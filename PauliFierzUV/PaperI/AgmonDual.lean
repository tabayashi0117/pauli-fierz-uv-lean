import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.Torus
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.PaperI.AgmonLattice
import PauliFierzUV.PaperI.PhaseMultiplication

/-!
# Paper I, Lemmas 7.6 (`lem:agmon`) & 7.7 (`lem:dual`): Torus Agmon Inequality and Dual Test Field

Paper I is arXiv:2610.34122. This module formalizes Section 7.3's torus Fourier analysis on the
reflection torus `T = (ℝ / 2 s ℤ)³` (fundamental domain `(-s, s)³`, volume `|T| = 8 s³`,
wavevectors `k_n = (π / s) n` for `n ∈ ℤ³`):
1. **3D complex cross product and reflection group `𝒢₀`** (`crossC`, `reflDiag`, `reflDiagC`,
   `reflDet`): BAC–CAB identity, Pythagorean norm identity `‖k × v‖² + ‖k · v‖² = |k|² ‖v‖²`,
   and equivariance `(J u) × (J v) = det(J) J (u × v)`.
2. **Reflection-torus Fourier modes and Parseval identity** (`reflWaveVec`, `reflMode`,
   `reflFourierSum`, `reflFourierEval`, `integral_openCube_reflFourierSum_norm_sq`): exact `L²`
   orthogonality on `(-s, s)³` and closure of `HasWeakGradOn` under `L²` convergence.
3. **Lemma 7.6 (`lem:agmon`)** (`paperI_lemma_7_6_agmon`): for any zero-mean Fourier coefficients
   `uhat : (Fin 3 → ℤ) → Vec3C` with finite `H¹` and `H²` torus norms `G` and `D`, the Fourier
   series converges absolutely to a continuous `2 s`-periodic vector field `u` satisfying
   `‖u x‖² ≤ C_A √G √D` everywhere on `ℝ³`, where `C_A = c₃ / (4 π³)` (`agmonCA`).
4. **Lemma 7.7 (`lem:dual` (a) & (b))** (`dualFieldCoeff`, `dualField`,
   `paperI_lemma_7_7_dual_a`, `paperI_lemma_7_7_dual_b`): from zero-mean divergence-free
   Fourier coefficients `ahat` with `L²(T)` mass `8 N` and `L²(T)` curl norm `√8 ‖ϖ‖`,
   the dual test field `g̃ = curl (-Δ_T)⁻¹ ã` (`g̃̂_n = (i / |k_n|²) k_n × â_n`) satisfies:
   - `g̃ ∈ C(ℝ³; ℂ³)` is `2 s`-periodic, real-valued (when `ahat` is Hermitian), and `H¹` on
     `(-s, s)³` and `Q = (0, s)³` (via `HasWeakGradOn`);
   - `curl g̃ = ã` in `L²((-s, s)³)` (and `L²(Q)`), `‖∇ g̃‖²_{L²(T)} = 8 N`,
     `‖Δ g̃‖²_{L²(T)} = 8 ‖ϖ‖²`, and `‖g̃ x‖² ≤ 8 C_A √N ‖ϖ‖` everywhere on `ℝ³`;
   - under reflection parity `â_{J n} = J â_n`, `g̃(J x) = det(J) J g̃(x)`, and on all six faces
     `x_j ∈ {0, s}` of `Q = [0, s]³`, the tangential components vanish (`n × g̃ = 0`).
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace ComplexConjugate
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier

namespace PauliFierzUV.PaperI

/-! ### Part 1: 3D complex cross product and reflection group `𝒢₀` -/

section CrossAndReflection

/-- 3D complex cross product `u × v` on `Vec3C = EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def crossC (u v : Vec3C) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
    | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
    | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

@[simp] lemma crossC_apply_0 (u v : Vec3C) : crossC u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma crossC_apply_1 (u v : Vec3C) : crossC u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma crossC_apply_2 (u v : Vec3C) : crossC u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma crossC_smul_left (c : ℂ) (u v : Vec3C) : crossC (c • u) v = c • crossC u v := by
  ext i
  fin_cases i <;> simp [crossC, WithLp.equiv_symm_apply] <;> ring

lemma crossC_smul_right (c : ℂ) (u v : Vec3C) : crossC u (c • v) = c • crossC u v := by
  ext i
  fin_cases i <;> simp [crossC, WithLp.equiv_symm_apply] <;> ring

lemma crossC_neg_left (u v : Vec3C) : crossC (-u) v = -crossC u v := by
  ext i
  fin_cases i <;> simp [crossC, WithLp.equiv_symm_apply] <;> ring

lemma crossC_zero_right (u : Vec3C) : crossC u 0 = 0 := by
  ext i
  fin_cases i <;> simp [crossC, WithLp.equiv_symm_apply]

/-- Complex bilinear dot product `∑_i u_i v_i` on `Vec3C`. -/
def dotC (u v : Vec3C) : ℂ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- BAC–CAB identity in `ℂ³` for a real vector `k : Vec3`:
`k × (k × v) = (k · v) k - |k|² v`. -/
lemma crossC_crossC_real (k : Vec3) (v : Vec3C) :
    crossC (vecToComplex 3 k) (crossC (vecToComplex 3 k) v)
      = dotC (vecToComplex 3 k) v • vecToComplex 3 k - ((‖k‖ ^ 2 : ℝ) : ℂ) • v := by
  have hnorm : ((‖k‖ ^ 2 : ℝ) : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 := by
    rw [norm_sq_vec, Fin.sum_univ_three]
    push_cast
    rfl
  ext i
  fin_cases i
  · change crossC (vecToComplex 3 k) (crossC (vecToComplex 3 k) v) 0
      = (dotC (vecToComplex 3 k) v • vecToComplex 3 k - ((‖k‖ ^ 2 : ℝ) : ℂ) • v) 0
    simp only [crossC_apply_0, crossC_apply_1, crossC_apply_2, dotC, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, vecToComplex_apply, hnorm]
    ring
  · change crossC (vecToComplex 3 k) (crossC (vecToComplex 3 k) v) 1
      = (dotC (vecToComplex 3 k) v • vecToComplex 3 k - ((‖k‖ ^ 2 : ℝ) : ℂ) • v) 1
    simp only [crossC_apply_0, crossC_apply_1, crossC_apply_2, dotC, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, vecToComplex_apply, hnorm]
    ring
  · change crossC (vecToComplex 3 k) (crossC (vecToComplex 3 k) v) 2
      = (dotC (vecToComplex 3 k) v • vecToComplex 3 k - ((‖k‖ ^ 2 : ℝ) : ℂ) • v) 2
    simp only [crossC_apply_0, crossC_apply_1, crossC_apply_2, dotC, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, vecToComplex_apply, hnorm]
    ring

/-- Complex conjugate coordinatewise on `Vec3C`. -/
noncomputable def conjVec3C (v : Vec3C) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => starRingEnd ℂ (v i)

@[simp] lemma conjVec3C_apply (v : Vec3C) (i : Fin 3) :
    conjVec3C v i = starRingEnd ℂ (v i) := rfl

lemma crossC_conj_real (k : Vec3) (v : Vec3C) :
    crossC (vecToComplex 3 k) (conjVec3C v) = conjVec3C (crossC (vecToComplex 3 k) v) := by
  ext i
  fin_cases i <;> simp [crossC, WithLp.equiv_symm_apply]

/-- Pythagorean norm identity for a real vector `k : Vec3` and complex vector `v : Vec3C`:
`‖k × v‖² + ‖k · v‖² = ‖k‖² ‖v‖²`. -/
lemma norm_sq_crossC_add_dotC (k : Vec3) (v : Vec3C) :
    ‖crossC (vecToComplex 3 k) v‖ ^ 2 + ‖dotC (vecToComplex 3 k) v‖ ^ 2
      = ‖k‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_vecC, norm_sq_vec, norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [crossC_apply_0, crossC_apply_1, crossC_apply_2, dotC, vecToComplex_apply,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- When `k · v = 0`, `‖k × v‖² = ‖k‖² ‖v‖²`. -/
lemma norm_sq_crossC_of_dotC_eq_zero {k : Vec3} {v : Vec3C}
    (hdiv : dotC (vecToComplex 3 k) v = 0) :
    ‖crossC (vecToComplex 3 k) v‖ ^ 2 = ‖k‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := norm_sq_crossC_add_dotC k v
  rw [hdiv, norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact h

/-- Diagonal reflection sign triple `σ : Fin 3 → ℤ` with `σ i ∈ {-1, 1}` (elements of `𝒢₀`). -/
def IsReflSign (σ : Fin 3 → ℤ) : Prop :=
  ∀ i : Fin 3, σ i = 1 ∨ σ i = -1

lemma IsReflSign.sq_eq_one {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (i : Fin 3) :
    (σ i : ℝ) ^ 2 = 1 := by
  rcases hσ i with h | h <;> simp [h]

lemma IsReflSign.sq_eq_one_int {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (i : Fin 3) :
    σ i * σ i = 1 := by
  rcases hσ i with h | h <;> simp [h]

/-- Determinant `det(J) = σ₀ σ₁ σ₂ ∈ {-1, 1}` of a diagonal reflection `σ ∈ 𝒢₀`. -/
def reflDet (σ : Fin 3 → ℤ) : ℝ :=
  (σ 0 : ℝ) * (σ 1 : ℝ) * (σ 2 : ℝ)

/-- Action of a diagonal reflection `J ∈ 𝒢₀` on integer lattice vectors `ℤ³`. -/
def reflInt (σ : Fin 3 → ℤ) (n : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => σ i * n i

/-- Action of a diagonal reflection `J ∈ 𝒢₀` on `Vec3`. -/
noncomputable def reflVec3 (σ : Fin 3 → ℤ) (x : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (σ i : ℝ) * x i

/-- Action of a diagonal reflection `J ∈ 𝒢₀` on `Vec3C`. -/
noncomputable def reflVec3C (σ : Fin 3 → ℤ) (v : Vec3C) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => ((σ i : ℝ) : ℂ) * v i

@[simp] lemma reflVec3_apply (σ : Fin 3 → ℤ) (x : Vec3) (i : Fin 3) :
    reflVec3 σ x i = (σ i : ℝ) * x i := rfl

@[simp] lemma reflVec3C_apply (σ : Fin 3 → ℤ) (v : Vec3C) (i : Fin 3) :
    reflVec3C σ v i = ((σ i : ℝ) : ℂ) * v i := rfl

lemma reflInt_involutive {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) :
    Function.Involutive (reflInt σ) := by
  intro n
  ext i
  simp only [reflInt, ← mul_assoc, hσ.sq_eq_one_int i, one_mul]

lemma reflInt_sqNorm {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (n : Fin 3 → ℤ) :
    intSqNorm3 (reflInt σ n) = intSqNorm3 n := by
  unfold intSqNorm3 reflInt
  simp only [Int.cast_mul, mul_pow, hσ.sq_eq_one 0, hσ.sq_eq_one 1, hσ.sq_eq_one 2, one_mul]

lemma reflVec3C_smul (σ : Fin 3 → ℤ) (c : ℂ) (v : Vec3C) :
    reflVec3C σ (c • v) = c • reflVec3C σ v := by
  ext i; simp [reflVec3C, WithLp.equiv_symm_apply]; ring

/-- Cross-product equivariance under diagonal reflections `J ∈ 𝒢₀`:
`(J u) × (J v) = det(J) J (u × v)`. -/
lemma crossC_reflVec3C {σ : Fin 3 → ℤ} (hσ : IsReflSign σ) (u v : Vec3C) :
    crossC (reflVec3C σ u) (reflVec3C σ v) = (reflDet σ : ℂ) • reflVec3C σ (crossC u v) := by
  have h0 : ((σ 0 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hσ.sq_eq_one 0
  have h1 : ((σ 1 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hσ.sq_eq_one 1
  have h2 : ((σ 2 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hσ.sq_eq_one 2
  ext i
  fin_cases i
  · simp only [reflVec3C_apply, PiLp.smul_apply, smul_eq_mul, reflDet, Complex.ofReal_mul]
    calc ((σ 1 : ℝ) : ℂ) * u 1 * (((σ 2 : ℝ) : ℂ) * v 2) -
            ((σ 2 : ℝ) : ℂ) * u 2 * (((σ 1 : ℝ) : ℂ) * v 1)
        = ((σ 0 : ℝ) : ℂ) ^ 2 * (((σ 1 : ℝ) : ℂ) * ((σ 2 : ℝ) : ℂ) * (u 1 * v 2 - u 2 * v 1)) := by
            rw [h0, one_mul]; ring
      _ = ((σ 0 : ℝ) : ℂ) * ((σ 1 : ℝ) : ℂ) * ((σ 2 : ℝ) : ℂ) *
            (((σ 0 : ℝ) : ℂ) * (u 1 * v 2 - u 2 * v 1)) := by ring
  · simp only [reflVec3C_apply, PiLp.smul_apply, smul_eq_mul, reflDet, Complex.ofReal_mul]
    calc ((σ 2 : ℝ) : ℂ) * u 2 * (((σ 0 : ℝ) : ℂ) * v 0) -
            ((σ 0 : ℝ) : ℂ) * u 0 * (((σ 2 : ℝ) : ℂ) * v 2)
        = ((σ 1 : ℝ) : ℂ) ^ 2 * (((σ 2 : ℝ) : ℂ) * ((σ 0 : ℝ) : ℂ) * (u 2 * v 0 - u 0 * v 2)) := by
            rw [h1, one_mul]; ring
      _ = ((σ 0 : ℝ) : ℂ) * ((σ 1 : ℝ) : ℂ) * ((σ 2 : ℝ) : ℂ) *
            (((σ 1 : ℝ) : ℂ) * (u 2 * v 0 - u 0 * v 2)) := by ring
  · simp only [reflVec3C_apply, PiLp.smul_apply, smul_eq_mul, reflDet, Complex.ofReal_mul]
    calc ((σ 0 : ℝ) : ℂ) * u 0 * (((σ 1 : ℝ) : ℂ) * v 1) -
            ((σ 1 : ℝ) : ℂ) * u 1 * (((σ 0 : ℝ) : ℂ) * v 0)
        = ((σ 2 : ℝ) : ℂ) ^ 2 * (((σ 0 : ℝ) : ℂ) * ((σ 1 : ℝ) : ℂ) * (u 0 * v 1 - u 1 * v 0)) := by
            rw [h2, one_mul]; ring
      _ = ((σ 0 : ℝ) : ℂ) * ((σ 1 : ℝ) : ℂ) * ((σ 2 : ℝ) : ℂ) *
            (((σ 2 : ℝ) : ℂ) * (u 0 * v 1 - u 1 * v 0)) := by ring

/-- Coordinate reflection `J_j` flipping coordinate `j` and fixing the other two coordinates. -/
def coordRefl (j : Fin 3) : Fin 3 → ℤ :=
  fun i => if i = j then -1 else 1

lemma isReflSign_coordRefl (j : Fin 3) : IsReflSign (coordRefl j) := fun i => by
  unfold coordRefl; split_ifs <;> simp

lemma reflDet_coordRefl (j : Fin 3) : reflDet (coordRefl j) = -1 := by
  fin_cases j <;> simp [reflDet, coordRefl]

end CrossAndReflection

/-! ### Part 2: Reflection-torus Fourier modes, Parseval, and `L²`-closed weak gradients -/

section ReflectionTorusFourier

/-- Reflection-torus wavevector `k_n = (π / s) n ∈ ℝ³` for `T = (ℝ / 2 s ℤ)³`. -/
noncomputable def reflWaveVec (s : ℝ) (n : Fin 3 → ℤ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (Real.pi / s) * (n i : ℝ)

@[simp] lemma reflWaveVec_apply (s : ℝ) (n : Fin 3 → ℤ) (i : Fin 3) :
    reflWaveVec s n i = (Real.pi / s) * (n i : ℝ) := rfl

lemma norm_sq_reflWaveVec (s : ℝ) (n : Fin 3 → ℤ) :
    ‖reflWaveVec s n‖ ^ 2 = (Real.pi / s) ^ 2 * intSqNorm3 n := by
  rw [norm_sq_vec, Fin.sum_univ_three]
  simp only [reflWaveVec_apply, intSqNorm3, mul_pow]
  ring

lemma reflWaveVec_reflInt (s : ℝ) (σ n : Fin 3 → ℤ) :
    reflWaveVec s (reflInt σ n) = reflVec3 σ (reflWaveVec s n) := by
  ext i; simp [reflWaveVec, reflInt, reflVec3, WithLp.equiv_symm_apply]; ring

lemma reflWaveVec_neg (s : ℝ) (n : Fin 3 → ℤ) :
    reflWaveVec s (-n) = -reflWaveVec s n := by
  ext i; simp [reflWaveVec, WithLp.equiv_symm_apply]

/-- Plane-wave factor `e_n(x) = exp(i (π / s) ⟨n, x⟩)` on the reflection torus `T = (ℝ / 2 s ℤ)³`. -/
noncomputable def reflMode (s : ℝ) (n : Fin 3 → ℤ) (x : Vec3) : ℂ :=
  Complex.exp (Complex.I * ((⟪reflWaveVec s n, x⟫_ℝ : ℝ) : ℂ))

lemma norm_reflMode (s : ℝ) (n : Fin 3 → ℤ) (x : Vec3) : ‖reflMode s n x‖ = 1 := by
  unfold reflMode
  rw [mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_reflMode (s : ℝ) (n : Fin 3 → ℤ) : Continuous (reflMode s n) := by
  unfold reflMode
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

lemma contDiff_reflMode (s : ℝ) (n : Fin 3 → ℤ) : ContDiff ℝ ∞ (reflMode s n) := by
  have hinner : ContDiff ℝ ∞ (fun x : Vec3 => ⟪reflWaveVec s n, x⟫_ℝ) :=
    (innerSL ℝ (reflWaveVec s n)).contDiff
  have harg : ContDiff ℝ ∞ (fun x : Vec3 => Complex.I * ((⟪reflWaveVec s n, x⟫_ℝ : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hinner)
  exact Complex.contDiff_exp.comp harg

lemma hasFDerivAt_reflMode (s : ℝ) (n : Fin 3 → ℤ) (x : Vec3) :
    HasFDerivAt (reflMode s n)
      ((Complex.I * reflMode s n x) •
        (Complex.ofRealCLM.comp (innerSL ℝ (reflWaveVec s n)))) x := by
  have h1 : HasFDerivAt (fun y : Vec3 => ((⟪reflWaveVec s n, y⟫_ℝ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ (reflWaveVec s n))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ (reflWaveVec s n)).hasFDerivAt
  have h2 := h1.const_mul Complex.I
  have h3 := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x h2
  change HasFDerivAt (Complex.exp ∘ fun y : Vec3 => Complex.I * ((⟪reflWaveVec s n, y⟫_ℝ : ℝ) : ℂ)) _ x
  refine h3.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, reflMode]
  ring

lemma fderiv_reflMode_stdBasis (s : ℝ) (n : Fin 3 → ℤ) (x : Vec3) (j : Fin 3) :
    fderiv ℝ (reflMode s n) x (stdBasis j)
      = Complex.I * (reflWaveVec s n j : ℂ) * reflMode s n x := by
  rw [(hasFDerivAt_reflMode s n x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, inner_stdBasis_right, smul_eq_mul]
  ring

lemma reflMode_periodic (s : ℝ) {hs : s ≠ 0} (n : Fin 3 → ℤ) (x : Vec3) (j : Fin 3) (m : ℤ) :
    reflMode s n (x + ((m : ℝ) * (2 * s)) • stdBasis j) = reflMode s n x := by
  unfold reflMode
  rw [inner_add_right, inner_smul_right, inner_stdBasis_right, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  have harg : Complex.I * (((m : ℝ) * (2 * s) * reflWaveVec s n j : ℝ) : ℂ)
      = ((m * n j : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    simp only [reflWaveVec_apply, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    field_simp [hsc]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma reflMode_reflVec3 (s : ℝ) (σ n : Fin 3 → ℤ) (x : Vec3) :
    reflMode s n (reflVec3 σ x) = reflMode s (reflInt σ n) x := by
  unfold reflMode
  congr 2
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, reflWaveVec_apply, reflVec3_apply, reflInt,
    Int.cast_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma reflMode_neg_conj (s : ℝ) (n : Fin 3 → ℤ) (x : Vec3) :
    reflMode s (-n) x = starRingEnd ℂ (reflMode s n x) := by
  unfold reflMode
  rw [← Complex.exp_conj, reflWaveVec_neg, inner_neg_left]
  simp

/-- Finite Fourier partial sum on the reflection torus `T = (ℝ / 2 s ℤ)³`. -/
noncomputable def reflFourierSum (s : ℝ) (F : Finset (Fin 3 → ℤ))
    (uhat : (Fin 3 → ℤ) → Vec3C) (x : Vec3) : Vec3C :=
  ∑ n ∈ F, reflMode s n x • uhat n

/-- Infinite Fourier series evaluation `u(x) = ∑'_n e_n(x) uhat_n` on `T = (ℝ / 2 s ℤ)³`. -/
noncomputable def reflFourierEval (s : ℝ) (uhat : (Fin 3 → ℤ) → Vec3C) (x : Vec3) : Vec3C :=
  ∑' n : Fin 3 → ℤ, reflMode s n x • uhat n

/-- 1D Fourier orthogonality on `(-s, s)`:
`∫ t in (-s)..s, exp(i (π / s) m t) = if m = 0 then 2 s else 0`. -/
private lemma intervalIntegral_exp_symm {s : ℝ} (hs : 0 < s) (m : ℤ) :
    ∫ t in (-s)..s, Complex.exp (Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ))
      = if m = 0 then ((2 * s : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    push_cast; ring
  · simp only [hm, ↓reduceIte]
    set c : ℂ := Complex.I * ((Real.pi * (m : ℝ) / s : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
      exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hm') hs.ne'
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((Real.pi / s * (m : ℝ) * t : ℝ) : ℂ)))
        = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      funext t; congr 1; simp only [c, Complex.ofReal_mul, Complex.ofReal_div]; ring
    rw [hfun]
    have hderiv : ∀ t ∈ Set.uIcc (-s) s,
        HasDerivAt (fun r : ℝ => Complex.exp (c * (r : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun r : ℝ => c * (r : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1).div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume (-s) s :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpos : c * (s : ℂ) = (m : ℂ) * (↑Real.pi * Complex.I) := by
      simp only [c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      field_simp [hsc]
    have hneg : c * ((-s : ℝ) : ℂ) = -((m : ℂ) * (↑Real.pi * Complex.I)) := by
      rw [Complex.ofReal_neg, mul_neg, hpos]
    rw [hpos, hneg]
    have hexp_eq : Complex.exp ((m : ℂ) * (↑Real.pi * Complex.I))
        = Complex.exp (-((m : ℂ) * (↑Real.pi * Complex.I))) := by
      have hdiff : (m : ℂ) * (↑Real.pi * Complex.I)
          = -((m : ℂ) * (↑Real.pi * Complex.I)) + (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
      conv_lhs => rw [hdiff]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]

/-- 3D product integral over the symmetric cube `openCube 0 (2 * s) = (-s, s)³`. -/
private lemma setIntegral_symmCube_prod {s : ℝ} (hs : 0 ≤ s) (g : Fin 3 → ℝ → ℂ) :
    ∫ x in openCube 0 (2 * s), ∏ i : Fin 3, g i (x i)
      = ∏ i : Fin 3, ∫ t in (-s)..s, g i t := by
  have hab : ∀ i : Fin 3, (0 : Vec3) i - (2 * s) / 2 = -s ∧ (0 : Vec3) i + (2 * s) / 2 = s := by
    intro i; simp
  have hpre : openCube 0 (2 * s) = (vecMeasurableEquivPi 3) ⁻¹'
      Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-s) s) := by
    ext x
    simp only [openCube, openCubeD, openBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    rw [(hab i).1, (hab i).2]
    rfl
  have heq : ∫ x in openCube 0 (2 * s), ∏ i : Fin 3, g i (x i)
      = ∫ y in Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-s) s), ∏ i : Fin 3, g i (y i) := by
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding
      (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-s) s)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i))
      = fun y : Fin 3 → ℝ => ∏ i : Fin 3, (Set.Ioo (-s) s).indicator (g i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-s) s)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

/-- Exact orthogonality of `reflMode s n` on `(-s, s)³`:
`∫_{(-s, s)³} conj(e_n(x)) e_m(x) dx = if n = m then 8 s³ else 0`. -/
theorem setIntegral_symmCube_reflMode_orth {s : ℝ} (hs : 0 < s) (n m : Fin 3 → ℤ) :
    ∫ x in openCube 0 (2 * s), starRingEnd ℂ (reflMode s n x) * reflMode s m x
      = if n = m then ((8 * s ^ 3 : ℝ) : ℂ) else 0 := by
  have hpt : (fun x : Vec3 => starRingEnd ℂ (reflMode s n x) * reflMode s m x)
      = fun x => ∏ i : Fin 3, Complex.exp (Complex.I *
          ((Real.pi / s * ((m i - n i : ℤ) : ℝ) * x i : ℝ) : ℂ)) := by
    funext x
    rw [← reflMode_neg_conj]
    unfold reflMode
    rw [← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, reflWaveVec_apply, Pi.neg_apply, Int.cast_neg,
      Int.cast_sub, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg]
    ring
  rw [hpt, setIntegral_symmCube_prod hs.le
    (fun i t => Complex.exp (Complex.I * ((Real.pi / s * ((m i - n i : ℤ) : ℝ) * t : ℝ) : ℂ)))]
  have hcoord : ∀ i : Fin 3,
      (∫ t in (-s)..s, Complex.exp (Complex.I * ((Real.pi / s * ((m i - n i : ℤ) : ℝ) * t : ℝ) : ℂ)))
        = if m i - n i = 0 then ((2 * s : ℝ) : ℂ) else 0 := fun i =>
    intervalIntegral_exp_symm hs (m i - n i)
  simp_rw [hcoord]
  by_cases hnm : n = m
  · subst hnm
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  · simp only [hnm, ↓reduceIte]
    have hex : ∃ i : Fin 3, m i - n i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnm (funext fun i => (sub_eq_zero.1 (hall i)).symm)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Exact Parseval identity for any finite scalar Fourier sum on `(-s, s)³`:
`∫_{(-s, s)³} ‖∑_{n ∈ F} e_n(x) c_n‖² dx = 8 s³ ∑_{n ∈ F} ‖c_n‖²`. -/
theorem setIntegral_symmCube_scalarFourierSum_norm_sq {s : ℝ} (hs : 0 < s)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ∫ x in openCube 0 (2 * s), ‖∑ n ∈ F, reflMode s n x * c n‖ ^ 2
      = 8 * s ^ 3 * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  have hint : ∀ n m : Fin 3 → ℤ,
      Integrable (fun x : Vec3 => (starRingEnd ℂ (c n) * c m) *
        (starRingEnd ℂ (reflMode s n x) * reflMode s m x))
        (volume.restrict (openCube 0 (2 * s))) := fun n m => by
    refine IntegrableOn.integrable ?_
    have hcont : Continuous (fun x : Vec3 => (starRingEnd ℂ (c n) * c m) *
        (starRingEnd ℂ (reflMode s n x) * reflMode s m x)) :=
      continuous_const.mul ((Complex.continuous_conj.comp (continuous_reflMode s n)).mul
        (continuous_reflMode s m))
    have hsub : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx i => by
      have hi := hx i
      change x i ∈ Set.Ioo ((0 : Vec3) i - (2 * s) / 2) ((0 : Vec3) i + (2 * s) / 2) at hi
      simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set hsub
  have hexpand : ∀ x : Vec3,
      ((‖∑ n ∈ F, reflMode s n x * c n‖ ^ 2 : ℝ) : ℂ)
        = ∑ n ∈ F, ∑ m ∈ F, (starRingEnd ℂ (c n) * c m) *
            (starRingEnd ℂ (reflMode s n x) * reflMode s m x) := fun x => by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]; ring
  have hC : ((∫ x in openCube 0 (2 * s), ‖∑ n ∈ F, reflMode s n x * c n‖ ^ 2 : ℝ) : ℂ)
      = ((8 * s ^ 3 * ∑ n ∈ F, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have h_ofReal : ((∫ x in openCube 0 (2 * s), ‖∑ n ∈ F, reflMode s n x * c n‖ ^ 2 : ℝ) : ℂ)
        = ∫ x in openCube 0 (2 * s), ((‖∑ n ∈ F, reflMode s n x * c n‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (f := fun x => ‖∑ n ∈ F, reflMode s n x * c n‖ ^ 2)).symm
    rw [h_ofReal]
    simp_rw [hexpand]
    rw [integral_finsetSum F fun n _ => integrable_finsetSum F fun m _ => hint n m]
    have hinner : ∀ n ∈ F,
        ∫ x in openCube 0 (2 * s), ∑ m ∈ F, (starRingEnd ℂ (c n) * c m) *
            (starRingEnd ℂ (reflMode s n x) * reflMode s m x)
          = ((8 * s ^ 3 : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := fun n hn => by
      rw [integral_finsetSum F fun m _ => hint n m]
      have hterm : ∀ m ∈ F,
          ∫ x in openCube 0 (2 * s), (starRingEnd ℂ (c n) * c m) *
              (starRingEnd ℂ (reflMode s n x) * reflMode s m x)
            = if n = m then ((8 * s ^ 3 : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := fun m _ => by
        rw [integral_const_mul, setIntegral_symmCube_reflMode_orth hs n m]
        split_ifs with hnm
        · subst hnm
          rw [Complex.conj_mul', Complex.ofReal_pow, mul_comm]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq F n, ite_eq_left hn]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    push_cast; rfl
  exact Complex.ofReal_injective hC

/-- Exact Parseval identity for finite `Vec3C`-valued Fourier sums on `(-s, s)³`:
`∫_{(-s, s)³} ‖∑_{n ∈ F} e_n(x) uhat_n‖² dx = 8 s³ ∑_{n ∈ F} ‖uhat_n‖²`. -/
theorem setIntegral_symmCube_reflFourierSum_norm_sq {s : ℝ} (hs : 0 < s)
    (F : Finset (Fin 3 → ℤ)) (uhat : (Fin 3 → ℤ) → Vec3C) :
    ∫ x in openCube 0 (2 * s), ‖reflFourierSum s F uhat x‖ ^ 2
      = 8 * s ^ 3 * ∑ n ∈ F, ‖uhat n‖ ^ 2 := by
  have hcomp : ∀ x : Vec3, ‖reflFourierSum s F uhat x‖ ^ 2
      = ∑ i : Fin 3, ‖∑ n ∈ F, reflMode s n x * uhat n i‖ ^ 2 := fun x => by
    rw [norm_sq_vecC]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [reflFourierSum, WithLp.ofLp_sum]
  have hint_i : ∀ i : Fin 3,
      Integrable (fun x : Vec3 => ‖∑ n ∈ F, reflMode s n x * uhat n i‖ ^ 2)
        (volume.restrict (openCube 0 (2 * s))) := fun i => by
    have hcont : Continuous (fun x : Vec3 => ‖∑ n ∈ F, reflMode s n x * uhat n i‖ ^ 2) :=
      (continuous_finsetSum F fun n _ => (continuous_reflMode s n).mul continuous_const).norm.pow 2
    have hsub : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
      have hj := hx j
      change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
      simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set hsub
  simp_rw [hcomp]
  rw [integral_finsetSum _ fun i _ => hint_i i]
  simp_rw [setIntegral_symmCube_scalarFourierSum_norm_sq hs F (fun n => uhat n _),
    ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := F)]
  congr 1
  exact Finset.sum_congr rfl fun n _ => (norm_sq_vecC (uhat n)).symm

/-- Monotone exhaustion of `ℤ³` by `intBox3 N`: for any nonnegative summable `f : ℤ³ → ℝ`,
`∑_{n ∈ intBox3 N} f n → ∑' n, f n` as `N → ∞`. -/
private lemma tendsto_sum_intBox3_of_nonneg {f : (Fin 3 → ℤ) → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑ n ∈ intBox3 N, f n) atTop (𝓝 (∑' n, f n)) := by
  have hmono : Monotone fun N : ℕ => ∑ n ∈ intBox3 N, f n := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_intBox3_iff.2 ((mem_intBox3_iff.1 hk).trans hmn))
      (fun k _ _ => hf_nn k)
  have hle_tsum : ∀ N : ℕ, ∑ n ∈ intBox3 N, f n ≤ ∑' n, f n :=
    fun N => hf.sum_le_tsum (intBox3 N) fun k _ => hf_nn k
  have hbdd : BddAbove (Set.range fun N : ℕ => ∑ n ∈ intBox3 N, f n) :=
    ⟨∑' n, f n, by rintro _ ⟨N, rfl⟩; exact hle_tsum N⟩
  have hsup_eq : ⨆ N : ℕ, ∑ n ∈ intBox3 N, f n = ∑' n, f n := by
    refine le_antisymm (ciSup_le hle_tsum) ?_
    refine hf.tsum_le_of_sum_le fun F => ?_
    let N : ℕ := F.sup intLinfNorm3
    have hsub : F ⊆ intBox3 N := fun k hk =>
      mem_intBox3_iff.2 (Finset.le_sup (f := intLinfNorm3) hk)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hf_nn k).trans
      (le_ciSup hbdd N)
  rw [← hsup_eq]
  exact tendsto_atTop_ciSup hmono hbdd

/-- Hilbert-space `L²` norm squared identity via `L2.inner_def`. -/
private lemma lp2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have hpt : (fun x => ⟪(f : α → ℂ) x, (f : α → ℂ) x⟫_ℂ)
      = fun x => ((‖(f : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp
  have hof : ∫ x, ((‖(f : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (Lp.memLp f).norm.integrable_sq
  rw [hpt, hof] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Existence of an `L²((-s, s)³)` Fourier series limit for any `ℓ²` coefficient family `c : ℤ³ → ℂ`:
there is a function `f ∈ L²((-s, s)³)` such that the cubic partial sums on `intBox3 N` converge to
`f` in `L²((-s, s)³)` and `∫_{(-s, s)³} ‖f‖² = 8 s³ ∑' n, ‖c n‖²`. -/
theorem exists_L2_reflFourier_limit {s : ℝ} (hs : 0 < s)
    (c : (Fin 3 → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2) :
    ∃ f : Vec3 → ℂ,
      MemLp f 2 (volume.restrict (openCube 0 (2 * s))) ∧
      Tendsto (fun N : ℕ => ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 N, reflMode s n x * c n) - f x‖ ^ 2) atTop (𝓝 0) ∧
      ∫ x in openCube 0 (2 * s), ‖f x‖ ^ 2 = 8 * s ^ 3 * ∑' n, ‖c n‖ ^ 2 := by
  let μ : Measure Vec3 := volume.restrict (openCube 0 (2 * s))
  let S : ℕ → Vec3 → ℂ := fun N x => ∑ n ∈ intBox3 N, reflMode s n x * c n
  have hS_cont : ∀ N, Continuous (S N) := fun N =>
    continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
  have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hS_mem : ∀ N, MemLp (S N) 2 μ := fun N => by
    have hcb : ContinuousOn (S N) (closedBox (fun _ => -s) (fun _ => s)) :=
      (hS_cont N).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => -s) (fun _ => s)).exists_bound_of_continuousOn hcb
    have hfin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ]
      exact volume_openCube_lt_top 0 (2 * s)
    have : IsFiniteMeasure μ := ⟨hfin⟩
    refine MemLp.of_bound (hS_cont N).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_openCube 0 (2 * s))] with x hx
    exact hM x (hsub_box hx)
  let seq : ℕ → Lp ℂ 2 μ := fun N => (hS_mem N).toLp (S N)
  -- Norm squared of difference `seq N - seq M` equals `8 s³ ∑_{n ∈ box N \ box M} ‖c n‖²`.
  have hdiff_sq : ∀ {M N : ℕ}, M ≤ N →
      ‖seq N - seq M‖ ^ 2 = 8 * s ^ 3 * ∑ n ∈ intBox3 N \ intBox3 M, ‖c n‖ ^ 2 := by
    intro M N hMN
    have hsub : intBox3 M ⊆ intBox3 N := fun n hn => by
      rw [mem_intBox3_iff] at hn ⊢; omega
    have hdiff_fn : ∀ x : Vec3, S N x - S M x = ∑ n ∈ intBox3 N \ intBox3 M, reflMode s n x * c n :=
      fun x => by
        simp only [S]
        rw [← Finset.sum_sdiff hsub]
        ring
    have hnorm : ‖seq N - seq M‖ ^ 2 = ∫ x in openCube 0 (2 * s), ‖S N x - S M x‖ ^ 2 := by
      have hae : ((seq N - seq M : Lp ℂ 2 μ) : Vec3 → ℂ) =ᵐ[μ] fun x => S N x - S M x := by
        filter_upwards [Lp.coeFn_sub (seq N) (seq M), (hS_mem N).coeFn_toLp, (hS_mem M).coeFn_toLp]
          with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [lp2_norm_sq_eq_integral (seq N - seq M)]
      exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    rw [hnorm]
    simp_rw [hdiff_fn]
    exact setIntegral_symmCube_scalarFourierSum_norm_sq hs (intBox3 N \ intBox3 M) c
  -- `seq` is Cauchy in `Lp ℂ 2 μ` because `∑ ‖c n‖² < ∞`.
  have hSum_tendsto : Tendsto (fun N : ℕ => ∑ n ∈ intBox3 N, ‖c n‖ ^ 2) atTop (𝓝 (∑' n, ‖c n‖ ^ 2)) :=
    tendsto_sum_intBox3_of_nonneg (fun _ => sq_nonneg _) hc
  have hCauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / (8 * s ^ 3) := by positivity
    have hCauchy_sum := hSum_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hCauchy_sum
    obtain ⟨N₀, hN₀⟩ := hCauchy_sum (ε ^ 2 / (8 * s ^ 3)) hε2
    refine ⟨N₀, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    have hsub : intBox3 m ⊆ intBox3 n := fun k hk => by rw [mem_intBox3_iff] at hk ⊢; omega
    have hdist_sum : ∑ k ∈ intBox3 n \ intBox3 m, ‖c k‖ ^ 2 < ε ^ 2 / (8 * s ^ 3) := by
      have h1 := hN₀ n hn m hm
      rw [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)),
        ← Finset.sum_sdiff_eq_sub hsub] at h1
      exact h1
    have hsq : ‖seq n - seq m‖ ^ 2 < ε ^ 2 := by
      rw [hdiff_sq hmn]
      have h8 : 0 < 8 * s ^ 3 := by positivity
      calc 8 * s ^ 3 * ∑ k ∈ intBox3 n \ intBox3 m, ‖c k‖ ^ 2
          < 8 * s ^ 3 * (ε ^ 2 / (8 * s ^ 3)) := mul_lt_mul_of_pos_left hdist_sum h8
        _ = ε ^ 2 := mul_div_cancel₀ _ h8.ne'
    nlinarith [norm_nonneg (seq n - seq m)]
  obtain ⟨F_lp, hF_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨(F_lp : Vec3 → ℂ), Lp.memLp F_lp, ?_, ?_⟩
  · have hnorm_sq : Tendsto (fun N : ℕ => ‖seq N - F_lp‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ‖seq N - F_lp‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hF_lim
      simpa using h1.pow 2
    refine hnorm_sq.congr fun N => ?_
    have hae : ((seq N - F_lp : Lp ℂ 2 μ) : Vec3 → ℂ) =ᵐ[μ] fun x => S N x - F_lp x := by
      filter_upwards [Lp.coeFn_sub (seq N) F_lp, (hS_mem N).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [lp2_norm_sq_eq_integral (seq N - F_lp)]
    exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
  · have hlim1 : Tendsto (fun N : ℕ => ‖seq N‖ ^ 2) atTop (𝓝 (‖F_lp‖ ^ 2)) :=
      (hF_lim.norm).pow 2
    have hlim2 : Tendsto (fun N : ℕ => ‖seq N‖ ^ 2) atTop (𝓝 (8 * s ^ 3 * ∑' n, ‖c n‖ ^ 2)) := by
      have heq : (fun N : ℕ => ‖seq N‖ ^ 2) = fun N => 8 * s ^ 3 * ∑ n ∈ intBox3 N, ‖c n‖ ^ 2 := by
        funext N
        rw [lp2_norm_sq_eq_integral (seq N)]
        have hcongr : ∫ x, ‖(seq N : Vec3 → ℂ) x‖ ^ 2 ∂μ
            = ∫ x in openCube 0 (2 * s), ‖S N x‖ ^ 2 :=
          integral_congr_ae ((hS_mem N).coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
        rw [hcongr]
        exact setIntegral_symmCube_scalarFourierSum_norm_sq hs (intBox3 N) c
      rw [heq]
      exact hSum_tendsto.const_mul (8 * s ^ 3)
    have hnormF : ‖F_lp‖ ^ 2 = ∫ x in openCube 0 (2 * s), ‖F_lp x‖ ^ 2 :=
      lp2_norm_sq_eq_integral F_lp
    rw [← hnormF]
    exact tendsto_nhds_unique hlim1 hlim2

/-- Closure of `HasWeakGradOn` under `L²(Ω)` convergence: if `(u_N, g_N)` satisfy
`HasWeakGradOn Ω (u_N) (g_N)` and converge in `L²(Ω)` to `(u, g)`, then `HasWeakGradOn Ω u g`. -/
theorem hasWeakGradOn_of_L2_tendsto {d : ℕ} {Ω : Set (Vec d)}
    {u : Vec d → ℂ} {g : Vec d → VecC d}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    {un : ℕ → Vec d → ℂ} {gn : ℕ → Vec d → VecC d}
    (hwg : ∀ N, HasWeakGradOn Ω (un N) (gn N))
    (hu_lim : Tendsto (fun N => ∫ x in Ω, ‖un N x - u x‖ ^ 2) atTop (𝓝 0))
    (hg_lim : Tendsto (fun N => ∫ x in Ω, ‖gn N x - g x‖ ^ 2) atTop (𝓝 0)) :
    HasWeakGradOn Ω u g := by
  refine ⟨hu, hg, fun φ hφ hcs hsupp i => ?_⟩
  let μ := volume.restrict Ω
  have hφ_mem : MemLp (fun x : Vec d => (φ x : ℂ)) 2 μ :=
    ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hcs.comp_left Complex.ofReal_zero)).mono_measure Measure.restrict_le_self
  have hdφ_cont : Continuous (fun x : Vec d => (fderiv ℝ φ x (stdBasis i) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdφ_cs : HasCompactSupport (fun x : Vec d => (fderiv ℝ φ x (stdBasis i) : ℂ)) :=
    ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)).comp_left
      Complex.ofReal_zero
  have hdφ_mem : MemLp (fun x : Vec d => (fderiv ℝ φ x (stdBasis i) : ℂ)) 2 μ :=
    (hdφ_cont.memLp_of_hasCompactSupport hdφ_cs).mono_measure Measure.restrict_le_self
  -- Left-hand side convergence via Cauchy–Schwarz in `L²(Ω)`.
  have hL_tend : Tendsto (fun N => ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * un N x)
      atTop (𝓝 (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun N => Real.sqrt (∫ x in Ω, ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ ^ 2) *
        Real.sqrt (∫ x in Ω, ‖un N x - u x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hu_lim).const_mul _
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsqrt
    have hi1 : Integrable (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * un N x) μ :=
      hdφ_mem.integrable_mul (hwg N).1
    have hi2 : Integrable (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * u x) μ :=
      hdφ_mem.integrable_mul hu
    rw [← integral_sub hi1 hi2]
    have hsub : ∀ x, (fderiv ℝ φ x (stdBasis i) : ℂ) * un N x - (fderiv ℝ φ x (stdBasis i) : ℂ) * u x
        = (fderiv ℝ φ x (stdBasis i) : ℂ) * (un N x - u x) := fun x => by ring
    simp_rw [hsub]
    calc ‖∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (un N x - u x)‖
        ≤ ∫ x in Ω, ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ * ‖un N x - u x‖ := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          exact integral_congr_ae (Eventually.of_forall fun x => norm_mul _ _)
      _ ≤ (∫ x in Ω, ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ x in Ω, ‖un N x - u x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          have h2 : ENNReal.ofReal 2 = 2 := by norm_num
          simpa only [one_div] using MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
            Real.HolderConjugate.two_two
            (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun _ => norm_nonneg _)
            (h2.symm ▸ hdφ_mem.norm) (h2.symm ▸ ((hwg N).1.sub hu).norm)
      _ = Real.sqrt (∫ x in Ω, ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ ^ 2) *
          Real.sqrt (∫ x in Ω, ‖un N x - u x‖ ^ 2) := by
          simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  -- Right-hand side convergence via Cauchy–Schwarz in `L²(Ω)`.
  have hR_tend : Tendsto (fun N => -(∫ x in Ω, (φ x : ℂ) * gn N x i))
      atTop (𝓝 (-(∫ x in Ω, (φ x : ℂ) * g x i))) := by
    refine Filter.Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun N => Real.sqrt (∫ x in Ω, ‖(φ x : ℂ)‖ ^ 2) *
        Real.sqrt (∫ x in Ω, ‖gn N x - g x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hg_lim).const_mul _
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsqrt
    have hgn_i : MemLp (fun x => gn N x i) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' (hwg N).2.1
    have hg_i : MemLp (fun x => g x i) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' hg
    have hi1 : Integrable (fun x => (φ x : ℂ) * gn N x i) μ := hφ_mem.integrable_mul hgn_i
    have hi2 : Integrable (fun x => (φ x : ℂ) * g x i) μ := hφ_mem.integrable_mul hg_i
    rw [← integral_sub hi1 hi2]
    have hsub : ∀ x, (φ x : ℂ) * gn N x i - (φ x : ℂ) * g x i
        = (φ x : ℂ) * (gn N x i - g x i) := fun x => by ring
    simp_rw [hsub]
    have hcoord_le : ∫ x in Ω, ‖gn N x i - g x i‖ ^ 2 ≤ ∫ x in Ω, ‖gn N x - g x‖ ^ 2 := by
      refine integral_mono (hgn_i.sub hg_i).norm.integrable_sq ((hwg N).2.1.sub hg).norm.integrable_sq
        fun x => ?_
      have h1 : ‖gn N x i - g x i‖ = ‖(gn N x - g x) i‖ := rfl
      rw [h1, norm_sq_vecC]
      exact Finset.single_le_sum (f := fun j : Fin d => ‖(gn N x - g x) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    calc ‖∫ x in Ω, (φ x : ℂ) * (gn N x i - g x i)‖
        ≤ ∫ x in Ω, ‖(φ x : ℂ)‖ * ‖gn N x i - g x i‖ := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          exact integral_congr_ae (Eventually.of_forall fun x => norm_mul _ _)
      _ ≤ (∫ x in Ω, ‖(φ x : ℂ)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ x in Ω, ‖gn N x i - g x i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          have h2 : ENNReal.ofReal 2 = 2 := by norm_num
          simpa only [one_div] using MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
            Real.HolderConjugate.two_two
            (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun _ => norm_nonneg _)
            (h2.symm ▸ hφ_mem.norm) (h2.symm ▸ (hgn_i.sub hg_i).norm)
      _ = Real.sqrt (∫ x in Ω, ‖(φ x : ℂ)‖ ^ 2) *
          Real.sqrt (∫ x in Ω, ‖gn N x i - g x i‖ ^ 2) := by
          simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt (∫ x in Ω, ‖(φ x : ℂ)‖ ^ 2) *
          Real.sqrt (∫ x in Ω, ‖gn N x - g x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcoord_le) (Real.sqrt_nonneg _)
  have heq_N : (fun N => ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * un N x)
      = fun N => -(∫ x in Ω, (φ x : ℂ) * gn N x i) := funext fun N => (hwg N).2.2 φ hφ hcs hsupp i
  rw [heq_N] at hL_tend
  exact tendsto_nhds_unique hL_tend hR_tend

end ReflectionTorusFourier

/-! ### Part 3: Lemma 7.6 (`lem:agmon`) — Agmon's Inequality on the Reflection Torus `T` -/

section TorusAgmon

/-- **Paper I, Lemma 7.6 (`lem:agmon`)**:
Let `s > 0` and let `uhat : (Fin 3 → ℤ) → Vec3C` have zero mean (`uhat 0 = 0`) and finite `H¹`
and `H²` torus seminorms on `T = (ℝ / 2 s ℤ)³`:
`G := 8 s³ ∑_n |k_n|² ‖uhat_n‖² < ∞` and `D := 8 s³ ∑_n |k_n|⁴ ‖uhat_n‖² < ∞`.
Then:
1. The Fourier series converges absolutely (`Summable (fun n => ‖uhat n‖)`);
2. The sum `u := reflFourierEval s uhat` is continuous on `ℝ³` and `2 s`-periodic;
3. For every `x : Vec3`, `‖u x‖² ≤ C_A √G √D`, with `C_A = c₃ / (4 π³)` (`agmonCA`),
   independent of `s`. -/
theorem paperI_lemma_7_6_agmon {s : ℝ} (hs : 0 < s)
    (uhat : (Fin 3 → ℤ) → Vec3C) (hmean : uhat 0 = 0)
    (hH1 : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖uhat n‖ ^ 2)
    (hH2 : Summable fun n => ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖uhat n‖ ^ 2) :
    Summable (fun n => ‖uhat n‖) ∧
    Continuous (reflFourierEval s uhat) ∧
    (∀ x : Vec3, ∀ j : Fin 3, ∀ m : ℤ,
      reflFourierEval s uhat (x + ((m : ℝ) * (2 * s)) • stdBasis j) = reflFourierEval s uhat x) ∧
    ∀ x : Vec3,
      ‖reflFourierEval s uhat x‖ ^ 2 ≤
        agmonCA *
          Real.sqrt (8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖uhat n‖ ^ 2) *
          Real.sqrt (8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖uhat n‖ ^ 2) := by
  obtain ⟨hsumm_norm, hagmon⟩ := agmon_fourier_core hs (fun n => ‖uhat n‖)
    (fun _ => norm_nonneg _) (by simp [hmean]) hH1 hH2
  have hbound : ∀ n : Fin 3 → ℤ, ∀ x : Vec3, ‖reflMode s n x • uhat n‖ ≤ ‖uhat n‖ := fun n x => by
    rw [norm_smul, norm_reflMode, one_mul]
  have hcont : Continuous (reflFourierEval s uhat) :=
    continuous_tsum (fun n => (continuous_reflMode s n).smul continuous_const) hsumm_norm hbound
  have hper : ∀ x : Vec3, ∀ j : Fin 3, ∀ m : ℤ,
      reflFourierEval s uhat (x + ((m : ℝ) * (2 * s)) • stdBasis j) = reflFourierEval s uhat x := by
    intro x j m
    unfold reflFourierEval
    refine tsum_congr fun n => ?_
    rw [reflMode_periodic s (hs := hs.ne') n x j m]
  refine ⟨hsumm_norm, hcont, hper, fun x => ?_⟩
  have hterm_summ : Summable fun n => ‖reflMode s n x • uhat n‖ := by
    refine hsumm_norm.congr fun n => ?_
    rw [norm_smul, norm_reflMode, one_mul]
  have htri : ‖reflFourierEval s uhat x‖ ≤ ∑' n, ‖uhat n‖ := by
    calc ‖∑' n, reflMode s n x • uhat n‖
        ≤ ∑' n, ‖reflMode s n x • uhat n‖ := norm_tsum_le_tsum_norm hterm_summ
      _ = ∑' n, ‖uhat n‖ := tsum_congr fun n => by rw [norm_smul, norm_reflMode, one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hagmon

end TorusAgmon

/-! ### Part 4: Lemma 7.7 (`lem:dual` (a) & (b)) — The Dual Test Field `g̃ = curl (-Δ_T)⁻¹ ã` -/

section DualTestField

/-- Fourier coefficients of the dual test field `g̃ = curl (-Δ_T)⁻¹ ã` on `T = (ℝ / 2 s ℤ)³`:
`g̃̂_0 = 0`, and for `n ≠ 0`, `g̃̂_n = (i / |k_n|²) (k_n × â_n)`. -/
noncomputable def dualFieldCoeff (s : ℝ) (ahat : (Fin 3 → ℤ) → Vec3C) (n : Fin 3 → ℤ) : Vec3C :=
  if n = 0 then 0
  else (Complex.I / ((‖reflWaveVec s n‖ ^ 2 : ℝ) : ℂ)) • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)

/-- The dual test field `g̃(x) := ∑'_n e_n(x) g̃̂_n` on `ℝ³` (restriction to `Q` is `g₀`). -/
noncomputable def dualField (s : ℝ) (ahat : (Fin 3 → ℤ) → Vec3C) (x : Vec3) : Vec3C :=
  reflFourierEval s (dualFieldCoeff s ahat) x

lemma dualFieldCoeff_zero (s : ℝ) (ahat : (Fin 3 → ℤ) → Vec3C) :
    dualFieldCoeff s ahat 0 = 0 := by
  simp [dualFieldCoeff]

/-- Exact curl-inversion in Fourier space: for divergence-free `ahat` (`k_n · â_n = 0`) and
`n ≠ 0`, `i k_n × g̃̂_n = â_n`. -/
lemma curl_dualFieldCoeff {s : ℝ} (hs : 0 < s) (ahat : (Fin 3 → ℤ) → Vec3C)
    (hmean : ahat 0 = 0)
    (hdiv : ∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0)
    (n : Fin 3 → ℤ) :
    Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (dualFieldCoeff s ahat n) = ahat n := by
  by_cases hn : n = 0
  · subst hn
    simp [dualFieldCoeff, hmean, crossC_zero_right]
  · simp only [dualFieldCoeff, hn, ↓reduceIte]
    rw [crossC_smul_right, smul_smul, crossC_crossC_real, hdiv n, zero_smul, zero_sub, smul_neg]
    have hkn_pos : 0 < ‖reflWaveVec s n‖ ^ 2 := by
      rw [norm_sq_reflWaveVec]
      have hsq : 0 < intSqNorm3 n := by
        have h1 := one_le_intNormSq_of_ne_zero hn
        have heq : intSqNorm3 n = intNormSq n := by
          unfold intSqNorm3 intNormSq; rw [Fin.sum_univ_three]
        linarith
      positivity
    have hkn_ne : ((‖reflWaveVec s n‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hkn_pos.ne'
    have hcoeff : -(Complex.I * (Complex.I / ((‖reflWaveVec s n‖ ^ 2 : ℝ) : ℂ)) *
        ((‖reflWaveVec s n‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [mul_div_assoc', div_mul_cancel₀ _ hkn_ne, Complex.I_mul_I, neg_neg]
    rw [smul_smul, ← neg_smul, hcoeff, one_smul]

/-- Exact `H¹` coefficient identity: for divergence-free `ahat` with `ahat 0 = 0`,
`|k_n|² ‖g̃̂_n‖² = ‖â_n‖²` for every `n ∈ ℤ³`. -/
lemma norm_sq_grad_dualFieldCoeff {s : ℝ} (hs : 0 < s) (ahat : (Fin 3 → ℤ) → Vec3C)
    (hmean : ahat 0 = 0)
    (hdiv : ∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0)
    (n : Fin 3 → ℤ) :
    ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖dualFieldCoeff s ahat n‖ ^ 2 = ‖ahat n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [dualFieldCoeff, hmean]
  · simp only [dualFieldCoeff, hn, ↓reduceIte]
    have hkn_eq : (Real.pi / s) ^ 2 * intSqNorm3 n = ‖reflWaveVec s n‖ ^ 2 :=
      (norm_sq_reflWaveVec s n).symm
    have hkn_pos : 0 < ‖reflWaveVec s n‖ ^ 2 := by
      rw [← hkn_eq]
      have h1 := one_le_intNormSq_of_ne_zero hn
      have heq : intSqNorm3 n = intNormSq n := by unfold intSqNorm3 intNormSq; rw [Fin.sum_univ_three]
      have hsq : 0 < intSqNorm3 n := by linarith
      positivity
    have hkn_norm_ne : ‖reflWaveVec s n‖ ≠ 0 := by
      intro h0; rw [h0] at hkn_pos; norm_num at hkn_pos
    rw [hkn_eq, norm_smul, mul_pow, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hkn_pos.le, one_div, inv_pow,
      norm_sq_crossC_of_dotC_eq_zero (hdiv n)]
    field_simp [hkn_norm_ne]

/-- Exact `H²` coefficient identity: for divergence-free `ahat` with `ahat 0 = 0`,
`|k_n|⁴ ‖g̃̂_n‖² = ‖i k_n × â_n‖²` (the Fourier coefficient squared of `curl ã`). -/
lemma norm_sq_lap_dualFieldCoeff {s : ℝ} (hs : 0 < s) (ahat : (Fin 3 → ℤ) → Vec3C)
    (hmean : ahat 0 = 0)
    (hdiv : ∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0)
    (n : Fin 3 → ℤ) :
    ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖dualFieldCoeff s ahat n‖ ^ 2
      = ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2 := by
  have hpow : (Real.pi / s) ^ 4 * intSqNorm3 n ^ 2
      = ((Real.pi / s) ^ 2 * intSqNorm3 n) * ((Real.pi / s) ^ 2 * intSqNorm3 n) := by ring
  rw [hpow, mul_assoc, norm_sq_grad_dualFieldCoeff hs ahat hmean hdiv n,
    ← norm_sq_reflWaveVec s n, norm_smul, Complex.norm_I, one_mul,
    norm_sq_crossC_of_dotC_eq_zero (hdiv n)]

/-- Hermitian reality of `dualField`: if `â_{-n} = conj(â_n)`, then `g̃̂_{-n} = conj(g̃̂_n)` and
`g̃(x)` is real-valued for all `x ∈ ℝ³`. -/
theorem dualField_im_eq_zero (s : ℝ) (ahat : (Fin 3 → ℤ) → Vec3C)
    (hherm : ∀ n, ahat (-n) = conjVec3C (ahat n))
    (hsumm : Summable fun n => ‖dualFieldCoeff s ahat n‖) (x : Vec3) (i : Fin 3) :
    (dualField s ahat x i).im = 0 := by
  have hcoeff_herm : ∀ n, dualFieldCoeff s ahat (-n) = conjVec3C (dualFieldCoeff s ahat n) := by
    intro n
    by_cases hn : n = 0
    · subst hn; ext j; simp [dualFieldCoeff]
    · have hneg : -n ≠ 0 := neg_ne_zero.2 hn
      simp only [dualFieldCoeff, hn, hneg, ↓reduceIte]
      have hkn : ‖reflWaveVec s (-n)‖ ^ 2 = ‖reflWaveVec s n‖ ^ 2 := by
        rw [reflWaveVec_neg, norm_neg]
      have hv : vecToComplex 3 (reflWaveVec s (-n)) = -vecToComplex 3 (reflWaveVec s n) := by
        ext j; simp [reflWaveVec_neg]
      rw [hkn, hv, hherm n, crossC_neg_left, crossC_conj_real]
      ext j
      simp only [PiLp.smul_apply, PiLp.neg_apply, conjVec3C_apply, smul_eq_mul, map_mul, map_div₀,
        Complex.conj_I, Complex.conj_ofReal]
      ring
  -- Show `conj(dualField s ahat x) = dualField s ahat x` by `n ↦ -n`.
  have hsumm_v : Summable fun n => reflMode s n x • dualFieldCoeff s ahat n :=
    (hsumm.congr fun n => by rw [norm_smul, norm_reflMode, one_mul]).of_norm
  have hsumm_i : Summable fun n => reflMode s n x * dualFieldCoeff s ahat n i := by
    have hL := (EuclideanSpace.proj (𝕜 := ℂ) i).hasSum hsumm_v.hasSum
    exact hL.summable
  have hval_i : dualField s ahat x i = ∑' n, reflMode s n x * dualFieldCoeff s ahat n i := by
    have hL := (EuclideanSpace.proj (𝕜 := ℂ) i).hasSum hsumm_v.hasSum
    simpa [dualField, reflFourierEval] using hL.tsum_eq.symm
  rw [← Complex.conj_eq_iff_im, hval_i]
  have hconj_tsum : starRingEnd ℂ (∑' n, reflMode s n x * dualFieldCoeff s ahat n i)
      = ∑' n, starRingEnd ℂ (reflMode s n x * dualFieldCoeff s ahat n i) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hsumm_i.hasSum).tsum_eq.symm
  rw [hconj_tsum]
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, map_mul, ← reflMode_neg_conj, neg_neg, hcoeff_herm n,
    conjVec3C_apply, Complex.conj_conj]

/-- Helper: `H¹((-s, s)³)` and `H¹(Q)` weak-gradient construction for a single component `c` of
a continuous, absolutely summable `H¹` Fourier series `reflFourierEval s ghat`. -/
private lemma reflFourierEval_component_hasWeakGradOn {s : ℝ} (hs : 0 < s)
    (ghat : (Fin 3 → ℤ) → Vec3C)
    (hsumm_g : Summable fun n => ‖ghat n‖)
    (hH1_summ : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2)
    (hcont_g : Continuous (reflFourierEval s ghat)) (c : Fin 3) :
    ∃ Gc : Vec3 → Vec3C,
      HasWeakGradOn (openCube 0 (2 * s)) (fun x => reflFourierEval s ghat x c) Gc ∧
      HasWeakGradOn (openOriginCube s) (fun x => reflFourierEval s ghat x c) Gc ∧
      (∫ x in openCube 0 (2 * s), ‖Gc x‖ ^ 2
        = 8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n c‖ ^ 2) := by
  let g := reflFourierEval s ghat
  have hGc_summ : ∀ j : Fin 3,
      Summable fun n => ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2 := fun j => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hH1_summ
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : (reflWaveVec s n j) ^ 2 ≤ (Real.pi / s) ^ 2 * intSqNorm3 n := by
      rw [← norm_sq_reflWaveVec s n, norm_sq_vec]
      exact Finset.single_le_sum (f := fun i : Fin 3 => (reflWaveVec s n i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ‖ghat n c‖ ^ 2 ≤ ‖ghat n‖ ^ 2 := by
      rw [norm_sq_vecC]
      exact Finset.single_le_sum (f := fun i : Fin 3 => ‖ghat n i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact mul_le_mul h1 h2 (sq_nonneg _) (by unfold intSqNorm3; positivity)
  have hex : ∀ j : Fin 3, ∃ Gcj : Vec3 → ℂ,
      MemLp Gcj 2 (volume.restrict (openCube 0 (2 * s))) ∧
      Tendsto (fun N : ℕ => ∫ x in openCube 0 (2 * s),
          ‖(∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
            Gcj x‖ ^ 2) atTop (𝓝 0) ∧
      ∫ x in openCube 0 (2 * s), ‖Gcj x‖ ^ 2
        = 8 * s ^ 3 * ∑' n, ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2 :=
    fun j => exists_L2_reflFourier_limit hs _ (hGc_summ j)
  choose Gcj hGcj_mem hGcj_lim hGcj_norm using hex
  let Gc : Vec3 → Vec3C := fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => Gcj j x
  have hGc_mem : MemLp Gc 2 (volume.restrict (openCube 0 (2 * s))) := by
    have hGc_eq : Gc = fun x => ∑ j : Fin 3, Gcj j x • stdBasisC j := by
      funext x; ext k
      simp [Gc, WithLp.equiv_symm_apply, Finset.sum_apply]
    rw [hGc_eq]
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (stdBasisC j)).comp_memLp'
      (hGcj_mem j)
  have hgc_cont : Continuous (fun x : Vec3 => g x c) :=
    (EuclideanSpace.proj (𝕜 := ℂ) c).continuous.comp hcont_g
  have hsub_box : openCube 0 (2 * s) ⊆ closedBox (fun _ => -s) (fun _ => s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2) at hj
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hgc_mem : MemLp (fun x : Vec3 => g x c) 2 (volume.restrict (openCube 0 (2 * s))) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => -s) (fun _ => s)).exists_bound_of_continuousOn
      hgc_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
      ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
    refine MemLp.of_bound hgc_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_openCube 0 (2 * s))] with x hx
    exact hM x (hsub_box hx)
  let un : ℕ → Vec3 → ℂ := fun N x => ∑ n ∈ intBox3 N, reflMode s n x * ghat n c
  let gn : ℕ → Vec3 → Vec3C := fun N x =>
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
      ∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)
  have hwg_N : ∀ N : ℕ, HasWeakGradOn (openCube 0 (2 * s)) (un N) (gn N) := fun N => by
    have hun_cd : ContDiff ℝ 1 (un N) :=
      ContDiff.sum fun n _ => ((contDiff_reflMode s n).of_le (by simp)).mul contDiff_const
    have hun_mem : MemLp (un N) 2 (volume.restrict (openCube 0 (2 * s))) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => -s) (fun _ => s)).exists_bound_of_continuousOn
        hun_cd.continuous.continuousOn
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      refine MemLp.of_bound hun_cd.continuous.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem (measurableSet_openCube 0 (2 * s))] with x hx
      exact hM x (hsub_box hx)
    have hgn_cont : Continuous (gn N) := by
      have hpi : Continuous (fun x : Vec3 => fun j : Fin 3 =>
          ∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) :=
        continuous_pi fun j => continuous_finsetSum _ fun n _ =>
          (continuous_reflMode s n).mul continuous_const
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hpi
    have hgn_mem : MemLp (gn N) 2 (volume.restrict (openCube 0 (2 * s))) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => -s) (fun _ => s)).exists_bound_of_continuousOn
        hgn_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      refine MemLp.of_bound hgn_cont.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem (measurableSet_openCube 0 (2 * s))] with x hx
      exact hM x (hsub_box hx)
    have hfd_eq : ∀ x : Vec3, ∀ j : Fin 3,
        fderiv ℝ (un N) x (stdBasis j) = gn N x j := fun x j => by
      have hsum : HasFDerivAt (un N)
          (∑ n ∈ intBox3 N, (ghat n c) • fderiv ℝ (reflMode s n) x) x := by
        have hterm : ∀ n ∈ intBox3 N, HasFDerivAt (fun y => reflMode s n y * ghat n c)
            ((ghat n c) • fderiv ℝ (reflMode s n) x) x := fun n _ => by
          have hd := ((contDiff_reflMode s n).differentiable (by simp) x).hasFDerivAt.mul_const (ghat n c)
          refine hd.congr_fderiv ?_
          ext v; simp
        exact HasFDerivAt.fun_sum hterm
      rw [hsum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        fderiv_reflMode_stdBasis, smul_eq_mul, gn, WithLp.equiv_symm_apply]
      refine Finset.sum_congr rfl fun n _ => by ring
    refine ⟨hun_mem, hgn_mem, fun φ hφ hcs hsupp j => ?_⟩
    have hL_all : ∫ x in openCube 0 (2 * s), (fderiv ℝ φ x (stdBasis j) : ℂ) * un N x
        = ∫ x : Vec3, (fderiv ℝ φ x (stdBasis j) : ℂ) * un N x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hnot : x ∉ tsupport (fderiv ℝ φ) := fun hm => hx (hsupp (tsupport_fderiv_subset ℝ hm))
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have hR_all : ∫ x in openCube 0 (2 * s), (φ x : ℂ) * gn N x j
        = ∫ x : Vec3, (φ x : ℂ) * fderiv ℝ (un N) x (stdBasis j) := by
      have hpt : ∀ x, (φ x : ℂ) * gn N x j = (φ x : ℂ) * fderiv ℝ (un N) x (stdBasis j) :=
        fun x => by rw [hfd_eq x j]
      simp_rw [hpt]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hsupp hm))]
    rw [hL_all, hR_all]
    have hφC : ContDiff ℝ 1 (fun x : Vec3 => (φ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
    have hφC_cs : HasCompactSupport (fun x : Vec3 => (φ x : ℂ)) :=
      hcs.comp_left Complex.ofReal_zero
    have hfd_φ : ∀ x : Vec3,
        fderiv ℝ (fun y : Vec3 => (φ y : ℂ)) x (stdBasis j) = (fderiv ℝ φ x (stdBasis j) : ℂ) := fun x => by
      have hd := Complex.ofRealCLM.hasFDerivAt.comp x ((hφ.differentiable (by simp) x).hasFDerivAt)
      change fderiv ℝ (⇑Complex.ofRealCLM ∘ φ) x (stdBasis j) = _
      rw [hd.fderiv]; rfl
    have h1 : Integrable (fun x : Vec3 => (fderiv ℝ φ x (stdBasis j) : ℂ) * un N x) volume := by
      have hcont : Continuous (fun x : Vec3 => (fderiv ℝ φ x (stdBasis j) : ℂ) * un N x) :=
        (Complex.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
          hun_cd.continuous
      have hcs1 : HasCompactSupport (fun x : Vec3 => (fderiv ℝ φ x (stdBasis j) : ℂ) * un N x) :=
        (((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis j)) (by simp)).comp_left
          Complex.ofReal_zero).mul_right
      exact hcont.integrable_of_hasCompactSupport hcs1
    have h2 : Integrable (fun x : Vec3 => (φ x : ℂ) * fderiv ℝ (un N) x (stdBasis j)) volume := by
      have hcont : Continuous (fun x : Vec3 => (φ x : ℂ) * fderiv ℝ (un N) x (stdBasis j)) :=
        hφC.continuous.mul ((hun_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      exact hcont.integrable_of_hasCompactSupport hφC_cs.mul_right
    have h3 : Integrable (fun x : Vec3 => (φ x : ℂ) * un N x) volume :=
      (hφC.continuous.mul hun_cd.continuous).integrable_of_hasCompactSupport hφC_cs.mul_right
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x : Vec3 => (φ x : ℂ)) (g := un N) (v := stdBasis j)
      (by simpa [hfd_φ] using h1) h2 h3
      (fun x _ => hφC.differentiable one_ne_zero x)
      (fun x _ => hun_cd.differentiable one_ne_zero x)
    simp only [hfd_φ] at hibp
    have hneg := congrArg Neg.neg hibp
    simpa [neg_neg] using hneg.symm
  have hun_lim : Tendsto (fun N => ∫ x in openCube 0 (2 * s), ‖un N x - g x c‖ ^ 2) atTop (𝓝 0) := by
    have hSum_g : Tendsto (fun N : ℕ => ∑ n ∈ intBox3 N, ‖ghat n‖) atTop (𝓝 (∑' n, ‖ghat n‖)) :=
      tendsto_sum_intBox3_of_nonneg (fun _ => norm_nonneg _) hsumm_g
    have htail : Tendsto (fun N : ℕ => (∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖) atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := ∑' n, ‖ghat n‖).sub hSum_g
      rwa [sub_self] at hsub
    have hvol : (volume (openCube 0 (2 * s))).toReal = 8 * s ^ 3 := by
      rw [volume_openCube 0 (by positivity), ENNReal.toReal_ofReal (by positivity)]; ring
    have hdom : Tendsto (fun N : ℕ => (8 * s ^ 3) * ((∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖) ^ 2)
        atTop (𝓝 0) := by
      simpa using (htail.pow 2).const_mul (8 * s ^ 3)
    refine squeeze_zero (fun _ => setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))
      (fun N => ?_) hdom
    have hpt_le : ∀ x : Vec3, ‖un N x - g x c‖ ≤ (∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖ := by
      intro x
      have hsumm_v : Summable fun n => reflMode s n x • ghat n :=
        (hsumm_g.congr fun n => by rw [norm_smul, norm_reflMode, one_mul]).of_norm
      have hsumm_c : Summable fun n => reflMode s n x * ghat n c :=
        ((EuclideanSpace.proj (𝕜 := ℂ) c).hasSum hsumm_v.hasSum).summable
      have hg_eq : g x c = ∑' n, reflMode s n x * ghat n c := by
        simpa [g, reflFourierEval] using
          ((EuclideanSpace.proj (𝕜 := ℂ) c).hasSum hsumm_v.hasSum).tsum_eq.symm
      rw [hg_eq, norm_sub_rev]
      have hdiff_eq : (∑' n, reflMode s n x * ghat n c) - un N x
          = ∑' n : ((intBox3 N : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), reflMode s n.1 x * ghat n.1 c := by
        have hsplit := hsumm_c.sum_add_tsum_compl (s := intBox3 N)
        unfold un
        exact (eq_sub_of_add_eq' hsplit).symm
      rw [hdiff_eq]
      have hsub_summ : Summable fun n : ((intBox3 N : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)) =>
          ‖reflMode s n.1 x * ghat n.1 c‖ := by
        have h1 := hsumm_g.subtype ((intBox3 N : Set (Fin 3 → ℤ))ᶜ)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
        rw [norm_mul, norm_reflMode, one_mul]
        exact PiLp.norm_apply_le (ghat n.1) c
      have hnorm_split : (∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖
          = ∑' n : ((intBox3 N : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), ‖ghat n.1‖ :=
        (eq_sub_of_add_eq' (hsumm_g.sum_add_tsum_compl (s := intBox3 N))).symm
      rw [hnorm_split]
      calc ‖∑' n : ((intBox3 N : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), reflMode s n.1 x * ghat n.1 c‖
          ≤ ∑' n : ((intBox3 N : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), ‖reflMode s n.1 x * ghat n.1 c‖ :=
            norm_tsum_le_tsum_norm hsub_summ
        _ ≤ ∑' n : ((intBox3 N : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), ‖ghat n.1‖ := by
            refine hsub_summ.tsum_le_tsum (fun n => ?_)
              (hsumm_g.subtype ((intBox3 N : Set (Fin 3 → ℤ))ᶜ))
            rw [norm_mul, norm_reflMode, one_mul]
            exact PiLp.norm_apply_le (ghat n.1) c
    have hconst_int : Integrable (fun _ : Vec3 => ((∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖) ^ 2)
        (volume.restrict (openCube 0 (2 * s))) := by
      have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      exact integrable_const _
    calc ∫ x in openCube 0 (2 * s), ‖un N x - g x c‖ ^ 2
        ≤ ∫ _x in openCube 0 (2 * s), ((∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖) ^ 2 := by
          refine integral_mono ((hwg_N N).1.sub hgc_mem).norm.integrable_sq hconst_int fun x => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hpt_le x) 2
      _ = (8 * s ^ 3) * ((∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 N, ‖ghat n‖) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
  have hgn_lim : Tendsto (fun N => ∫ x in openCube 0 (2 * s), ‖gn N x - Gc x‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N => ∑ j : Fin 3, ∫ x in openCube 0 (2 * s),
        ‖(∑ n ∈ intBox3 N, reflMode s n x * (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) -
          Gcj j x‖ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => hGcj_lim j
    refine hsum.congr fun N => ?_
    have hint_j : ∀ j : Fin 3,
        Integrable (fun x => ‖(∑ n ∈ intBox3 N, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) - Gcj j x‖ ^ 2)
          (volume.restrict (openCube 0 (2 * s))) := fun j => by
      have h1 : MemLp (fun x => ∑ n ∈ intBox3 N, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c))
          2 (volume.restrict (openCube 0 (2 * s))) := by
        have hc_j : Continuous (fun x : Vec3 => ∑ n ∈ intBox3 N, reflMode s n x *
            (Complex.I * (reflWaveVec s n j : ℂ) * ghat n c)) :=
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
        obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => -s) (fun _ => s)).exists_bound_of_continuousOn
          hc_j.continuousOn
        have : IsFiniteMeasure (volume.restrict (openCube 0 (2 * s))) :=
          ⟨by simp only [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        refine MemLp.of_bound hc_j.aestronglyMeasurable M ?_
        filter_upwards [ae_restrict_mem (measurableSet_openCube 0 (2 * s))] with x hx
        exact hM x (hsub_box hx)
      exact (h1.sub (hGcj_mem j)).norm.integrable_sq
    rw [← integral_finsetSum _ fun j _ => hint_j j]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_sq_vecC]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply, gn, Gc, WithLp.equiv_symm_apply]
  have hwg_T : HasWeakGradOn (openCube 0 (2 * s)) (fun x => g x c) Gc :=
    hasWeakGradOn_of_L2_tendsto hgc_mem hGc_mem hwg_N hun_lim hgn_lim
  have hQ_sub : openOriginCube s ⊆ openCube 0 (2 * s) := fun x hx j => by
    have hj := hx j
    change x j ∈ Set.Ioo (0 : ℝ) s at hj
    change x j ∈ Set.Ioo ((0 : Vec3) j - (2 * s) / 2) ((0 : Vec3) j + (2 * s) / 2)
    simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hj ⊢
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hGc_norm : ∫ x in openCube 0 (2 * s), ‖Gc x‖ ^ 2
      = 8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n c‖ ^ 2 := by
    have hpt : (fun x : Vec3 => ‖Gc x‖ ^ 2) = fun x => ∑ j : Fin 3, ‖Gcj j x‖ ^ 2 := by
      funext x; rw [norm_sq_vecC]; rfl
    rw [hpt, integral_finsetSum _ fun j _ => (hGcj_mem j).norm.integrable_sq]
    simp_rw [hGcj_norm, ← Finset.mul_sum]
    congr 1
    rw [← Summable.tsum_finsetSum fun j _ => hGc_summ j]
    refine tsum_congr fun n => ?_
    have hterm : ∀ j : Fin 3,
        ‖Complex.I * (reflWaveVec s n j : ℂ) * ghat n c‖ ^ 2
          = (reflWaveVec s n j) ^ 2 * ‖ghat n c‖ ^ 2 := fun j => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hterm, ← Finset.sum_mul, ← norm_sq_vec, norm_sq_reflWaveVec]
  exact ⟨Gc, hwg_T, hasWeakGradOn_mono hQ_sub hwg_T, hGc_norm⟩

/-- **Paper I, Lemma 7.7(a) (`lem:dual` (a))**:
Let `s > 0`, `N ≥ 0`, `W ≥ 0` (representing `‖ϖ‖_{L²(Q)}`), and let `ahat : (Fin 3 → ℤ) → Vec3C`
have zero mean, zero divergence (`k_n · â_n = 0`), finite `L²(T)` mass `8 s³ ∑ ‖â_n‖² = 8 N`,
and finite `L²(T)` curl mass `8 s³ ∑ ‖i k_n × â_n‖² = 8 W²`.
Then `g̃ := dualField s ahat` satisfies:
1. `g̃` is continuous and `2 s`-periodic on `ℝ³`;
2. `‖∇ g̃‖_{L²(T)} = √(8 N)` and `‖Δ g̃‖_{L²(T)} = √8 W` (in Fourier / `L²(T)` norms);
3. For every `x : Vec3` (and in particular on `Q = (0, s)³`),
   `‖g̃ x‖² ≤ 8 C_A √N W`, i.e., `Φ*² ≤ 8 C_A √N ‖ϖ‖_{L²(Q)}`;
4. Each component `g̃_c` lies in `H¹((-s, s)³)` and `H¹(Q)` (`HasWeakGradOn`), with exact `L²(T)`
   gradient norm `8 s³ ∑_n |k_n|² ‖g̃̂_n c‖²`. -/
theorem paperI_lemma_7_7_dual_a {s N W : ℝ} (hs : 0 < s) (hW : 0 ≤ W)
    (ahat : (Fin 3 → ℤ) → Vec3C) (hmean : ahat 0 = 0)
    (hdiv : ∀ n, dotC (vecToComplex 3 (reflWaveVec s n)) (ahat n) = 0)
    (hL2_summ : Summable fun n => ‖ahat n‖ ^ 2)
    (hCurl_summ : Summable fun n => ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2)
    (hL2_eq : 8 * s ^ 3 * ∑' n, ‖ahat n‖ ^ 2 = 8 * N)
    (hCurl_eq : 8 * s ^ 3 *
      ∑' n, ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2 = 8 * W ^ 2) :
    let g := dualField s ahat
    let ghat := dualFieldCoeff s ahat
    Continuous g ∧
    (∀ x : Vec3, ∀ j : Fin 3, ∀ m : ℤ, g (x + ((m : ℝ) * (2 * s)) • stdBasis j) = g x) ∧
    (Real.sqrt (8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2)
      = Real.sqrt (8 * N)) ∧
    (Real.sqrt (8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2)
      = Real.sqrt 8 * W) ∧
    (∀ x : Vec3, ‖g x‖ ^ 2 ≤ 8 * agmonCA * Real.sqrt N * W) ∧
    (∀ c : Fin 3, ∃ Gc : Vec3 → Vec3C,
      HasWeakGradOn (openCube 0 (2 * s)) (fun x => g x c) Gc ∧
      HasWeakGradOn (openOriginCube s) (fun x => g x c) Gc ∧
      (∫ x in openCube 0 (2 * s), ‖Gc x‖ ^ 2
        = 8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n c‖ ^ 2)) := by
  intro g ghat
  have hH1_eq : (fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2)
      = fun n => ‖ahat n‖ ^ 2 :=
    funext fun n => norm_sq_grad_dualFieldCoeff hs ahat hmean hdiv n
  have hH2_eq : (fun n => ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2)
      = fun n => ‖Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ahat n)‖ ^ 2 :=
    funext fun n => norm_sq_lap_dualFieldCoeff hs ahat hmean hdiv n
  have hH1_summ : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2 := by
    rwa [hH1_eq]
  have hH2_summ : Summable fun n => ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2 := by
    rwa [hH2_eq]
  obtain ⟨hsumm_g, hcont_g, hper_g, hagmon_g⟩ :=
    paperI_lemma_7_6_agmon hs ghat (dualFieldCoeff_zero s ahat) hH1_summ hH2_summ
  have hG_val : 8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2 = 8 * N := by
    rw [hH1_eq, hL2_eq]
  have hD_val : 8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2 = 8 * W ^ 2 := by
    rw [hH2_eq, hCurl_eq]
  have hD_sqrt : Real.sqrt (8 * s ^ 3 * ∑' n, ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2)
      = Real.sqrt 8 * W := by
    rw [hD_val, Real.sqrt_mul (by norm_num), Real.sqrt_sq hW]
  have hPhi : ∀ x : Vec3, ‖g x‖ ^ 2 ≤ 8 * agmonCA * Real.sqrt N * W := fun x => by
    have h1 := hagmon_g x
    rw [hG_val, hD_val, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hW] at h1
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    calc ‖g x‖ ^ 2
        ≤ agmonCA * (Real.sqrt 8 * Real.sqrt N) * (Real.sqrt 8 * W) := h1
      _ = (Real.sqrt 8 * Real.sqrt 8) * agmonCA * Real.sqrt N * W := by ring
      _ = 8 * agmonCA * Real.sqrt N * W := by rw [h8]
  exact ⟨hcont_g, hper_g, by rw [hG_val], hD_sqrt, hPhi,
    fun c => reflFourierEval_component_hasWeakGradOn hs ghat hsumm_g hH1_summ hcont_g c⟩

/-- **Paper I, Lemma 7.7(b) (`lem:dual` (b)) — Reflection equivariance and vanishing tangential
boundary traces `n × g₀ = 0` on all six faces of `Q = [0, s]³`**:
If `ahat` has reflection parity `â_{J n} = J â_n` for all `J ∈ 𝒢₀` (as holds for `ã = ℛ a'`),
then:
1. `g̃(J x) = det(J) J g̃(x)` for all `J ∈ 𝒢₀` and `x ∈ ℝ³`;
2. On every face `{x : x_j = 0}` and `{x : x_j = s}` of `Q = [0, s]³`, every tangential
   component `i ≠ j` satisfies `g̃(x)_i = 0`, and `e_j × g̃(x) = 0`. -/
theorem paperI_lemma_7_7_dual_b {s : ℝ} (hs : 0 < s)
    (ahat : (Fin 3 → ℤ) → Vec3C)
    (hrefl : ∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ n, ahat (reflInt σ n) = reflVec3C σ (ahat n))
    (hsumm : Summable fun n => ‖dualFieldCoeff s ahat n‖) :
    (∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ x : Vec3,
      dualField s ahat (reflVec3 σ x) = (reflDet σ : ℂ) • reflVec3C σ (dualField s ahat x)) ∧
    (∀ j : Fin 3, ∀ x : Vec3, (x j = 0 ∨ x j = s) →
      (∀ i : Fin 3, i ≠ j → dualField s ahat x i = 0) ∧
      crossC (vecToComplex 3 (stdBasis j)) (dualField s ahat x) = 0) := by
  have hcoeff_refl : ∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ n,
      dualFieldCoeff s ahat (reflInt σ n) = (reflDet σ : ℂ) • reflVec3C σ (dualFieldCoeff s ahat n) := by
    intro σ hσ n
    by_cases hn : n = 0
    · subst hn
      have hr0 : reflInt σ 0 = 0 := by ext i; simp [reflInt]
      rw [hr0, dualFieldCoeff_zero]
      ext i; simp [reflVec3C]
    · have hrn : reflInt σ n ≠ 0 := by
        intro h0
        apply hn
        have := congrArg (reflInt σ) h0
        have hr0 : reflInt σ 0 = 0 := by ext i; simp [reflInt]
        rw [reflInt_involutive hσ n, hr0] at this
        exact this
      simp only [dualFieldCoeff, hn, hrn, ↓reduceIte]
      have hkn : ‖reflWaveVec s (reflInt σ n)‖ ^ 2 = ‖reflWaveVec s n‖ ^ 2 := by
        rw [norm_sq_reflWaveVec, norm_sq_reflWaveVec, reflInt_sqNorm hσ n]
      have hvec : vecToComplex 3 (reflWaveVec s (reflInt σ n))
          = reflVec3C σ (vecToComplex 3 (reflWaveVec s n)) := by
        ext i; simp [reflWaveVec_reflInt]
      rw [hkn, hvec, hrefl σ hσ n, crossC_reflVec3C hσ, reflVec3C_smul, smul_smul, smul_smul,
        mul_comm]
  have hequiv : ∀ σ : Fin 3 → ℤ, IsReflSign σ → ∀ x : Vec3,
      dualField s ahat (reflVec3 σ x) = (reflDet σ : ℂ) • reflVec3C σ (dualField s ahat x) := by
    intro σ hσ x
    let e : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
      (reflInt_involutive hσ).toPerm (reflInt σ)
    have hsumm_x : Summable fun n => reflMode s n x • dualFieldCoeff s ahat n :=
      (hsumm.congr fun n => by rw [norm_smul, norm_reflMode, one_mul]).of_norm
    -- Define the continuous linear map `T v := det(σ) • reflVec3C σ v` on `Vec3C`.
    let T : Vec3C →L[ℂ] Vec3C :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => (reflDet σ : ℂ) • reflVec3C σ v
          map_add' := fun u v => by ext i; simp [reflVec3C]; ring
          map_smul' := fun c v => by ext i; simp [reflVec3C]; ring }
    have hT_tsum : T (dualField s ahat x)
        = ∑' n, T (reflMode s n x • dualFieldCoeff s ahat n) :=
      (T.hasSum hsumm_x.hasSum).tsum_eq.symm
    change dualField s ahat (reflVec3 σ x) = T (dualField s ahat x)
    rw [hT_tsum]
    unfold dualField reflFourierEval
    rw [← e.tsum_eq]
    refine tsum_congr fun n => ?_
    have he_n : e n = reflInt σ n := rfl
    rw [he_n, reflMode_reflVec3, reflInt_involutive hσ n, hcoeff_refl σ hσ n]
    ext i
    simp [T, reflVec3C]
  refine ⟨hequiv, fun j x hx => ?_⟩
  -- For `σ = coordRefl j`, `dualField s ahat (reflVec3 σ x) = dualField s ahat x` on both faces!
  have hfix : dualField s ahat (reflVec3 (coordRefl j) x) = dualField s ahat x := by
    rcases hx with hx0 | hxs
    · have hxeq : reflVec3 (coordRefl j) x = x := by
        ext i
        simp only [reflVec3_apply, coordRefl]
        split_ifs with hij
        · subst hij; simp [hx0]
        · simp
      rw [hxeq]
    · have hxeq : reflVec3 (coordRefl j) x = x + ((-1 : ℤ) * (2 * s)) • stdBasis j := by
        ext i
        simp only [reflVec3_apply, coordRefl, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply,
          smul_eq_mul, Int.cast_neg, Int.cast_one]
        split_ifs with hij
        · subst hij; rw [hxs]; ring
        · ring
      rw [hxeq]
      unfold dualField reflFourierEval
      refine tsum_congr fun n => ?_
      rw [reflMode_periodic s (hs := hs.ne') n x j (-1)]
  have hsym := hequiv (coordRefl j) (isReflSign_coordRefl j) x
  rw [hfix, reflDet_coordRefl j] at hsym
  have htan : ∀ i : Fin 3, i ≠ j → dualField s ahat x i = 0 := by
    intro i hij
    have hi := congrArg (fun v : Vec3C => v i) hsym
    simp only [PiLp.smul_apply, reflVec3C_apply, coordRefl, hij, ↓reduceIte, Int.cast_one,
      Complex.ofReal_neg, Complex.ofReal_one, smul_eq_mul, one_mul, neg_mul] at hi
    have h2 : (2 : ℂ) * dualField s ahat x i = 0 := by linear_combination hi
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨htan, ?_⟩
  ext k
  fin_cases j <;> fin_cases k <;>
    simp [crossC, WithLp.equiv_symm_apply, htan]

end DualTestField

end PauliFierzUV.PaperI
