import PauliFierzUV.Foundations.Fock.Bogoliubov.QuadraticTools
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Finite-Dimensional Coupled Bosonic Oscillator Normal Form

This module proves the exact unitary Bogoliubov diagonalization and ground-state energy formula
for finite-dimensional coupled bosonic harmonic oscillators on FockSpace (EuclideanSpace ℂ (Fin m)):
𝒰 (dΓ(ω) + ½ q · C q) 𝒰* = dΓ((ω² + C)^{1/2}) + ½ Tr((ω² + C)^{1/2} - ω),
where ω > 0 and C ≥ 0 are real symmetric m × m matrices and q_j = segalField (ω^{-1/2} e_j).
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate CStarAlgebra BigOperators TensorProduct ENNReal Matrix
open Filter Topology UniformSpace

namespace PauliFierzUV.Foundations.Fock

open PauliFierzUV.Foundations.Operators
/-! ### Section 7: Finite-Dimensional Oscillator Normal Form -/

section FiniteDimOscillator

/-- Standard coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin m)`. -/
def coordConj (m : ℕ) : Conjugation (EuclideanSpace ℂ (Fin m)) where
  toEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun i => starRingEnd ℂ (x.ofLp i))
      invFun := fun x => WithLp.toLp 2 (fun i => starRingEnd ℂ (x.ofLp i))
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        simp }
  involutive := fun x => by ext i; simp

lemma coordConj_apply {m : ℕ} (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    ((coordConj m).toEquiv x).ofLp i = starRingEnd ℂ (x.ofLp i) := rfl

private lemma euclideanSingle_apply {m : ℕ} (i j : Fin m) (c : ℂ) :
    (EuclideanSpace.single i c).ofLp j = if j = i then c else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma coordConj_single_isReal {m : ℕ} (i : Fin m) :
    (coordConj m).IsReal (EuclideanSpace.single i (1 : ℂ)) := by
  ext j
  rw [coordConj_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Lift a real `m × m` matrix to a bounded `ℂ`-linear operator on `EuclideanSpace ℂ (Fin m)`. -/
def realMatCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => ∑ j : Fin m, (A i j : ℂ) * x.ofLp j)
      map_add' := fun x y => by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }

lemma realMatCLM_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (realMatCLM A x).ofLp i = ∑ j : Fin m, (A i j : ℂ) * x.ofLp j := rfl

private lemma realMat_transpose_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose] using h

lemma realMatCLM_one (m : ℕ) :
    realMatCLM (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  apply ContinuousLinearMap.ext; intro x; ext i
  change ∑ j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) i j : ℂ) * x.ofLp j = x.ofLp i
  simp [Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ), ite_mul, one_mul, zero_mul]

lemma realMatCLM_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    realMatCLM (A + B) = realMatCLM A + realMatCLM B := by
  ext x i
  simp [realMatCLM_apply, add_mul, Finset.sum_add_distrib]

lemma realMatCLM_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    realMatCLM (A - B) = realMatCLM A - realMatCLM B := by
  ext x i
  simp [realMatCLM_apply, sub_mul, Finset.sum_sub_distrib]

lemma realMatCLM_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    realMatCLM (c • A) = (c : ℂ) • realMatCLM A := by
  ext x i
  simp [realMatCLM_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma realMatCLM_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    realMatCLM (A * B) = realMatCLM A * realMatCLM B := by
  ext x i
  change ∑ k : Fin m, ((A * B) i k : ℂ) * x.ofLp k =
    ∑ j : Fin m, (A i j : ℂ) * ∑ k : Fin m, (B j k : ℂ) * x.ofLp k
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma realMatCLM_commutes {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (coordConj m).Commutes (realMatCLM A) := by
  intro x; ext i
  simp [coordConj_apply, realMatCLM_apply]

lemma realMatCLM_adjoint {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (realMatCLM A).adjoint = realMatCLM Aᵀ := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, realMatCLM_apply, Matrix.transpose_apply,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma realMatCLM_isSelfAdjoint {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    IsSelfAdjoint (realMatCLM A) := by
  change (realMatCLM A).adjoint = realMatCLM A
  rw [realMatCLM_adjoint, realMat_transpose_eq hA]

lemma realMatCLM_inner_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℂ (Fin m)) :
    0 ≤ (⟪x, realMatCLM A x⟫_ℂ).re := by
  have hre : (⟪x, realMatCLM A x⟫_ℂ).re =
      ∑ i : Fin m, ∑ j : Fin m, A i j * ((x.ofLp i).re * (x.ofLp j).re + (x.ofLp i).im * (x.ofLp j).im) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, realMatCLM_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre]
  have h1 : 0 ≤ (fun i => (x.ofLp i).re) ⬝ᵥ (A *ᵥ (fun i => (x.ofLp i).re)) :=
    hA.re_dotProduct_nonneg (fun i => (x.ofLp i).re)
  have h2 : 0 ≤ (fun i => (x.ofLp i).im) ⬝ᵥ (A *ᵥ (fun i => (x.ofLp i).im)) :=
    hA.re_dotProduct_nonneg (fun i => (x.ofLp i).im)
  have heq : (fun i => (x.ofLp i).re) ⬝ᵥ (A *ᵥ (fun i => (x.ofLp i).re)) +
      (fun i => (x.ofLp i).im) ⬝ᵥ (A *ᵥ (fun i => (x.ofLp i).im)) =
      ∑ i : Fin m, ∑ j : Fin m, A i j * ((x.ofLp i).re * (x.ofLp j).re + (x.ofLp i).im * (x.ofLp j).im) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Explicit Hilbert–Schmidt tensor kernel of `realMatCLM A` in `HilbertTensor (EuclideanSpace ℂ (Fin m)) _`. -/
def realMatHSKernel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    HilbertTensor (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin m)) :=
  ∑ i : Fin m, tmulHilbert (realMatCLM A (EuclideanSpace.single i (1 : ℂ)))
    (EuclideanSpace.single i (1 : ℂ))

lemma hsOp_realMatHSKernel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    hsOp (coordConj m) (realMatHSKernel A) = realMatCLM A := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_left ℂ; intro y
  rw [inner_hsOp_right, realMatHSKernel, inner_sum]
  have hterm : ∀ i : Fin m,
      ⟪tmulHilbert y ((coordConj m).toEquiv x),
        tmulHilbert (realMatCLM A (EuclideanSpace.single i (1 : ℂ)))
          (EuclideanSpace.single i (1 : ℂ))⟫_ℂ =
      x.ofLp i * ⟪y, realMatCLM A (EuclideanSpace.single i (1 : ℂ))⟫_ℂ := fun i => by
    rw [inner_tmulHilbert]
    have hconj : ⟪(coordConj m).toEquiv x, EuclideanSpace.single i (1 : ℂ)⟫_ℂ = x.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, coordConj_apply]
    rw [hconj, mul_comm]
  simp_rw [hterm, ← inner_smul_right, ← inner_sum, ← map_smul, ← map_sum]
  refine congrArg (fun v => ⟪y, realMatCLM A v⟫_ℂ) ?_
  ext j
  simp [Pi.single_apply]

lemma norm_realMatHSKernel_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖realMatHSKernel A‖ ^ 2 = (Aᵀ * A).trace := by
  have hsq : ((‖realMatHSKernel A‖ ^ 2 : ℝ) : ℂ) = (((Aᵀ * A).trace : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
      ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), realMatHSKernel, sum_inner]
    simp_rw [inner_sum, inner_tmulHilbert]
    have hdelta : ∀ i j : Fin m,
        ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
          if i = j then 1 else 0 := fun i j => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      by_cases h : i = j
      · subst h; simp [dotProduct]
      · simp [dotProduct, h, Ne.symm h]
    simp only [hdelta]
    have hsum_i : ∀ i : Fin m,
        ∑ j : Fin m, ⟪realMatCLM A (EuclideanSpace.single i (1 : ℂ)),
          realMatCLM A (EuclideanSpace.single j (1 : ℂ))⟫_ℂ * (if i = j then (1 : ℂ) else 0) =
        ⟪realMatCLM A (EuclideanSpace.single i (1 : ℂ)),
          realMatCLM A (EuclideanSpace.single i (1 : ℂ))⟫_ℂ := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hsum_i]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, realMatCLM_apply, euclideanSingle_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    rfl
  exact Complex.ofReal_injective hsq

lemma realMatCLM_cfc_sqrt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (hSS : S * S = A) :
    CFC.sqrt (realMatCLM A) = realMatCLM S := by
  have hAnn : 0 ≤ realMatCLM A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (realMatCLM_isSelfAdjoint hA.1), fun x => by
        change 0 ≤ (⟪realMatCLM A x, x⟫_ℂ).re
        rw [← inner_conj_symm, Complex.conj_re]
        exact realMatCLM_inner_nonneg hA x⟩
  have hSnn : 0 ≤ realMatCLM S :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (realMatCLM_isSelfAdjoint hS.1), fun x => by
        change 0 ≤ (⟪realMatCLM S x, x⟫_ℂ).re
        rw [← inner_conj_symm, Complex.conj_re]
        exact realMatCLM_inner_nonneg hS x⟩
  have hmul : realMatCLM S * realMatCLM S = realMatCLM A := by
    rw [← realMatCLM_mul, hSS]
  exact (CFC.sqrt_eq_iff (realMatCLM A) (realMatCLM S) hAnn hSnn).mpr hmul

/-- Real symmetric matrix functional calculus `f(A) := U · diag(f ∘ λ) · Uᵀ`. -/
def realMatFun {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (f ∘ hA.eigenvalues) *
    star (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)

lemma realMatFun_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (realMatFun hA f).IsHermitian := by
  rw [Matrix.IsHermitian, realMatFun, ← Matrix.star_eq_conjTranspose, star_mul, star_mul,
    star_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  simp only [star_trivial, Matrix.star_eq_conjTranspose]
  rw [Matrix.mul_assoc]

lemma realMatFun_id {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    realMatFun hA id = A := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [realMatFun] using h.symm

lemma realMatFun_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    realMatFun hA (fun _ => 1) = 1 := by
  rw [realMatFun]
  have h1 : Matrix.diagonal ((fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h1, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma realMatFun_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    realMatFun hA f * realMatFun hA g = realMatFun hA (fun x => f x * g x) := by
  rw [realMatFun, realMatFun, realMatFun]
  set U : Matrix (Fin m) (Fin m) ℝ := ↑hA.eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc (U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U) *
        (U * Matrix.diagonal (g ∘ hA.eigenvalues) * star U)
      = U * Matrix.diagonal (f ∘ hA.eigenvalues) * ((star U * U) *
          Matrix.diagonal (g ∘ hA.eigenvalues)) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (f ∘ hA.eigenvalues) * Matrix.diagonal (g ∘ hA.eigenvalues)) * star U := by
        rw [hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal ((fun x => f x * g x) ∘ hA.eigenvalues) * star U := by
        rw [Matrix.diagonal_mul_diagonal]; rfl

lemma realMatFun_trace {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    (realMatFun hA f).trace = ∑ i : Fin m, f (hA.eigenvalues i) := by
  have hUU : star (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [realMatFun, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

lemma realMatFun_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i : Fin m, 0 ≤ f (hA.eigenvalues i)) :
    (realMatFun hA f).PosSemidef := by
  rw [realMatFun]
  have hd : (Matrix.diagonal (f ∘ hA.eigenvalues)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => hf i
  have hconj : ((hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal (f ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ).PosSemidef :=
    Matrix.PosSemidef.mul_mul_conjTranspose_same hd _
  simpa [Matrix.star_eq_conjTranspose] using hconj

lemma realMatFun_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i : Fin m, 0 < f (hA.eigenvalues i)) :
    (realMatFun hA f).PosDef := by
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := Unitary.isUnit_coe
  have hd : (Matrix.diagonal (f ∘ hA.eigenvalues)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => hf i
  have hconj : ((hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal (f ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᴴ).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mpr hd
  simpa [realMatFun, Matrix.star_eq_conjTranspose] using hconj

/-- If `ω` is symmetric positive definite and `C` is symmetric positive semidefinite, then
`ω² + C` is symmetric positive definite. -/
lemma oscillatorSqMat_posDef {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) : (ω * ω + C).PosDef := by
  have hω2 : (ω * ω).PosDef := by
    have heq : ω * ω = realMatFun hω.1 (fun x => x * x) := by
      change ω * ω = realMatFun hω.1 (fun x => id x * id x)
      rw [← realMatFun_mul hω.1 id id, realMatFun_id hω.1]
    rw [heq]
    exact realMatFun_posDef hω.1 fun i => mul_pos (hω.eigenvalues_pos i) (hω.eigenvalues_pos i)
  exact hω2.add_posSemidef hC

/-- Normal-mode frequency matrix `E := (ω² + C)^{1/2}`. -/
def oscillatorFreqMat {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) : Matrix (Fin m) (Fin m) ℝ :=
  realMatFun (oscillatorSqMat_posDef hω hC).1 Real.sqrt

lemma oscillatorFreqMat_posDef {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) : (oscillatorFreqMat hω hC).PosDef :=
  realMatFun_posDef _ fun i => Real.sqrt_pos.mpr ((oscillatorSqMat_posDef hω hC).eigenvalues_pos i)

lemma oscillatorFreqMat_sq {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    oscillatorFreqMat hω hC * oscillatorFreqMat hω hC = ω * ω + C := by
  rw [oscillatorFreqMat, realMatFun_mul]
  have heq : realMatFun (oscillatorSqMat_posDef hω hC).1 (fun x => Real.sqrt x * Real.sqrt x) =
      realMatFun (oscillatorSqMat_posDef hω hC).1 id := by
    rw [realMatFun, realMatFun]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Real.mul_self_sqrt ((oscillatorSqMat_posDef hω hC).eigenvalues_pos i).le]
    · simp [h]
  rw [heq, realMatFun_id]

/-- Explicit Bogoliubov matrices `U₁ = ½(E^{1/2} ω^{-1/2} + E^{-1/2} ω^{1/2})` and
`V₁ = ½(E^{-1/2} ω^{1/2} - E^{1/2} ω^{-1/2})` diagonalizing the finite-dimensional oscillator
Hamiltonian `dΓ(ω) + ½ q · C q`. -/
def oscillatorBogoliubovData {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) : BogoliubovData (coordConj m) :=
  let hE := oscillatorFreqMat_posDef hω hC
  let ω_h := realMatFun hω.1 Real.sqrt
  let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
  let E_h := realMatFun hE.1 Real.sqrt
  let E_nh := realMatFun hE.1 (fun x => (Real.sqrt x)⁻¹)
  let X := E_h * ω_nh
  let Y := E_nh * ω_h
  let U_mat := ((1 / 2 : ℝ) • (X + Y))
  let V_mat := ((1 / 2 : ℝ) • (Y - X))
  have hω_h_T : ω_hᵀ = ω_h := realMat_transpose_eq (realMatFun_isHermitian hω.1 Real.sqrt)
  have hω_nh_T : ω_nhᵀ = ω_nh := realMat_transpose_eq (realMatFun_isHermitian hω.1 (fun x => (Real.sqrt x)⁻¹))
  have hE_h_T : E_hᵀ = E_h := realMat_transpose_eq (realMatFun_isHermitian hE.1 Real.sqrt)
  have hE_nh_T : E_nhᵀ = E_nh := realMat_transpose_eq (realMatFun_isHermitian hE.1 (fun x => (Real.sqrt x)⁻¹))
  have hω_h_nh : ω_h * ω_nh = 1 := by
    rw [realMatFun_mul]
    have h1 : realMatFun hω.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = realMatFun hω.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hω_nh_h : ω_nh * ω_h = 1 := by
    rw [realMatFun_mul]
    have h1 : realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) = realMatFun hω.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hE_h_nh : E_h * E_nh = 1 := by
    rw [realMatFun_mul]
    have h1 : realMatFun hE.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = realMatFun hE.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hE.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hE_nh_h : E_nh * E_h = 1 := by
    rw [realMatFun_mul]
    have h1 : realMatFun hE.1 (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) = realMatFun hE.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hE.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hXTY : Xᵀ * Y = 1 := by
    dsimp only [X, Y]; rw [Matrix.transpose_mul, hE_h_T, hω_nh_T]
    calc (ω_nh * E_h) * (E_nh * ω_h) = ω_nh * ((E_h * E_nh) * ω_h) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE_h_nh, Matrix.one_mul, hω_nh_h]
  have hYTX : Yᵀ * X = 1 := by
    dsimp only [X, Y]; rw [Matrix.transpose_mul, hE_nh_T, hω_h_T]
    calc (ω_h * E_nh) * (E_h * ω_nh) = ω_h * ((E_nh * E_h) * ω_nh) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE_nh_h, Matrix.one_mul, hω_h_nh]
  have hXYT : X * Yᵀ = 1 := by
    dsimp only [X, Y]; rw [Matrix.transpose_mul, hE_nh_T, hω_h_T]
    calc (E_h * ω_nh) * (ω_h * E_nh) = E_h * ((ω_nh * ω_h) * E_nh) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hω_nh_h, Matrix.one_mul, hE_h_nh]
  have hYXT : Y * Xᵀ = 1 := by
    dsimp only [X, Y]; rw [Matrix.transpose_mul, hE_h_T, hω_nh_T]
    calc (E_nh * ω_h) * (ω_nh * E_h) = E_nh * ((ω_h * ω_nh) * E_h) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hω_h_nh, Matrix.one_mul, hE_nh_h]
  { U₁ := realMatCLM U_mat
    V₁ := realMatCLM V_mat
    K_V := realMatHSKernel V_mat
    V₁_eq := (hsOp_realMatHSKernel V_mat).symm
    comm_U₁ := realMatCLM_commutes U_mat
    comm_V₁ := realMatCLM_commutes V_mat
    adj_mul_sub := by
      rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul,
        ← realMatCLM_sub, ← realMatCLM_one]
      congr 1
      dsimp only [U_mat, V_mat]
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, hXTY, hYTX]
      ext i j; simp; ring
    mul_adj_sub := by
      rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul,
        ← realMatCLM_sub, ← realMatCLM_one]
      congr 1
      dsimp only [U_mat, V_mat]
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, hXYT, hYXT]
      ext i j; simp; ring
    adj_sym := by
      rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul]
      congr 1
      dsimp only [U_mat, V_mat]
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, hXTY, hYTX]
      ext i j; simp; ring
    sym_adj := by
      rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul]
      congr 1
      dsimp only [U_mat, V_mat]
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, hXYT, hYXT]
      ext i j; simp; ring }

/-- Bogoliubov unitary equivalence `𝒰` diagonalizing the finite-dimensional oscillator Hamiltonian. -/
def oscillatorUnitary {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    FockSpace (EuclideanSpace ℂ (Fin m)) ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin m)) :=
  bogoliubovUnitary (oscillatorBogoliubovData hω hC)

/-- Positive real scaling preserves the form domain of any nonnegative self-adjoint operator. -/
private lemma form_domain_le_smulRealSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {c : ℝ} (hc : 0 < c)
    (T : SelfAdjointOperator H) (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    have hT'0 : (smulRealSelfAdjoint c hc T).toPMap.IsSemiboundedBelow 0 :=
      ⟨(smulRealSelfAdjoint c hc T).isSymmetric, fun x => by
        change 0 * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), (c : ℂ) • T.toPMap x⟫_ℂ).re
        rw [zero_mul, inner_smul_right, Complex.re_ofReal_mul]
        have := hT0.2 x; rw [zero_mul] at this
        exact mul_nonneg hc.le this⟩
    (T.form ⟨0, hT0⟩).domain ≤ ((smulRealSelfAdjoint c hc T).form ⟨0, hT'0⟩).domain := by
  intro hT'0 ψ hψ
  set T' := smulRealSelfAdjoint c hc T
  have hcore := T.form_hasFormCore_domain ⟨0, hT0⟩
  have hγT : (T.form ⟨0, hT0⟩).IsCoerciveShift 1 := fun x => by
    linarith [T.form_eval_nonneg hT0 x]
  have hγT' : (T'.form ⟨0, hT'0⟩).IsCoerciveShift 1 := fun x => by
    linarith [T'.form_eval_nonneg hT'0 x]
  have hcl := hcore.2 1 hγT ⟨⟨ψ, hψ⟩⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, hu_dom, hulim⟩ := hcl
  have : CompleteSpace (SemiboundedForm.FormSpace (T'.form ⟨0, hT'0⟩) 1 hγT') :=
    (T'.form_isClosed _).completeSpace hγT'
  let u' : ℕ → SemiboundedForm.FormSpace (T'.form ⟨0, hT'0⟩) 1 hγT' :=
    fun n => ⟨⟨(u n).val.1, (T'.form_hasFormCore_domain _).le_domain (hu_dom n)⟩⟩
  have hu'_cauchy : CauchySeq u' := by
    have hsc_norm : ∀ m n, ‖u' m - u' n‖ ^ 2 ≤ max c 1 * ‖u m - u n‖ ^ 2 := fun m n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq, one_mul, one_mul]
      have hdm : (u m).val.1 - (u n).val.1 ∈ T.toPMap.domain :=
        T.toPMap.domain.sub_mem (hu_dom m) (hu_dom n)
      have he1 := T.form_eval_domain ⟨0, hT0⟩ ⟨_, hdm⟩
      have he2 := T'.form_eval_domain ⟨0, hT'0⟩ ⟨_, hdm⟩
      have hev_eq : (T'.form ⟨0, hT'0⟩).eval (u' m - u' n).val =
          c * (T.form ⟨0, hT0⟩).eval (u m - u n).val := by
        change (T'.form _).eval ⟨_, (T'.form_hasFormCore_domain _).le_domain hdm⟩ =
          c * (T.form _).eval ⟨_, (T.form_hasFormCore_domain _).le_domain hdm⟩
        rw [he1, he2]
        change (⟪(u m).val.1 - (u n).val.1, (c : ℂ) • T.toPMap ⟨_, hdm⟩⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul]
      rw [hev_eq]
      have hnn := T.form_eval_nonneg hT0 (u m - u n).val
      have hle1 : c ≤ max c 1 := le_max_left _ _
      have hle2 : (1 : ℝ) ≤ max c 1 := le_max_right _ _
      change c * (T.form _).eval (u m - u n).val + ‖(u m).val.1 - (u n).val.1‖ ^ 2 ≤
        max c 1 * ((T.form _).eval (u m - u n).val + ‖(u m).val.1 - (u n).val.1‖ ^ 2)
      nlinarith [sq_nonneg ‖(u m).val.1 - (u n).val.1‖]
    have huc := hulim.cauchySeq
    rw [Metric.cauchySeq_iff] at huc ⊢
    intro ε hε
    set M : ℝ := Real.sqrt (max c 1)
    have hM : 0 < M := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    obtain ⟨N, hN⟩ := huc (ε / M) (div_pos hε hM)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsq := hsc_norm m n
    have hM2 : M ^ 2 = max c 1 := Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _))
    have hle : ‖u' m - u' n‖ ≤ M * ‖u m - u n‖ := by
      have : ‖u' m - u' n‖ ^ 2 ≤ (M * ‖u m - u n‖) ^ 2 := by rw [mul_pow, hM2]; exact hsq
      nlinarith [norm_nonneg (u' m - u' n), mul_nonneg hM.le (norm_nonneg (u m - u n))]
    calc ‖u' m - u' n‖ ≤ M * ‖u m - u n‖ := hle
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hd hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  obtain ⟨z', hz'⟩ := cauchySeq_tendsto_of_complete hu'_cauchy
  have hH1 : Tendsto (fun n => (u n).val.1) atTop (𝓝 ψ) :=
    ((SemiboundedForm.FormSpace.toHilbert (T.form ⟨0, hT0⟩) 1 hγT).continuous.continuousAt.tendsto.comp hulim).congr
      fun n => SemiboundedForm.FormSpace.toHilbert_apply (u n)
  have hH2 : Tendsto (fun n => (u n).val.1) atTop (𝓝 z'.val.1) :=
    ((SemiboundedForm.FormSpace.toHilbert (T'.form ⟨0, hT'0⟩) 1 hγT').continuous.continuousAt.tendsto.comp hz').congr
      fun n => SemiboundedForm.FormSpace.toHilbert_apply (u' n)
  have hz_eq : z'.val.1 = ψ := tendsto_nhds_unique hH2 hH1
  exact hz_eq ▸ z'.val.2

/-- Helper: for positive definite `A`, `Q(dΓ(A)) = numFormDomain (EuclideanSpace ℂ (Fin m))`. -/
lemma dGamma_realMat_form_domain_eq_numFormDomain {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    let T := SelfAdjointOperator.ofCLM (realMatCLM A) (realMatCLM_isSelfAdjoint hA.1)
    have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hA.posSemidef x.1⟩
    ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain =
      numFormDomain (EuclideanSpace ℂ (Fin m)) := by
  intro T hT0
  have hle1 : numFormDomain (EuclideanSpace ℂ (Fin m)) ≤
      ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain :=
    (dGamma_ofCLM_form_eq_norm_rTensor (realMatCLM A) (realMatCLM_isSelfAdjoint hA.1)
      (realMatCLM_inner_nonneg hA.posSemidef)).choose
  -- Reverse inclusion: `c_min • I ≤ A` gives `Q(dΓ(A)) ≤ Q(dΓ(c_min • I)) = numFormDomain`!
  -- Even simpler: prove `c_min • ‖x‖² ≤ Re ⟪x, A x⟫`, hence `c_min * ‖totalAnnihilate φ‖² ≤ q_T[φ]` on `D(dΓ(T))`!
  refine le_antisymm ?_ hle1
  by_cases hm : m = 0
  · subst hm
    intro ψ _
    rw [mem_numFormDomain_iff]
    have hsec0 : ∀ n : ℕ, ψ (n + 1) = 0 := fun n => by
      have : Subsingleton (EuclideanSpace ℂ (Fin 0)) := ⟨fun a b => by ext i; exact Fin.elim0 i⟩
      have hsym : Subsingleton (SymHilbert (n + 1) (EuclideanSpace ℂ (Fin 0))) := by
        constructor; intro a b
        have htriv : ∀ z : SymHilbert (n + 1) (EuclideanSpace ℂ (Fin 0)), z = 0 := fun z => by
          apply Subtype.ext
          have hnorm0 : ‖(z.1 : TensorPowerHilbert (n + 1) (EuclideanSpace ℂ (Fin 0)))‖ = 0 := by
            induction z.1 using Completion.induction_on with
            | hp => exact isClosed_eq continuous_norm continuous_const
            | ih w =>
              have hall0 : ∀ w' : PiTensorProduct ℂ (fun _ : Fin (n + 1) => EuclideanSpace ℂ (Fin 0)),
                  w' = 0 := fun w' => by
                induction w' using PiTensorProduct.induction_on with
                | smul_tprod r f =>
                  have hf0 : f 0 = 0 := Subsingleton.elim _ _
                  have ht : PiTensorProduct.tprod ℂ f = 0 :=
                    MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) (0 : Fin (n + 1)) hf0
                  rw [ht, smul_zero]
                | add u v hu hv => rw [hu, hv, add_zero]
              have hw0 : (w : TensorPowerPre (n + 1) (EuclideanSpace ℂ (Fin 0))) = 0 := hall0 w
              rw [hw0, Completion.coe_zero]
              exact norm_zero
          exact norm_eq_zero.mp hnorm0
        rw [htriv a, htriv b]
      exact Subsingleton.elim _ _
    have : (fun n : ℕ => (n : ℝ) * ‖ψ n‖ ^ 2) = fun _ => 0 := funext fun n => by
      cases n with
      | zero => simp
      | succ k => simp [hsec0 k]
    rw [this]; exact summable_zero
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hA.1.eigenvalues Finset.univ_nonempty
    set c : ℝ := hA.1.eigenvalues i₀
    have hc : 0 < c := hA.eigenvalues_pos i₀
    have hA_ge : ∀ x : EuclideanSpace ℂ (Fin m), c * ‖x‖ ^ 2 ≤ (⟪x, realMatCLM A x⟫_ℂ).re := by
      intro x
      have hpos : (A - c • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
        have h1 : A - c • (1 : Matrix (Fin m) (Fin m) ℝ) = realMatFun hA.1 (fun t => t - c) := by
          calc A - c • (1 : Matrix (Fin m) (Fin m) ℝ)
              = realMatFun hA.1 id - c • realMatFun hA.1 (fun _ => 1) := by
                  rw [realMatFun_id hA.1, realMatFun_one hA.1]
            _ = (hA.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
                  (Matrix.diagonal (id ∘ hA.1.eigenvalues) -
                    c • Matrix.diagonal ((fun _ => 1) ∘ hA.1.eigenvalues)) *
                  star (hA.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
                  dsimp only [realMatFun]
                  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
            _ = realMatFun hA.1 (fun t => t - c) := by
                  dsimp only [realMatFun]; congr 2; ext i j
                  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
                    Function.comp_apply, id_eq, smul_eq_mul]
                  split_ifs <;> ring
        rw [h1]
        exact realMatFun_posSemidef hA.1 fun i => sub_nonneg.mpr (hi₀ i (Finset.mem_univ i))
      have hnn := realMatCLM_inner_nonneg hpos x
      rw [realMatCLM_sub, realMatCLM_smul, realMatCLM_one] at hnn
      simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
        inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq] at hnn
      linarith
    have hT_inv : ((c⁻¹ : ℝ) • A).PosDef := by
      have : (c⁻¹ : ℝ) • A = realMatFun hA.1 (fun t => c⁻¹ * t) := by
        calc (c⁻¹ : ℝ) • A
            = (c⁻¹ : ℝ) • realMatFun hA.1 id := by rw [realMatFun_id hA.1]
          _ = (hA.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
                ((c⁻¹ : ℝ) • Matrix.diagonal (id ∘ hA.1.eigenvalues)) *
                star (hA.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
                dsimp only [realMatFun]
                simp only [Matrix.mul_smul, Matrix.smul_mul]
          _ = realMatFun hA.1 (fun t => c⁻¹ * t) := by
                dsimp only [realMatFun]; congr 2; ext i j
                simp only [Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply, id_eq,
                  smul_eq_mul]
                split_ifs <;> ring
      rw [this]; exact realMatFun_posDef hA.1 fun i => mul_pos (inv_pos.mpr hc) (hA.eigenvalues_pos i)
    set T' := SelfAdjointOperator.ofCLM (realMatCLM ((c⁻¹ : ℝ) • A)) (realMatCLM_isSelfAdjoint hT_inv.1)
    have hT'0 : T'.toPMap.IsSemiboundedBelow 0 :=
      ⟨T'.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hT_inv.posSemidef x.1⟩
    have hId0 : (idSelfAdjoint (EuclideanSpace ℂ (Fin m))).toPMap.IsSemiboundedBelow 0 :=
      ⟨(idSelfAdjoint _).isSymmetric, fun x => by
        change 0 * ‖(x : _)‖ ^ 2 ≤ (⟪(x : _), (x : _)⟫_ℂ).re
        rw [zero_mul, inner_self_re_eq_norm_sq]; positivity⟩
    have hmono := dGamma_form_mono (T₁ := idSelfAdjoint (EuclideanSpace ℂ (Fin m))) (T₂ := T')
      hId0 hT'0 (fun _ _ => trivial) fun x => by
        change (⟪x.1, x.1⟫_ℂ).re ≤ (⟪x.1, realMatCLM ((c⁻¹ : ℝ) • A) x.1⟫_ℂ).re
        rw [inner_self_re_eq_norm_sq, realMatCLM_smul, smul_apply, inner_smul_right,
          Complex.re_ofReal_mul]
        have := hA_ge x.1
        rw [← le_div_iff₀' hc] at this
        rwa [inv_mul_eq_div]
    have hdom_num : ((dGamma (idSelfAdjoint (EuclideanSpace ℂ (Fin m)))).form
        (dGamma_bddBelow_of_nonneg (idSelfAdjoint (EuclideanSpace ℂ (Fin m))) hId0)).domain =
        numFormDomain (EuclideanSpace ℂ (Fin m)) := by
      have heq_f := numberOp_form_eq_ofLinearPMap_totalAnnihilate (ℌ := EuclideanSpace ℂ (Fin m))
      have hdom := congrArg SemiboundedForm.domain heq_f
      exact hdom
    have hT'_eq : dGamma T' = smulRealSelfAdjoint c⁻¹ (inv_pos.mpr hc) (dGamma T) := by
      have heq_op : smulRealSelfAdjoint c⁻¹ (inv_pos.mpr hc) T = T' := by
        apply SelfAdjointOperator.ext
        refine LinearPMap.ext rfl fun x _ _ => ?_
        change ((c⁻¹ : ℝ) : ℂ) • realMatCLM A x = realMatCLM ((c⁻¹ : ℝ) • A) x
        rw [realMatCLM_smul, smul_apply]
      rw [← heq_op, dGamma_smulReal (inv_pos.mpr hc) T]
    have hle_sc : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain ≤
        ((dGamma T').form (dGamma_bddBelow_of_nonneg T' hT'0)).domain := by
      have h1 := form_domain_le_smulRealSelfAdjoint (inv_pos.mpr hc) (dGamma T)
        (dGamma_isSemiboundedBelow_zero T hT0)
      intro ψ hψ
      have hψ1 := h1 hψ
      have hform_eq : ∀ {S₁ S₂ : SelfAdjointOperator (FockSpace (EuclideanSpace ℂ (Fin m)))}
          (h : S₁ = S₂) (hB₁ : S₁.toPMap.BddBelow) (hB₂ : S₂.toPMap.BddBelow),
          (S₁.form hB₁).domain = (S₂.form hB₂).domain := by
        rintro _ _ rfl _ _; rfl
      rw [hform_eq hT'_eq _ _]
      exact hψ1
    intro ψ hψ
    have hψ_id := hmono.1 (hle_sc hψ)
    rwa [hdom_num] at hψ_id

/-- The finite-dimensional coupled oscillator quadratic form on `Q(dΓ(ω)) = numFormDomain`:
`q_osc[ψ] = q_{dΓ(ω)}[ψ] + ½ ∑_{j,k} C_{jk} ⟪q_j ψ, q_k ψ⟫`, where `q_j = segalField (ω^{-1/2} e_j)`. -/
def oscillatorForm {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    SemiboundedForm (FockSpace (EuclideanSpace ℂ (Fin m))) :=
  let Tω := SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
  have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
    ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
  let qω := (dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)
  have hqω_dom : qω.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    dGamma_realMat_form_domain_eq_numFormDomain hω
  let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
  let C_h := realMatFun hC.1 Real.sqrt
  let f : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
    ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
  let v : qω.domain →ₗ⋆[ℂ] qω.domain →ₗ[ℂ] ℂ :=
    { toFun := fun ψ₁ =>
        { toFun := fun ψ₂ =>
            (1 / 2 : ℂ) * ∑ r : Fin m,
              ⟪fieldOp (f r) ⟨ψ₁.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ ψ₁.2)⟩,
                fieldOp (f r) ⟨ψ₂.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ ψ₂.2)⟩⟫_ℂ
          map_add' := fun a b => by
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            have hadd : (⟨(a + b).1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ (a + b).2)⟩ :
                (fieldOp (f r)).domain) =
                ⟨a.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ a.2)⟩ +
                ⟨b.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ b.2)⟩ := Subtype.ext rfl
            rw [hadd, LinearPMap.map_add, inner_add_right]
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hsm : (⟨(c • a).1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ (c • a).2)⟩ :
                (fieldOp (f r)).domain) =
                c • ⟨a.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ a.2)⟩ := Subtype.ext rfl
            rw [hsm, LinearPMap.map_smul, inner_smul_right]; ring }
      map_add' := fun a b => by
        ext ψ₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← mul_add,
          ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        have hadd : (⟨(a + b).1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ (a + b).2)⟩ :
            (fieldOp (f r)).domain) =
            ⟨a.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ a.2)⟩ +
            ⟨b.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ b.2)⟩ := Subtype.ext rfl
        rw [hadd, LinearPMap.map_add, inner_add_left]
      map_smul' := fun c a => by
        ext ψ₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsm : (⟨(c • a).1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ (c • a).2)⟩ :
            (fieldOp (f r)).domain) =
            c • ⟨a.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ a.2)⟩ := Subtype.ext rfl
        rw [hsm, LinearPMap.map_smul, inner_smul_left]; ring }
  addPosRelBoundedForm qω
    (fun ψ => by simpa using (dGamma Tω).form_eval_nonneg (dGamma_isSemiboundedBelow_zero Tω hTω0) ψ)
    v
    (fun ψ₁ ψ₂ => by
      change starRingEnd ℂ ((1 / 2 : ℂ) * ∑ r : Fin m, _) = (1 / 2 : ℂ) * ∑ r : Fin m, _
      rw [map_mul, map_sum]
      have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        simp only [map_div₀, map_one, map_ofNat]
      rw [hhalf]
      refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun r _ => inner_conj_symm _ _))
    (fun ψ => by
      change 0 ≤ ((1 / 2 : ℂ) * ∑ r : Fin m, _).re
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h12, Complex.re_ofReal_mul, Complex.re_sum]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => by
        rw [inner_self_re_eq_norm_sq]; exact sq_nonneg _))

lemma oscillatorForm_domain {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    (oscillatorForm hω hC).domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
  dGamma_realMat_form_domain_eq_numFormDomain hω

lemma oscillatorForm_toSesq {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef)
    (ψ₁ ψ₂ : numFormDomain (EuclideanSpace ℂ (Fin m))) :
    let Tω := SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
    have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
      ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
    let hqω_dom := dGamma_realMat_form_domain_eq_numFormDomain hω
    let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
    let C_h := realMatFun hC.1 Real.sqrt
    let f : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
      ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
    (oscillatorForm hω hC).toSesq
        ⟨ψ₁.1, (oscillatorForm_domain hω hC).symm ▸ ψ₁.2⟩
        ⟨ψ₂.1, (oscillatorForm_domain hω hC).symm ▸ ψ₂.2⟩ =
      ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).toSesq
        ⟨ψ₁.1, hqω_dom.symm ▸ ψ₁.2⟩ ⟨ψ₂.1, hqω_dom.symm ▸ ψ₂.2⟩ +
      (1 / 2 : ℂ) * ∑ r : Fin m,
        ⟪fieldOp (f r) ⟨ψ₁.1, numFormDomain_le_createDomain (f r) ψ₁.2⟩,
          fieldOp (f r) ⟨ψ₂.1, numFormDomain_le_createDomain (f r) ψ₂.2⟩⟫_ℂ := rfl

/-- Explicit coordinate identity showing the potential term of `oscillatorForm hω hC` equals
`½ ∑_{j,k} C_{jk} ⟪q_j ψ₁, q_k ψ₂⟫` with oscillator positions `q_j = segalField (ω^{-1/2} e_j)`. -/
lemma oscillatorForm_potential_eq_position {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) (ψ₁ ψ₂ : numFormDomain (EuclideanSpace ℂ (Fin m))) :
    let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
    let C_h := realMatFun hC.1 Real.sqrt
    let f : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
      ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
    let q : Fin m → EuclideanSpace ℂ (Fin m) := fun j =>
      realMatCLM ω_nh (EuclideanSpace.single j (1 : ℂ))
    (1 / 2 : ℂ) * ∑ r : Fin m,
        ⟪fieldOp (f r) ⟨ψ₁.1, numFormDomain_le_createDomain (f r) ψ₁.2⟩,
          fieldOp (f r) ⟨ψ₂.1, numFormDomain_le_createDomain (f r) ψ₂.2⟩⟫_ℂ =
      (1 / 2 : ℂ) * ∑ j : Fin m, ∑ k : Fin m, (C j k : ℂ) *
        ⟪segalField (q j) ⟨ψ₁.1, numFormDomain_le_createDomain (q j) ψ₁.2⟩,
          segalField (q k) ⟨ψ₂.1, numFormDomain_le_createDomain (q k) ψ₂.2⟩⟫_ℂ := by
  intro ω_nh C_h f q
  congr 1
  have hfield_lin : ∀ (r : Fin m) (ψ : numFormDomain (EuclideanSpace ℂ (Fin m))),
      fieldOp (f r) ⟨ψ.1, numFormDomain_le_createDomain (f r) ψ.2⟩ =
        ∑ j : Fin m, (C_h j r : ℂ) • segalField (q j) ⟨ψ.1, numFormDomain_le_createDomain (q j) ψ.2⟩ := by
    intro r ψ
    have hfr_eq : f r = ∑ j : Fin m, (C_h j r : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • q j) := by
      ext i
      change ((Real.sqrt 2 : ℂ)⁻¹) * (realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))).ofLp i =
        (∑ j : Fin m, (C_h j r : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • q j)).ofLp i
      dsimp only [q]
      rw [realMatCLM_mul, mul_apply_eq_comp, realMatCLM_apply]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        realMatCLM_apply, euclideanSingle_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hfield_sum : ∀ (s : Finset (Fin m)) (c : Fin m → ℝ) (v : Fin m → EuclideanSpace ℂ (Fin m)),
        fieldOp (∑ j ∈ s, (c j : ℂ) • v j) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ =
          ∑ j ∈ s, (c j : ℂ) • fieldOp (v j) ⟨ψ.1, numFormDomain_le_createDomain (v j) ψ.2⟩ := by
      intro s c v
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        rw [fieldOp_num_apply 0 ψ,
          show (0 : EuclideanSpace ℂ (Fin m)) = (0 : ℂ) • (0 : EuclideanSpace ℂ (Fin m)) from (zero_smul _ _).symm,
          create_smul_arg, annihilate_smul_arg]
        simp
      | cons a s ha ih =>
        have hsum_eq : ∑ j ∈ Finset.cons a s ha, (c j : ℂ) • v j =
            (c a : ℂ) • v a + ∑ j ∈ s, (c j : ℂ) • v j := Finset.sum_cons ha
        rw [fieldOp_num_apply _ ψ, create_arg_eq hsum_eq ψ, annihilate_arg_eq hsum_eq ψ,
          create_add_arg, annihilate_add_arg, create_smul_arg, annihilate_smul_arg,
          Complex.conj_ofReal, Finset.sum_cons, ← ih,
          fieldOp_num_apply (v a) ψ, fieldOp_num_apply (∑ j ∈ s, (c j : ℂ) • v j) ψ, smul_add]
        abel
    have hfield_arg : fieldOp (f r) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ =
        fieldOp (∑ j : Fin m, (C_h j r : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • q j))
          ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
      rw [fieldOp_num_apply (f r) ψ, fieldOp_num_apply _ ψ,
        create_arg_eq hfr_eq ψ, annihilate_arg_eq hfr_eq ψ]
    rw [hfield_arg, hfield_sum Finset.univ (fun j => C_h j r) (fun j => ((Real.sqrt 2 : ℂ)⁻¹) • q j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg ((C_h j r : ℂ) • ·) ?_
    rw [fieldOp_num_apply _ ψ, segalField_num_apply (q j) ψ, fieldOp_num_apply (q j) ψ,
      create_smul_arg, annihilate_smul_arg, ← Complex.ofReal_inv, Complex.conj_ofReal, smul_add]
  simp_rw [hfield_lin, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hC_sq : C_h * C_h = C := by
    rw [show C_h = realMatFun hC.1 Real.sqrt from rfl, realMatFun_mul]
    have h1 : realMatFun hC.1 (fun x => Real.sqrt x * Real.sqrt x) = realMatFun hC.1 id := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hC.eigenvalues_nonneg i)]
      · simp [h]
    rw [h1, realMatFun_id]
  have hC_sym : ∀ j r, C_h j r = C_h r j := fun j r => by
    have hT : C_hᵀ = C_h := realMat_transpose_eq (realMatFun_isHermitian hC.1 Real.sqrt)
    exact congrFun (congrFun hT r) j
  calc ∑ r : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (C_h j r : ℂ) * ((C_h k r : ℂ) *
          ⟪segalField (q j) ⟨ψ₁.1, numFormDomain_le_createDomain (q j) ψ₁.2⟩,
            segalField (q k) ⟨ψ₂.1, numFormDomain_le_createDomain (q k) ψ₂.2⟩⟫_ℂ)
      = ∑ j : Fin m, ∑ k : Fin m, (∑ r : Fin m, (C_h j r : ℂ) * (C_h r k : ℂ)) *
          ⟪segalField (q j) ⟨ψ₁.1, numFormDomain_le_createDomain (q j) ψ₁.2⟩,
            segalField (q k) ⟨ψ₂.1, numFormDomain_le_createDomain (q k) ψ₂.2⟩⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [hC_sym k r]; ring
    _ = ∑ j : Fin m, ∑ k : Fin m, (C j k : ℂ) *
          ⟪segalField (q j) ⟨ψ₁.1, numFormDomain_le_createDomain (q j) ψ₁.2⟩,
            segalField (q k) ⟨ψ₂.1, numFormDomain_le_createDomain (q k) ψ₂.2⟩⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have := congrFun (congrFun hC_sq j) k
        rw [Matrix.mul_apply] at this
        rw [← this, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ => by push_cast; rfl

lemma oscillatorForm_isClosed {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    (oscillatorForm hω hC).IsClosed := by
  let Tω := SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
  have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
    ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
  let qω := (dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)
  have hqω_dom : qω.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    dGamma_realMat_form_domain_eq_numFormDomain hω
  let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
  let C_h := realMatFun hC.1 Real.sqrt
  let f : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
    ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
  -- Each `f r` satisfies `‖⟪f r, x⟫‖² ≤ ‖ω^{-1/2} f r‖² ⟪x, ω x⟫`!
  have hrel : ∀ r : Fin m, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Tω.toPMap.domain,
      ‖⟪f r, (x : EuclideanSpace ℂ (Fin m))⟫_ℂ‖ ^ 2 ≤ K ^ 2 * (⟪(x : EuclideanSpace ℂ (Fin m)), Tω.toPMap x⟫_ℂ).re := by
    intro r
    let ω_h := realMatFun hω.1 Real.sqrt
    have hω_h_nh : ω_h * ω_nh = 1 := by
      rw [show ω_h = realMatFun hω.1 Real.sqrt from rfl, show ω_nh = realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹) from rfl,
        realMatFun_mul]
      have h1 : realMatFun hω.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = realMatFun hω.1 (fun _ => 1) := by
        rw [realMatFun, realMatFun]; congr 2; ext i j
        by_cases h : i = j
        · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne']
        · simp [h]
      rw [h1, realMatFun_one]
    have hω_sq : ω_h * ω_h = ω := by
      rw [show ω_h = realMatFun hω.1 Real.sqrt from rfl, realMatFun_mul]
      have h1 : realMatFun hω.1 (fun x => Real.sqrt x * Real.sqrt x) = realMatFun hω.1 id := by
        rw [realMatFun, realMatFun]; congr 2; ext i j
        by_cases h : i = j
        · subst h; simp [Real.mul_self_sqrt (hω.eigenvalues_pos i).le]
        · simp [h]
      rw [h1, realMatFun_id]
    refine ⟨‖realMatCLM ω_nh (f r)‖, norm_nonneg _, fun x => ?_⟩
    have hfr : f r = realMatCLM ω_h (realMatCLM ω_nh (f r)) := by
      rw [← mul_apply_eq_comp, ← realMatCLM_mul, hω_h_nh, realMatCLM_one]; rfl
    have hcs : ‖⟪f r, x.1⟫_ℂ‖ ≤ ‖realMatCLM ω_nh (f r)‖ * ‖realMatCLM ω_h x.1‖ := by
      conv_lhs => rw [hfr]
      rw [← ContinuousLinearMap.adjoint_inner_right,
        show (realMatCLM ω_h).adjoint = realMatCLM ω_h from realMatCLM_isSelfAdjoint (realMatFun_isHermitian hω.1 Real.sqrt)]
      exact norm_inner_le_norm _ _
    have hnorm_sq : ‖realMatCLM ω_h x.1‖ ^ 2 = (⟪x.1, Tω.toPMap x⟫_ℂ).re := by
      rw [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        show (realMatCLM ω_h).adjoint = realMatCLM ω_h from realMatCLM_isSelfAdjoint (realMatFun_isHermitian hω.1 Real.sqrt),
        ← mul_apply_eq_comp, ← realMatCLM_mul, hω_sq]; rfl
    calc ‖⟪f r, x.1⟫_ℂ‖ ^ 2
        ≤ (‖realMatCLM ω_nh (f r)‖ * ‖realMatCLM ω_h x.1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖realMatCLM ω_nh (f r)‖ ^ 2 * (⟪x.1, Tω.toPMap x⟫_ℂ).re := by rw [mul_pow, hnorm_sq]
  choose K hK0 hKbd using hrel
  set a : ℝ := ∑ r : Fin m, 2 * (K r) ^ 2
  set b : ℝ := ∑ r : Fin m, ‖f r‖ ^ 2
  unfold oscillatorForm
  refine addPosRelBoundedForm_isClosed ((dGamma Tω).form_isClosed _) _ _ _ _ (a := a) (b := b)
    (Finset.sum_nonneg fun r _ => by positivity)
    (Finset.sum_nonneg fun r _ => sq_nonneg _)
    fun ψ => ?_
  change ((1 / 2 : ℂ) * ∑ r : Fin m, _).re ≤ a * qω.eval ψ + b * ‖ψ.1‖ ^ 2
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h12, Complex.re_ofReal_mul, Complex.re_sum]
  have hterm : ∀ r : Fin m,
      (⟪fieldOp (f r) ⟨ψ.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ ψ.2)⟩,
        fieldOp (f r) ⟨ψ.1, numFormDomain_le_createDomain (f r) (hqω_dom ▸ ψ.2)⟩⟫_ℂ).re ≤
      4 * (K r) ^ 2 * qω.eval ψ + 2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2 := fun r => by
    rw [inner_self_re_eq_norm_sq]
    exact norm_fieldOp_sq_le_dGamma_form Tω hTω0 (f r) (hKbd r) ψ
  calc (1 / 2 : ℝ) * ∑ r : Fin m, _
      ≤ (1 / 2 : ℝ) * ∑ r : Fin m, (4 * (K r) ^ 2 * qω.eval ψ + 2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm r) (by norm_num)
    _ = a * qω.eval ψ + b * ‖ψ.1‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add,
          ← mul_assoc, ← mul_assoc]
        dsimp only [a, b]
        congr 1
        · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring

/-- The self-adjoint finite-dimensional coupled bosonic oscillator Hamiltonian
`H_osc = dΓ(ω) + ½ q · C q`. -/
def oscillatorOp {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    SelfAdjointOperator (FockSpace (EuclideanSpace ℂ (Fin m))) :=
  (oscillatorForm hω hC).toSelfAdjointOperator (oscillatorForm_isClosed hω hC)
    (by rw [oscillatorForm_domain]; exact dense_numFormDomain (ℌ := EuclideanSpace ℂ (Fin m)))

private lemma sesq_eq_inner_on_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : SemiboundedForm H) (S : H →ₗ.[ℂ] H) {s : Set H}
    (hs_q : ∀ x ∈ s, x ∈ q.domain) (hs_S : ∀ x ∈ s, x ∈ S.domain)
    (heq : ∀ (x y : H) (hx : x ∈ s) (hy : y ∈ s),
      q.toSesq ⟨x, hs_q x hx⟩ ⟨y, hs_q y hy⟩ = ⟪x, S ⟨y, hs_S y hy⟩⟫_ℂ)
    {φ₁ φ₂ : H} (hφ₁ : φ₁ ∈ Submodule.span ℂ s) (hφ₂ : φ₂ ∈ Submodule.span ℂ s) :
    q.toSesq ⟨φ₁, Submodule.span_le.mpr hs_q hφ₁⟩ ⟨φ₂, Submodule.span_le.mpr hs_q hφ₂⟩ =
      ⟪φ₁, S ⟨φ₂, Submodule.span_le.mpr hs_S hφ₂⟩⟫_ℂ := by
  induction hφ₁ using Submodule.span_induction with
  | mem x₁ hx₁ =>
    induction hφ₂ using Submodule.span_induction with
    | mem x₂ hx₂ => exact heq x₁ x₂ hx₁ hx₂
    | zero =>
      have h0 : (⟨0, Submodule.span_le.mpr hs_q (Submodule.zero_mem _)⟩ : q.domain) = 0 := Subtype.ext rfl
      have h0s : (⟨0, Submodule.span_le.mpr hs_S (Submodule.zero_mem _)⟩ : S.domain) = 0 := Subtype.ext rfl
      rw [h0, map_zero, h0s, LinearPMap.map_zero, inner_zero_right]
    | add y₁ y₂ hy₁ hy₂ ihy₁ ihy₂ =>
      have hadd : (⟨y₁ + y₂, Submodule.span_le.mpr hs_q (Submodule.add_mem _ hy₁ hy₂)⟩ : q.domain) =
          ⟨y₁, Submodule.span_le.mpr hs_q hy₁⟩ + ⟨y₂, Submodule.span_le.mpr hs_q hy₂⟩ := Subtype.ext rfl
      have hadds : (⟨y₁ + y₂, Submodule.span_le.mpr hs_S (Submodule.add_mem _ hy₁ hy₂)⟩ : S.domain) =
          ⟨y₁, Submodule.span_le.mpr hs_S hy₁⟩ + ⟨y₂, Submodule.span_le.mpr hs_S hy₂⟩ := Subtype.ext rfl
      rw [hadd, map_add, hadds, LinearPMap.map_add, inner_add_right, ihy₁, ihy₂]
    | smul r y hy ihy =>
      have hsm : (⟨r • y, Submodule.span_le.mpr hs_q (Submodule.smul_mem _ r hy)⟩ : q.domain) =
          r • ⟨y, Submodule.span_le.mpr hs_q hy⟩ := Subtype.ext rfl
      have hsms : (⟨r • y, Submodule.span_le.mpr hs_S (Submodule.smul_mem _ r hy)⟩ : S.domain) =
          r • ⟨y, Submodule.span_le.mpr hs_S hy⟩ := Subtype.ext rfl
      rw [hsm, map_smul, smul_eq_mul, hsms, LinearPMap.map_smul, inner_smul_right, ihy]
  | zero =>
    have h0 : (⟨0, Submodule.span_le.mpr hs_q (Submodule.zero_mem _)⟩ : q.domain) = 0 := Subtype.ext rfl
    rw [h0, map_zero, LinearMap.zero_apply, inner_zero_left]
  | add x₁ x₂ hx₁ hx₂ ihx₁ ihx₂ =>
    have hadd : (⟨x₁ + x₂, Submodule.span_le.mpr hs_q (Submodule.add_mem _ hx₁ hx₂)⟩ : q.domain) =
        ⟨x₁, Submodule.span_le.mpr hs_q hx₁⟩ + ⟨x₂, Submodule.span_le.mpr hs_q hx₂⟩ := Subtype.ext rfl
    rw [hadd, map_add, LinearMap.add_apply, inner_add_left, ihx₁, ihx₂]
  | smul r x hx ihx =>
    have hsm : (⟨r • x, Submodule.span_le.mpr hs_q (Submodule.smul_mem _ r hx)⟩ : q.domain) =
        r • ⟨x, Submodule.span_le.mpr hs_q hx⟩ := Subtype.ext rfl
    rw [hsm, q.toSesq.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, inner_smul_left, ihx]

private lemma oscillatorForm_conj_domain {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    (conjUnitaryForm (oscillatorUnitary hω hC) (oscillatorForm hω hC)).domain =
      numFormDomain (EuclideanSpace ℂ (Fin m)) := by
  ext ψ
  simp only [conjUnitaryForm, Submodule.mem_map, oscillatorForm_domain]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact bogoliubovUnitary_mem_numFormDomain (oscillatorBogoliubovData hω hC) hφ
  · intro hψ
    exact ⟨(oscillatorUnitary hω hC).symm ψ,
      bogoliubovUnitary_symm_mem_numFormDomain (oscillatorBogoliubovData hω hC) hψ,
      (oscillatorUnitary hω hC).apply_symm_apply ψ⟩

private lemma oscillatorForm_conj_sesq_expVec {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) (g₁ g₂ : EuclideanSpace ℂ (Fin m)) :
    (conjUnitaryForm (oscillatorUnitary hω hC) (oscillatorForm hω hC)).toSesq
        ⟨expVec g₁, (oscillatorForm_conj_domain hω hC).symm ▸ expVec_mem_numFormDomain g₁⟩
        ⟨expVec g₂, (oscillatorForm_conj_domain hω hC).symm ▸ expVec_mem_numFormDomain g₂⟩ =
      ⟪expVec g₁,
        (addRealSelfAdjoint
          (dGamma (SelfAdjointOperator.ofCLM (realMatCLM (oscillatorFreqMat hω hC))
            (realMatCLM_isSelfAdjoint (oscillatorFreqMat_posDef hω hC).1)))
          ((1 / 2 : ℝ) * (oscillatorFreqMat hω hC - ω).trace)).toPMap
          ⟨expVec g₂, expVec_mem_dGamma
            (SelfAdjointOperator.ofCLM (realMatCLM (oscillatorFreqMat hω hC))
              (realMatCLM_isSelfAdjoint (oscillatorFreqMat_posDef hω hC).1))
            ⟨g₂, trivial⟩⟩⟫_ℂ := by
  set E := oscillatorFreqMat hω hC
  have hE := oscillatorFreqMat_posDef hω hC
  set B := oscillatorBogoliubovData hω hC
  set 𝒰 := oscillatorUnitary hω hC
  set ℰ : ℝ := (1 / 2 : ℝ) * (E - ω).trace
  set TE := SelfAdjointOperator.ofCLM (realMatCLM E) (realMatCLM_isSelfAdjoint hE.1)
  have hTE0 : TE.toPMap.IsSemiboundedBelow 0 :=
    ⟨TE.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hE.posSemidef x.1⟩
  set Tω := SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
  have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
    ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
  set S := addRealSelfAdjoint (dGamma TE) ℰ
  have hqω_dom : ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).domain =
      numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    dGamma_realMat_form_domain_eq_numFormDomain hω
  set q_𝒰 := conjUnitaryForm 𝒰 (oscillatorForm hω hC)
  have hq_𝒰_dom : q_𝒰.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    oscillatorForm_conj_domain hω hC
  -- Key matrix identities for `B = oscillatorBogoliubovData hω hC`!
  let ω_h := realMatFun hω.1 Real.sqrt
  let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
  let E_h := realMatFun hE.1 Real.sqrt
  let E_nh := realMatFun hE.1 (fun x => (Real.sqrt x)⁻¹)
  let C_h := realMatFun hC.1 Real.sqrt
  let X := E_h * ω_nh
  let Y := E_nh * ω_h
  let U_mat := (1 / 2 : ℝ) • (X + Y)
  let V_mat := (1 / 2 : ℝ) • (Y - X)
  have hω_h_T : ω_hᵀ = ω_h := realMat_transpose_eq (realMatFun_isHermitian hω.1 Real.sqrt)
  have hω_nh_T : ω_nhᵀ = ω_nh := realMat_transpose_eq (realMatFun_isHermitian hω.1 (fun x => (Real.sqrt x)⁻¹))
  have hE_h_T : E_hᵀ = E_h := realMat_transpose_eq (realMatFun_isHermitian hE.1 Real.sqrt)
  have hE_nh_T : E_nhᵀ = E_nh := realMat_transpose_eq (realMatFun_isHermitian hE.1 (fun x => (Real.sqrt x)⁻¹))
  have hC_h_T : C_hᵀ = C_h := realMat_transpose_eq (realMatFun_isHermitian hC.1 Real.sqrt)
  have hω_sq : ω_h * ω_h = ω := by
    rw [show ω_h = realMatFun hω.1 Real.sqrt from rfl, realMatFun_mul]
    have h1 : realMatFun hω.1 (fun x => Real.sqrt x * Real.sqrt x) = realMatFun hω.1 id := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hω.eigenvalues_pos i).le]
      · simp [h]
    rw [h1, realMatFun_id]
  have hE_sq_h : E_h * E_h = E := by
    rw [show E_h = realMatFun hE.1 Real.sqrt from rfl, realMatFun_mul]
    have h1 : realMatFun hE.1 (fun x => Real.sqrt x * Real.sqrt x) = realMatFun hE.1 id := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hE.eigenvalues_pos i).le]
      · simp [h]
    rw [h1, realMatFun_id]
  have hC_sq : C_h * C_h = C := by
    rw [show C_h = realMatFun hC.1 Real.sqrt from rfl, realMatFun_mul]
    have h1 : realMatFun hC.1 (fun x => Real.sqrt x * Real.sqrt x) = realMatFun hC.1 id := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hC.eigenvalues_nonneg i)]
      · simp [h]
    rw [h1, realMatFun_id]
  have hω_h_nh : ω_h * ω_nh = 1 := by
    rw [show ω_h = realMatFun hω.1 Real.sqrt from rfl, show ω_nh = realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹) from rfl, realMatFun_mul]
    have h1 : realMatFun hω.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = realMatFun hω.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hω_nh_h : ω_nh * ω_h = 1 := by
    rw [show ω_h = realMatFun hω.1 Real.sqrt from rfl, show ω_nh = realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹) from rfl, realMatFun_mul]
    have h1 : realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) = realMatFun hω.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hE_h_nh : E_h * E_nh = 1 := by
    rw [show E_h = realMatFun hE.1 Real.sqrt from rfl, show E_nh = realMatFun hE.1 (fun x => (Real.sqrt x)⁻¹) from rfl, realMatFun_mul]
    have h1 : realMatFun hE.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = realMatFun hE.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hE.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hE_nh_h : E_nh * E_h = 1 := by
    rw [show E_h = realMatFun hE.1 Real.sqrt from rfl, show E_nh = realMatFun hE.1 (fun x => (Real.sqrt x)⁻¹) from rfl, realMatFun_mul]
    have h1 : realMatFun hE.1 (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) = realMatFun hE.1 (fun _ => 1) := by
      rw [realMatFun, realMatFun]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hE.eigenvalues_pos i)).ne']
      · simp [h]
    rw [h1, realMatFun_one]
  have hXωXT : X * ω * Xᵀ = E := by
    dsimp only [X]; rw [Matrix.transpose_mul, hE_h_T, hω_nh_T, ← hω_sq]
    calc (E_h * ω_nh) * (ω_h * ω_h) * (ω_nh * E_h)
        = E_h * ((ω_nh * ω_h) * (ω_h * ω_nh)) * E_h := by simp only [Matrix.mul_assoc]
      _ = E_h * E_h := by rw [hω_nh_h, hω_h_nh, Matrix.mul_one, Matrix.mul_one]
      _ = E := hE_sq_h
  have hYωYT : Y * ω * Yᵀ = E_nh * (ω * ω) * E_nh := by
    dsimp only [Y]; rw [Matrix.transpose_mul, hE_nh_T, hω_h_T]
    calc (E_nh * ω_h) * ω * (ω_h * E_nh)
        = E_nh * ((ω_h * (ω_h * ω_h)) * ω_h) * E_nh := by rw [hω_sq]; simp only [Matrix.mul_assoc]
      _ = E_nh * ((ω_h * ω_h) * (ω_h * ω_h)) * E_nh := by simp only [Matrix.mul_assoc]
      _ = E_nh * (ω * ω) * E_nh := by rw [hω_sq]
  have hE_nh_C : E_nh * C * E_nh = E - E_nh * (ω * ω) * E_nh := by
    have hC_eq : C = E * E - ω * ω := by
      have := oscillatorFreqMat_sq hω hC; exact eq_sub_of_add_eq' this.symm
    rw [hC_eq, Matrix.mul_sub, Matrix.sub_mul]
    refine congrArg (· - E_nh * (ω * ω) * E_nh) ?_
    rw [← hE_sq_h]
    calc E_nh * (E_h * E_h * (E_h * E_h)) * E_nh
        = (E_nh * E_h) * (E_h * E_h) * (E_h * E_nh) := by simp only [Matrix.mul_assoc]
      _ = E_h * E_h := by rw [hE_nh_h, hE_h_nh, Matrix.one_mul, Matrix.mul_one]
  -- Algebraic matrix identities for the diagonalization!
  have hdiag_mat : U_mat * ω * U_matᵀ + V_mat * ω * V_matᵀ + (1 / 2 : ℝ) • (E_nh * C * E_nh) = E := by
    dsimp only [U_mat, V_mat]
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hXωXT, hYωYT, hE_nh_C]
    ext i j; simp; ring
  have hpair_mat : V_mat * ω * U_matᵀ + U_mat * ω * V_matᵀ + (1 / 2 : ℝ) • (E_nh * C * E_nh) = 0 := by
    dsimp only [U_mat, V_mat]
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hXωXT, hYωYT, hE_nh_C]
    ext i j; simp; ring
  have hE_vac_mat : ((V_mat * ω_h)ᵀ * (V_mat * ω_h)).trace + (1 / 4 : ℝ) * (E_nh * C * E_nh).trace = ℰ := by
    have htr1 : ((V_mat * ω_h)ᵀ * (V_mat * ω_h)).trace = (V_mat * ω * V_matᵀ).trace := by
      rw [Matrix.transpose_mul, hω_h_T, Matrix.trace_mul_comm]
      calc (V_mat * ω_h * (ω_h * V_matᵀ)).trace = (V_mat * (ω_h * ω_h) * V_matᵀ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (V_mat * ω * V_matᵀ).trace := by rw [hω_sq]
    have hXωYT : (X * ω * Yᵀ).trace = ω.trace := by
      dsimp only [X, Y]; rw [Matrix.transpose_mul, hE_nh_T, hω_h_T]
      conv_lhs => rw [← hω_sq]
      calc (E_h * ω_nh * (ω_h * ω_h) * (ω_h * E_nh)).trace
          = (E_h * (ω_nh * ω_h) * (ω_h * ω_h) * E_nh).trace := by simp only [Matrix.mul_assoc]
        _ = (E_h * (ω_h * ω_h) * E_nh).trace := by rw [hω_nh_h, Matrix.mul_one]
        _ = (E_nh * E_h * (ω_h * ω_h)).trace := Matrix.trace_mul_cycle E_h (ω_h * ω_h) E_nh
        _ = ω.trace := by rw [hE_nh_h, Matrix.one_mul, hω_sq]
    have hYωXT : (Y * ω * Xᵀ).trace = ω.trace := by
      rw [← Matrix.trace_transpose]
      have htr_eq : (Y * ω * Xᵀ)ᵀ = X * ω * Yᵀ := by
        rw [Matrix.transpose_mul (Y * ω) Xᵀ, Matrix.transpose_transpose X, Matrix.transpose_mul Y ω,
          realMat_transpose_eq hω.1, ← Matrix.mul_assoc]
      rw [htr_eq]
      exact hXωYT
    rw [htr1]
    have htr_V : (V_mat * ω * V_matᵀ).trace =
        (1 / 4 : ℝ) * ((E_nh * (ω * ω) * E_nh).trace - 2 * ω.trace + E.trace) := by
      dsimp only [V_mat]
      simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
        hXωXT, hYωYT, hXωYT, hYωXT, smul_eq_mul]
      ring
    rw [htr_V, hE_nh_C, Matrix.trace_sub]
    dsimp only [ℰ]; rw [Matrix.trace_sub]; ring
  -- Now verify `q_𝒰.toSesq (expVec g₁) (expVec g₂) = ⟪expVec g₁, S (expVec g₂)⟫`!
  have hexp_sesq : ∀ g₁ g₂ : EuclideanSpace ℂ (Fin m),
      q_𝒰.toSesq
          ⟨expVec g₁, hq_𝒰_dom ▸ expVec_mem_numFormDomain g₁⟩
          ⟨expVec g₂, hq_𝒰_dom ▸ expVec_mem_numFormDomain g₂⟩ =
        ⟪expVec g₁, S.toPMap ⟨expVec g₂, expVec_mem_dGamma TE ⟨g₂, trivial⟩⟩⟫_ℂ := by
    intro g₁ g₂
    set f : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
      ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
    set w : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
      ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (E_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
    have hf_real : ∀ r : Fin m, (coordConj m).IsReal (f r) := fun r => by
      change (coordConj m).toEquiv (f r) = f r
      dsimp only [f]
      rw [map_smulₛₗ, ← Complex.ofReal_inv, Complex.conj_ofReal, realMatCLM_commutes,
        coordConj_single_isReal]
    have hUV_f : ∀ r : Fin m, (B.U₁ + B.V₁) (f r) = w r := fun r => by
      have hUV_mat : U_mat + V_mat = Y := by dsimp only [U_mat, V_mat]; ext i j; simp; ring
      change (realMatCLM U_mat + realMatCLM V_mat) (f r) = w r
      rw [← realMatCLM_add, hUV_mat]
      dsimp only [f, w]
      rw [map_smul, ← mul_apply_eq_comp, ← realMatCLM_mul]
      refine congrArg (fun M => ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM M (EuclideanSpace.single r (1 : ℂ))) ?_
      dsimp only [Y]
      calc (E_nh * ω_h) * (ω_nh * C_h) = E_nh * ((ω_h * ω_nh) * C_h) := by simp only [Matrix.mul_assoc]
        _ = E_nh * C_h := by rw [hω_h_nh, Matrix.one_mul]
    have hw_real : ∀ r : Fin m, (coordConj m).IsReal (w r) := fun r => by
      change (coordConj m).toEquiv (w r) = w r
      dsimp only [w]
      rw [map_smulₛₗ, ← Complex.ofReal_inv, Complex.conj_ofReal, realMatCLM_commutes,
        coordConj_single_isReal]
    have hq_split : q_𝒰.toSesq
          ⟨expVec g₁, hq_𝒰_dom ▸ expVec_mem_numFormDomain g₁⟩
          ⟨expVec g₂, hq_𝒰_dom ▸ expVec_mem_numFormDomain g₂⟩ =
        ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).toSesq
            ⟨𝒰.symm (expVec g₁), hqω_dom ▸ bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₁)⟩
            ⟨𝒰.symm (expVec g₂), hqω_dom ▸ bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₂)⟩ +
        (1 / 2 : ℂ) * ∑ r : Fin m,
          ⟪fieldOp (w r) ⟨expVec g₁, numFormDomain_le_createDomain (w r) (expVec_mem_numFormDomain g₁)⟩,
            fieldOp (w r) ⟨expVec g₂, numFormDomain_le_createDomain (w r) (expVec_mem_numFormDomain g₂)⟩⟫_ℂ := by
      have h1 := oscillatorForm_toSesq hω hC
        ⟨𝒰.symm (expVec g₁), bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₁)⟩
        ⟨𝒰.symm (expVec g₂), bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₂)⟩
      change (oscillatorForm hω hC).toSesq _ _ = _
      rw [h1]
      refine congrArg₂ (· + (1 / 2 : ℂ) * ·) rfl (Finset.sum_congr rfl fun r _ => ?_)
      rw [← 𝒰.inner_map_map]
      change ⟪bogoliubovUnitary B (fieldOp (f r) ⟨(bogoliubovUnitary B).symm (expVec g₁), _⟩),
        bogoliubovUnitary B (fieldOp (f r) ⟨(bogoliubovUnitary B).symm (expVec g₂), _⟩)⟫_ℂ = _
      rw [bogoliubovUnitary_fieldOp_isReal B (hf_real r) ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
        bogoliubovUnitary_fieldOp_isReal B (hf_real r) ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩]
      have harg1 : fieldOp ((B.U₁ + B.V₁) (f r)) ⟨expVec g₁, mem_creDom _ (expVec_mem_numFormDomain g₁)⟩ =
          fieldOp (w r) ⟨expVec g₁, mem_creDom (w r) (expVec_mem_numFormDomain g₁)⟩ := by
        rw [fieldOp_num_apply ((B.U₁ + B.V₁) (f r)) ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
          fieldOp_num_apply (w r) ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
          create_arg_eq (hUV_f r) ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩,
          annihilate_arg_eq (hUV_f r) ⟨expVec g₁, expVec_mem_numFormDomain g₁⟩]
      have harg2 : fieldOp ((B.U₁ + B.V₁) (f r)) ⟨expVec g₂, mem_creDom _ (expVec_mem_numFormDomain g₂)⟩ =
          fieldOp (w r) ⟨expVec g₂, mem_creDom (w r) (expVec_mem_numFormDomain g₂)⟩ := by
        rw [fieldOp_num_apply ((B.U₁ + B.V₁) (f r)) ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩,
          fieldOp_num_apply (w r) ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩,
          create_arg_eq (hUV_f r) ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩,
          annihilate_arg_eq (hUV_f r) ⟨expVec g₂, expVec_mem_numFormDomain g₂⟩]
      exact congrArg₂ (inner ℂ) harg1 harg2
    rw [hq_split]
    have hdG := bogoliubovUnitary_dGamma_ofCLM_expVec B (realMatCLM ω)
      (realMatCLM_isSelfAdjoint hω.1) (realMatCLM_inner_nonneg hω.posSemidef)
      (realMatCLM_commutes ω) g₁ g₂
    have hK_VS_norm : ‖HilbertTensor.lTensor (EuclideanSpace ℂ (Fin m)) (CFC.sqrt (realMatCLM ω)) B.K_V‖ ^ 2 =
        ((V_mat * ω_h)ᵀ * (V_mat * ω_h)).trace := by
      have hsqrt : CFC.sqrt (realMatCLM ω) = realMatCLM ω_h :=
        realMatCLM_cfc_sqrt hω.posSemidef (realMatFun_posSemidef hω.1 fun i => Real.sqrt_nonneg _) hω_sq
      have hK_eq : HilbertTensor.lTensor (EuclideanSpace ℂ (Fin m)) (CFC.sqrt (realMatCLM ω)) B.K_V =
          realMatHSKernel (V_mat * ω_h) := by
        apply hsOp_injective (coordConj m)
        rw [hsOp_lTensor_commutes (coordConj m) (by rw [hsqrt]; exact realMatCLM_isSelfAdjoint (realMatFun_isHermitian hω.1 Real.sqrt))
          (by rw [hsqrt]; exact realMatCLM_commutes ω_h) B.K_V, hsOp_realMatHSKernel, ← B.V₁_eq, hsqrt,
          realMatCLM_mul]
        rfl
      rw [hK_eq, norm_realMatHSKernel_sq]
    have hsum_w : ∀ a b : EuclideanSpace ℂ (Fin m),
        ∑ r : Fin m, ⟪a, w r⟫_ℂ * ⟪w r, b⟫_ℂ =
          (1 / 2 : ℂ) * ⟪a, realMatCLM (E_nh * C * E_nh) b⟫_ℂ := fun a b => by
      have hterm : ∀ r : Fin m, ⟪a, w r⟫_ℂ * ⟪w r, b⟫_ℂ =
          (1 / 2 : ℂ) * (⟪realMatCLM (C_h * E_nh) a, EuclideanSpace.single r (1 : ℂ)⟫_ℂ *
            ⟪EuclideanSpace.single r (1 : ℂ), realMatCLM (C_h * E_nh) b⟫_ℂ) := fun r => by
        dsimp only [w]
        rw [inner_smul_right, inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal]
        have hadj : (realMatCLM (E_nh * C_h)).adjoint = realMatCLM (C_h * E_nh) := by
          rw [realMatCLM_adjoint, Matrix.transpose_mul, hC_h_T, hE_nh_T]
        rw [← ContinuousLinearMap.adjoint_inner_left (realMatCLM (E_nh * C_h)),
          ← ContinuousLinearMap.adjoint_inner_right (realMatCLM (E_nh * C_h)), hadj]
        have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          push_cast; ring
        linear_combination (⟪realMatCLM (C_h * E_nh) a, EuclideanSpace.single r (1 : ℂ)⟫_ℂ *
          ⟪EuclideanSpace.single r (1 : ℂ), realMatCLM (C_h * E_nh) b⟫_ℂ) * h2
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hparseval : ∀ u v : EuclideanSpace ℂ (Fin m),
          ∑ r : Fin m, ⟪u, EuclideanSpace.single r (1 : ℂ)⟫_ℂ *
            ⟪EuclideanSpace.single r (1 : ℂ), v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_left, map_one, one_mul]
        refine Finset.sum_congr rfl fun r _ => by
          rw [Complex.star_def]; ring
      rw [hparseval, ← ContinuousLinearMap.adjoint_inner_right (realMatCLM (C_h * E_nh)),
        realMatCLM_adjoint, Matrix.transpose_mul, hE_nh_T, hC_h_T,
        ← mul_apply_eq_comp, ← realMatCLM_mul]
      refine congrArg (fun M => ⟪a, realMatCLM M b⟫_ℂ) ?_
      calc (E_nh * C_h) * (C_h * E_nh) = E_nh * (C_h * C_h) * E_nh := by simp only [Matrix.mul_assoc]
        _ = E_nh * C * E_nh := by rw [hC_sq]
    have hsum_w_sq1 : ∑ r : Fin m, ⟪g₁, w r⟫_ℂ ^ 2 =
        (1 / 2 : ℂ) * ⟪g₁, realMatCLM (E_nh * C * E_nh) ((coordConj m).toEquiv g₁)⟫_ℂ := by
      rw [← hsum_w g₁ ((coordConj m).toEquiv g₁)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ⟪w r, (coordConj m).toEquiv g₁⟫_ℂ = ⟪g₁, w r⟫_ℂ := by
        calc ⟪w r, (coordConj m).toEquiv g₁⟫_ℂ
            = ⟪(coordConj m).toEquiv (w r), (coordConj m).toEquiv g₁⟫_ℂ := by rw [hw_real r]
          _ = ⟪g₁, w r⟫_ℂ := (coordConj m).inner_map_map _ _
      rw [h1, sq]
    have hsum_w_sq2 : ∑ r : Fin m, ⟪w r, g₂⟫_ℂ ^ 2 =
        (1 / 2 : ℂ) * ⟪realMatCLM (E_nh * C * E_nh) ((coordConj m).toEquiv g₂), g₂⟫_ℂ := by
      have hsym_mat : (realMatCLM (E_nh * C * E_nh)).adjoint = realMatCLM (E_nh * C * E_nh) := by
        rw [realMatCLM_adjoint, Matrix.transpose_mul, Matrix.transpose_mul, hE_nh_T,
          realMat_transpose_eq hC.1,
          Matrix.mul_assoc]
      rw [← ContinuousLinearMap.adjoint_inner_right, hsym_mat, ← hsum_w ((coordConj m).toEquiv g₂) g₂]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ⟪(coordConj m).toEquiv g₂, w r⟫_ℂ = ⟪w r, g₂⟫_ℂ := by
        calc ⟪(coordConj m).toEquiv g₂, w r⟫_ℂ
            = ⟪(coordConj m).toEquiv g₂, (coordConj m).toEquiv (w r)⟫_ℂ := by rw [hw_real r]
          _ = ⟪w r, g₂⟫_ℂ := (coordConj m).inner_map_map _ _
      rw [h1, sq]
    have hsum_w_norm : ∑ r : Fin m, ((‖w r‖ ^ 2 : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * (E_nh * C * E_nh).trace : ℝ) : ℂ) := by
      have h1 : ∑ r : Fin m, ‖w r‖ ^ 2 = (1 / 2 : ℝ) * (E_nh * C * E_nh).trace := by
        have hterm : ∀ r : Fin m, ‖w r‖ ^ 2 =
            (1 / 2 : ℝ) * ‖realMatCLM (E_nh * C_h) (EuclideanSpace.single r (1 : ℂ))‖ ^ 2 := fun r => by
          dsimp only [w]
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        have htr := norm_realMatHSKernel_sq (E_nh * C_h)
        have hsum_eq : ∑ r : Fin m, ‖realMatCLM (E_nh * C_h) (EuclideanSpace.single r (1 : ℂ))‖ ^ 2 =
            ‖realMatHSKernel (E_nh * C_h)‖ ^ 2 := by
          have hsq : ((∑ r : Fin m, ‖realMatCLM (E_nh * C_h) (EuclideanSpace.single r (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) =
              ((‖realMatHSKernel (E_nh * C_h)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
              ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), realMatHSKernel, sum_inner]
            simp_rw [inner_sum, inner_tmulHilbert]
            have hdelta : ∀ i j : Fin m,
                ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
                  if i = j then 1 else 0 := fun i j => by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              by_cases h : i = j
              · subst h; simp [dotProduct]
              · simp [dotProduct, h, Ne.symm h]
            simp only [hdelta]
            have hsum_i : ∀ i : Fin m,
                ∑ j : Fin m, ⟪realMatCLM (E_nh * C_h) (EuclideanSpace.single i (1 : ℂ)),
                  realMatCLM (E_nh * C_h) (EuclideanSpace.single j (1 : ℂ))⟫_ℂ *
                    (if i = j then (1 : ℂ) else 0) =
                ⟪realMatCLM (E_nh * C_h) (EuclideanSpace.single i (1 : ℂ)),
                  realMatCLM (E_nh * C_h) (EuclideanSpace.single i (1 : ℂ))⟫_ℂ := fun i => by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            simp_rw [hsum_i]
            push_cast
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          exact Complex.ofReal_injective hsq
        rw [hsum_eq, htr, Matrix.transpose_mul, hC_h_T, hE_nh_T, Matrix.trace_mul_comm]
        calc (E_nh * C_h * (C_h * E_nh)).trace = (E_nh * (C_h * C_h) * E_nh).trace := by
              simp only [Matrix.mul_assoc]
          _ = (E_nh * C * E_nh).trace := by rw [hC_sq]
      rw [← Complex.ofReal_sum, h1]
    have hsym_quad : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℂ (Fin m)),
        ⟪g, realMatCLM M ((coordConj m).toEquiv g)⟫_ℂ =
          ⟪g, realMatCLM Mᵀ ((coordConj m).toEquiv g)⟫_ℂ := fun M g => by
      calc ⟪g, realMatCLM M ((coordConj m).toEquiv g)⟫_ℂ
          = ⟪(realMatCLM M).adjoint g, (coordConj m).toEquiv g⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (realMatCLM M) ((coordConj m).toEquiv g) g).symm
        _ = ⟪realMatCLM Mᵀ g, (coordConj m).toEquiv g⟫_ℂ := by rw [realMatCLM_adjoint]
        _ = ⟪(coordConj m).toEquiv ((coordConj m).toEquiv (realMatCLM Mᵀ g)),
              (coordConj m).toEquiv g⟫_ℂ := by rw [(coordConj m).apply_apply]
        _ = ⟪g, (coordConj m).toEquiv (realMatCLM Mᵀ g)⟫_ℂ := (coordConj m).inner_map_map _ _
        _ = ⟪g, realMatCLM Mᵀ ((coordConj m).toEquiv g)⟫_ℂ := by rw [realMatCLM_commutes]
    have hcancel1 : ⟪g₁, (B.V₁ * realMatCLM ω * B.U₁.adjoint) ((coordConj m).toEquiv g₁)⟫_ℂ +
        (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ⟪g₁, realMatCLM (E_nh * C * E_nh) ((coordConj m).toEquiv g₁)⟫_ℂ) = 0 := by
      have h1 : B.V₁ * realMatCLM ω * B.U₁.adjoint = realMatCLM (V_mat * ω * U_matᵀ) := by
        change realMatCLM V_mat * realMatCLM ω * (realMatCLM U_mat).adjoint = _
        rw [realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul]
      have h2 : (V_mat * ω * U_matᵀ)ᵀ = U_mat * ω * V_matᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          realMat_transpose_eq hω.1,
          Matrix.mul_assoc]
      have hsym1 : ⟪g₁, realMatCLM (V_mat * ω * U_matᵀ) ((coordConj m).toEquiv g₁)⟫_ℂ =
          (1 / 2 : ℂ) * ⟪g₁, realMatCLM (V_mat * ω * U_matᵀ + U_mat * ω * V_matᵀ) ((coordConj m).toEquiv g₁)⟫_ℂ := by
        rw [realMatCLM_add, add_apply, inner_add_right, ← h2, ← hsym_quad (V_mat * ω * U_matᵀ) g₁]
        ring
      rw [h1, hsym1]
      have hzero : ⟪g₁, realMatCLM (V_mat * ω * U_matᵀ + U_mat * ω * V_matᵀ + (1 / 2 : ℝ) • (E_nh * C * E_nh))
          ((coordConj m).toEquiv g₁)⟫_ℂ = 0 := by
        rw [hpair_mat]
        have h0 : realMatCLM (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := by ext x i; simp [realMatCLM_apply]
        rw [h0, zero_apply, inner_zero_right]
      rw [realMatCLM_add, realMatCLM_smul, add_apply, smul_apply, inner_add_right, inner_smul_right] at hzero
      have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [hhalf] at hzero
      linear_combination (1 / 2 : ℂ) * hzero
    have hcancel2 : ⟪(B.V₁ * realMatCLM ω * B.U₁.adjoint) ((coordConj m).toEquiv g₂), g₂⟫_ℂ +
        (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ⟪realMatCLM (E_nh * C * E_nh) ((coordConj m).toEquiv g₂), g₂⟫_ℂ) = 0 := by
      have h1 : B.V₁ * realMatCLM ω * B.U₁.adjoint = realMatCLM (V_mat * ω * U_matᵀ) := by
        change realMatCLM V_mat * realMatCLM ω * (realMatCLM U_mat).adjoint = _
        rw [realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul]
      have h2 : (V_mat * ω * U_matᵀ)ᵀ = U_mat * ω * V_matᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          realMat_transpose_eq hω.1,
          Matrix.mul_assoc]
      have hsym2 : ⟪realMatCLM (V_mat * ω * U_matᵀ) ((coordConj m).toEquiv g₂), g₂⟫_ℂ =
          (1 / 2 : ℂ) * ⟪realMatCLM (V_mat * ω * U_matᵀ + U_mat * ω * V_matᵀ) ((coordConj m).toEquiv g₂), g₂⟫_ℂ := by
        have hc := congrArg (starRingEnd ℂ) (hsym_quad (V_mat * ω * U_matᵀ) g₂)
        rw [inner_conj_symm, inner_conj_symm, h2] at hc
        rw [realMatCLM_add, add_apply, inner_add_left, ← hc]
        ring
      rw [h1, hsym2]
      have hzero : ⟪realMatCLM (V_mat * ω * U_matᵀ + U_mat * ω * V_matᵀ + (1 / 2 : ℝ) • (E_nh * C * E_nh))
          ((coordConj m).toEquiv g₂), g₂⟫_ℂ = 0 := by
        rw [hpair_mat]
        have h0 : realMatCLM (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := by ext x i; simp [realMatCLM_apply]
        rw [h0, zero_apply, inner_zero_left]
      rw [realMatCLM_add, realMatCLM_smul, add_apply, smul_apply, inner_add_left, inner_smul_left] at hzero
      have hhalf : starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [Complex.conj_ofReal]; push_cast; rfl
      rw [hhalf] at hzero
      linear_combination (1 / 2 : ℂ) * hzero
    have hdiag_ip : ⟪g₁, (B.U₁ * realMatCLM ω * B.U₁.adjoint + B.V₁ * realMatCLM ω * B.V₁.adjoint) g₂⟫_ℂ +
        (1 / 2 : ℂ) * ⟪g₁, realMatCLM (E_nh * C * E_nh) g₂⟫_ℂ =
        ⟪g₁, realMatCLM E g₂⟫_ℂ := by
      have h1 : B.U₁ * realMatCLM ω * B.U₁.adjoint + B.V₁ * realMatCLM ω * B.V₁.adjoint =
          realMatCLM (U_mat * ω * U_matᵀ + V_mat * ω * V_matᵀ) := by
        change realMatCLM U_mat * realMatCLM ω * (realMatCLM U_mat).adjoint +
            realMatCLM V_mat * realMatCLM ω * (realMatCLM V_mat).adjoint = _
        rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul,
          ← realMatCLM_mul, ← realMatCLM_mul, ← realMatCLM_add]
      rw [h1]
      conv_rhs => rw [← hdiag_mat, realMatCLM_add, realMatCLM_smul, add_apply, smul_apply,
        inner_add_right, inner_smul_right]
      push_cast; ring
    have hS_rhs : ⟪expVec g₁, S.toPMap ⟨expVec g₂, expVec_mem_dGamma TE ⟨g₂, trivial⟩⟩⟫_ℂ =
        (⟪g₁, realMatCLM E g₂⟫_ℂ + (ℰ : ℂ)) * ⟪expVec g₁, expVec g₂⟫_ℂ := by
      have hSap : S.toPMap ⟨expVec g₂, expVec_mem_dGamma TE ⟨g₂, trivial⟩⟩ =
          (dGamma TE).toPMap ⟨expVec g₂, expVec_mem_dGamma TE ⟨g₂, trivial⟩⟩ + (ℰ : ℂ) • expVec g₂ :=
        addRealSelfAdjoint_apply (dGamma TE) ℰ ⟨expVec g₂, expVec_mem_dGamma TE ⟨g₂, trivial⟩⟩
      rw [hSap, inner_add_right, inner_smul_right, dGamma_expVec TE ⟨g₂, trivial⟩]
      have hcr : ⟪expVec g₁, create (TE.toPMap ⟨g₂, trivial⟩) ⟨expVec g₂, expVec_mem_createDomain _ g₂⟩⟫_ℂ =
          ⟪annihilate (realMatCLM E g₂) ⟨expVec g₁, expVec_mem_createDomain _ g₁⟩, expVec g₂⟫_ℂ := by
        have h := inner_create_eq_inner_annihilate (realMatCLM E g₂)
          ⟨expVec g₂, expVec_mem_createDomain _ g₂⟩ ⟨expVec g₁, expVec_mem_createDomain _ g₁⟩
        simpa [TE, SelfAdjointOperator.ofCLM, inner_conj_symm] using congrArg (starRingEnd ℂ) h
      rw [hcr, annihilate_expVec, inner_smul_left, inner_conj_symm]
      ring
    -- Assemble all pieces!
    have hdG' : ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).toSesq
          ⟨𝒰.symm (expVec g₁), hqω_dom ▸ bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₁)⟩
          ⟨𝒰.symm (expVec g₂), hqω_dom ▸ bogoliubovUnitary_symm_mem_numFormDomain B (expVec_mem_numFormDomain g₂)⟩ =
        (⟪g₁, (B.U₁ * realMatCLM ω * B.U₁.adjoint + B.V₁ * realMatCLM ω * B.V₁.adjoint) g₂⟫_ℂ +
          ⟪g₁, (B.V₁ * realMatCLM ω * B.U₁.adjoint) ((coordConj m).toEquiv g₁)⟫_ℂ +
          ⟪(B.V₁ * realMatCLM ω * B.U₁.adjoint) ((coordConj m).toEquiv g₂), g₂⟫_ℂ +
          ((‖HilbertTensor.lTensor (EuclideanSpace ℂ (Fin m)) (CFC.sqrt (realMatCLM ω)) B.K_V‖ ^ 2 : ℝ) : ℂ)) *
          ⟪expVec g₁, expVec g₂⟫_ℂ := hdG
    rw [hdG', hK_VS_norm, hS_rhs]
    simp_rw [inner_fieldOp_expVec]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hmul2 : ∑ r : Fin m, (2 : ℂ) * ⟪g₁, w r⟫_ℂ * ⟪w r, g₂⟫_ℂ =
        (2 : ℂ) * ∑ r : Fin m, ⟪g₁, w r⟫_ℂ * ⟪w r, g₂⟫_ℂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul2, hsum_w g₁ g₂, hsum_w_sq1, hsum_w_sq2, hsum_w_norm]
    have hEvacC : ((((V_mat * ω_h)ᵀ * (V_mat * ω_h)).trace : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (((1 / 2 : ℝ) * (E_nh * C * E_nh).trace : ℝ) : ℂ) = (ℰ : ℂ) := by
      rw [← hE_vac_mat]; push_cast; ring
    linear_combination (hdiag_ip + hcancel1 + hcancel2 + hEvacC) * ⟪expVec g₁, expVec g₂⟫_ℂ
  exact hexp_sesq g₁ g₂

private lemma oscillatorForm_conj_isCoerciveShift_one {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    (conjUnitaryForm (oscillatorUnitary hω hC) (oscillatorForm hω hC)).IsCoerciveShift 1 := by
  set B := oscillatorBogoliubovData hω hC
  set 𝒰 := oscillatorUnitary hω hC
  set Tω := SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
  have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
    ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
  have hqω_dom : ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).domain =
      numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    dGamma_realMat_form_domain_eq_numFormDomain hω
  set q_𝒰 := conjUnitaryForm 𝒰 (oscillatorForm hω hC)
  have hq_𝒰_dom : q_𝒰.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    oscillatorForm_conj_domain hω hC
  intro z
  have hnn : 0 ≤ q_𝒰.eval z := by
    rw [conjUnitaryForm_eval]
    have h1 := congrArg Complex.re (oscillatorForm_toSesq hω hC
      ⟨𝒰.symm z.1, bogoliubovUnitary_symm_mem_numFormDomain B (hq_𝒰_dom ▸ z.2)⟩
      ⟨𝒰.symm z.1, bogoliubovUnitary_symm_mem_numFormDomain B (hq_𝒰_dom ▸ z.2)⟩)
    change 0 ≤ ((oscillatorForm hω hC).toSesq ⟨𝒰.symm z.1, _⟩ ⟨𝒰.symm z.1, _⟩).re
    rw [h1, Complex.add_re]
    have h1a := (dGamma Tω).form_eval_nonneg (dGamma_isSemiboundedBelow_zero Tω hTω0)
      ⟨𝒰.symm z.1, hqω_dom.symm ▸ bogoliubovUnitary_symm_mem_numFormDomain B (hq_𝒰_dom ▸ z.2)⟩
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, Complex.re_ofReal_mul, Complex.re_sum]
    refine add_nonneg ?_ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => by
      rw [inner_self_re_eq_norm_sq]; exact sq_nonneg _))
    simpa [SemiboundedForm.eval] using h1a
  linarith

private lemma bogoliubovUnitary_symm_totalAnnihilate_sq_le
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} (B : BogoliubovData J) (ψ : numFormDomain ℌ) :
    ‖totalAnnihilate ⟨(bogoliubovUnitary B).symm ψ.1,
        mem_totDom (bogoliubovUnitary_symm_mem_numFormDomain B ψ.2)⟩‖ ^ 2 ≤
      2 * (‖B.U₁‖ + ‖B.V₁‖) ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 +
        2 * ‖B.K_V‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  set 𝒰 := bogoliubovUnitary B
  set φ : numFormDomain ℌ := ⟨𝒰.symm ψ.1, bogoliubovUnitary_symm_mem_numFormDomain B ψ.2⟩
  rcases bogoliubovUnitary_symm_mem_numFormDomain_and_totalAnnihilate B ψ with ⟨_, heq⟩
  have h1 : ‖HilbertTensor.mapCLM B.U₁.adjoint
      (𝒰.symm.toLinearIsometry.toContinuousLinearMap) (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ≤
      ‖B.U₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ := by
    have hn : ‖HilbertTensor.mapCLM B.U₁.adjoint (𝒰.symm.toLinearIsometry.toContinuousLinearMap)‖ ≤ ‖B.U₁‖ := by
      calc _ ≤ ‖B.U₁.adjoint‖ * ‖𝒰.symm.toLinearIsometry.toContinuousLinearMap‖ := HilbertTensor.norm_mapCLM_le _ _
        _ ≤ ‖B.U₁‖ * 1 := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_left 𝒰.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
        _ = ‖B.U₁‖ := mul_one _
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have h2 : ‖HilbertTensor.lTensor ℌ
      (𝒰.symm.toLinearIsometry.toContinuousLinearMap) (pairLeftCreate J B.K_V ψ)‖ ≤
      ‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖ := by
    have hpl_sq : ‖pairLeftCreate J B.K_V ψ‖ ^ 2 =
        ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint
            (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ^ 2 + ‖B.K_V‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
      have h := norm_pairLeftCreateCLM_sq J ψ B.K_V
      rw [← B.V₁_eq] at h; exact h
    have hr : ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint
        (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ≤ ‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ := by
      have hn : ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint‖ ≤ ‖B.V₁‖ := by
        dsimp only [HilbertTensor.rTensor]
        calc _ ≤ ‖B.V₁.adjoint‖ * ‖ContinuousLinearMap.id ℂ _‖ := HilbertTensor.norm_mapCLM_le _ _
          _ ≤ ‖B.V₁‖ * 1 := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
          _ = ‖B.V₁‖ := mul_one _
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    have hl : ‖HilbertTensor.lTensor ℌ (𝒰.symm.toLinearIsometry.toContinuousLinearMap)‖ ≤ 1 := by
      dsimp only [HilbertTensor.lTensor]
      calc _ ≤ ‖ContinuousLinearMap.id ℂ _‖ * ‖𝒰.symm.toLinearIsometry.toContinuousLinearMap‖ :=
            HilbertTensor.norm_mapCLM_le _ _
        _ ≤ 1 * 1 := mul_le_mul ContinuousLinearMap.norm_id_le
            𝒰.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hpl : ‖pairLeftCreate J B.K_V ψ‖ ≤
        ‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖ := by
      have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
      have hcross : 0 ≤ ‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ * (‖B.K_V‖ * ‖ψ.1‖) :=
        mul_nonneg (mul_nonneg (norm_nonneg B.V₁) (norm_nonneg _)) (mul_nonneg (norm_nonneg B.K_V) (norm_nonneg ψ.1))
      have hsq : ‖pairLeftCreate J B.K_V ψ‖ ^ 2 ≤
          (‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖) ^ 2 := by
        rw [hpl_sq]
        have hr2' : ‖HilbertTensor.rTensor (FockSpace ℌ) B.V₁.adjoint
            (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ ^ 2 ≤
            ‖B.V₁‖ ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 := by
          simpa [mul_pow] using hr2
        have hexp : (‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖) ^ 2 =
            ‖B.V₁‖ ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 +
            2 * (‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ * (‖B.K_V‖ * ‖ψ.1‖)) +
            ‖B.K_V‖ ^ 2 * ‖ψ.1‖ ^ 2 := by ring
        linarith only [hr2', hcross, hexp]
      have hsum_nn : 0 ≤ ‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖ :=
        add_nonneg (mul_nonneg (norm_nonneg B.V₁) (norm_nonneg _)) (mul_nonneg (norm_nonneg B.K_V) (norm_nonneg ψ.1))
      by_contra hlt
      push Not at hlt
      have hsq' := pow_lt_pow_left₀ hlt hsum_nn two_ne_zero
      linarith only [hsq, hsq']
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (by simpa using hpl))
  have htot_le : ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ≤
      (‖B.U₁‖ + ‖B.V₁‖) * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖ := by
    have heq' : totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩ = _ := heq
    rw [heq']
    calc _ ≤ ‖HilbertTensor.mapCLM B.U₁.adjoint _ (totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩)‖ +
            ‖HilbertTensor.lTensor _ _ (pairLeftCreate J B.K_V ψ)‖ := norm_add_le _ _
      _ ≤ ‖B.U₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ +
            (‖B.V₁‖ * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖) := add_le_add h1 h2
      _ = (‖B.U₁‖ + ‖B.V₁‖) * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖ := by ring
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htot_le 2
  have hdiff : 0 ≤ ((‖B.U₁‖ + ‖B.V₁‖) * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ - ‖B.K_V‖ * ‖ψ.1‖) ^ 2 := sq_nonneg _
  have hsq2 : ((‖B.U₁‖ + ‖B.V₁‖) * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ + ‖B.K_V‖ * ‖ψ.1‖) ^ 2 +
      ((‖B.U₁‖ + ‖B.V₁‖) * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ - ‖B.K_V‖ * ‖ψ.1‖) ^ 2 =
      2 * (‖B.U₁‖ + ‖B.V₁‖) ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + 2 * ‖B.K_V‖ ^ 2 * ‖ψ.1‖ ^ 2 := by ring
  linarith only [hsq1, hdiff, hsq2]

private lemma dGamma_ofCLM_form_eval_le
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (A : ℌ →L[ℂ] ℌ) (hA : IsSelfAdjoint A) (hA0 : ∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re)
    (φ : numFormDomain ℌ)
    (hφ : φ.1 ∈ ((dGamma (SelfAdjointOperator.ofCLM A hA)).form
      (dGamma_bddBelow_of_nonneg (SelfAdjointOperator.ofCLM A hA)
        ⟨(SelfAdjointOperator.ofCLM A hA).isSymmetric, fun x => by rw [zero_mul]; exact hA0 x.1⟩)).domain) :
    ((dGamma (SelfAdjointOperator.ofCLM A hA)).form
        (dGamma_bddBelow_of_nonneg (SelfAdjointOperator.ofCLM A hA)
          ⟨(SelfAdjointOperator.ofCLM A hA).isSymmetric, fun x => by rw [zero_mul]; exact hA0 x.1⟩)).eval ⟨φ.1, hφ⟩ ≤
      ‖CFC.sqrt A‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 := by
  have hev := (dGamma_ofCLM_form_eq_norm_rTensor A hA hA0).choose_spec φ
  rw [hev]
  have hn : ‖HilbertTensor.rTensor (FockSpace ℌ) (CFC.sqrt A)‖ ≤ ‖CFC.sqrt A‖ := by
    dsimp only [HilbertTensor.rTensor]
    calc _ ≤ ‖CFC.sqrt A‖ * ‖ContinuousLinearMap.id ℂ _‖ := HilbertTensor.norm_mapCLM_le _ _
      _ ≤ ‖CFC.sqrt A‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖CFC.sqrt A‖ := mul_one _
  have hle : ‖HilbertTensor.rTensor (FockSpace ℌ) (CFC.sqrt A) (totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩)‖ ≤
      ‖CFC.sqrt A‖ * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma oscillatorForm_conj_le_num {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : numFormDomain (EuclideanSpace ℂ (Fin m)),
      (conjUnitaryForm (oscillatorUnitary hω hC) (oscillatorForm hω hC)).eval
          ⟨ψ.1, (oscillatorForm_conj_domain hω hC).symm ▸ ψ.2⟩ ≤
        K * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2) := by
  set B := oscillatorBogoliubovData hω hC
  set 𝒰 := oscillatorUnitary hω hC
  set Tω := SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
  have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
    ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
  have hqω_dom : ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).domain =
      numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    dGamma_realMat_form_domain_eq_numFormDomain hω
  set q_𝒰 := conjUnitaryForm 𝒰 (oscillatorForm hω hC)
  have hq_𝒰_dom : q_𝒰.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    oscillatorForm_conj_domain hω hC
  let ω_nh := realMatFun hω.1 (fun x => (Real.sqrt x)⁻¹)
  let C_h := realMatFun hC.1 Real.sqrt
  set Sω := CFC.sqrt (realMatCLM ω)
  set f : Fin m → EuclideanSpace ℂ (Fin m) := fun r =>
    ((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM (ω_nh * C_h) (EuclideanSpace.single r (1 : ℂ))
  set C_U : ℝ := ‖B.U₁‖ + ‖B.V₁‖
  set C_K : ℝ := ‖B.K_V‖
  set C_f : ℝ := ∑ r : Fin m, ‖f r‖ ^ 2
  have hC_f0 : 0 ≤ C_f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set M : ℝ := 2 * (‖Sω‖ ^ 2 + 2 * C_f) * (C_U ^ 2 + C_K ^ 2) + C_f
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hC_f0)))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) hC_f0
  refine ⟨M, hM0, fun ψ => by
    set φ : numFormDomain (EuclideanSpace ℂ (Fin m)) := ⟨𝒰.symm ψ.1, bogoliubovUnitary_symm_mem_numFormDomain B ψ.2⟩
    have hφ_ann : ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 ≤
        2 * C_U ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + 2 * C_K ^ 2 * ‖ψ.1‖ ^ 2 :=
      bogoliubovUnitary_symm_totalAnnihilate_sq_le B ψ
    have hqω_le : ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).eval ⟨φ.1, hqω_dom.symm ▸ φ.2⟩ ≤
        ‖Sω‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 :=
      dGamma_ofCLM_form_eval_le (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
        (realMatCLM_inner_nonneg hω.posSemidef) φ (hqω_dom.symm ▸ φ.2)
    have hpot_le : (1 / 2 : ℝ) * ∑ r : Fin m,
          ‖fieldOp (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2 ≤
        2 * C_f * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 + C_f * ‖ψ.1‖ ^ 2 := by
      have hterm : ∀ r : Fin m, ‖fieldOp (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2 ≤
          4 * ‖f r‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 + 2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2 := fun r => by
        have h1 := norm_fieldOp_sq_le_annihilate (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩
        have h2 : ‖annihilate (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ≤
            ‖f r‖ * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ := by
          rw [← contractLeft_totAnn (f r) φ]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_contractLeft_le (f r)) (norm_nonneg _))
        have h2sq : ‖annihilate (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2 ≤
            ‖f r‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hφn : ‖φ.1‖ = ‖ψ.1‖ := 𝒰.symm.norm_map ψ.1
        rw [hφn] at h1
        calc ‖fieldOp (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2
            ≤ 4 * ‖annihilate (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2 +
                2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2 := h1
          _ ≤ 4 * (‖f r‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2) +
                2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2 := by linarith only [h2sq]
          _ = 4 * ‖f r‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 +
                2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2 := by ring
      calc (1 / 2 : ℝ) * ∑ r : Fin m, _
          ≤ (1 / 2 : ℝ) * ∑ r : Fin m,
              (4 * ‖f r‖ ^ 2 * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 + 2 * ‖f r‖ ^ 2 * ‖ψ.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm r) (by norm_num)
        _ = 2 * C_f * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 + C_f * ‖ψ.1‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
            dsimp only [C_f]
            have ha : ∑ r : Fin m, 4 * ‖f r‖ ^ 2 = 4 * ∑ r : Fin m, ‖f r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            have hb : ∑ r : Fin m, 2 * ‖f r‖ ^ 2 = 2 * ∑ r : Fin m, ‖f r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            rw [ha, hb]; ring
    have hev_split : q_𝒰.eval ⟨ψ.1, hq_𝒰_dom.symm ▸ ψ.2⟩ =
        ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).eval ⟨φ.1, hqω_dom.symm ▸ φ.2⟩ +
        (1 / 2 : ℝ) * ∑ r : Fin m, ‖fieldOp (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2 := by
      rw [conjUnitaryForm_eval]
      have h1 := congrArg Complex.re (oscillatorForm_toSesq hω hC φ φ)
      have hev_eq : (oscillatorForm hω hC).eval ⟨𝒰.symm ψ.1, _⟩ =
          ((oscillatorForm hω hC).toSesq ⟨φ.1, (oscillatorForm_domain hω hC).symm ▸ φ.2⟩
            ⟨φ.1, (oscillatorForm_domain hω hC).symm ▸ φ.2⟩).re := rfl
      rw [hev_eq, h1, Complex.add_re]
      congr 1
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h12, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => inner_self_re_eq_norm_sq _
    rw [hev_split]
    have hnn1 : 0 ≤ ‖Sω‖ ^ 2 + 2 * C_f := add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hC_f0)
    have hstep1 : ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).eval ⟨φ.1, hqω_dom.symm ▸ φ.2⟩ +
        (1 / 2 : ℝ) * ∑ r : Fin m, ‖fieldOp (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2 ≤
        (‖Sω‖ ^ 2 + 2 * C_f) * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 + C_f * ‖ψ.1‖ ^ 2 := by
      linarith only [hqω_le, hpot_le]
    have hstep2 : (‖Sω‖ ^ 2 + 2 * C_f) * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 ≤
        (‖Sω‖ ^ 2 + 2 * C_f) * (2 * C_U ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + 2 * C_K ^ 2 * ‖ψ.1‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hφ_ann hnn1
    have hstep3 : 2 * C_U ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + 2 * C_K ^ 2 * ‖ψ.1‖ ^ 2 ≤
        2 * (C_U ^ 2 + C_K ^ 2) * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2) := by
      have h1 : 0 ≤ 2 * C_U ^ 2 * ‖ψ.1‖ ^ 2 := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)
      have h2 : 0 ≤ 2 * C_K ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 :=
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)
      have hring : 2 * (C_U ^ 2 + C_K ^ 2) * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2) =
          (2 * C_U ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + 2 * C_K ^ 2 * ‖ψ.1‖ ^ 2) +
          2 * C_U ^ 2 * ‖ψ.1‖ ^ 2 + 2 * C_K ^ 2 * ‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 := by ring
      linarith only [h1, h2, hring]
    have hstep4 : C_f * ‖ψ.1‖ ^ 2 ≤ C_f * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC_f0
    calc ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).eval ⟨φ.1, hqω_dom.symm ▸ φ.2⟩ +
          (1 / 2 : ℝ) * ∑ r : Fin m, ‖fieldOp (f r) ⟨φ.1, numFormDomain_le_createDomain (f r) φ.2⟩‖ ^ 2
        ≤ (‖Sω‖ ^ 2 + 2 * C_f) * ‖totalAnnihilate ⟨φ.1, mem_totDom φ.2⟩‖ ^ 2 + C_f * ‖ψ.1‖ ^ 2 := hstep1
      _ ≤ (‖Sω‖ ^ 2 + 2 * C_f) * (2 * (C_U ^ 2 + C_K ^ 2) * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2)) +
          C_f * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2) :=
          add_le_add (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 hnn1)) hstep4
      _ = M * (‖totalAnnihilate ⟨ψ.1, mem_totDom ψ.2⟩‖ ^ 2 + ‖ψ.1‖ ^ 2) := by dsimp only [M]; ring⟩

private lemma oscillatorForm_conj_hasFormCore {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    (conjUnitaryForm (oscillatorUnitary hω hC) (oscillatorForm hω hC)).HasFormCore
      (Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m))))) := by
  set 𝒰 := oscillatorUnitary hω hC
  set q_𝒰 := conjUnitaryForm 𝒰 (oscillatorForm hω hC)
  have hq_𝒰_dom : q_𝒰.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    oscillatorForm_conj_domain hω hC
  have hs_q : ∀ x ∈ Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m))), x ∈ q_𝒰.domain := by
    rintro _ ⟨g, rfl⟩; rw [hq_𝒰_dom]; exact expVec_mem_numFormDomain g
  have hq_𝒰_le_num := oscillatorForm_conj_le_num hω hC
  have hγ : q_𝒰.IsCoerciveShift 1 := oscillatorForm_conj_isCoerciveShift_one hω hC
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  refine ⟨Submodule.span_le.mpr hs_q, ?_⟩
  rw [Metric.dense_iff]
  intro x ε hε
  rcases hq_𝒰_le_num with ⟨K, hK0, hKbd⟩
  set M : ℝ := Real.sqrt (K + 1)
  have hM : 0 < M := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨φ, hφ_span, hφ_d, hφ_ann⟩ := dense_expVec_graphTotalAnnihilate
    ⟨x.val.1, hq_𝒰_dom ▸ x.val.2⟩ (ε / (2 * M)) (div_pos hε (by positivity))
  have hφ_num : φ ∈ numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact expVec_mem_numFormDomain g) hφ_span
  refine ⟨⟨⟨φ, hq_𝒰_dom.symm ▸ hφ_num⟩⟩, ?_, hφ_span⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hsq : ‖x - ⟨⟨φ, hq_𝒰_dom.symm ▸ hφ_num⟩⟩‖ ^ 2 < ε ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    set d : numFormDomain (EuclideanSpace ℂ (Fin m)) := ⟨x.val.1 - φ, (numFormDomain _).sub_mem (hq_𝒰_dom ▸ x.val.2) hφ_num⟩
    have hbd := hKbd d
    have htot_d : totalAnnihilate ⟨d.1, mem_totDom d.2⟩ =
        totalAnnihilate ⟨x.val.1, mem_totDom (hq_𝒰_dom ▸ x.val.2)⟩ -
        totalAnnihilate ⟨φ, mem_totDom hφ_num⟩ := by
      have hmk : (⟨d.1, mem_totDom d.2⟩ : totalAnnihilate.domain) =
          ⟨x.val.1, mem_totDom (hq_𝒰_dom ▸ x.val.2)⟩ - ⟨φ, mem_totDom hφ_num⟩ := Subtype.ext rfl
      rw [hmk, LinearPMap.map_sub]
    rw [htot_d] at hbd
    have h1 : ‖totalAnnihilate ⟨x.val.1, mem_totDom (hq_𝒰_dom ▸ x.val.2)⟩ -
        totalAnnihilate ⟨φ, mem_totDom hφ_num⟩‖ ^ 2 < (ε / (2 * M)) ^ 2 :=
      pow_lt_pow_left₀ hφ_ann (norm_nonneg _) two_ne_zero
    have h2 : ‖x.val.1 - φ‖ ^ 2 < (ε / (2 * M)) ^ 2 :=
      pow_lt_pow_left₀ hφ_d (norm_nonneg _) two_ne_zero
    have hM2 : M ^ 2 = K + 1 := Real.sq_sqrt (by linarith)
    have hval_eq : q_𝒰.eval (x - ⟨⟨φ, hq_𝒰_dom.symm ▸ hφ_num⟩⟩).val = q_𝒰.eval ⟨d.1, hq_𝒰_dom.symm ▸ d.2⟩ := rfl
    rw [hval_eq]
    have hnn_tot : 0 ≤ ‖totalAnnihilate ⟨x.val.1, mem_totDom (hq_𝒰_dom ▸ x.val.2)⟩ -
        totalAnnihilate ⟨φ, mem_totDom hφ_num⟩‖ ^ 2 := sq_nonneg _
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    calc q_𝒰.eval ⟨d.1, hq_𝒰_dom.symm ▸ d.2⟩ + ‖x.val.1 - φ‖ ^ 2
        ≤ K * (‖totalAnnihilate ⟨x.val.1, mem_totDom (hq_𝒰_dom ▸ x.val.2)⟩ -
              totalAnnihilate ⟨φ, mem_totDom hφ_num⟩‖ ^ 2 + ‖x.val.1 - φ‖ ^ 2) + ‖x.val.1 - φ‖ ^ 2 := by linarith
      _ ≤ (K + 1) * (‖totalAnnihilate ⟨x.val.1, mem_totDom (hq_𝒰_dom ▸ x.val.2)⟩ -
              totalAnnihilate ⟨φ, mem_totDom hφ_num⟩‖ ^ 2 + ‖x.val.1 - φ‖ ^ 2) := by linarith
      _ < (K + 1) * ((ε / (2 * M)) ^ 2 + (ε / (2 * M)) ^ 2) :=
            mul_lt_mul_of_pos_left (add_lt_add h1 h2) (by linarith)
      _ = ε ^ 2 / 2 := by rw [← hM2]; field_simp [hM.ne']; ring
      _ < ε ^ 2 := by linarith
  by_contra hle
  push Not at hle
  have hle2 := pow_le_pow_left₀ hε.le hle 2
  linarith only [hsq, hle2]

/-- **Finite-Dimensional Oscillator Normal Form**:
`𝒰 (dΓ(ω) + ½ q · C q) 𝒰* = dΓ((ω² + C)^{1/2}) + ½ Tr((ω² + C)^{1/2} - ω)`. -/
theorem oscillatorOp_conjUnitary_eq {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    (oscillatorOp hω hC).conjUnitary (oscillatorUnitary hω hC) =
      addRealSelfAdjoint
        (dGamma (SelfAdjointOperator.ofCLM (realMatCLM (oscillatorFreqMat hω hC))
          (realMatCLM_isSelfAdjoint (oscillatorFreqMat_posDef hω hC).1)))
        ((1 / 2 : ℝ) * (oscillatorFreqMat hω hC - ω).trace) := by
  set E := oscillatorFreqMat hω hC
  have hE := oscillatorFreqMat_posDef hω hC
  set 𝒰 := oscillatorUnitary hω hC
  set ℰ : ℝ := (1 / 2 : ℝ) * (E - ω).trace
  set TE := SelfAdjointOperator.ofCLM (realMatCLM E) (realMatCLM_isSelfAdjoint hE.1)
  have hTE0 : TE.toPMap.IsSemiboundedBelow 0 :=
    ⟨TE.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hE.posSemidef x.1⟩
  set S := addRealSelfAdjoint (dGamma TE) ℰ
  have hqE_dom : ((dGamma TE).form (dGamma_bddBelow_of_nonneg TE hTE0)).domain =
      numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    dGamma_realMat_form_domain_eq_numFormDomain hE
  set q_𝒰 := conjUnitaryForm 𝒰 (oscillatorForm hω hC)
  have hq_𝒰_dom : q_𝒰.domain = numFormDomain (EuclideanSpace ℂ (Fin m)) :=
    oscillatorForm_conj_domain hω hC
  have hs_q : ∀ x ∈ Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m))), x ∈ q_𝒰.domain := by
    rintro _ ⟨g, rfl⟩; rw [hq_𝒰_dom]; exact expVec_mem_numFormDomain g
  have hs_S : ∀ x ∈ Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m))), x ∈ S.toPMap.domain := by
    rintro _ ⟨g, rfl⟩; exact expVec_mem_dGamma TE ⟨g, trivial⟩
  have hD_le : Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))) ≤ S.toPMap.domain :=
    Submodule.span_le.mpr hs_S
  have hspan_sesq : ∀ (φ₁ φ₂ : FockSpace (EuclideanSpace ℂ (Fin m)))
      (hφ₁ : φ₁ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))))
      (hφ₂ : φ₂ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m))))),
      q_𝒰.toSesq ⟨φ₁, Submodule.span_le.mpr hs_q hφ₁⟩ ⟨φ₂, Submodule.span_le.mpr hs_q hφ₂⟩ =
        ⟪φ₁, S.toPMap ⟨φ₂, hD_le hφ₂⟩⟫_ℂ := fun φ₁ φ₂ hφ₁ hφ₂ =>
    sesq_eq_inner_on_span q_𝒰 S.toPMap hs_q hs_S
      (by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact oscillatorForm_conj_sesq_expVec hω hC g₁ g₂)
      hφ₁ hφ₂
  have hD_core_qU : q_𝒰.HasFormCore (Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m))))) :=
    oscillatorForm_conj_hasFormCore hω hC
  have hS_core_qU : q_𝒰.HasFormCore S.toPMap.domain := by
    have hS_le : S.toPMap.domain ≤ q_𝒰.domain := by
      rw [hq_𝒰_dom, ← hqE_dom]
      exact ((dGamma TE).form_hasFormCore_domain (dGamma_bddBelow_of_nonneg TE hTE0)).le_domain
    refine ⟨hS_le, fun γ hγ => ?_⟩
    exact (hD_core_qU.2 γ hγ).mono fun z hz => hD_le hz
  have hS_eval : ∀ x : S.toPMap.domain,
      q_𝒰.eval ⟨x.1, hS_core_qU.le_domain x.2⟩ = (⟪x.1, S.toPMap x⟫_ℂ).re := by
    intro x
    -- `span {expVec g}` is an OPERATOR core of `dGamma TE`, hence of `S = addRealSelfAdjoint (dGamma TE) ℰ`!
    have hcore_E := dGamma_hasCore_expVec TE
    have hD_eq : Submodule.span ℂ {ψ : FockSpace (EuclideanSpace ℂ (Fin m)) |
          ∃ h : TE.toPMap.domain, ψ = expVec (h : EuclideanSpace ℂ (Fin m))} =
        Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))) := by
      congr 1; ext ψ; simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨h, hh⟩ => ⟨h.1, hh.symm⟩, fun ⟨g, hg⟩ => ⟨⟨g, trivial⟩, hg.symm⟩⟩
    rw [hD_eq] at hcore_E
    -- Approximate `x` in the graph norm of `dGamma TE` (hence of `S`!) by `u_n ∈ span {expVec g}`!
    let xE : (dGamma TE).toPMap.domain := ⟨x.1, x.2⟩
    have hx_cl : ((x.1, (dGamma TE).toPMap xE) : FockSpace _ × FockSpace _) ∈
        ((dGamma TE).toPMap.domRestrict (Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))))).graph.topologicalClosure := by
      have hmem : (xE.1, (dGamma TE).toPMap xE) ∈ (dGamma TE).toPMap.graph :=
        LinearPMap.mem_graph (dGamma TE).toPMap xE
      have hmem' : (xE.1, (dGamma TE).toPMap xE) ∈
          ((dGamma TE).toPMap.domRestrict (Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))))).closure.graph := by
        rw [hcore_E.2]; exact hmem
      have hclosable : ((dGamma TE).toPMap.domRestrict (Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))))).IsClosable :=
        (dGamma TE).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
      rwa [← hclosable.graph_closure_eq_closure_graph] at hmem'
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hx_cl
    obtain ⟨p, hp_mem, hp_lim⟩ := hx_cl
    have hp_span : ∀ n, (p n).1 ∈ Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))) := fun n => by
      have hpm := hp_mem n
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hpm
      rcases hpm with ⟨z, hz1, _⟩
      rw [← hz1]; exact z.2.1
    have hp_val : ∀ n, (p n).2 = (dGamma TE).toPMap ⟨(p n).1, hD_le (hp_span n)⟩ := fun n => by
      have hpm := hp_mem n
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hpm
      rcases hpm with ⟨z, hz1, hz2⟩
      rw [← hz2]; exact congrArg (dGamma TE).toPMap (Subtype.ext hz1)
    have htend_x : Tendsto (fun n => (p n).1) atTop (𝓝 x.1) :=
      (continuous_fst.continuousAt.tendsto).comp hp_lim
    have htend_Ex : Tendsto (fun n => (dGamma TE).toPMap ⟨(p n).1, hD_le (hp_span n)⟩) atTop
        (𝓝 ((dGamma TE).toPMap xE)) := by
      have := (continuous_snd.continuousAt.tendsto).comp hp_lim
      exact this.congr fun n => hp_val n
    have htend_Sx : Tendsto (fun n => S.toPMap ⟨(p n).1, hD_le (hp_span n)⟩) atTop (𝓝 (S.toPMap x)) := by
      have hSx_eq : (dGamma TE).toPMap xE + (ℰ : ℂ) • x.1 = S.toPMap x :=
        (addRealSelfAdjoint_apply (dGamma TE) ℰ xE).symm
      rw [← hSx_eq]
      have h1 := htend_Ex.add (htend_x.const_smul (ℰ : ℂ))
      refine h1.congr fun n => ?_
      exact (addRealSelfAdjoint_apply (dGamma TE) ℰ ⟨(p n).1, hD_le (hp_span n)⟩).symm
    have hγ : q_𝒰.IsCoerciveShift 1 := oscillatorForm_conj_isCoerciveShift_one hω hC
    have : CompleteSpace (SemiboundedForm.FormSpace q_𝒰 1 hγ) :=
      (conjUnitaryForm_isClosed 𝒰 (oscillatorForm_isClosed hω hC)).completeSpace hγ
    let u : ℕ → SemiboundedForm.FormSpace q_𝒰 1 hγ := fun n =>
      ⟨⟨(p n).1, Submodule.span_le.mpr hs_q (hp_span n)⟩⟩
    have hu_cauchy : CauchySeq u := by
      have hx_c := htend_x.cauchySeq
      have hSx_c := htend_Sx.cauchySeq
      rw [Metric.cauchySeq_iff] at hx_c hSx_c ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hx_c (min (ε / 2) (ε ^ 2 / 4)) (lt_min (by positivity) (by positivity))
      obtain ⟨N₂, hN₂⟩ := hSx_c 1 zero_lt_one
      refine ⟨max N₁ N₂, fun j hj k hk => ?_⟩
      have hd1 := hN₁ j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk)
      have hd2 := hN₂ j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk)
      rw [dist_eq_norm] at hd1 hd2 ⊢
      have hsub_span : (p j).1 - (p k).1 ∈ Submodule.span ℂ (Set.range (expVec (ℌ := EuclideanSpace ℂ (Fin m)))) :=
        Submodule.sub_mem _ (hp_span j) (hp_span k)
      have hsq : ‖u j - u k‖ ^ 2 < ε ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
        have hev : q_𝒰.eval (u j - u k).val =
            (⟪(p j).1 - (p k).1, S.toPMap ⟨(p j).1, hD_le (hp_span j)⟩ - S.toPMap ⟨(p k).1, hD_le (hp_span k)⟩⟫_ℂ).re := by
          have h1 := congrArg Complex.re (hspan_sesq ((p j).1 - (p k).1) ((p j).1 - (p k).1) hsub_span hsub_span)
          have hsub_s : (⟨(p j).1 - (p k).1, hD_le hsub_span⟩ : S.toPMap.domain) =
              ⟨(p j).1, hD_le (hp_span j)⟩ - ⟨(p k).1, hD_le (hp_span k)⟩ := Subtype.ext rfl
          rw [hsub_s, LinearPMap.map_sub] at h1
          exact h1
        rw [hev]
        have hcs : (⟪(p j).1 - (p k).1, S.toPMap ⟨(p j).1, hD_le (hp_span j)⟩ - S.toPMap ⟨(p k).1, hD_le (hp_span k)⟩⟫_ℂ).re ≤
            ‖(p j).1 - (p k).1‖ * ‖S.toPMap ⟨(p j).1, hD_le (hp_span j)⟩ - S.toPMap ⟨(p k).1, hD_le (hp_span k)⟩‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have hd1a : ‖(p j).1 - (p k).1‖ < ε / 2 := lt_of_lt_of_le hd1 (min_le_left _ _)
        have hd1b : ‖(p j).1 - (p k).1‖ < ε ^ 2 / 4 := lt_of_lt_of_le hd1 (min_le_right _ _)
        have h12 : ‖(p j).1 - (p k).1‖ * ‖S.toPMap ⟨(p j).1, hD_le (hp_span j)⟩ - S.toPMap ⟨(p k).1, hD_le (hp_span k)⟩‖ < ε ^ 2 / 4 := by
          calc _ ≤ ‖(p j).1 - (p k).1‖ * 1 := mul_le_mul_of_nonneg_left hd2.le (norm_nonneg _)
            _ = ‖(p j).1 - (p k).1‖ := mul_one _
            _ < ε ^ 2 / 4 := hd1b
        have hsq2 : ‖(p j).1 - (p k).1‖ ^ 2 < (ε / 2) ^ 2 := pow_lt_pow_left₀ hd1a (norm_nonneg _) two_ne_zero
        have hsq2' : ‖(p j).1 - (p k).1‖ ^ 2 < ε ^ 2 / 4 := by
          have hq : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
          linarith
        have hε2 : 0 < ε ^ 2 := by positivity
        change _ + ‖(p j).1 - (p k).1‖ ^ 2 < ε ^ 2
        linarith
      nlinarith [norm_nonneg (u j - u k)]
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hzH : Tendsto (fun n => (p n).1) atTop (𝓝 z.val.1) :=
      (SemiboundedForm.FormSpace.toHilbert q_𝒰 1 hγ).continuous.continuousAt.tendsto.comp hz
    have hz_eq : z.val.1 = x.1 := tendsto_nhds_unique hzH htend_x
    have htend_lhs : Tendsto (fun n => q_𝒰.eval (u n).val) atTop
        (𝓝 (q_𝒰.eval ⟨x.1, hS_core_qU.le_domain x.2⟩)) := by
      have h1 := (hz.norm.pow 2).sub (htend_x.norm.pow 2)
      have heqn : ∀ n, ‖u n‖ ^ 2 - ‖(p n).1‖ ^ 2 = q_𝒰.eval (u n).val := fun n => by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; ring
      have heqz : ‖z‖ ^ 2 - ‖x.1‖ ^ 2 = q_𝒰.eval ⟨x.1, hS_core_qU.le_domain x.2⟩ := by
        have hmk : z.val = ⟨x.1, hS_core_qU.le_domain x.2⟩ := Subtype.ext hz_eq
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul, hmk]; ring
      simpa [heqn, heqz] using h1
    have htend_rhs : Tendsto (fun n => q_𝒰.eval (u n).val) atTop (𝓝 ((⟪x.1, S.toPMap x⟫_ℂ).re)) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp (htend_x.inner htend_Sx)
      refine h1.congr fun n => ?_
      exact (congrArg Complex.re (hspan_sesq (p n).1 (p n).1 (hp_span n) (hp_span n))).symm
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hD_osc : Dense ((oscillatorForm hω hC).domain : Set (FockSpace (EuclideanSpace ℂ (Fin m)))) := by
    rw [oscillatorForm_domain]; exact dense_numFormDomain (ℌ := EuclideanSpace ℂ (Fin m))
  have hD_qU : Dense (q_𝒰.domain : Set (FockSpace (EuclideanSpace ℂ (Fin m)))) := by
    rw [hq_𝒰_dom]; exact dense_numFormDomain (ℌ := EuclideanSpace ℂ (Fin m))
  have hconj_eq := conjUnitaryForm_toSelfAdjointOperator 𝒰 (oscillatorForm_isClosed hω hC) hD_osc
  have hS_eq := SemiboundedForm.eq_toSelfAdjointOperator_of_hasFormCore
    (conjUnitaryForm_isClosed 𝒰 (oscillatorForm_isClosed hω hC)) hD_qU hS_core_qU hS_eval
  exact hconj_eq.symm.trans hS_eq.symm

/-- **Exact Ground-State Energy of Coupled Bosonic Oscillators**:
`inf σ(dΓ(ω) + ½ q · C q) = ½ Tr((ω² + C)^{1/2} - ω)`. -/
theorem infSpectrum_oscillatorOp_eq_half_trace {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    infSpectrum (oscillatorOp hω hC).toPMap =
      (1 / 2 : ℝ) * (oscillatorFreqMat hω hC - ω).trace := by
  have : Nontrivial (FockSpace (EuclideanSpace ℂ (Fin m))) := ⟨⟨vacuum _, 0, fun h => by
    have := congrArg norm h; rw [norm_vacuum, norm_zero] at this; norm_num at this⟩⟩
  set E := oscillatorFreqMat hω hC
  have hE := oscillatorFreqMat_posDef hω hC
  set TE := SelfAdjointOperator.ofCLM (realMatCLM E) (realMatCLM_isSelfAdjoint hE.1)
  have hTE0 : TE.toPMap.IsSemiboundedBelow 0 :=
    ⟨TE.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hE.posSemidef x.1⟩
  calc infSpectrum (oscillatorOp hω hC).toPMap
      = infSpectrum ((oscillatorOp hω hC).conjUnitary (oscillatorUnitary hω hC)).toPMap :=
        (infSpectrum_conjUnitary (oscillatorUnitary hω hC) (oscillatorOp hω hC).toPMap).symm
    _ = infSpectrum (addRealSelfAdjoint (dGamma TE) ((1 / 2 : ℝ) * (E - ω).trace)).toPMap := by
        rw [oscillatorOp_conjUnitary_eq hω hC]
    _ = infSpectrum (dGamma TE).toPMap + (1 / 2 : ℝ) * (E - ω).trace :=
        infSpectrum_addRealSelfAdjoint (dGamma TE) (dGamma_bddBelow_of_nonneg TE hTE0) _
    _ = (1 / 2 : ℝ) * (E - ω).trace := by
        rw [infSpectrum_dGamma_of_nonneg TE hTE0, zero_add]

/-- Eigenvalue-sum form of the finite-dimensional oscillator ground-state energy:
`inf σ(dΓ(ω) + ½ q · C q) = ½ ∑_i (√(λ_i(ω² + C)) - λ_i(ω))`. -/
theorem infSpectrum_oscillatorOp_eq_half_sum_eigenvalues {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) :
    infSpectrum (oscillatorOp hω hC).toPMap =
      (1 / 2 : ℝ) * ∑ i : Fin m,
        (Real.sqrt ((oscillatorSqMat_posDef hω hC).1.eigenvalues i) - hω.1.eigenvalues i) := by
  rw [infSpectrum_oscillatorOp_eq_half_trace hω hC, Matrix.trace_sub, oscillatorFreqMat,
    realMatFun_trace, hω.1.trace_eq_sum_eigenvalues, Finset.sum_sub_distrib]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Exact transformation of the oscillator position operators under `oscillatorUnitary hω hC`:
`𝒰 φ(ω^{-1/2} x) 𝒰* = φ(E^{-1/2} x)` for every real vector `x`. -/
theorem oscillatorUnitary_segalField_position {m : ℕ} {ω C : Matrix (Fin m) (Fin m) ℝ}
    (hω : ω.PosDef) (hC : C.PosSemidef) {x : EuclideanSpace ℂ (Fin m)}
    (hx : (coordConj m).IsReal x) (ψ : numFormDomain (EuclideanSpace ℂ (Fin m))) :
    let ω_nh := realMatFun hω.1 (fun t => (Real.sqrt t)⁻¹)
    let E_nh := realMatFun (oscillatorFreqMat_posDef hω hC).1 (fun t => (Real.sqrt t)⁻¹)
    oscillatorUnitary hω hC
      (segalField (realMatCLM ω_nh x) ⟨(oscillatorUnitary hω hC).symm ψ.1,
        numFormDomain_le_createDomain _
          (bogoliubovUnitary_symm_mem_numFormDomain (oscillatorBogoliubovData hω hC) ψ.2)⟩) =
      segalField (realMatCLM E_nh x) ⟨ψ.1, numFormDomain_le_createDomain _ ψ.2⟩ := by
  intro ω_nh E_nh
  have hf_real : (coordConj m).IsReal (realMatCLM ω_nh x) := by
    change (coordConj m).toEquiv (realMatCLM ω_nh x) = realMatCLM ω_nh x
    rw [realMatCLM_commutes, hx]
  change bogoliubovUnitary (oscillatorBogoliubovData hω hC)
    (segalField (realMatCLM ω_nh x) ⟨(bogoliubovUnitary (oscillatorBogoliubovData hω hC)).symm ψ.1,
      numFormDomain_le_createDomain _
        (bogoliubovUnitary_symm_mem_numFormDomain (oscillatorBogoliubovData hω hC) ψ.2)⟩) = _
  rw [bogoliubovUnitary_segalField_isReal (oscillatorBogoliubovData hω hC) hf_real ψ]
  have harg : ((oscillatorBogoliubovData hω hC).U₁ + (oscillatorBogoliubovData hω hC).V₁)
      (realMatCLM ω_nh x) = realMatCLM E_nh x := by
    let ω_h := realMatFun hω.1 Real.sqrt
    have hω_h_nh : ω_h * ω_nh = 1 := by
      rw [show ω_h = realMatFun hω.1 Real.sqrt from rfl,
        show ω_nh = realMatFun hω.1 (fun t => (Real.sqrt t)⁻¹) from rfl, realMatFun_mul]
      have h1 : realMatFun hω.1 (fun t => Real.sqrt t * (Real.sqrt t)⁻¹) = realMatFun hω.1 (fun _ => 1) := by
        rw [realMatFun, realMatFun]; congr 2; ext i j
        by_cases h : i = j
        · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne']
        · simp [h]
      rw [h1, realMatFun_one]
    change (realMatCLM ((1 / 2 : ℝ) • (realMatFun (oscillatorFreqMat_posDef hω hC).1 Real.sqrt * ω_nh + E_nh * ω_h)) +
      realMatCLM ((1 / 2 : ℝ) • (E_nh * ω_h - realMatFun (oscillatorFreqMat_posDef hω hC).1 Real.sqrt * ω_nh)))
        (realMatCLM ω_nh x) = realMatCLM E_nh x
    rw [← realMatCLM_add, ← mul_apply_eq_comp, ← realMatCLM_mul]
    congr 1
    have hsum : ((1 / 2 : ℝ) • (realMatFun (oscillatorFreqMat_posDef hω hC).1 Real.sqrt * ω_nh + E_nh * ω_h) +
        (1 / 2 : ℝ) • (E_nh * ω_h - realMatFun (oscillatorFreqMat_posDef hω hC).1 Real.sqrt * ω_nh)) * ω_nh =
        E_nh := by
      have h1 : (1 / 2 : ℝ) • (realMatFun (oscillatorFreqMat_posDef hω hC).1 Real.sqrt * ω_nh + E_nh * ω_h) +
          (1 / 2 : ℝ) • (E_nh * ω_h - realMatFun (oscillatorFreqMat_posDef hω hC).1 Real.sqrt * ω_nh) =
          E_nh * ω_h := by ext i j; simp; ring
      rw [h1, Matrix.mul_assoc, hω_h_nh, Matrix.mul_one]
    rw [hsum]
  rw [segalField_num_apply _ ψ, segalField_num_apply (realMatCLM E_nh x) ψ,
    fieldOp_num_apply _ ψ, fieldOp_num_apply (realMatCLM E_nh x) ψ,
    create_arg_eq harg ψ, annihilate_arg_eq harg ψ]

end FiniteDimOscillator

end PauliFierzUV.Foundations.Fock

