import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.PaperII.PartII.ExternalSubspace

/-!
# Paper II, Part II: Finite-Dimensional Hardy Inequality and Localized Oscillator Bound

This file proves the full finite-dimensional core of **Lemma 8.6 (`lem:hardy`)** in
Section 8 (`sec5_surgery`) and Appendix B (`appB_cited`) of Paper II (`arXiv:2610.34125`):

1. **Matrix functional calculus & positive-definite square roots** (`hermMap`, `posDefSqrt`,
   `posDefInvSqrt`, `posDef_sqrt_unique`): spectral calculus for real symmetric matrices,
   uniqueness of positive-definite square roots, trace positivity `tr(Q B) ≥ 0` for `Q, B ≥ 0`,
   and the sharp polar-factor trace bound `tr((P K P)^{1/2}) ≥ tr(K^{1/2} P)` for symmetric
   positive-definite `P, K`.
2. **Lemma 8.6(iii) (`lem:hardy(iii)`) — Matrix trace bound & `n`-dimensional harmonic
   oscillator kinetic localization**:
   for every `K > 0`, symmetric `0 ≤ M ≤ 1`, and `ε_H ∈ [0, 1]`,
   - Matrix bound (`lem_hardy_iii_matrix_trace`):
     `½ tr(((1 - ε_H M)^{1/2} K (1 - ε_H M)^{1/2})^{1/2}) ≥ ½ tr(K^{1/2}) - (ε_H / 4)(1 + ε_H) tr(K^{1/2} M)`
     for all `0 ≤ ε_H < 1`.
   - Oscillator quadratic-form bound (`lem_hardy_iii_oscillator_form`):
     for every `ψ ∈ C¹_c(ℝ^n; ℂ)` and ALL `0 ≤ ε_H ≤ 1`,
     `½ ∫ ⟨∇ψ, (1 - ε_H M) ∇ψ⟩ + ½ ∫ |ψ|² ⟨q, K q⟩ ≥ (½ tr(K^{1/2}) - (ε_H / 4)(1 + ε_H) tr(K^{1/2} M)) ∫ |ψ|²`,
     proved directly by completing the square (`A^{1/2}(∇ψ + Ω q ψ)` with `Ω = A^{-1/2} R A^{-1/2}`)
     and passing `ε_H ↑ 1` continuously.
3. **Lemma 8.6(i) (`lem:hardy(i)`) — Finite-dimensional divergence Hardy inequality on `ℝ^n`**:
   for any real linear map `L : Vec n →L[ℝ] H` into a real inner product space `H`, any shift `b : H`,
   and gap `g := ∑ i, ‖L e_i‖² - 2 ‖L‖² > 0`, every `ψ ∈ C¹_c(ℝ^n; ℂ)` satisfies
   `Integrable (fun x => ‖ψ x‖² / ‖L x + b‖²) volume` and
   `∫ ‖ψ x‖² / ‖L x + b‖² ≤ (4 / g²) ∫ (‖L (∇ Re ψ)‖² + ‖L (∇ Im ψ)‖²)`,
   independent of `b` (via `ε`-regularization `u_ε = ‖L x + b‖² + ε` and monotone convergence).
-/

noncomputable section

open MeasureTheory Set Filter Topology Real Matrix
open scoped InnerProductSpace ENNReal Matrix

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Spectral Calculus for Real Symmetric Matrices & Positive-Definite Square Roots -/

/-- Spectral functional calculus `f(A) := U diag(f ∘ λ) Uᵀ` for a real symmetric matrix `A`. -/
def hermMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (f ∘ hA.eigenvalues) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private lemma eigU_mul_star {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma eigU_star_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma dotProduct_mulVec_eq_mulVec_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec_eq_mulVec_transpose, dotProduct_comm]

lemma hermMap_id {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    hermMap hA (fun x => x) = A := by
  have h := hA.spectral_theorem
  simpa [hermMap, Unitary.conjStarAlgAut_apply, Function.comp_def] using h.symm

lemma hermMap_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    hermMap hA (fun _ => 1) = 1 := by
  simp only [hermMap, Function.comp_def, Matrix.diagonal_one, Matrix.mul_one, eigU_mul_star]

lemma hermMap_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermMap hA f * hermMap hA g = hermMap hA (fun x => f x * g x) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  change (U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U) *
      (U * Matrix.diagonal (g ∘ hA.eigenvalues) * star U) =
    U * Matrix.diagonal ((fun x => f x * g x) ∘ hA.eigenvalues) * star U
  calc (U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U) *
        (U * Matrix.diagonal (g ∘ hA.eigenvalues) * star U)
      = U * Matrix.diagonal (f ∘ hA.eigenvalues) * (star U * U) *
          Matrix.diagonal (g ∘ hA.eigenvalues) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (f ∘ hA.eigenvalues) * Matrix.diagonal (g ∘ hA.eigenvalues)) * star U := by
        rw [eigU_star_mul hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal ((fun x => f x * g x) ∘ hA.eigenvalues) * star U := by
        rw [Matrix.diagonal_mul_diagonal]; rfl

lemma hermMap_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermMap hA (fun x => f x + g x) = hermMap hA f + hermMap hA g := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  change U * Matrix.diagonal (fun i => f (hA.eigenvalues i) + g (hA.eigenvalues i)) * star U =
    U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U +
      U * Matrix.diagonal (g ∘ hA.eigenvalues) * star U
  have hdiag : Matrix.diagonal (fun i => f (hA.eigenvalues i) + g (hA.eigenvalues i)) =
      Matrix.diagonal (f ∘ hA.eigenvalues) + Matrix.diagonal (g ∘ hA.eigenvalues) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]

lemma hermMap_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermMap hA (fun x => f x - g x) = hermMap hA f - hermMap hA g := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  change U * Matrix.diagonal (fun i => f (hA.eigenvalues i) - g (hA.eigenvalues i)) * star U =
    U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U -
      U * Matrix.diagonal (g ∘ hA.eigenvalues) * star U
  have hdiag : Matrix.diagonal (fun i => f (hA.eigenvalues i) - g (hA.eigenvalues i)) =
      Matrix.diagonal (f ∘ hA.eigenvalues) - Matrix.diagonal (g ∘ hA.eigenvalues) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]

lemma hermMap_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    hermMap hA (fun x => c * f x) = c • hermMap hA f := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  change U * Matrix.diagonal (fun i => c * f (hA.eigenvalues i)) * star U =
    c • (U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U)
  have hdiag : Matrix.diagonal (fun i => c * f (hA.eigenvalues i)) =
      c • Matrix.diagonal (f ∘ hA.eigenvalues) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

lemma hermMap_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermMap hA f).IsHermitian := by
  unfold Matrix.IsHermitian hermMap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc, star_trivial, Function.comp_def]

lemma hermMap_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermMap hA f).trace = ∑ i : Fin n, f (hA.eigenvalues i) := by
  unfold hermMap
  rw [Matrix.trace_mul_cycle, eigU_star_mul hA, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

lemma hermMap_quad_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (x : Fin n → ℝ) :
    dotProduct x ((hermMap hA f).mulVec x) =
      ∑ i : Fin n, f (hA.eigenvalues i) *
        (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let y : Fin n → ℝ := star U *ᵥ x
  change dotProduct x ((U * Matrix.diagonal (f ∘ hA.eigenvalues) * star U) *ᵥ x) =
    ∑ i : Fin n, f (hA.eigenvalues i) * y i ^ 2
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hT : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [dotProduct_mulVec_eq_mulVec_transpose, hT]
  change dotProduct y (Matrix.diagonal (f ∘ hA.eigenvalues) *ᵥ y) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hermMap_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : Fin n, 0 ≤ f (hA.eigenvalues i)) :
    (hermMap hA f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermMap_isHermitian hA f) fun x => ?_
  simp only [star_trivial]
  rw [hermMap_quad_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _)

lemma hermMap_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : Fin n, 0 < f (hA.eigenvalues i)) :
    (hermMap hA f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hermMap_isHermitian hA f) fun x hx => ?_
  simp only [star_trivial]
  rw [hermMap_quad_eq]
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let y : Fin n → ℝ := star U *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    have h1 : U *ᵥ y = x := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, eigU_mul_star hA, Matrix.one_mulVec]
    rw [← h1, hy0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hy_ne
  have hterm_pos : 0 < f (hA.eigenvalues i₀) * y i₀ ^ 2 :=
    mul_pos (hf i₀) (sq_pos_of_ne_zero hi₀)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (sq_nonneg _)) ⟨i₀, Finset.mem_univ _, hterm_pos⟩

/-- Positive-definite square root `A^{1/2}` of a real symmetric positive-definite matrix `A`. -/
def posDefSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  hermMap hA.1 Real.sqrt

/-- Inverse positive-definite square root `A^{-1/2}` of a real symmetric positive-definite matrix `A`. -/
def posDefInvSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  hermMap hA.1 (fun x => (Real.sqrt x)⁻¹)

lemma posDefSqrt_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (posDefSqrt hA).PosDef :=
  hermMap_posDef hA.1 fun i => Real.sqrt_pos.2 (hA.eigenvalues_pos i)

lemma posDefInvSqrt_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (posDefInvSqrt hA).PosDef :=
  hermMap_posDef hA.1 fun i => inv_pos.2 (Real.sqrt_pos.2 (hA.eigenvalues_pos i))

lemma posDefSqrt_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    posDefSqrt hA * posDefSqrt hA = A := by
  unfold posDefSqrt
  rw [hermMap_mul]
  have hdiag : Matrix.diagonal ((fun x => Real.sqrt x * Real.sqrt x) ∘ hA.1.eigenvalues) =
      Matrix.diagonal (id ∘ hA.1.eigenvalues) := by
    congr 1; funext i
    exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  change (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal ((fun x => Real.sqrt x * Real.sqrt x) ∘ hA.1.eigenvalues) *
      star (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = A
  rw [hdiag]
  exact hermMap_id hA.1

lemma posDefInvSqrt_mul_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    posDefInvSqrt hA * posDefSqrt hA = 1 := by
  unfold posDefInvSqrt posDefSqrt
  rw [hermMap_mul]
  have hdiag : Matrix.diagonal ((fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) ∘ hA.1.eigenvalues) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hA.eigenvalues_pos i)).ne'
  change (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal ((fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) ∘ hA.1.eigenvalues) *
      star (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1
  rw [hdiag, Matrix.mul_one, eigU_mul_star hA.1]

lemma posDefSqrt_mul_invSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    posDefSqrt hA * posDefInvSqrt hA = 1 := by
  unfold posDefInvSqrt posDefSqrt
  rw [hermMap_mul]
  have hdiag : Matrix.diagonal ((fun x => Real.sqrt x * (Real.sqrt x)⁻¹) ∘ hA.1.eigenvalues) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hA.eigenvalues_pos i)).ne'
  change (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal ((fun x => Real.sqrt x * (Real.sqrt x)⁻¹) ∘ hA.1.eigenvalues) *
      star (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1
  rw [hdiag, Matrix.mul_one, eigU_mul_star hA.1]

/-- Uniqueness of positive-definite square roots of a real symmetric matrix. -/
theorem posDef_sqrt_unique {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hC : C.PosDef) (hsq : B * B = C * C) : B = C := by
  -- Compare matrix elements in the eigenbases of `B` and `C`.
  have heq_mul : ∀ v : Vec n, B *ᵥ v.ofLp = C *ᵥ v.ofLp := by
    intro v
    have hinner : ∀ i j : Fin n,
        ⟪hB.1.eigenvectorBasis i,
          (WithLp.equiv 2 (Fin n → ℝ)).symm (B *ᵥ (hC.1.eigenvectorBasis j).ofLp)⟫_ℝ =
        ⟪hB.1.eigenvectorBasis i,
          (WithLp.equiv 2 (Fin n → ℝ)).symm (C *ᵥ (hC.1.eigenvectorBasis j).ofLp)⟫_ℝ := by
      intro i j
      set bi : Vec n := hB.1.eigenvectorBasis i
      set cj : Vec n := hC.1.eigenvectorBasis j
      set li : ℝ := hB.1.eigenvalues i
      set mj : ℝ := hC.1.eigenvalues j
      have hBbi : B *ᵥ bi.ofLp = li • bi.ofLp := hB.1.mulVec_eigenvectorBasis i
      have hCcj : C *ᵥ cj.ofLp = mj • cj.ofLp := hC.1.mulVec_eigenvectorBasis j
      have hBT : Bᵀ = B := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1
      have hBinner : ∀ x y : Fin n → ℝ, dotProduct x (B *ᵥ y) = dotProduct (B *ᵥ x) y := fun x y => by
        rw [dotProduct_mulVec_eq_mulVec_transpose, hBT]
      have h1 : dotProduct bi.ofLp (B *ᵥ cj.ofLp) = li * dotProduct bi.ofLp cj.ofLp := by
        rw [hBinner, hBbi, smul_dotProduct, smul_eq_mul]
      have h2 : dotProduct bi.ofLp (C *ᵥ cj.ofLp) = mj * dotProduct bi.ofLp cj.ofLp := by
        rw [hCcj, dotProduct_smul, smul_eq_mul]
      have hsq_eq : li ^ 2 * dotProduct bi.ofLp cj.ofLp = mj ^ 2 * dotProduct bi.ofLp cj.ofLp := by
        have hLHS : dotProduct bi.ofLp ((B * B) *ᵥ cj.ofLp) = li ^ 2 * dotProduct bi.ofLp cj.ofLp := by
          rw [← Matrix.mulVec_mulVec, hBinner, hBbi, smul_dotProduct, smul_eq_mul, h1]; ring
        have hRHS : dotProduct bi.ofLp ((C * C) *ᵥ cj.ofLp) = mj ^ 2 * dotProduct bi.ofLp cj.ofLp := by
          rw [← Matrix.mulVec_mulVec, hCcj, Matrix.mulVec_smul, hCcj, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [← hLHS, hsq, hRHS]
      have hsum_pos : 0 < li + mj := add_pos (hB.eigenvalues_pos i) (hC.eigenvalues_pos j)
      have hdiff_zero : (li - mj) * dotProduct bi.ofLp cj.ofLp = 0 := by
        have hfac : (li + mj) * ((li - mj) * dotProduct bi.ofLp cj.ofLp) = 0 := by linarith
        exact (mul_eq_zero.1 hfac).resolve_left hsum_pos.ne'
      have hdp : dotProduct bi.ofLp (B *ᵥ cj.ofLp) = dotProduct bi.ofLp (C *ᵥ cj.ofLp) := by
        rw [h1, h2]; linarith
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      change dotProduct (B *ᵥ cj.ofLp) bi.ofLp = dotProduct (C *ᵥ cj.ofLp) bi.ofLp
      rw [dotProduct_comm _ bi.ofLp, dotProduct_comm _ bi.ofLp]
      exact hdp
    have hbasis : ∀ j : Fin n, B *ᵥ (hC.1.eigenvectorBasis j).ofLp = C *ᵥ (hC.1.eigenvectorBasis j).ofLp := by
      intro j
      have hv_eq : (WithLp.equiv 2 (Fin n → ℝ)).symm (B *ᵥ (hC.1.eigenvectorBasis j).ofLp) =
          (WithLp.equiv 2 (Fin n → ℝ)).symm (C *ᵥ (hC.1.eigenvectorBasis j).ofLp) := by
        refine hB.1.eigenvectorBasis.repr.injective ?_
        ext i
        simpa [OrthonormalBasis.repr_apply_apply] using hinner i j
      exact congrArg WithLp.ofLp hv_eq
    have hv_sum : v = ∑ j : Fin n, ⟪hC.1.eigenvectorBasis j, v⟫_ℝ • hC.1.eigenvectorBasis j :=
      (hC.1.eigenvectorBasis.sum_repr' v).symm
    have hof : v.ofLp = ∑ j : Fin n, ⟪hC.1.eigenvectorBasis j, v⟫_ℝ • (hC.1.eigenvectorBasis j).ofLp := by
      conv_lhs => rw [hv_sum]
      ext k; simp [Finset.sum_apply]
    rw [hof, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis j]
  ext i j
  have h := congrFun (heq_mul (stdBasis j)) i
  have he_eq : (stdBasis j).ofLp = Pi.single j (1 : ℝ) := by
    ext k; simp [stdBasis_apply, Pi.single_apply]
  rw [he_eq] at h
  simpa [Matrix.mulVec_single, Matrix.col_apply] using h

lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let R : Matrix (Fin n) (Fin n) ℝ := hermMap hA.1 Real.sqrt
  have hR_sq : R * R = A := by
    dsimp only [R]; rw [hermMap_mul]
    have hdiag : Matrix.diagonal ((fun x => Real.sqrt x * Real.sqrt x) ∘ hA.1.eigenvalues) =
        Matrix.diagonal (id ∘ hA.1.eigenvalues) := by
      congr 1; funext i
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    change (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal ((fun x => Real.sqrt x * Real.sqrt x) ∘ hA.1.eigenvalues) *
        star (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = A
    rw [hdiag]; exact hermMap_id hA.1
  have hRT : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hermMap_isHermitian hA.1 Real.sqrt
  have hcyc : (A * B).trace = (R * B * R).trace := by
    rw [← hR_sq, Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag_i : Matrix.diag (R * B * R) i = dotProduct (R *ᵥ Pi.single i 1) (B *ᵥ (R *ᵥ Pi.single i 1)) := by
    rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec R, hRT, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, dotProduct_comm (Pi.single i 1), dotProduct_single,
      mul_one, Matrix.diag_apply]
    simp [Matrix.mulVec_single, Matrix.col_apply]
  rw [hdiag_i]
  simpa [star_trivial] using hB.dotProduct_mulVec_nonneg (R *ᵥ Pi.single i 1)

lemma posDef_conj_of_posDef {n : ℕ} {P K : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hK : K.PosDef) :
    (P * K * P).PosDef := by
  have hPT : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have hKT : Kᵀ = K := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      hPT, hKT, Matrix.mul_assoc]
  · simp only [star_trivial]
    have hPx_ne : P *ᵥ x ≠ 0 := by
      intro h0
      have hpos := hP.dotProduct_mulVec_pos hx
      simp only [star_trivial, h0, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hquad : dotProduct x ((P * K * P) *ᵥ x) = dotProduct (P *ᵥ x) (K *ᵥ (P *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_mulVec_transpose,
        hPT, ← Matrix.mulVec_mulVec]
    rw [hquad]
    simpa [star_trivial] using hK.dotProduct_mulVec_pos hPx_ne

/-- **Polar-factor trace inequality (`appB_cited`, Proof of Lemma 8.6(iii))**:
for any two symmetric positive-definite real matrices `P, K`,
`tr(K^{1/2} P) ≤ tr((P K P)^{1/2})`. -/
theorem trace_posDefSqrt_mul_le_trace_sqrt_conj {n : ℕ} {P K : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hK : K.PosDef) :
    (posDefSqrt hK * P).trace ≤ (posDefSqrt (posDef_conj_of_posDef hP hK)).trace := by
  set Q : Matrix (Fin n) (Fin n) ℝ := posDefSqrt hK
  set hPKP : (P * K * P).PosDef := posDef_conj_of_posDef hP hK
  set R : Matrix (Fin n) (Fin n) ℝ := posDefSqrt hPKP
  set Rinv : Matrix (Fin n) (Fin n) ℝ := posDefInvSqrt hPKP
  set S : Matrix (Fin n) (Fin n) ℝ := Q * P
  set U : Matrix (Fin n) (Fin n) ℝ := S * Rinv
  have hPT : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have hQT : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (posDefSqrt_posDef hK).1
  have hRinvT : Rinvᵀ = Rinv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (posDefInvSqrt_posDef hPKP).1
  -- `Uᵀ * U = 1`, so `U` is orthogonal (`‖U v‖ = ‖v‖`).
  have hU_orth : Uᵀ * U = 1 := by
    have hStS : Sᵀ * S = R * R := by
      dsimp only [S, R]
      rw [Matrix.transpose_mul, hPT, hQT, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q P,
        posDefSqrt_mul_self hK, ← Matrix.mul_assoc, posDefSqrt_mul_self hPKP]
    dsimp only [U]
    calc (S * Rinv)ᵀ * (S * Rinv)
        = Rinv * (Sᵀ * S) * Rinv := by rw [Matrix.transpose_mul, hRinvT]; simp only [Matrix.mul_assoc]
      _ = (Rinv * R) * (R * Rinv) := by rw [hStS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [posDefInvSqrt_mul_sqrt hPKP, posDefSqrt_mul_invSqrt hPKP, Matrix.mul_one]
  -- `S = U * R`.
  have hS_eq : S = U * R := by
    dsimp only [U]
    rw [Matrix.mul_assoc, posDefInvSqrt_mul_sqrt hPKP, Matrix.mul_one]
  -- Diagonalize `R` with orthonormal eigenbasis `{e_i}` and eigenvalues `r_i > 0`.
  have hR_pos : R.PosDef := posDefSqrt_posDef hPKP
  let W : Matrix (Fin n) (Fin n) ℝ := hR_pos.1.eigenvectorUnitary
  have hW_mul : W * star W = 1 := eigU_mul_star hR_pos.1
  have hW_star : star W * W = 1 := eigU_star_mul hR_pos.1
  have hWT : Wᵀ = star W := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hR_spec : R = W * Matrix.diagonal hR_pos.1.eigenvalues * star W := by
    simpa [hermMap, Function.comp_def] using (hermMap_id hR_pos.1).symm
  -- Express `tr(S) = tr(U R) = ∑ i, r_i * (Wᵀ U W)_{ii}` and bound `(Wᵀ U W)_{ii} ≤ 1`.
  have htr_S : S.trace = ∑ i : Fin n, hR_pos.1.eigenvalues i * (star W * U * W) i i := by
    conv_lhs => rw [hS_eq, hR_spec]
    have hcyc : (U * (W * Matrix.diagonal hR_pos.1.eigenvalues * star W)).trace =
        (Matrix.diagonal hR_pos.1.eigenvalues * (star W * U * W)).trace := by
      calc (U * (W * Matrix.diagonal hR_pos.1.eigenvalues * star W)).trace
          = ((U * W) * (Matrix.diagonal hR_pos.1.eigenvalues * star W)).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal hR_pos.1.eigenvalues * star W * (U * W)).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal hR_pos.1.eigenvalues * (star W * U * W)).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have htr_R : R.trace = ∑ i : Fin n, hR_pos.1.eigenvalues i := hR_pos.1.trace_eq_sum_eigenvalues
  rw [htr_S, htr_R]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr_pos : 0 < hR_pos.1.eigenvalues i := hR_pos.eigenvalues_pos i
  -- `((star W * U * W) i i) = dotProduct (W *ᵥ e_i) (U *ᵥ (W *ᵥ e_i)) ≤ ‖W e_i‖ * ‖U W e_i‖ = 1`.
  set ei : Fin n → ℝ := Pi.single i 1
  set wi : Fin n → ℝ := W *ᵥ ei
  have hwi_norm : dotProduct wi wi = 1 := by
    dsimp only [wi]
    rw [dotProduct_mulVec_eq_mulVec_transpose, hWT, Matrix.mulVec_mulVec,
      hW_star, Matrix.one_mulVec]
    simp [ei, dotProduct_single]
  have hUwi_norm : dotProduct (U *ᵥ wi) (U *ᵥ wi) = 1 := by
    rw [dotProduct_mulVec_eq_mulVec_transpose, Matrix.mulVec_mulVec,
      hU_orth, Matrix.one_mulVec, hwi_norm]
  have hdiag_le : (star W * U * W) i i ≤ 1 := by
    have hdp : (star W * U * W) i i = dotProduct wi (U *ᵥ wi) := by
      dsimp only [wi, ei]
      rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec W, hWT,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        dotProduct_comm (Pi.single i 1), dotProduct_single, mul_one]
      simp [Matrix.mulVec_single, Matrix.col_apply]
    rw [hdp]
    -- `2 * dotProduct wi (U *ᵥ wi) ≤ dotProduct wi wi + dotProduct (U *ᵥ wi) (U *ᵥ wi) = 2`.
    have hnn : 0 ≤ dotProduct (wi - U *ᵥ wi) (wi - U *ᵥ wi) :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hexp : dotProduct (wi - U *ᵥ wi) (wi - U *ᵥ wi) =
        dotProduct wi wi - 2 * dotProduct wi (U *ᵥ wi) + dotProduct (U *ᵥ wi) (U *ᵥ wi) := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (U *ᵥ wi) wi]
      ring
    linarith
  nlinarith

/-! ### 2. Lemma 8.6(iii) (`lem:hardy(iii)`): Matrix Trace & Oscillator Kinetic Localization -/

/-- **Paper II, Lemma 8.6(iii) (`lem:hardy(iii)`), matrix trace inequality**:
for `K > 0`, symmetric `0 ≤ M ≤ 1`, and `0 ≤ ε_H < 1`, setting `A := 1 - ε_H • M` (`A > 0`),
`½ tr((A^{1/2} K A^{1/2})^{1/2}) ≥ ½ tr(K^{1/2}) - (ε_H / 4)(1 + ε_H) tr(K^{1/2} M)`. -/
theorem lem_hardy_iii_matrix_trace {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (hM_symm : M.IsHermitian)
    (hM_bounds : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (M *ᵥ x) ∧ dotProduct x (M *ᵥ x) ≤ dotProduct x x)
    {ε_H : ℝ} (hε0 : 0 ≤ ε_H) (hε1 : ε_H < 1) :
    let A : Matrix (Fin n) (Fin n) ℝ := 1 - ε_H • M
    ∃ hA : A.PosDef,
      (1 / 2 : ℝ) * (posDefSqrt hK).trace -
          (ε_H / 4) * (1 + ε_H) * (posDefSqrt hK * M).trace ≤
        (1 / 2 : ℝ) * (posDefSqrt (posDef_conj_of_posDef (posDefSqrt_posDef hA) hK)).trace := by
  intro A
  have hM_eig : ∀ i : Fin n, 0 ≤ hM_symm.eigenvalues i ∧ hM_symm.eigenvalues i ≤ 1 := fun i => by
    have heig := hM_symm.eigenvalues_eq i
    have hnorm : dotProduct (hM_symm.eigenvectorBasis i).ofLp (hM_symm.eigenvectorBasis i).ofLp = 1 := by
      have h1 := hM_symm.eigenvectorBasis.orthonormal.1 i
      have h2 := real_inner_self_eq_norm_sq (hM_symm.eigenvectorBasis i)
      rw [h1, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [star_trivial] using h2
    have hbd := hM_bounds (hM_symm.eigenvectorBasis i).ofLp
    rw [hnorm] at hbd
    rw [heig]
    simpa [star_trivial] using hbd
  have hA_eq : A = hermMap hM_symm (fun m => 1 - ε_H * m) := by
    dsimp only [A]
    rw [hermMap_sub, hermMap_one, hermMap_smul, hermMap_id]
  have hA : A.PosDef := by
    rw [hA_eq]
    refine hermMap_posDef hM_symm fun i => ?_
    nlinarith [(hM_eig i).1, (hM_eig i).2]
  refine ⟨hA, ?_⟩
  -- Identify `posDefSqrt hA = hermMap hM_symm (fun m => √(1 - ε_H * m))` by uniqueness.
  let P : Matrix (Fin n) (Fin n) ℝ := hermMap hM_symm (fun m => Real.sqrt (1 - ε_H * m))
  have hP_pos : P.PosDef := hermMap_posDef hM_symm fun i =>
    Real.sqrt_pos.2 (by nlinarith [(hM_eig i).1, (hM_eig i).2])
  have hP_sq : P * P = A := by
    dsimp only [P]; rw [hermMap_mul, hA_eq]
    unfold hermMap
    congr 3; funext i
    exact Real.mul_self_sqrt (by nlinarith [(hM_eig i).1, (hM_eig i).2])
  have hP_eq : posDefSqrt hA = P :=
    posDef_sqrt_unique (posDefSqrt_posDef hA) hP_pos ((posDefSqrt_mul_self hA).trans hP_sq.symm)
  -- Operator lower bound `P - (1 - (ε_H / 2)(1 + ε_H) • M) ≥ 0` from `lem_hardy_iii_scalar`.
  have hB_psd : (P - (1 - ((ε_H / 2) * (1 + ε_H)) • M)).PosSemidef := by
    have hB_eq : P - (1 - ((ε_H / 2) * (1 + ε_H)) • M) =
        hermMap hM_symm (fun m => Real.sqrt (1 - ε_H * m) - (1 - (ε_H / 2) * (1 + ε_H) * m)) := by
      dsimp only [P]
      rw [hermMap_sub, hermMap_sub, hermMap_one, hermMap_smul, hermMap_id]
    rw [hB_eq]
    refine hermMap_posSemidef hM_symm fun i => ?_
    have hsc := lem_hardy_iii_scalar hε0 hε1.le (hM_eig i).1 (hM_eig i).2
    linarith
  have htr_diff : 0 ≤ (posDefSqrt hK * (P - (1 - ((ε_H / 2) * (1 + ε_H)) • M))).trace :=
    trace_mul_nonneg_of_posSemidef (posDefSqrt_posDef hK).posSemidef hB_psd
  have htr_lin : (posDefSqrt hK * (P - (1 - ((ε_H / 2) * (1 + ε_H)) • M))).trace =
      (posDefSqrt hK * P).trace - (posDefSqrt hK).trace +
        (ε_H / 2) * (1 + ε_H) * (posDefSqrt hK * M).trace := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have hpolar := trace_posDefSqrt_mul_le_trace_sqrt_conj (posDefSqrt_posDef hA) hK
  have htr_eq : (posDefSqrt hK * posDefSqrt hA).trace = (posDefSqrt hK * P).trace := by rw [hP_eq]
  linarith

/-- Helper: real-part complex inner product quadratic form `Re ∑_{i,j} conj(∂_i ψ) A_{ij} (∂_j ψ)`
for a `C¹` function `ψ : Vec n → ℂ` and real symmetric matrix `A`. -/
def gradMatrixForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Vec n → ℂ) (x : Vec n) : ℝ :=
  dotProduct (fun i => (fderiv ℝ ψ x (stdBasis i)).re) (A *ᵥ fun i => (fderiv ℝ ψ x (stdBasis i)).re) +
  dotProduct (fun i => (fderiv ℝ ψ x (stdBasis i)).im) (A *ᵥ fun i => (fderiv ℝ ψ x (stdBasis i)).im)

/-- **Completing-the-square harmonic oscillator lower bound (`appB_cited`, Lemma 8.6(iii))**:
for any real symmetric positive-definite matrices `A, K > 0` and any `ψ ∈ C¹_c(ℝ^n; ℂ)`,
`½ tr((A^{1/2} K A^{1/2})^{1/2}) ∫ |ψ|² ≤ ½ ∫ ⟨∇ψ, A ∇ψ⟩ + ½ ∫ |ψ|² ⟨q, K q⟩`. -/
theorem harmonic_oscillator_form_lower_bound {n : ℕ} {A K : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hK : K.PosDef)
    {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    (1 / 2 : ℝ) * (posDefSqrt (posDef_conj_of_posDef (posDefSqrt_posDef hA) hK)).trace *
        (∫ q : Vec n, ‖ψ q‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ q : Vec n, gradMatrixForm A ψ q) +
        (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) := by
  set P : Matrix (Fin n) (Fin n) ℝ := posDefSqrt hA
  set Pinv : Matrix (Fin n) (Fin n) ℝ := posDefInvSqrt hA
  set hPKP : (P * K * P).PosDef := posDef_conj_of_posDef (posDefSqrt_posDef hA) hK
  set R : Matrix (Fin n) (Fin n) ℝ := posDefSqrt hPKP
  set Ω : Matrix (Fin n) (Fin n) ℝ := Pinv * R * Pinv
  have hPT : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (posDefSqrt_posDef hA).1
  have hPinvT : Pinvᵀ = Pinv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (posDefInvSqrt_posDef hA).1
  have hRT : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (posDefSqrt_posDef hPKP).1
  have hΩT : Ωᵀ = Ω := by
    dsimp only [Ω]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hPinvT, hRT, Matrix.mul_assoc]
  have hPP : P * P = A := posDefSqrt_mul_self hA
  have hΩAΩ : Ω * A * Ω = K := by
    dsimp only [Ω]
    calc (Pinv * R * Pinv) * A * (Pinv * R * Pinv)
        = Pinv * R * (Pinv * (P * P) * Pinv) * R * Pinv := by
            rw [← hPP]; simp only [Matrix.mul_assoc]
      _ = Pinv * (R * R) * Pinv := by
            have h1 : Pinv * (P * P) * Pinv = 1 := by
              calc Pinv * (P * P) * Pinv = (Pinv * P) * (P * Pinv) := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [posDefInvSqrt_mul_sqrt hA, posDefSqrt_mul_invSqrt hA, Matrix.mul_one]
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pinv * (P * K * P) * Pinv := by rw [posDefSqrt_mul_self hPKP]
      _ = (Pinv * P) * K * (P * Pinv) := by simp only [Matrix.mul_assoc]
      _ = K := by rw [posDefInvSqrt_mul_sqrt hA, posDefSqrt_mul_invSqrt hA, Matrix.one_mul, Matrix.mul_one]
  have htr_AΩ : (A * Ω).trace = R.trace := by
    dsimp only [Ω]
    calc (A * (Pinv * R * Pinv)).trace
        = ((P * P) * (Pinv * R * Pinv)).trace := by rw [hPP]
      _ = (P * ((P * Pinv) * R * Pinv)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * R) * Pinv).trace := by rw [posDefSqrt_mul_invSqrt hA, Matrix.one_mul, ← Matrix.mul_assoc]
      _ = (Pinv * (P * R)).trace := Matrix.trace_mul_comm _ _
      _ = ((Pinv * P) * R).trace := by simp only [Matrix.mul_assoc]
      _ = R.trace := by rw [posDefInvSqrt_mul_sqrt hA, Matrix.one_mul]
  -- Pointwise completing the square:
  -- `0 ≤ ‖P(∇Re ψ + (Re ψ) Ω q)‖² + ‖P(∇Im ψ + (Im ψ) Ω q)‖²`
  -- `  = gradMatrixForm A ψ q + ‖ψ q‖² ⟨q, K q⟩ + ∑ i, (∂_i ‖ψ‖²) * (A Ω q)_i`.
  have hpt : ∀ q : Vec n,
      0 ≤ gradMatrixForm A ψ q + ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp) +
        ∑ i : Fin n, (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i := fun q => by
    let gR : Fin n → ℝ := fun i => (fderiv ℝ ψ q (stdBasis i)).re
    let gI : Fin n → ℝ := fun i => (fderiv ℝ ψ q (stdBasis i)).im
    let uR : ℝ := (ψ q).re
    let uI : ℝ := (ψ q).im
    let v : Fin n → ℝ := Ω *ᵥ q.ofLp
    have h1 : 0 ≤ dotProduct (P *ᵥ (gR + uR • v)) (P *ᵥ (gR + uR • v)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2 : 0 ≤ dotProduct (P *ᵥ (gI + uI • v)) (P *ᵥ (gI + uI • v)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp_vec : ∀ (g : Fin n → ℝ) (u : ℝ),
        dotProduct (P *ᵥ (g + u • v)) (P *ᵥ (g + u • v)) =
        dotProduct g (A *ᵥ g) + u ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp) +
          2 * u * dotProduct g ((A * Ω) *ᵥ q.ofLp) := fun g u => by
      have hP2 : ∀ x y : Fin n → ℝ, dotProduct (P *ᵥ x) (P *ᵥ y) = dotProduct x (A *ᵥ y) := fun x y => by
        rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec P, hPT, Matrix.mulVec_mulVec, hPP]
      rw [hP2, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct]
      have hAT : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
      have hsym : dotProduct v (A *ᵥ g) = dotProduct g (A *ᵥ v) := by
        rw [dotProduct_mulVec_eq_mulVec_transpose, hAT, dotProduct_comm]
      have hvv : dotProduct v (A *ᵥ v) = dotProduct q.ofLp (K *ᵥ q.ofLp) := by
        dsimp only [v]
        rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec Ω, hΩT,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΩAΩ]
      have hAv : A *ᵥ v = (A * Ω) *ᵥ q.ofLp := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec]
      rw [hsym, hvv, hAv]
      simp only [smul_eq_mul]
      ring
    have hsum := add_nonneg h1 h2
    rw [hexp_vec gR uR, hexp_vec gI uI] at hsum
    have hnorm : uR ^ 2 + uI ^ 2 = ‖ψ q‖ ^ 2 := by
      dsimp only [uR, uI]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hcross : 2 * uR * dotProduct gR ((A * Ω) *ᵥ q.ofLp) +
        2 * uI * dotProduct gI ((A * Ω) *ᵥ q.ofLp) =
        ∑ i : Fin n, (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hin : ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ = uR * gR i + uI * gI i := by
        dsimp only [uR, uI, gR, gI]
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hin]; ring
    have hgm : gradMatrixForm A ψ q = dotProduct gR (A *ᵥ gR) + dotProduct gI (A *ᵥ gI) := rfl
    have hpot_eq : uR ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp) + uI ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp) =
        ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp) := by
      rw [← add_mul, hnorm]
    rw [hgm]
    linarith
  -- Integration by parts on `∑ i, (2 * ⟪ψ q, ∂_i ψ q⟫_ℝ) * ((A * Ω) *ᵥ q)_i`:
  have hnorm_sq_cd : ContDiff ℝ 1 (fun q : Vec n => ‖ψ q‖ ^ 2) := by
    have heq : (fun q : Vec n => ‖ψ q‖ ^ 2) = fun q => ⟪ψ q, ψ q⟫_ℝ := by
      ext q; exact (real_inner_self_eq_norm_sq (ψ q)).symm
    rw [heq]; exact hψ.inner ℝ hψ
  have hnorm_sq_cs : HasCompactSupport (fun q : Vec n => ‖ψ q‖ ^ 2) :=
    hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hdu_cont : ∀ i : Fin n, Continuous (fun q : Vec n => fderiv ℝ ψ q (stdBasis i)) := fun i =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hibp_coord : ∀ i : Fin n,
      ∫ q : Vec n, (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i =
        -((A * Ω) i i) * ∫ q : Vec n, ‖ψ q‖ ^ 2 := fun i => by
    let lin_i : Vec n →L[ℝ] ℝ :=
      ∑ j : Fin n, ((A * Ω) i j) • EuclideanSpace.proj (𝕜 := ℝ) j
    have hlin_apply : ∀ q : Vec n, lin_i q = ((A * Ω) *ᵥ q.ofLp) i := fun q => by
      simp [lin_i, Matrix.mulVec, dotProduct, _root_.smul_apply]
    have hlin_deriv : ∀ q : Vec n, fderiv ℝ lin_i q (stdBasis i) = (A * Ω) i i := fun q => by
      rw [lin_i.fderiv, hlin_apply]
      have he : (stdBasis i).ofLp = Pi.single i (1 : ℝ) := by
        ext k; simp [stdBasis_apply, Pi.single_apply]
      rw [he]
      simp [Matrix.mulVec_single, Matrix.col_apply]
    have hdnorm_cont : Continuous (fun q => fderiv ℝ (fun y => ‖ψ y‖ ^ 2) q (stdBasis i)) :=
      (hnorm_sq_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdnorm_cs : HasCompactSupport (fun q => fderiv ℝ (fun y => ‖ψ y‖ ^ 2) q (stdBasis i)) :=
      (hnorm_sq_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Vec n →L[ℝ] ℝ => T (stdBasis i)) (by simp)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => ‖ψ y‖ ^ 2) (g := fun y => lin_i y) (v := stdBasis i)
      ((hdnorm_cont.mul lin_i.continuous).integrable_of_hasCompactSupport hdnorm_cs.mul_right)
      ((hnorm_sq_cd.continuous.mul (((lin_i.contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        hnorm_sq_cs.mul_right)
      ((hnorm_sq_cd.continuous.mul lin_i.continuous).integrable_of_hasCompactSupport hnorm_sq_cs.mul_right)
      (fun x _ => hnorm_sq_cd.differentiable (by simp) x)
      (fun x _ => lin_i.differentiableAt)
    have hLHS : ∫ q : Vec n, (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i =
        ∫ q : Vec n, fderiv ℝ (fun y => ‖ψ y‖ ^ 2) q (stdBasis i) * lin_i q := by
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      have hfd : HasFDerivAt (fun y : Vec n => ‖ψ y‖ ^ 2)
          ((2 : ℝ) • ((innerSL ℝ (ψ q)).comp (fderiv ℝ ψ q))) q := by
        have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ (ψ q)) (ψ q) := by
          have h := (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) (ψ q)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) (ψ q))
          have heq : (fun w : ℂ => ⟪id w, id w⟫_ℝ) = fun w => ‖w‖ ^ 2 := by ext w; exact real_inner_self_eq_norm_sq w
          rw [heq] at h
          convert h using 1; ext v; simp [innerSL_apply_apply, real_inner_comm]; ring
        have hc := h1.comp q (hψ.differentiable (by simp) q).hasFDerivAt
        change HasFDerivAt (fun y : Vec n => ‖ψ y‖ ^ 2) _ q at hc
        convert hc using 1; ext v; simp [_root_.smul_apply]
      rw [hfd.fderiv, hlin_apply]
      simp [ContinuousLinearMap.comp_apply, _root_.smul_apply, innerSL_apply_apply]
    have hRHS : ∫ q : Vec n, ‖ψ q‖ ^ 2 * fderiv ℝ (fun y => lin_i y) q (stdBasis i) =
        ((A * Ω) i i) * ∫ q : Vec n, ‖ψ q‖ ^ 2 := by
      have hcongr : (fun q : Vec n => ‖ψ q‖ ^ 2 * fderiv ℝ (fun y => lin_i y) q (stdBasis i)) =
          fun q => ((A * Ω) i i) * ‖ψ q‖ ^ 2 := by
        ext q; rw [hlin_deriv q, mul_comm]
      rw [hcongr, integral_const_mul]
    rw [hLHS, neg_eq_iff_eq_neg.1 hibp.symm, hRHS]
    ring
  -- Integrate the pointwise nonnegativity inequality over `Vec n`.
  have hint_grad : Integrable (fun q : Vec n => gradMatrixForm A ψ q) volume := by
    have hcont : Continuous (fun q : Vec n => gradMatrixForm A ψ q) := by
      unfold gradMatrixForm dotProduct Matrix.mulVec
      exact (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_re.comp (hdu_cont i)).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_re.comp (hdu_cont j)))).add
        (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (hdu_cont i)).mul
            (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_im.comp (hdu_cont j))))
    have hcs_g : HasCompactSupport (fun q : Vec n => gradMatrixForm A ψ q) := by
      have hzero : ∀ q, (∀ i, fderiv ℝ ψ q (stdBasis i) = 0) → gradMatrixForm A ψ q = 0 := fun q hq => by
        simp [gradMatrixForm, dotProduct, Matrix.mulVec, hq]
      refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)).isCompact ?_
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hnot
      have h0 : fderiv ℝ ψ q = 0 := by
        by_contra hne
        exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
      exact hq (hzero q fun i => by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs_g
  have hint_pot : Integrable (fun q : Vec n => ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) volume := by
    have hcont_K : Continuous (fun q : Vec n => dotProduct q.ofLp (K *ᵥ q.ofLp)) := by
      unfold dotProduct Matrix.mulVec
      exact continuous_finsetSum _ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
    exact (hnorm_sq_cd.continuous.mul hcont_K).integrable_of_hasCompactSupport hnorm_sq_cs.mul_right
  have hint_cross : ∀ i : Fin n, Integrable
      (fun q : Vec n => (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i) volume := fun i => by
    have hcont_l : Continuous (fun q : Vec n => ((A * Ω) *ᵥ q.ofLp) i) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hcont : Continuous (fun q : Vec n => (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i) :=
      (continuous_const.mul (hψ.continuous.inner (hdu_cont i))).mul hcont_l
    have hcs_i : HasCompactSupport (fun q : Vec n => (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i) :=
      HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun q hq => by
        rw [Function.mem_support] at hq
        by_contra hnot
        have h0 : ψ q = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
        exact hq (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs_i
  have hint_gp : Integrable (fun q : Vec n => gradMatrixForm A ψ q + ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) volume :=
    hint_grad.add hint_pot
  have hint_nn : 0 ≤ ∫ q : Vec n, ((gradMatrixForm A ψ q + ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) +
      ∑ i : Fin n, (2 * ⟪ψ q, fderiv ℝ ψ q (stdBasis i)⟫_ℝ) * ((A * Ω) *ᵥ q.ofLp) i) :=
    integral_nonneg hpt
  rw [integral_add hint_gp (integrable_finsetSum _ fun i _ => hint_cross i),
    integral_add hint_grad hint_pot, integral_finsetSum _ fun i _ => hint_cross i] at hint_nn
  simp_rw [hibp_coord] at hint_nn
  have hsum_tr : ∑ i : Fin n, -((A * Ω) i i) * ∫ q : Vec n, ‖ψ q‖ ^ 2 =
      -R.trace * ∫ q : Vec n, ‖ψ q‖ ^ 2 := by
    rw [← Finset.sum_mul, ← htr_AΩ, Matrix.trace]
    simp [Matrix.diag_apply, Finset.sum_neg_distrib]
  rw [hsum_tr] at hint_nn
  linarith

/-- **Paper II, Lemma 8.6(iii) (`lem:hardy(iii)`), full `n`-dimensional harmonic oscillator
kinetic localization for ALL `0 ≤ ε_H ≤ 1`**:
for any `K > 0`, symmetric `0 ≤ M ≤ 1`, `0 ≤ ε_H ≤ 1`, and any `ψ ∈ C¹_c(ℝ^n; ℂ)`,
`½ ∫ ⟨∇ψ, (1 - ε_H M) ∇ψ⟩ + ½ ∫ |ψ|² ⟨q, K q⟩ ≥ (½ tr(K^{1/2}) - (ε_H / 4)(1 + ε_H) tr(K^{1/2} M)) ∫ |ψ|²`. -/
theorem lem_hardy_iii_oscillator_form {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (hM_symm : M.IsHermitian)
    (hM_bounds : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (M *ᵥ x) ∧ dotProduct x (M *ᵥ x) ≤ dotProduct x x)
    {ε_H : ℝ} (hε0 : 0 ≤ ε_H) (hε1 : ε_H ≤ 1)
    {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    ((1 / 2 : ℝ) * (posDefSqrt hK).trace - (ε_H / 4) * (1 + ε_H) * (posDefSqrt hK * M).trace) *
        (∫ q : Vec n, ‖ψ q‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ q : Vec n, gradMatrixForm (1 - ε_H • M) ψ q) +
        (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) := by
  have hstrict : ∀ t : ℝ, 0 ≤ t → t < 1 →
      ((1 / 2 : ℝ) * (posDefSqrt hK).trace - (t / 4) * (1 + t) * (posDefSqrt hK * M).trace) *
          (∫ q : Vec n, ‖ψ q‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∫ q : Vec n, gradMatrixForm (1 - t • M) ψ q) +
          (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) := fun t ht0 ht1 => by
    obtain ⟨hA, htr⟩ := lem_hardy_iii_matrix_trace hK hM_symm hM_bounds ht0 ht1
    have hosc := harmonic_oscillator_form_lower_bound hA hK hψ hcs
    have hnorm_nn : 0 ≤ ∫ q : Vec n, ‖ψ q‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_right htr hnorm_nn).trans hosc
  rcases lt_or_eq_of_le hε1 with hlt | rfl
  · exact hstrict ε_H hε0 hlt
  · -- Pass to the limit `t ↑ 1` using linearity of `t ↦ ∫ gradMatrixForm (1 - t • M) ψ`.
    have hdu_cont : ∀ i : Fin n, Continuous (fun q : Vec n => fderiv ℝ ψ q (stdBasis i)) := fun i =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint_g : ∀ B : Matrix (Fin n) (Fin n) ℝ,
        Integrable (fun q : Vec n => gradMatrixForm B ψ q) volume := fun B => by
      have hcont : Continuous (fun q : Vec n => gradMatrixForm B ψ q) := by
        unfold gradMatrixForm dotProduct Matrix.mulVec
        exact (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_re.comp (hdu_cont i)).mul
            (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_re.comp (hdu_cont j)))).add
          (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (hdu_cont i)).mul
              (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_im.comp (hdu_cont j))))
      have hcs_g : HasCompactSupport (fun q : Vec n => gradMatrixForm B ψ q) :=
        HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)).isCompact fun q hq => by
          rw [Function.mem_support] at hq
          by_contra hnot
          have h0 : fderiv ℝ ψ q = 0 := by
            by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
          exact hq (by simp [gradMatrixForm, dotProduct, Matrix.mulVec, h0])
      exact hcont.integrable_of_hasCompactSupport hcs_g
    have hlin : ∀ t : ℝ, ∫ q : Vec n, gradMatrixForm (1 - t • M) ψ q =
        (∫ q : Vec n, gradMatrixForm 1 ψ q) - t * (∫ q : Vec n, gradMatrixForm M ψ q) := fun t => by
      have hpt : (fun q : Vec n => gradMatrixForm (1 - t • M) ψ q) =
          fun q => gradMatrixForm 1 ψ q - t * gradMatrixForm M ψ q := by
        ext q
        unfold gradMatrixForm
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      rw [hpt, integral_sub (hint_g 1) ((hint_g M).const_mul t), integral_const_mul]
    have hcont_L : Continuous (fun t : ℝ =>
        ((1 / 2 : ℝ) * (posDefSqrt hK).trace - (t / 4) * (1 + t) * (posDefSqrt hK * M).trace) *
          (∫ q : Vec n, ‖ψ q‖ ^ 2)) := by fun_prop
    have hcont_R : Continuous (fun t : ℝ =>
        (1 / 2 : ℝ) * ((∫ q : Vec n, gradMatrixForm 1 ψ q) - t * (∫ q : Vec n, gradMatrixForm M ψ q)) +
          (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp))) := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        ((1 / 2 : ℝ) * (posDefSqrt hK).trace - (t / 4) * (1 + t) * (posDefSqrt hK * M).trace) *
            (∫ q : Vec n, ‖ψ q‖ ^ 2) ≤
          (1 / 2 : ℝ) * ((∫ q : Vec n, gradMatrixForm 1 ψ q) - t * (∫ q : Vec n, gradMatrixForm M ψ q)) +
            (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [← hlin t]
      exact hstrict t ht.1.le ht.2
    have hlim := le_of_tendsto_of_tendsto
      (hcont_L.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont_R.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
    rwa [hlin 1]

/-! ### 3. Lemma 8.6(i) (`lem:hardy(i)`): Finite-Dimensional Divergence Hardy Inequality on `ℝ^n` -/

/-- Hilbert–Schmidt trace `tr(L* L) = ∑ i, ‖L e_i‖²` of a linear map `L : Vec n →L[ℝ] H`. -/
def trGram {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) : ℝ :=
  ∑ i : Fin n, ‖L (stdBasis i)‖ ^ 2

/-- Real and imaginary coordinate gradients `∇(Re ψ)` and `∇(Im ψ)` in `Vec n`. -/
def gradRe {n : ℕ} (ψ : Vec n → ℂ) (x : Vec n) : Vec n :=
  ∑ i : Fin n, (fderiv ℝ ψ x (stdBasis i)).re • stdBasis i

def gradIm {n : ℕ} (ψ : Vec n → ℂ) (x : Vec n) : Vec n :=
  ∑ i : Fin n, (fderiv ℝ ψ x (stdBasis i)).im • stdBasis i

/-- Adjoint norm bound `∑ i, ⟪L e_i, v⟫² ≤ ‖L‖² ‖v‖²` (no `CompleteSpace H` required). -/
lemma sum_inner_stdBasis_sq_le {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) (v : H) :
    ∑ i : Fin n, ⟪L (stdBasis i), v⟫_ℝ ^ 2 ≤ ‖L‖ ^ 2 * ‖v‖ ^ 2 := by
  let w : Vec n := ∑ i : Fin n, ⟪L (stdBasis i), v⟫_ℝ • stdBasis i
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ i : Fin n, ⟪L (stdBasis i), v⟫_ℝ ^ 2 := by
    rw [norm_sq_vec]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : w j = ⟪L (stdBasis j), v⟫_ℝ := by
      simp [w, Finset.sum_apply, stdBasis_apply]
    rw [hj]
  have hw_inner : ‖w‖ ^ 2 = ⟪L w, v⟫_ℝ := by
    rw [hw_norm_sq]
    dsimp only [w]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left]; simp; ring
  have hle : ‖w‖ ^ 2 ≤ ‖L‖ * ‖w‖ * ‖v‖ := by
    calc ‖w‖ ^ 2 = ⟪L w, v⟫_ℝ := hw_inner
      _ ≤ ‖L w‖ * ‖v‖ := real_inner_le_norm (L w) v
      _ ≤ (‖L‖ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm w) (norm_nonneg v)
  rw [← hw_norm_sq]
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0, zero_pow two_ne_zero]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have h1 : ‖w‖ ≤ ‖L‖ * ‖v‖ := by nlinarith
    calc ‖w‖ ^ 2 ≤ (‖L‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h1 2
      _ = ‖L‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2

/-- Regularized (`ε > 0`) finite-dimensional Hardy inequality on `ℝ^n`. -/
lemma lem_hardy_i_eps {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) (b : H)
    (hg : 0 < trGram L - 2 * ‖L‖ ^ 2) {ε : ℝ} (hε : 0 < ε)
    {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    ∫ x : Vec n, ‖ψ x‖ ^ 2 / (‖L x + b‖ ^ 2 + ε) ≤
      (4 / (trGram L - 2 * ‖L‖ ^ 2) ^ 2) *
        ∫ x : Vec n, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by
  set g : ℝ := trGram L - 2 * ‖L‖ ^ 2
  let v : Vec n → H := fun x => L x + b
  let u : Vec n → ℝ := fun x => ‖v x‖ ^ 2 + ε
  have hu_pos : ∀ x : Vec n, 0 < u x := fun x => by dsimp only [u]; positivity
  have hv_cd : ContDiff ℝ 1 v := (L.contDiff.of_le le_top).add contDiff_const
  have hu_cd : ContDiff ℝ 1 u := by
    have heq : u = fun x => ⟪v x, v x⟫_ℝ + ε := by
      ext x; dsimp only [u]; rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (hv_cd.inner ℝ hv_cd).add contDiff_const
  have hu_fderiv : ∀ x : Vec n, HasFDerivAt u ((2 : ℝ) • ((innerSL ℝ (v x)).comp L)) x := fun x => by
    have h1 : HasFDerivAt (fun w : H => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ (v x)) (v x) := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) (E := H) (v x)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (E := H) (v x))
      have heq : (fun w : H => ⟪id w, id w⟫_ℝ) = fun w => ‖w‖ ^ 2 := by ext w; exact real_inner_self_eq_norm_sq w
      rw [heq] at h
      convert h using 1; ext w; simp [innerSL_apply_apply, real_inner_comm]; ring
    have hv_fd : HasFDerivAt v L x := L.hasFDerivAt.add_const b
    have hc := (h1.comp x hv_fd).add_const ε
    change HasFDerivAt u _ x at hc
    convert hc using 1; ext w; simp [_root_.smul_apply]
  -- Smooth vector field `F_i(x) = ⟪L e_i, v x⟫ / u x`.
  let F : Fin n → Vec n → ℝ := fun i x => ⟪L (stdBasis i), v x⟫_ℝ / u x
  have hF_cd : ∀ i : Fin n, ContDiff ℝ 1 (F i) := fun i =>
    (contDiff_const.inner ℝ hv_cd).div hu_cd fun x => (hu_pos x).ne'
  have hF_deriv : ∀ (i : Fin n) (x : Vec n),
      fderiv ℝ (F i) x (stdBasis i) =
        ‖L (stdBasis i)‖ ^ 2 / u x - 2 * ⟪L (stdBasis i), v x⟫_ℝ ^ 2 / (u x) ^ 2 := fun i x => by
    have hnum : HasFDerivAt (fun y : Vec n => ⟪L (stdBasis i), v y⟫_ℝ)
        ((innerSL ℝ (L (stdBasis i))).comp L) x :=
      (innerSL ℝ (L (stdBasis i))).hasFDerivAt.comp x (L.hasFDerivAt.add_const b)
    have hinv : HasFDerivAt (fun y : Vec n => (u y)⁻¹)
        ((-(u x ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • ((innerSL ℝ (v x)).comp L))) x :=
      (hasDerivAt_inv (hu_pos x).ne').comp_hasFDerivAt x (hu_fderiv x)
    have hdiv := hnum.mul hinv
    change HasFDerivAt (fun y : Vec n => ⟪L (stdBasis i), v y⟫_ℝ * (u y)⁻¹) _ x at hdiv
    have hF_eq : (fun y : Vec n => ⟪L (stdBasis i), v y⟫_ℝ * (u y)⁻¹) = F i := by
      ext y; exact (div_eq_mul_inv _ _).symm
    rw [hF_eq] at hdiv
    rw [hdiv.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_self_eq_norm_sq, real_inner_comm (v x) (L (stdBasis i))]
    have hu_ne : u x ≠ 0 := (hu_pos x).ne'
    field_simp [hu_ne]
    ring
  -- Divergence lower bound `∑ i, ∂_i F_i(x) ≥ g / u(x)`.
  have hdiv_ge : ∀ x : Vec n, g / u x ≤ ∑ i : Fin n, fderiv ℝ (F i) x (stdBasis i) := fun x => by
    simp_rw [hF_deriv]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have hsum_num : ∑ i : Fin n, 2 * ⟪L (stdBasis i), v x⟫_ℝ ^ 2 ≤ 2 * ‖L‖ ^ 2 * u x := by
      rw [← Finset.mul_sum]
      have h1 := sum_inner_stdBasis_sq_le L (v x)
      have h2 : ‖v x‖ ^ 2 ≤ u x := by dsimp only [u]; linarith
      have h3 : ‖L‖ ^ 2 * ‖v x‖ ^ 2 ≤ ‖L‖ ^ 2 * u x := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      linarith
    have hterm2 : (∑ i : Fin n, 2 * ⟪L (stdBasis i), v x⟫_ℝ ^ 2) / (u x) ^ 2 ≤
        2 * ‖L‖ ^ 2 / u x := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (hu_pos x)) (hu_pos x)]
      nlinarith [hu_pos x]
    dsimp only [g, trGram]
    rw [sub_div]
    linarith
  -- Integration by parts on `∫ ‖ψ x‖² * ∂_i F_i(x) = - ∫ (2 ⟪ψ x, ∂_i ψ x⟫_ℝ) * F_i(x)`.
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : Vec n => ‖ψ x‖ ^ 2) := by
    have heq : (fun x : Vec n => ‖ψ x‖ ^ 2) = fun x => ⟪ψ x, ψ x⟫_ℝ := by
      ext x; exact (real_inner_self_eq_norm_sq (ψ x)).symm
    rw [heq]; exact hψ.inner ℝ hψ
  have hnorm_sq_cs : HasCompactSupport (fun x : Vec n => ‖ψ x‖ ^ 2) :=
    hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hdu_cont : ∀ i : Fin n, Continuous (fun x : Vec n => fderiv ℝ ψ x (stdBasis i)) := fun i =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hibp_coord : ∀ i : Fin n,
      ∫ x : Vec n, ‖ψ x‖ ^ 2 * fderiv ℝ (F i) x (stdBasis i) =
        -∫ x : Vec n, (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x := fun i => by
    have hdnorm_cont : Continuous (fun x => fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x (stdBasis i)) :=
      (hnorm_sq_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdnorm_cs : HasCompactSupport (fun x => fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x (stdBasis i)) :=
      (hnorm_sq_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Vec n →L[ℝ] ℝ => T (stdBasis i)) (by simp)
    have hdF_cont : Continuous (fun x => fderiv ℝ (F i) x (stdBasis i)) :=
      ((hF_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => ‖ψ y‖ ^ 2) (g := F i) (v := stdBasis i)
      ((hdnorm_cont.mul (hF_cd i).continuous).integrable_of_hasCompactSupport hdnorm_cs.mul_right)
      ((hnorm_sq_cd.continuous.mul hdF_cont).integrable_of_hasCompactSupport hnorm_sq_cs.mul_right)
      ((hnorm_sq_cd.continuous.mul (hF_cd i).continuous).integrable_of_hasCompactSupport hnorm_sq_cs.mul_right)
      (fun x _ => hnorm_sq_cd.differentiable (by simp) x)
      (fun x _ => (hF_cd i).differentiable (by simp) x)
    rw [hibp]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hfd : HasFDerivAt (fun y : Vec n => ‖ψ y‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (ψ x)).comp (fderiv ℝ ψ x))) x := by
      have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ (ψ x)) (ψ x) := by
        have h := (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) (ψ x)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) (ψ x))
        have heq : (fun w : ℂ => ⟪id w, id w⟫_ℝ) = fun w => ‖w‖ ^ 2 := by ext w; exact real_inner_self_eq_norm_sq w
        rw [heq] at h
        convert h using 1; ext w; simp [innerSL_apply_apply, real_inner_comm]; ring
      have hc := h1.comp x (hψ.differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt (fun y : Vec n => ‖ψ y‖ ^ 2) _ x at hc
      convert hc using 1; ext w; simp [_root_.smul_apply]
    rw [hfd.fderiv]
    simp [ContinuousLinearMap.comp_apply, _root_.smul_apply, innerSL_apply_apply]
  -- Pointwise bound on `-∑ i, (2 ⟪ψ x, ∂_i ψ x⟫_ℝ) F_i(x)`.
  have hcross_pt : ∀ x : Vec n,
      -(∑ i : Fin n, (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x) ≤
        2 * (‖ψ x‖ / Real.sqrt (u x)) *
          Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := fun x => by
    have hsum_eq : ∑ i : Fin n, (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x =
        (2 / u x) * ((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ) := by
      dsimp only [F, gradRe, gradIm]
      simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hin : ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ =
          (ψ x).re * (fderiv ℝ ψ x (stdBasis i)).re + (ψ x).im * (fderiv ℝ ψ x (stdBasis i)).im := by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hin]; ring
    rw [hsum_eq]
    have hcs1 : |((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)| ≤
        ‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) * ‖v x‖ := by
      have htri : |((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)| ≤
          |(ψ x).re| * ‖L (gradRe ψ x)‖ * ‖v x‖ + |(ψ x).im| * ‖L (gradIm ψ x)‖ * ‖v x‖ := by
        calc |((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)|
            ≤ |(ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ| + |(ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ| := abs_add_le _ _
          _ = |(ψ x).re| * |⟪L (gradRe ψ x), v x⟫_ℝ| + |(ψ x).im| * |⟪L (gradIm ψ x), v x⟫_ℝ| := by
              rw [abs_mul, abs_mul]
          _ ≤ |(ψ x).re| * (‖L (gradRe ψ x)‖ * ‖v x‖) + |(ψ x).im| * (‖L (gradIm ψ x)‖ * ‖v x‖) := by
              gcongr <;> exact abs_real_inner_le_norm _ _
          _ = _ := by ring
      have hcs2 : |(ψ x).re| * ‖L (gradRe ψ x)‖ + |(ψ x).im| * ‖L (gradIm ψ x)‖ ≤
          ‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by
        have hsq : (|(ψ x).re| * ‖L (gradRe ψ x)‖ + |(ψ x).im| * ‖L (gradIm ψ x)‖) ^ 2 ≤
            (‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
          have hlag : ((ψ x).re ^ 2 + (ψ x).im ^ 2) * (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) -
              (|(ψ x).re| * ‖L (gradRe ψ x)‖ + |(ψ x).im| * ‖L (gradIm ψ x)‖) ^ 2 =
              (|(ψ x).re| * ‖L (gradIm ψ x)‖ - |(ψ x).im| * ‖L (gradRe ψ x)‖) ^ 2 := by
            have hr : |(ψ x).re| ^ 2 = (ψ x).re ^ 2 := sq_abs _
            have hi : |(ψ x).im| ^ 2 = (ψ x).im ^ 2 := sq_abs _
            nlinarith
          nlinarith [sq_nonneg (|(ψ x).re| * ‖L (gradIm ψ x)‖ - |(ψ x).im| * ‖L (gradRe ψ x)‖)]
        exact le_of_sq_le_sq hsq (by positivity)
      calc |((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)|
          ≤ (|(ψ x).re| * ‖L (gradRe ψ x)‖ + |(ψ x).im| * ‖L (gradIm ψ x)‖) * ‖v x‖ := by linarith
        _ ≤ (‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2)) * ‖v x‖ :=
            mul_le_mul_of_nonneg_right hcs2 (norm_nonneg _)
    have hv_le : ‖v x‖ / u x ≤ 1 / Real.sqrt (u x) := by
      have hsq : ‖v x‖ ≤ Real.sqrt (u x) :=
        (Real.le_sqrt (norm_nonneg _) (hu_pos x).le).2 (by dsimp only [u]; linarith)
      rw [div_le_div_iff₀ (hu_pos x) (Real.sqrt_pos.2 (hu_pos x)), one_mul]
      calc ‖v x‖ * Real.sqrt (u x) ≤ Real.sqrt (u x) * Real.sqrt (u x) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
        _ = u x := Real.mul_self_sqrt (hu_pos x).le
    have hneg : -((2 / u x) * ((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)) ≤
        (2 / u x) * |((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)| := by
      have h1 := neg_le_abs ((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ)
      have h2 : 0 ≤ 2 / u x := div_nonneg (by norm_num) (hu_pos x).le
      nlinarith
    calc -((2 / u x) * ((ψ x).re * ⟪L (gradRe ψ x), v x⟫_ℝ + (ψ x).im * ⟪L (gradIm ψ x), v x⟫_ℝ))
        ≤ (2 / u x) * (‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) * ‖v x‖) :=
          hneg.trans (mul_le_mul_of_nonneg_left hcs1 (div_nonneg (by norm_num) (hu_pos x).le))
      _ = 2 * ‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) * (‖v x‖ / u x) := by ring
      _ ≤ 2 * ‖ψ x‖ * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) * (1 / Real.sqrt (u x)) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = 2 * (‖ψ x‖ / Real.sqrt (u x)) * Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by ring
  -- Integrate and apply Cauchy–Schwarz (`AM-GM` with optimal `t > 0` avoids `MemLp` boilerplate!).
  have hcont_lhs : Continuous (fun x : Vec n => ‖ψ x‖ ^ 2 / u x) :=
    hnorm_sq_cd.continuous.div hu_cd.continuous fun x => (hu_pos x).ne'
  have hint_lhs : Integrable (fun x : Vec n => ‖ψ x‖ ^ 2 / u x) volume :=
    hcont_lhs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hnorm_sq_cs.isCompact fun x hx => by
        rw [Function.mem_support] at hx; by_contra hnot
        have h0 : ‖ψ x‖ ^ 2 = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
        exact hx (by simp [h0]))
  have hcont_gradR : Continuous (fun x : Vec n => gradRe ψ x) :=
    continuous_finsetSum _ fun i _ => (Complex.continuous_re.comp (hdu_cont i)).smul continuous_const
  have hcont_gradI : Continuous (fun x : Vec n => gradIm ψ x) :=
    continuous_finsetSum _ fun i _ => (Complex.continuous_im.comp (hdu_cont i)).smul continuous_const
  have hcont_rhs : Continuous (fun x : Vec n => ‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) :=
    ((L.continuous.comp hcont_gradR).norm.pow 2).add ((L.continuous.comp hcont_gradI).norm.pow 2)
  have hint_rhs : Integrable (fun x : Vec n => ‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) volume :=
    hcont_rhs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)).isCompact fun x hx => by
        rw [Function.mem_support] at hx; by_contra hnot
        have h0 : fderiv ℝ ψ x = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
        exact hx (by simp [gradRe, gradIm, h0]))
  have hint_div_i : ∀ i : Fin n, Integrable (fun x : Vec n => ‖ψ x‖ ^ 2 * fderiv ℝ (F i) x (stdBasis i)) volume :=
    fun i => (hnorm_sq_cd.continuous.mul (((hF_cd i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hnorm_sq_cs.mul_right
  have hint_cross_i : ∀ i : Fin n, Integrable (fun x : Vec n => (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x) volume :=
    fun i => ((continuous_const.mul (hψ.continuous.inner (hdu_cont i))).mul (hF_cd i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        rw [Function.mem_support] at hx; by_contra hnot
        have h0 : ψ x = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
        exact hx (by simp [h0]))
  -- AM-GM: `2 a b ≤ (g/2) a² + (2/g) b²` pointwise! (Even cleaner than Cauchy–Schwarz!)
  have hamgm : ∀ x : Vec n,
      g * (‖ψ x‖ ^ 2 / u x) ≤
        (g / 2) * (‖ψ x‖ ^ 2 / u x) + (2 / g) * (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) +
          (∑ i : Fin n, ‖ψ x‖ ^ 2 * fderiv ℝ (F i) x (stdBasis i) +
            ∑ i : Fin n, (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x) := fun x => by
    have h1 : g * (‖ψ x‖ ^ 2 / u x) ≤ ∑ i : Fin n, ‖ψ x‖ ^ 2 * fderiv ℝ (F i) x (stdBasis i) := by
      rw [← Finset.mul_sum]
      calc g * (‖ψ x‖ ^ 2 / u x) = ‖ψ x‖ ^ 2 * (g / u x) := by ring
        _ ≤ ‖ψ x‖ ^ 2 * ∑ i : Fin n, fderiv ℝ (F i) x (stdBasis i) :=
            mul_le_mul_of_nonneg_left (hdiv_ge x) (sq_nonneg _)
    have h2 := hcross_pt x
    set a : ℝ := ‖ψ x‖ / Real.sqrt (u x)
    set b_val : ℝ := Real.sqrt (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2)
    have ha2 : a ^ 2 = ‖ψ x‖ ^ 2 / u x := by
      dsimp only [a]; rw [div_pow, Real.sq_sqrt (hu_pos x).le]
    have hb2 : b_val ^ 2 = ‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsq : 0 ≤ (Real.sqrt (g / 2) * a - Real.sqrt (2 / g) * b_val) ^ 2 := sq_nonneg _
    have hprod_rt : Real.sqrt (g / 2) * Real.sqrt (2 / g) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1' : g / 2 * (2 / g) = 1 := by field_simp [hg.ne']
      rw [h1', Real.sqrt_one]
    have hab : 2 * a * b_val ≤ (g / 2) * a ^ 2 + (2 / g) * b_val ^ 2 := by
      have hexp : (Real.sqrt (g / 2) * a - Real.sqrt (2 / g) * b_val) ^ 2 =
          (g / 2) * a ^ 2 - 2 * (Real.sqrt (g / 2) * Real.sqrt (2 / g)) * a * b_val + (2 / g) * b_val ^ 2 := by
        have h1' : Real.sqrt (g / 2) ^ 2 = g / 2 := Real.sq_sqrt (by positivity)
        have h2' : Real.sqrt (2 / g) ^ 2 = 2 / g := Real.sq_sqrt (by positivity)
        nlinarith
      rw [hprod_rt] at hexp
      linarith
    rw [ha2, hb2] at hab
    linarith
  have hIBP_zero : ∫ x : Vec n, (∑ i : Fin n, ‖ψ x‖ ^ 2 * fderiv ℝ (F i) x (stdBasis i) +
      ∑ i : Fin n, (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x) = 0 := by
    rw [integral_add (integrable_finsetSum _ fun i _ => hint_div_i i)
      (integrable_finsetSum _ fun i _ => hint_cross_i i),
      integral_finsetSum _ fun i _ => hint_div_i i,
      integral_finsetSum _ fun i _ => hint_cross_i i]
    simp_rw [hibp_coord]
    simp
  have hint_pair1 : Integrable (fun x : Vec n =>
      (g / 2) * (‖ψ x‖ ^ 2 / u x) + (2 / g) * (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2)) volume :=
    (hint_lhs.const_mul (g / 2)).add (hint_rhs.const_mul (2 / g))
  have hint_pair2 : Integrable (fun x : Vec n =>
      ∑ i : Fin n, ‖ψ x‖ ^ 2 * fderiv ℝ (F i) x (stdBasis i) +
        ∑ i : Fin n, (2 * ⟪ψ x, fderiv ℝ ψ x (stdBasis i)⟫_ℝ) * F i x) volume :=
    (integrable_finsetSum _ fun i _ => hint_div_i i).add (integrable_finsetSum _ fun i _ => hint_cross_i i)
  have hint_main := integral_mono (hint_lhs.const_mul g) (hint_pair1.add hint_pair2) hamgm
  simp only [Pi.add_apply] at hint_main
  rw [integral_add hint_pair1 hint_pair2, hIBP_zero, add_zero,
    integral_add (hint_lhs.const_mul (g / 2)) (hint_rhs.const_mul (2 / g)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_main
  have hhalf : (g / 2) * ∫ x : Vec n, ‖ψ x‖ ^ 2 / u x ≤
      (2 / g) * ∫ x : Vec n, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by linarith
  have hdiv := (le_div_iff₀' (show 0 < g / 2 by positivity)).2 hhalf
  calc ∫ x : Vec n, ‖ψ x‖ ^ 2 / u x
      ≤ ((2 / g) * ∫ x : Vec n, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2)) / (g / 2) := hdiv
    _ = (4 / g ^ 2) * ∫ x : Vec n, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by
        field_simp [hg.ne']; ring

/-- **Paper II, Lemma 8.6(i) (`lem:hardy(i)`), finite-dimensional core Hardy inequality**:
for any linear map `L : Vec n →L[ℝ] H` into a real inner product space `H`, any shift `b : H`,
and gap `g := trGram L - 2 ‖L‖² > 0`, every `ψ ∈ C¹_c(ℝ^n; ℂ)` satisfies
`Integrable (fun x => ‖ψ x‖² / ‖L x + b‖²) volume` and
`∫ ‖ψ x‖² / ‖L x + b‖² ≤ (4 / g²) ∫ (‖L (gradRe ψ)‖² + ‖L (gradIm ψ)‖²)`,
completely independent of the shift `b`. -/
theorem lem_hardy_i_fin_dim {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) (b : H)
    (hg : 0 < trGram L - 2 * ‖L‖ ^ 2)
    {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    Integrable (fun x : Vec n => ‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) volume ∧
    ∫ x : Vec n, ‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2 ≤
      (4 / (trGram L - 2 * ‖L‖ ^ 2) ^ 2) *
        ∫ x : Vec n, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by
  set g : ℝ := trGram L - 2 * ‖L‖ ^ 2
  set R : ℝ := (4 / g ^ 2) * ∫ x : Vec n, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2)
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  -- `{x | L x + b = 0}` has Lebesgue measure zero because `g > 0` implies `L ≠ 0`, so `ker L ≠ ⊤`.
  have hzero_null : ∀ᵐ x : Vec n, L x + b ≠ 0 := by
    have hL_ne : L ≠ 0 := by
      intro h0
      have htr : trGram L = 0 := by simp [trGram, h0]
      have hn : ‖L‖ = 0 := by simp [h0]
      dsimp only [g] at hg
      rw [htr, hn] at hg
      norm_num at hg
    have hker_ne : LinearMap.ker L.toLinearMap ≠ ⊤ := by
      intro htop
      apply hL_ne
      ext x
      have hx : x ∈ LinearMap.ker L.toLinearMap := by rw [htop]; trivial
      exact hx
    have hvol_ker : (volume : Measure (Vec n)) (LinearMap.ker L.toLinearMap : Set (Vec n)) = 0 :=
      Measure.addHaar_submodule volume (LinearMap.ker L.toLinearMap) hker_ne
    rw [ae_iff]
    simp only [Classical.not_not]
    by_cases hex : ∃ x₀ : Vec n, L x₀ + b = 0
    · obtain ⟨x₀, hx₀⟩ := hex
      have hset : {x : Vec n | L x + b = 0} = (fun x : Vec n => x - x₀) ⁻¹' (LinearMap.ker L.toLinearMap : Set (Vec n)) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, map_sub]
        constructor
        · intro hx
          have : L x - L x₀ = (L x + b) - (L x₀ + b) := by abel
          rw [this, hx, hx₀, sub_self]
        · intro hx
          have : L x + b = (L x - L x₀) + (L x₀ + b) := by abel
          rw [this, hx, hx₀, add_zero]
      rw [hset]
      have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure (Vec n)) x₀
      rw [← hmp.measure_preimage (LinearMap.ker L.toLinearMap).closed_of_finiteDimensional.measurableSet.nullMeasurableSet] at hvol_ker
      exact hvol_ker
    · push Not at hex
      have hset : {x : Vec n | L x + b = 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 hex
      rw [hset, measure_empty]
  -- Monotone convergence along `ε_k = 1 / (k + 1) ↓ 0`.
  let f : ℕ → Vec n → ℝ≥0∞ := fun k x => ENNReal.ofReal (‖ψ x‖ ^ 2 / (‖L x + b‖ ^ 2 + 1 / ((k : ℝ) + 1)))
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k =>
    ENNReal.measurable_ofReal.comp
      ((hψ.continuous.norm.pow 2).measurable.div
        (((L.continuous.add continuous_const).norm.pow 2).add continuous_const).measurable)
  have hf_mono : Monotone f := fun j k hjk x => by
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
    linarith
  have hlim_ae : ∀ᵐ x : Vec n,
      (⨆ k : ℕ, f k x) = ENNReal.ofReal (‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) := by
    filter_upwards [hzero_null] with x hx
    have hv_pos : 0 < ‖L x + b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    have htend : Tendsto (fun k : ℕ => ‖ψ x‖ ^ 2 / (‖L x + b‖ ^ 2 + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hden : Tendsto (fun k : ℕ => ‖L x + b‖ ^ 2 + 1 / ((k : ℝ) + 1))
          atTop (𝓝 (‖L x + b‖ ^ 2 + 0)) := tendsto_const_nhds.add h1
      have hq := (tendsto_const_nhds (x := ‖ψ x‖ ^ 2)).div hden (by linarith)
      rw [add_zero] at hq
      exact hq
    have htend_e : Tendsto (fun k : ℕ => f k x) atTop (𝓝 (ENNReal.ofReal (‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp htend
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun j k hjk => hf_mono hjk x)) htend_e
  have hlint_le : ∫⁻ x : Vec n, ENNReal.ofReal (‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) ≤ ENNReal.ofReal R := by
    rw [← lintegral_congr_ae hlim_ae, lintegral_iSup hf_meas hf_mono]
    refine iSup_le fun k => ?_
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hcont_k : Continuous (fun x : Vec n => ‖ψ x‖ ^ 2 / (‖L x + b‖ ^ 2 + 1 / ((k : ℝ) + 1))) :=
      (hψ.continuous.norm.pow 2).div (((L.continuous.add continuous_const).norm.pow 2).add continuous_const)
        fun x => by positivity
    have hint_k : Integrable (fun x : Vec n => ‖ψ x‖ ^ 2 / (‖L x + b‖ ^ 2 + 1 / ((k : ℝ) + 1))) volume :=
      hcont_k.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          rw [Function.mem_support] at hx; by_contra hnot
          have h0 : ψ x = 0 := by
            by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
          exact hx (by simp [h0]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (lem_hardy_i_eps L b hg hε hψ hcs)
  have hmeas_lim : AEStronglyMeasurable (fun x : Vec n => ‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) volume :=
    ((hψ.continuous.norm.pow 2).measurable.div
      ((L.continuous.add continuous_const).norm.pow 2).measurable).aestronglyMeasurable
  have hint_lim : Integrable (fun x : Vec n => ‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) volume := by
    refine ⟨hmeas_lim, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x : Vec n => ‖‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2‖ₑ) =
        fun x => ENNReal.ofReal (‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) := by
      ext x
      rw [Real.enorm_eq_ofReal (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_lim, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lim (ae_of_all _ fun _ => by positivity)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 hlint_le

end PauliFierzUV.PaperII
