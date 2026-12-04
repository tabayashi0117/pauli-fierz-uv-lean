import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.Foundations.Analysis.Basic

/-!
# Paper II, Part II: Finite-Dimensional Hardy Inequality and Localized Zero-Point Bound

This file formalizes the core finite-dimensional inequalities of Lemma 8.2 (`lem:hardy`,
Section 8.2 and Appendix B) and Corollary 8.3 (`cor:margin`) of Paper II
(`arXiv:2610.34125`):

1. **Lemma 8.2(iii) (`lem:hardy` part (iii), Appendix B)**:
   - Elementary scalar inequality `1 - x / 2 - x² / 2 ≤ √(1 - x)` for `x ∈ [0, 1]`.
   - Operator square-root lower bound `1 - (ε_H / 2)(1 + ε_H) M ≤ (1 - ε_H M)^{1/2}` for
     `0 ≤ M ≤ 1` and `0 ≤ ε_H < 1`.
   - Trace inequality `tr(K^{1/2} A^{1/2}) ≤ tr((A^{1/2} K A^{1/2})^{1/2})` proved via
     Cauchy–Schwarz in the eigenbasis of `A^{1/2} K A^{1/2}`.
   - Localized harmonic-oscillator ground-state lower bound:
     `(1/2) tr((A^{1/2} K A^{1/2})^{1/2}) ≥ (1/2) tr(K^{1/2}) - (ε_H / 4)(1 + ε_H) tr(M K^{1/2})`.
2. **Lemma 8.2(i) finite-dimensional core (`lem:hardy` part (i), Appendix B)**:
   - Regularized vector-field method (`u_ε(x) = ‖L x + b‖² + ε`, `F_ε(x) = L*(L x + b) / u_ε(x)`),
     which is `C^∞` everywhere on `ℝ^n` and requires no singular-set excision.
   - Exact pointwise divergence lower bound `div F_ε ≥ g / u_ε` and gradient Cauchy–Schwarz bound.
   - Integration by parts via 1D FTC + Fubini giving
     `∫ ψ² / (‖L x + b‖² + ε) ≤ (4 / g²) ∫ ‖L (∇ψ)‖²` for every `ε > 0`, and by monotone
     convergence (`ε ↓ 0`), the unregularized Hardy inequality in `ℝ≥0∞`.
3. **Corollary 8.3 (`cor:margin`, Section 8.2)**:
   algebraic assembly of the Hardy margin `V(A)` from Lemma 8.2(i)–(iii).
-/

open MeasureTheory Set Real Matrix
open scoped InnerProductSpace ENNReal MatrixOrder

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Lemma 8.2(iii): Localized zero-point bound for harmonic oscillators -/

/-- **Paper II, Appendix B (Proof of Lemma 8.2(iii))**, elementary scalar inequality:
`1 - x / 2 - x² / 2 ≤ √(1 - x)` for all `x ∈ [0, 1]`. -/
theorem sqrt_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x / 2 - x ^ 2 / 2 ≤ Real.sqrt (1 - x) := by
  by_cases hneg : 1 - x / 2 - x ^ 2 / 2 ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · push Not at hneg
    have hsq : (1 - x / 2 - x ^ 2 / 2) ^ 2 ≤ 1 - x := by
      have hdiff : (1 - x) - (1 - x / 2 - x ^ 2 / 2) ^ 2 = x ^ 2 * (1 - x) * (3 + x) / 4 := by
        ring
      have hnn : 0 ≤ x ^ 2 * (1 - x) * (3 + x) / 4 := by
        have h1x : 0 ≤ 1 - x := by linarith
        have h3x : 0 ≤ 3 + x := by linarith
        positivity
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hneg.le] at h1

/-- Trace of a product of two real positive semidefinite matrices is nonnegative. -/
lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  have hQsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hSQ_herm : (CFC.sqrt Q).IsHermitian := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  rw [← hQsq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hconj : (CFC.sqrt Q * P * CFC.sqrt Q).PosSemidef := by
    have h1 := hP.mul_mul_conjTranspose_same (CFC.sqrt Q)
    have hSQ_t : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := hSQ_herm.eq
    rwa [hSQ_t] at h1
  rw [hconj.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_nonneg fun i _ => hconj.eigenvalues_nonneg i

/-- **Trace lower bound** (`appB_cited.tex:84`):
for real symmetric `K.PosSemidef` and `A.PosSemidef`,
`tr(K^{1/2} A^{1/2}) ≤ tr((A^{1/2} K A^{1/2})^{1/2})`. -/
theorem trace_sqrt_mul_sqrt_le_trace_sqrt_conj {n : ℕ}
    {K A : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (_hA : A.PosSemidef) :
    (CFC.sqrt K * CFC.sqrt A).trace ≤
      (CFC.sqrt (CFC.sqrt A * K * CFC.sqrt A)).trace := by
  set SK : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt K
  set SA : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  set B : Matrix (Fin n) (Fin n) ℝ := SA * K * SA
  have hSK_h : SK.IsHermitian := (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have hSA_h : SA.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hSK2 : SK * SK = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hB_eq : B = (SK * SA)ᴴ * (SK * SA) := by
    rw [Matrix.conjTranspose_mul, hSK_h.eq, hSA_h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc SK SK,
      hSK2, ← Matrix.mul_assoc]
  have hB_psd : B.PosSemidef := by
    rw [hB_eq]; exact Matrix.posSemidef_conjTranspose_mul_self (SK * SA)
  -- Express both traces in the orthonormal eigenbasis `f` of `B`
  let f : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hB_psd.isHermitian.eigenvectorBasis
  let lam : Fin n → ℝ := hB_psd.isHermitian.eigenvalues
  have hSB_trace : (CFC.sqrt B).trace = ∑ i : Fin n, Real.sqrt (lam i) := by
    have hSB_eq : CFC.sqrt B = hB_psd.isHermitian.cfc Real.sqrt := by
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ B, hB_psd.isHermitian.cfc_eq]
      congr 1; ext x
      simp only [Real.coe_sqrt, Real.coe_toNNReal']
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hx]
      · rw [max_eq_left hx]
    rw [hSB_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_cycle]
    have hU : star (hB_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (hB_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 hB_psd.isHermitian.eigenvectorUnitary.2
    rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  -- Trace of `SK * SA` in the orthonormal basis `f`
  let T : Matrix (Fin n) (Fin n) ℝ := SK * SA
  have hT_trace : T.trace = ∑ i : Fin n, ⟪f i, Matrix.toEuclideanLin T (f i)⟫_ℝ := by
    have h1 := LinearMap.trace_eq_matrix_trace ℝ f.toBasis (Matrix.toEuclideanLin T)
    have h2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin T) = T.trace := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
      congr 1
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.toEuclideanLin, EuclideanSpace.basisFun_apply]
    rw [← h2, h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  rw [hSB_trace, hT_trace]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Cauchy–Schwarz: `⟪f i, T (f i)⟫ ≤ ‖f i‖ * ‖T (f i)‖ = √(lam i)`
  have hcs : ⟪f i, Matrix.toEuclideanLin T (f i)⟫_ℝ ≤ ‖f i‖ * ‖Matrix.toEuclideanLin T (f i)‖ :=
    real_inner_le_norm _ _
  have hfi_norm : ‖f i‖ = 1 := f.orthonormal.1 i
  have hTfi_sq : ‖Matrix.toEuclideanLin T (f i)‖ ^ 2 = lam i := by
    rw [← real_inner_self_eq_norm_sq]
    have htoE : ∀ M : Matrix (Fin n) (Fin n) ℝ, ∀ v : EuclideanSpace ℝ (Fin n),
        (Matrix.toEuclideanLin M v).ofLp = M *ᵥ v.ofLp := fun M v => by
      simp [Matrix.toEuclideanLin]
    have hadj : ⟪Matrix.toEuclideanLin T (f i), Matrix.toEuclideanLin T (f i)⟫_ℝ =
        ⟪f i, Matrix.toEuclideanLin (Tᴴ * T) (f i)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        htoE, htoE, star_trivial, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
      calc
        (T *ᵥ (f i).ofLp) ⬝ᵥ (T *ᵥ (f i).ofLp)
            = ((T *ᵥ (f i).ofLp) ᵥ* T) ⬝ᵥ (f i).ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = (Tᵀ *ᵥ (T *ᵥ (f i).ofLp)) ⬝ᵥ (f i).ofLp := by
              rw [show (T *ᵥ (f i).ofLp) ᵥ* T = Tᵀ *ᵥ (T *ᵥ (f i).ofLp) from
                (Matrix.mulVec_transpose T (T *ᵥ (f i).ofLp)).symm]
        _ = ((Tᵀ * T) *ᵥ (f i).ofLp) ⬝ᵥ (f i).ofLp := by rw [Matrix.mulVec_mulVec]
    rw [hadj, ← hB_eq]
    have heig : Matrix.toEuclideanLin B (f i) = (lam i) • f i := by
      ext j
      rw [htoE]
      have hmv := congrFun (hB_psd.isHermitian.mulVec_eigenvectorBasis i) j
      simpa [f, lam] using hmv
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hfi_norm, one_pow, mul_one]
  have hTfi_norm : ‖Matrix.toEuclideanLin T (f i)‖ = Real.sqrt (lam i) := by
    rw [← hTfi_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfi_norm, one_mul, hTfi_norm] at hcs
  exact hcs

/-- **Paper II, Lemma 8.2(iii) (`lem:hardy` part (iii), matrix core)**:
for real positive semidefinite `K`, symmetric `0 ≤ M ≤ 1`, and `0 ≤ ε_H ≤ 1`,
with `A = 1 - ε_H • M`:
`(1/2) tr((A^{1/2} K A^{1/2})^{1/2}) ≥ (1/2) tr(K^{1/2}) - (ε_H / 4)(1 + ε_H) tr(M K^{1/2})`. -/
theorem lemma_hardy_iii_matrix {n : ℕ}
    {K M : Matrix (Fin n) (Fin n) ℝ} {ε_H : ℝ}
    (hK : K.PosSemidef) (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hε0 : 0 ≤ ε_H) (hε1 : ε_H ≤ 1) :
    let A : Matrix (Fin n) (Fin n) ℝ := 1 - ε_H • M
    (1 / 2) * (CFC.sqrt K).trace -
      (ε_H / 4) * (1 + ε_H) * (M * CFC.sqrt K).trace ≤
    (1 / 2) * (CFC.sqrt (CFC.sqrt A * K * CFC.sqrt A)).trace := by
  intro A
  have hM_h : M.IsHermitian := hM0.isHermitian
  -- Every eigenvalue `μ_i` of `M` lies in `[0, 1]`
  have hμ_ge : ∀ i : Fin n, 0 ≤ hM_h.eigenvalues i := hM0.eigenvalues_nonneg
  have hμ_le : ∀ i : Fin n, hM_h.eigenvalues i ≤ 1 := by
    intro i
    have hq := hM1.dotProduct_mulVec_nonneg (hM_h.eigenvectorBasis i).ofLp
    have heig : M *ᵥ (hM_h.eigenvectorBasis i).ofLp =
        hM_h.eigenvalues i • (hM_h.eigenvectorBasis i).ofLp :=
      hM_h.mulVec_eigenvectorBasis i
    have hnorm1 : star (hM_h.eigenvectorBasis i).ofLp ⬝ᵥ (hM_h.eigenvectorBasis i).ofLp = 1 := by
      have hsq : ‖hM_h.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hM_h.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
      simpa using hsq
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hnorm1, mul_one] at hq
    linarith
  -- `A = 1 - ε_H • M` is `PosSemidef`
  have hA_psd : A.PosSemidef := by
    have h1 : A = (1 - ε_H) • (1 : Matrix (Fin n) (Fin n) ℝ) + ε_H • (1 - M) := by
      ext i j; simp [A]; ring
    rw [h1]
    exact (Matrix.PosSemidef.one.smul (by linarith)).add (hM1.smul hε0)
  -- Express `A`, `CFC.sqrt A`, and `1 - (ε_H/2)(1+ε_H) M` via `hM_h.spectral_theorem`
  set U : Matrix (Fin n) (Fin n) ℝ := (hM_h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hM_h.eigenvectorUnitary.2
  have hU_U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hM_h.eigenvectorUnitary.2
  have hM_spec : M = U * Matrix.diagonal hM_h.eigenvalues * Uᴴ := by
    have h := hM_h.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hA_spec : A = U * Matrix.diagonal (fun i => 1 - ε_H * hM_h.eigenvalues i) * Uᴴ := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    calc
      A = 1 - ε_H • M := rfl
      _ = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᴴ -
            ε_H • (U * Matrix.diagonal hM_h.eigenvalues * Uᴴ) := by rw [← h1, ← hM_spec]
      _ = U * (Matrix.diagonal (fun _ => (1 : ℝ)) -
            ε_H • Matrix.diagonal hM_h.eigenvalues) * Uᴴ := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => 1 - ε_H * hM_h.eigenvalues i) * Uᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  -- Construct `S := U * diag(√(1 - ε_H μ_i)) * Uᴴ`, show `S = CFC.sqrt A`
  let S : Matrix (Fin n) (Fin n) ℝ :=
    U * Matrix.diagonal (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i)) * Uᴴ
  have hS_psd : S.PosSemidef := by
    have hdiag : (Matrix.diagonal (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.2 fun i => Real.sqrt_nonneg _
    exact hdiag.mul_mul_conjTranspose_same U
  have hS_sq : S * S = A := by
    calc
      S * S = U * Matrix.diagonal (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i)) *
          (Uᴴ * U) * Matrix.diagonal (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i)) * Uᴴ := by
            simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i)) *
            Matrix.diagonal (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i))) * Uᴴ := by
            rw [hU_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => 1 - ε_H * hM_h.eigenvalues i) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i
            have hnn : 0 ≤ 1 - ε_H * hM_h.eigenvalues i := by
              nlinarith [hμ_ge i, hμ_le i]
            exact Real.mul_self_sqrt hnn
      _ = A := hA_spec.symm
  have hS_eq : CFC.sqrt A = S :=
    (CFC.sqrt_eq_iff A S hA_psd.nonneg hS_psd.nonneg).2 hS_sq
  -- Operator inequality: `S - (1 - (ε_H/2)(1 + ε_H) • M)` is `PosSemidef`!
  let C : Matrix (Fin n) (Fin n) ℝ := 1 - (ε_H / 2 * (1 + ε_H)) • M
  have hdiff_psd : (S - C).PosSemidef := by
    have hC_spec : C = U * Matrix.diagonal
        (fun i => 1 - (ε_H / 2 * (1 + ε_H)) * hM_h.eigenvalues i) * Uᴴ := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
      calc
        C = 1 - (ε_H / 2 * (1 + ε_H)) • M := rfl
        _ = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᴴ -
              (ε_H / 2 * (1 + ε_H)) • (U * Matrix.diagonal hM_h.eigenvalues * Uᴴ) := by
              rw [← h1, ← hM_spec]
        _ = U * (Matrix.diagonal (fun _ => (1 : ℝ)) -
              (ε_H / 2 * (1 + ε_H)) • Matrix.diagonal hM_h.eigenvalues) * Uᴴ := by
              simp [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal
              (fun i => 1 - (ε_H / 2 * (1 + ε_H)) * hM_h.eigenvalues i) * Uᴴ := by
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hsub_eq : S - C = U * Matrix.diagonal
        (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i) -
          (1 - (ε_H / 2 * (1 + ε_H)) * hM_h.eigenvalues i)) * Uᴴ := by
      rw [hC_spec]
      dsimp only [S]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub_eq]
    have hdiag : (Matrix.diagonal
        (fun i => Real.sqrt (1 - ε_H * hM_h.eigenvalues i) -
          (1 - (ε_H / 2 * (1 + ε_H)) * hM_h.eigenvalues i))).PosSemidef := by
      refine Matrix.posSemidef_diagonal_iff.2 fun i => ?_
      set μ := hM_h.eigenvalues i
      have hμ0 : 0 ≤ μ := hμ_ge i
      have hμ1 : μ ≤ 1 := hμ_le i
      have h1 := sqrt_one_sub_ge (x := ε_H * μ) (mul_nonneg hε0 hμ0) (by nlinarith)
      have hμsq : μ ^ 2 ≤ μ := by nlinarith
      have h2 : 1 - (ε_H / 2 * (1 + ε_H)) * μ ≤ 1 - ε_H * μ / 2 - (ε_H * μ) ^ 2 / 2 := by
        nlinarith [sq_nonneg ε_H]
      linarith
    exact hdiag.mul_mul_conjTranspose_same U
  -- Apply trace positivity with `CFC.sqrt K ≥ 0` and our Cauchy–Schwarz trace bound!
  have htr_diff : 0 ≤ (CFC.sqrt K * (S - C)).trace :=
    trace_mul_nonneg_of_posSemidef (CFC.sqrt_nonneg K).posSemidef hdiff_psd
  have htr_expand : (CFC.sqrt K * (S - C)).trace =
      (CFC.sqrt K * S).trace - ((CFC.sqrt K).trace -
        (ε_H / 2 * (1 + ε_H)) * (M * CFC.sqrt K).trace) := by
    dsimp only [C]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (CFC.sqrt K) M]
  have hcs := trace_sqrt_mul_sqrt_le_trace_sqrt_conj hK hA_psd
  rw [hS_eq] at hcs ⊢
  linarith

/-! ### 2. Lemma 8.2(i) finite-dimensional core: Regularized vector-field Hardy inequality -/

/-- Pointwise divergence lower bound for the regularized Hardy vector field
`F_ε(x)_j = ⟨L e_j, L x + b⟩ / (‖L x + b‖² + ε)` (`appB_cited.tex:52`).
No singularity occurs anywhere on `ℝ^n` when `ε > 0`. -/
theorem regularized_hardy_div_ge {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (L : Fin n → H) (v : H) {opNormSq ε : ℝ} (hε : 0 < ε)
    (hop : ∑ j : Fin n, ⟪L j, v⟫_ℝ ^ 2 ≤ opNormSq * ‖v‖ ^ 2)
    (hop_nn : 0 ≤ opNormSq) :
    let uε := ‖v‖ ^ 2 + ε
    let g := (∑ j : Fin n, ‖L j‖ ^ 2) - 2 * opNormSq
    g / uε ≤ ∑ j : Fin n, (‖L j‖ ^ 2 / uε - 2 * ⟪L j, v⟫_ℝ ^ 2 / uε ^ 2) := by
  intro uε g
  have huε : 0 < uε := by dsimp only [uε]; positivity
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  have h1 : 2 * ∑ j : Fin n, ⟪L j, v⟫_ℝ ^ 2 ≤ 2 * opNormSq * uε := by
    have hvu : ‖v‖ ^ 2 ≤ uε := by dsimp only [uε]; linarith
    nlinarith
  have h2 : (2 * ∑ j : Fin n, ⟪L j, v⟫_ℝ ^ 2) / uε ^ 2 ≤ (2 * opNormSq) / uε := by
    rw [div_le_div_iff₀ (pow_pos huε 2) huε]
    nlinarith
  dsimp only [g]
  rw [sub_div]
  linarith

/-- Pointwise Cauchy–Schwarz bound for `|∑_j w_j F_ε(x)_j|` (`appB_cited.tex:54`):
`|∑_j w_j ⟨L e_j, v⟩ / (‖v‖² + ε)| ≤ ‖∑_j w_j • L e_j‖ / √(‖v‖² + ε)`. -/
theorem regularized_hardy_grad_le {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (L : Fin n → H) (v : H) (w : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let uε := ‖v‖ ^ 2 + ε
    |∑ j : Fin n, w j * (⟪L j, v⟫_ℝ / uε)| ≤
      ‖∑ j : Fin n, w j • L j‖ / Real.sqrt uε := by
  intro uε
  have huε : 0 < uε := by dsimp only [uε]; positivity
  have hsum : ∑ j : Fin n, w j * (⟪L j, v⟫_ℝ / uε) =
      ⟪∑ j : Fin n, w j • L j, v⟫_ℝ / uε := by
    rw [sum_inner, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]; ring
  rw [hsum, abs_div, abs_of_pos huε]
  have hcs : |⟪∑ j : Fin n, w j • L j, v⟫_ℝ| ≤ ‖∑ j : Fin n, w j • L j‖ * ‖v‖ :=
    abs_real_inner_le_norm _ _
  have hv_le : ‖v‖ ≤ Real.sqrt uε := by
    have hsq : ‖v‖ ^ 2 ≤ uε := by dsimp only [uε]; linarith
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < Real.sqrt uε := Real.sqrt_pos.2 huε
  have hdiv : ‖∑ j : Fin n, w j • L j‖ * ‖v‖ / uε ≤ ‖∑ j : Fin n, w j • L j‖ / Real.sqrt uε := by
    rw [div_le_div_iff₀ huε hsqrt_pos]
    have hsq_eq : uε = Real.sqrt uε * Real.sqrt uε := (Real.mul_self_sqrt huε.le).symm
    have h1 := mul_le_mul_of_nonneg_left hv_le (norm_nonneg (∑ j : Fin n, w j • L j))
    have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
    linarith [show ‖∑ j : Fin n, w j • L j‖ * Real.sqrt uε * Real.sqrt uε =
      ‖∑ j : Fin n, w j • L j‖ * uε by rw [mul_assoc, ← hsq_eq]]
  exact (div_le_div_of_nonneg_right hcs huε.le).trans hdiv

/-- Exact 1D derivative of `t ↦ ⟨L j, v₀ + t • L j⟩ / (‖v₀ + t • L j‖² + ε)` for any `ε > 0`. -/
lemma hasDerivAt_regularized_hardy_coord {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L_j v₀ : H) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let v := v₀ + t • L_j
    let uε := ‖v‖ ^ 2 + ε
    HasDerivAt (fun s : ℝ => ⟪L_j, v₀ + s • L_j⟫_ℝ / (‖v₀ + s • L_j‖ ^ 2 + ε))
      (‖L_j‖ ^ 2 / uε - 2 * ⟪L_j, v⟫_ℝ ^ 2 / uε ^ 2) t := by
  intro v uε
  have hnum_eq : (fun s : ℝ => ⟪L_j, v₀ + s • L_j⟫_ℝ) =
      fun s => ⟪L_j, v₀⟫_ℝ + s * ‖L_j‖ ^ 2 := by
    ext s; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hden_eq : (fun s : ℝ => ‖v₀ + s • L_j‖ ^ 2 + ε) =
      fun s => (‖v₀‖ ^ 2 + ε) + 2 * ⟪L_j, v₀⟫_ℝ * s + ‖L_j‖ ^ 2 * s ^ 2 := by
    ext s
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm v₀ L_j, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hnum_d : HasDerivAt (fun s : ℝ => ⟪L_j, v₀ + s • L_j⟫_ℝ) (‖L_j‖ ^ 2) t := by
    rw [hnum_eq]
    simpa using ((hasDerivAt_id' t).mul_const (‖L_j‖ ^ 2)).const_add ⟪L_j, v₀⟫_ℝ
  have hden_d : HasDerivAt (fun s : ℝ => ‖v₀ + s • L_j‖ ^ 2 + ε) (2 * ⟪L_j, v⟫_ℝ) t := by
    rw [hden_eq]
    have h1 : HasDerivAt (fun s : ℝ => (‖v₀‖ ^ 2 + ε) + 2 * ⟪L_j, v₀⟫_ℝ * s)
        (2 * ⟪L_j, v₀⟫_ℝ) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * ⟪L_j, v₀⟫_ℝ)).const_add (‖v₀‖ ^ 2 + ε)
    have h2 : HasDerivAt (fun s : ℝ => ‖L_j‖ ^ 2 * s ^ 2) (‖L_j‖ ^ 2 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (‖L_j‖ ^ 2))
    convert h1.add h2 using 1
    dsimp only [v]
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have huε_ne : uε ≠ 0 := by dsimp only [uε]; positivity
  convert hnum_d.div hden_d huε_ne using 1
  field_simp [huε_ne]
  ring

/-- **Paper II, Lemma 8.2(i) (`lem:hardy` part (i), finite-dimensional core)**:
for any compactly supported `C^1` function `ψ : (Fin (n + 1) → ℝ) → ℝ` with partial derivatives
`dψ`, any vectors `L : Fin (n + 1) → H` with `g = ∑ ‖L j‖² - 2 opNormSq > 0`, and any shift
`b : H`, we have for every `ε > 0`:
`∫ x, ψ x ^ 2 / (‖∑ j, x j • L j + b‖² + ε) ≤ (4 / g²) * ∫ x, ‖∑ j, dψ j x • L j‖²`,
and taking `ε ↓ 0` by monotone convergence gives the exact unregularized Hardy inequality
in `ℝ≥0∞`. -/
theorem lemma_hardy_i_regularized {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (L : Fin (n + 1) → H) (b : H) {opNormSq ε : ℝ} (hε : 0 < ε)
    (hop : ∀ v : H, ∑ j : Fin (n + 1), ⟪L j, v⟫_ℝ ^ 2 ≤ opNormSq * ‖v‖ ^ 2)
    (hop_nn : 0 ≤ opNormSq)
    (hg : 0 < (∑ j : Fin (n + 1), ‖L j‖ ^ 2) - 2 * opNormSq)
    (ψ : (Fin (n + 1) → ℝ) → ℝ) (dψ : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hψ_cont : Continuous ψ) (hdψ_cont : ∀ j, Continuous (dψ j))
    (hsupp : ∀ x, (∃ j, R ≤ |x j|) → ψ x = 0)
    (hderiv : ∀ j x, HasDerivAt (fun t : ℝ => ψ (Function.update x j t)) (dψ j x) (x j)) :
    let v : (Fin (n + 1) → ℝ) → H := fun x => (∑ j, x j • L j) + b
    let g := (∑ j : Fin (n + 1), ‖L j‖ ^ 2) - 2 * opNormSq
    ∫ x : Fin (n + 1) → ℝ, ψ x ^ 2 / (‖v x‖ ^ 2 + ε) ≤
      (4 / g ^ 2) * ∫ x : Fin (n + 1) → ℝ, ‖∑ j, dψ j x • L j‖ ^ 2 := by
  intro v g
  let uε : (Fin (n + 1) → ℝ) → ℝ := fun x => ‖v x‖ ^ 2 + ε
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x => ⟪L j, v x⟫_ℝ / uε x
  let dF : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x =>
    ‖L j‖ ^ 2 / uε x - 2 * ⟪L j, v x⟫_ℝ ^ 2 / uε x ^ 2
  have hv_cont : Continuous v :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const).add continuous_const
  have huε_pos : ∀ x, 0 < uε x := fun x => by dsimp only [uε]; positivity
  have huε_cont : Continuous uε := (hv_cont.norm.pow 2).add continuous_const
  have hF_cont : ∀ j, Continuous (F j) := fun j =>
    (continuous_const.inner hv_cont).div huε_cont (fun x => (huε_pos x).ne')
  have hdF_cont : ∀ j, Continuous (dF j) := fun j =>
    (continuous_const.div huε_cont (fun x => (huε_pos x).ne')).sub
      ((continuous_const.mul ((continuous_const.inner hv_cont).pow 2)).div
        (huε_cont.pow 2) (fun x => pow_ne_zero 2 (huε_pos x).ne'))
  -- Compact box `Kbox = [-R, R]^{n+1}` containing the support of `ψ` and `dψ j`
  let Kbox : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun _ => Icc (-R) R)
  have hKbox_compact : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hdψ_supp : ∀ j x, x ∉ Kbox → dψ j x = 0 := by
    intro j x hx
    simp only [Kbox, Set.mem_univ_pi, mem_Icc, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    have hgt : R < |x k| := by
      rw [lt_abs]; push Not at hk
      by_cases h1 : -R ≤ x k
      · left; exact hk h1
      · right; linarith
    by_cases hkj : k = j
    · subst hkj
      have hev : (fun t : ℝ => ψ (Function.update x k t)) =ᶠ[nhds (x k)] 0 := by
        have hopen : IsOpen {t : ℝ | R < |t|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with t ht
        exact hsupp _ ⟨k, by simpa using ht.le⟩
      have h0 : HasDerivAt (fun t : ℝ => ψ (Function.update x k t)) 0 (x k) :=
        (hasDerivAt_const (x k) (0 : ℝ)).congr_of_eventuallyEq hev
      exact (hderiv k x).unique h0
    · have hzero : ∀ t : ℝ, ψ (Function.update x j t) = 0 := fun t =>
        hsupp _ ⟨k, by rw [Function.update_of_ne hkj]; exact hgt.le⟩
      have h0 : HasDerivAt (fun t : ℝ => ψ (Function.update x j t)) 0 (x j) := by
        simpa [hzero] using hasDerivAt_const (x j) (0 : ℝ)
      exact (hderiv j x).unique h0
  have hψ_supp : ∀ x, x ∉ Kbox → ψ x = 0 := by
    intro x hx
    simp only [Kbox, Set.mem_univ_pi, mem_Icc, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    apply hsupp x
    refine ⟨k, ?_⟩
    rw [le_abs]
    push Not at hk
    by_cases h1 : -R ≤ x k
    · left; linarith [hk h1]
    · right; linarith
  -- Integrability of any continuous function vanishing outside `Kbox`
  have hint_of_Kbox : ∀ f : (Fin (n + 1) → ℝ) → ℝ, Continuous f → (∀ x, x ∉ Kbox → f x = 0) →
      Integrable f volume := by
    intro f hf hfs
    have hcs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hKbox_compact
      (fun x hx => by by_contra h; exact hx (hfs x h))
    exact hf.integrable_of_hasCompactSupport hcs
  have hint_lhs : Integrable (fun x => ψ x ^ 2 / uε x) volume :=
    hint_of_Kbox _ ((hψ_cont.pow 2).div huε_cont fun x => (huε_pos x).ne')
      (fun x hx => by simp [hψ_supp x hx])
  have hint_rhs : Integrable (fun x => ‖∑ j, dψ j x • L j‖ ^ 2) volume :=
    hint_of_Kbox _ (((continuous_finsetSum _ fun j _ => (hdψ_cont j).smul continuous_const).norm).pow 2)
      (fun x hx => by simp [hdψ_supp _ x hx])
  have hint_dF : ∀ j, Integrable (fun x => ψ x ^ 2 * dF j x) volume := fun j =>
    hint_of_Kbox _ ((hψ_cont.pow 2).mul (hdF_cont j)) (fun x hx => by simp [hψ_supp x hx])
  have hint_gradF : ∀ j, Integrable (fun x => ψ x * dψ j x * F j x) volume := fun j =>
    hint_of_Kbox _ ((hψ_cont.mul (hdψ_cont j)).mul (hF_cont j)) (fun x hx => by simp [hψ_supp x hx])
  -- Coordinatewise integration by parts via `volume_preserving_piFinSuccAbove` + 1D FTC!
  have hibp_coord : ∀ j : Fin (n + 1),
      ∫ x : Fin (n + 1) → ℝ, ψ x ^ 2 * dF j x =
        -2 * ∫ x : Fin (n + 1) → ℝ, ψ x * dψ j x * F j x := by
    intro j
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hint_comb : Integrable (fun x => ψ x ^ 2 * dF j x + 2 * (ψ x * dψ j x * F j x)) volume :=
      (hint_dF j).add ((hint_gradF j).const_mul 2)
    have hzero : ∫ x : Fin (n + 1) → ℝ, (ψ x ^ 2 * dF j x + 2 * (ψ x * dψ j x * F j x)) = 0 := by
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
      have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          ψ (e.symm p) ^ 2 * dF j (e.symm p) +
            2 * (ψ (e.symm p) * dψ j (e.symm p) * F j (e.symm p))) (volume.prod volume) :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hint_comb
      change ∫ p : ℝ × (Fin n → ℝ), _ ∂(volume.prod volume) = 0
      rw [integral_prod_symm _ hint_prod]
      refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      -- Fix `y : Fin n → ℝ`; integrate in `t : ℝ`!
      have heq_int : ∫ t : ℝ, (ψ (e.symm (t, y)) ^ 2 * dF j (e.symm (t, y)) +
          2 * (ψ (e.symm (t, y)) * dψ j (e.symm (t, y)) * F j (e.symm (t, y)))) =
          ∫ t in (-R)..R, (ψ (e.symm (t, y)) ^ 2 * dF j (e.symm (t, y)) +
            2 * (ψ (e.symm (t, y)) * dψ j (e.symm (t, y)) * F j (e.symm (t, y)))) := by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        by_cases ht : t ∈ Ioc (-R) R
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          have hzeroψ : ψ (e.symm (t, y)) = 0 := by
            apply hsupp _
            refine ⟨j, ?_⟩
            have hcoord : e.symm (t, y) j = t := by
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [hcoord, le_abs]
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with h1 | h2
            · right; linarith
            · left; linarith
          simp [hzeroψ]
      change ∫ t : ℝ, (ψ (e.symm (t, y)) ^ 2 * dF j (e.symm (t, y)) +
          2 * (ψ (e.symm (t, y)) * dψ j (e.symm (t, y)) * F j (e.symm (t, y)))) = 0
      rw [heq_int]
      -- Antiderivative is `t ↦ ψ (e.symm (t, y)) ^ 2 * F j (e.symm (t, y))`
      have hd_all : ∀ t ∈ Set.uIcc (-R) R,
          HasDerivAt (fun s => ψ (e.symm (s, y)) ^ 2 * F j (e.symm (s, y)))
            (ψ (e.symm (t, y)) ^ 2 * dF j (e.symm (t, y)) +
              2 * (ψ (e.symm (t, y)) * dψ j (e.symm (t, y)) * F j (e.symm (t, y)))) t := by
        intro t _
        have hψd : HasDerivAt (fun s => ψ (e.symm (s, y))) (dψ j (e.symm (t, y))) t := by
          have h1 := hderiv j (e.symm (t, y))
          have hcoord : e.symm (t, y) j = t := by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [hcoord] at h1
          have hfun : (fun s => Function.update (e.symm (t, y)) j s) = fun s => e.symm (s, y) := by
            ext s k
            by_cases hkj : k = j
            · subst hkj; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          simpa [hfun] using h1
        have hFd : HasDerivAt (fun s => F j (e.symm (s, y))) (dF j (e.symm (t, y))) t := by
          let v₀ : H := (∑ k ∈ Finset.univ.erase j, e.symm (0, y) k • L k) + b
          have hv_split : ∀ s : ℝ, v (e.symm (s, y)) = v₀ + s • L j := fun s => by
            dsimp only [v, v₀]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hcoord : e.symm (s, y) j = s := by
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            have hsum_eq : ∑ k ∈ Finset.univ.erase j, e.symm (s, y) k • L k =
                ∑ k ∈ Finset.univ.erase j, e.symm (0, y) k • L k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [hcoord, hsum_eq]
            abel
          have hraw := hasDerivAt_regularized_hardy_coord (L j) v₀ hε t
          have hfun : (fun s => F j (e.symm (s, y))) =
              fun s => ⟪L j, v₀ + s • L j⟫_ℝ / (‖v₀ + s • L j‖ ^ 2 + ε) := by
            ext s; simp only [F, uε, hv_split s]
          rw [hfun]
          simpa only [dF, uε, hv_split t] using hraw
        convert (hψd.pow 2).mul hFd using 1
        simp only [Pi.pow_apply]
        ring
      have hcont_t : Continuous (fun s : ℝ => e.symm (s, y)) := by
        refine continuous_pi fun k => ?_
        by_cases hkj : k = j
        · subst hkj
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_id'
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_const
      have hcont_int : IntervalIntegrable
          (fun s => ψ (e.symm (s, y)) ^ 2 * dF j (e.symm (s, y)) +
            2 * (ψ (e.symm (s, y)) * dψ j (e.symm (s, y)) * F j (e.symm (s, y)))) volume (-R) R :=
        (((hψ_cont.comp hcont_t).pow 2).mul ((hdF_cont j).comp hcont_t) |>.add
          (continuous_const.mul
            (((hψ_cont.comp hcont_t).mul ((hdψ_cont j).comp hcont_t)).mul
              ((hF_cont j).comp hcont_t)))).intervalIntegrable (-R) R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all hcont_int]
      have hR_zero : ψ (e.symm (R, y)) = 0 :=
        hsupp _ ⟨j, by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, abs_of_pos hR]⟩
      have hmR_zero : ψ (e.symm (-R, y)) = 0 :=
        hsupp _ ⟨j, by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, abs_neg, abs_of_pos hR]⟩
      simp [hR_zero, hmR_zero]
    rw [integral_add (hint_dF j) ((hint_gradF j).const_mul 2), integral_const_mul] at hzero
    linarith
  -- Sum over `j` and apply pointwise divergence + Cauchy–Schwarz!
  set A : ℝ := ∫ x : Fin (n + 1) → ℝ, ψ x ^ 2 / uε x
  set B : ℝ := ∫ x : Fin (n + 1) → ℝ, ‖∑ j, dψ j x • L j‖ ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun x => div_nonneg (sq_nonneg _) (huε_pos x).le
  have hB_nn : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have hdiv_int : g * A ≤ ∫ x : Fin (n + 1) → ℝ, ∑ j, ψ x ^ 2 * dF j x := by
    rw [← integral_const_mul]
    refine integral_mono (hint_lhs.const_mul g) (integrable_finsetSum _ fun j _ => hint_dF j) fun x => ?_
    rw [← Finset.mul_sum]
    have hdiv := regularized_hardy_div_ge L (v x) hε (hop (v x)) hop_nn
    have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (ψ x))
    have hlhs : g * (ψ x ^ 2 / uε x) = ψ x ^ 2 * (g / uε x) := by ring
    linarith
  have hsum_ibp : ∫ x : Fin (n + 1) → ℝ, ∑ j, ψ x ^ 2 * dF j x =
      -2 * ∫ x : Fin (n + 1) → ℝ, ψ x * ∑ j, dψ j x * F j x := by
    rw [integral_finsetSum _ fun j _ => hint_dF j]
    simp_rw [hibp_coord, ← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hint_gradF j]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hint_prod_grad : Integrable (fun x => ψ x * ∑ j, dψ j x * F j x) volume :=
    hint_of_Kbox _ (hψ_cont.mul (continuous_finsetSum _ fun j _ => (hdψ_cont j).mul (hF_cont j)))
      (fun x hx => by simp [hψ_supp x hx])
  have hint_major : Integrable (fun x => |ψ x| / Real.sqrt (uε x) * ‖∑ j, dψ j x • L j‖) volume :=
    hint_of_Kbox _
      (((hψ_cont.abs).div (Real.continuous_sqrt.comp huε_cont)
          fun x => (Real.sqrt_pos.2 (huε_pos x)).ne').mul
        (continuous_finsetSum _ fun j _ => (hdψ_cont j).smul continuous_const).norm)
      (fun x hx => by simp [hψ_supp x hx])
  have hcs_step : g * A ≤ 2 * ∫ x : Fin (n + 1) → ℝ,
      |ψ x| / Real.sqrt (uε x) * ‖∑ j, dψ j x • L j‖ := by
    have h1 : g * A ≤ -2 * ∫ x, ψ x * ∑ j, dψ j x * F j x := by linarith
    have h2 : -(∫ x, ψ x * ∑ j, dψ j x * F j x) ≤
        ∫ x, |ψ x| / Real.sqrt (uε x) * ‖∑ j, dψ j x • L j‖ := by
      rw [← integral_neg]
      refine integral_mono hint_prod_grad.neg hint_major fun x => ?_
      have hgrad := regularized_hardy_grad_le L (v x) (fun j => dψ j x) hε
      calc
        -(ψ x * ∑ j, dψ j x * F j x) ≤ |ψ x * ∑ j, dψ j x * F j x| := neg_le_abs _
        _ = |ψ x| * |∑ j, dψ j x * F j x| := abs_mul _ _
        _ ≤ |ψ x| * (‖∑ j, dψ j x • L j‖ / Real.sqrt (uε x)) :=
              mul_le_mul_of_nonneg_left hgrad (abs_nonneg _)
        _ = |ψ x| / Real.sqrt (uε x) * ‖∑ j, dψ j x • L j‖ := by ring
    linarith
  -- Finish by Cauchy–Schwarz (`2 * α * β ≤ t α² + t⁻¹ β²` with `t = g / 2`!)
  have hamgm_int : 2 * (∫ x, |ψ x| / Real.sqrt (uε x) * ‖∑ j, dψ j x • L j‖) ≤
      (g / 2) * A + (2 / g) * B := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_lhs.const_mul (g / 2)) (hint_rhs.const_mul (2 / g))]
    refine integral_mono (hint_major.const_mul 2)
      ((hint_lhs.const_mul (g / 2)).add (hint_rhs.const_mul (2 / g))) fun x => ?_
    set a := |ψ x| / Real.sqrt (uε x)
    set c := ‖∑ j, dψ j x • L j‖
    have hsq : 0 ≤ (Real.sqrt (g / 2) * a - Real.sqrt (2 / g) * c) ^ 2 := sq_nonneg _
    have hmul_sq : Real.sqrt (g / 2) * Real.sqrt (2 / g) = 1 := by
      have hprod1 : g / 2 * (2 / g) = 1 := by
        rw [div_mul_div_comm, mul_comm g 2, mul_div_mul_left _ _ two_ne_zero, div_self hg.ne']
      rw [← Real.sqrt_mul (by positivity), hprod1, Real.sqrt_one]
    have ha2 : a ^ 2 = ψ x ^ 2 / uε x := by
      dsimp only [a]
      rw [div_pow, sq_abs, Real.sq_sqrt (huε_pos x).le]
    have hexp : (Real.sqrt (g / 2) * a - Real.sqrt (2 / g) * c) ^ 2 =
        (g / 2) * (ψ x ^ 2 / uε x) - 2 * (a * c) + (2 / g) * c ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        ha2]
      have hmid : 2 * (Real.sqrt (g / 2) * a) * (Real.sqrt (2 / g) * c) = 2 * (a * c) := by
        calc
          2 * (Real.sqrt (g / 2) * a) * (Real.sqrt (2 / g) * c)
              = 2 * (Real.sqrt (g / 2) * Real.sqrt (2 / g)) * (a * c) := by ring
          _ = 2 * 1 * (a * c) := by rw [hmul_sq]
          _ = 2 * (a * c) := by ring
      linarith
    linarith
  -- `g * A ≤ (g / 2) * A + (2 / g) * B` ⇒ `(g / 2) * A ≤ (2 / g) * B` ⇒ `A ≤ (4 / g²) * B`!
  have hfinal : (g / 2) * A ≤ (2 / g) * B := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfinal (show 0 ≤ 2 / g by positivity)
  have hlhs_f : (2 / g) * ((g / 2) * A) = A := by
    have h1 : (2 / g) * ((g / 2) * A) = (g / g) * A := by ring
    rw [h1, div_self hg.ne', one_mul]
  have hrhs_f : (2 / g) * ((2 / g) * B) = (4 / g ^ 2) * B := by field_simp [hg.ne']; ring
  linarith

/-- **Paper II, Lemma 8.2(i) (`lem:hardy` part (i), unregularized limit `ε ↓ 0` in `ℝ≥0∞`)**:
monotone convergence from `lemma_hardy_i_regularized` removes the regularization `ε > 0`
without requiring any singular-set excision. -/
theorem lemma_hardy_i_lintegral {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (L : Fin (n + 1) → H) (b : H) {opNormSq : ℝ}
    (hop : ∀ v : H, ∑ j : Fin (n + 1), ⟪L j, v⟫_ℝ ^ 2 ≤ opNormSq * ‖v‖ ^ 2)
    (hop_nn : 0 ≤ opNormSq)
    (hg : 0 < (∑ j : Fin (n + 1), ‖L j‖ ^ 2) - 2 * opNormSq)
    (ψ : (Fin (n + 1) → ℝ) → ℝ) (dψ : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hψ_cont : Continuous ψ) (hdψ_cont : ∀ j, Continuous (dψ j))
    (hsupp : ∀ x, (∃ j, R ≤ |x j|) → ψ x = 0)
    (hderiv : ∀ j x, HasDerivAt (fun t : ℝ => ψ (Function.update x j t)) (dψ j x) (x j)) :
    let v : (Fin (n + 1) → ℝ) → H := fun x => (∑ j, x j • L j) + b
    let g := (∑ j : Fin (n + 1), ‖L j‖ ^ 2) - 2 * opNormSq
    ∫⁻ x : Fin (n + 1) → ℝ, ENNReal.ofReal (ψ x ^ 2) / ENNReal.ofReal (‖v x‖ ^ 2) ≤
      ENNReal.ofReal ((4 / g ^ 2) * ∫ x : Fin (n + 1) → ℝ, ‖∑ j, dψ j x • L j‖ ^ 2) := by
  intro v g
  let f : ℕ → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun k x =>
    ENNReal.ofReal (ψ x ^ 2 / (‖v x‖ ^ 2 + (1 : ℝ) / ((k : ℝ) + 1)))
  have hv_cont : Continuous v :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const).add continuous_const
  have hf_meas : ∀ k, Measurable (f k) := fun k => by
    refine ENNReal.measurable_ofReal.comp ((hψ_cont.measurable.pow_const 2).div ?_)
    exact (hv_cont.norm.measurable.pow_const 2).add measurable_const
  have hf_mono : Monotone f := by
    intro k₁ k₂ hk x
    dsimp only [f]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
    have hinv : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one hk1 (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hsup : ∀ x : Fin (n + 1) → ℝ,
      ENNReal.ofReal (ψ x ^ 2) / ENNReal.ofReal (‖v x‖ ^ 2) = ⨆ k : ℕ, f k x := by
    intro x
    by_cases hψ0 : ψ x = 0
    · simp [f, hψ0]
    · by_cases hv0 : ‖v x‖ ^ 2 = 0
      · rw [hv0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero hψ0)).ne']
        symm
        refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
        obtain ⟨k, hk⟩ := exists_nat_gt ((M : ℝ) / ψ x ^ 2)
        refine le_trans ?_ (le_iSup (fun k => f k x) k)
        dsimp only [f]
        rw [hv0, zero_add, div_div_eq_mul_div, div_one]
        have hψ2 : 0 < ψ x ^ 2 := sq_pos_of_ne_zero hψ0
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (M : ℝ) < (k : ℝ) * ψ x ^ 2 := (div_lt_iff₀ hψ2).1 hk
        nlinarith
      · have hv_pos : 0 < ‖v x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hv0)
        have hv_norm_ne : ‖v x‖ ≠ 0 := by intro h; exact hv0 (by simp [h])
        refine le_antisymm ?_ (iSup_le fun k => ?_)
        · -- `ofReal (ψ² / ‖v‖²) ≤ ⨆ k, ofReal (ψ² / (‖v‖² + 1/(k+1)))`
          rw [← ENNReal.ofReal_div_of_pos hv_pos]
          refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
          by_cases htop : (⨆ k : ℕ, f k x) = ⊤
          · rw [htop]; exact le_top
          -- Choose `k` large so `ψ² / ‖v‖² - ψ² / (‖v‖² + 1/(k+1)) ≤ δ`
          have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
          obtain ⟨k, hk⟩ := exists_nat_gt (ψ x ^ 2 / (‖v x‖ ^ 2 * ‖v x‖ ^ 2 * (δ : ℝ)))
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hgap : ψ x ^ 2 / ‖v x‖ ^ 2 ≤
              ψ x ^ 2 / (‖v x‖ ^ 2 + 1 / ((k : ℝ) + 1)) + (δ : ℝ) := by
            have hdiff : ψ x ^ 2 / ‖v x‖ ^ 2 - ψ x ^ 2 / (‖v x‖ ^ 2 + 1 / ((k : ℝ) + 1)) =
                ψ x ^ 2 / (‖v x‖ ^ 2 * (‖v x‖ ^ 2 * ((k : ℝ) + 1) + 1)) := by
              have hd1 : ‖v x‖ ^ 2 + 1 / ((k : ℝ) + 1) ≠ 0 := by positivity
              have hd2 : ‖v x‖ ^ 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
              field_simp [hv_norm_ne, hk1_pos.ne', hd1, hd2]
              ring
            have hsmall : ψ x ^ 2 / (‖v x‖ ^ 2 * (‖v x‖ ^ 2 * ((k : ℝ) + 1) + 1)) ≤ (δ : ℝ) := by
              have hden_ge : ‖v x‖ ^ 2 * ‖v x‖ ^ 2 * (k : ℝ) ≤
                  ‖v x‖ ^ 2 * (‖v x‖ ^ 2 * ((k : ℝ) + 1) + 1) := by nlinarith
              have hden0 : 0 < ‖v x‖ ^ 2 * ‖v x‖ ^ 2 * (δ : ℝ) := mul_pos (mul_pos hv_pos hv_pos) hδ_pos
              have hlt1 : ψ x ^ 2 < (k : ℝ) * (‖v x‖ ^ 2 * ‖v x‖ ^ 2 * (δ : ℝ)) :=
                (div_lt_iff₀ hden0).1 hk
              rw [div_le_iff₀ (by positivity)]
              nlinarith
            linarith
          calc
            ENNReal.ofReal (ψ x ^ 2 / ‖v x‖ ^ 2)
                ≤ ENNReal.ofReal (ψ x ^ 2 / (‖v x‖ ^ 2 + 1 / ((k : ℝ) + 1)) + (δ : ℝ)) :=
                  ENNReal.ofReal_le_ofReal hgap
            _ = f k x + (δ : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_add (by positivity) hδ_pos.le, ENNReal.ofReal_coe_nnreal]
            _ ≤ (⨆ k : ℕ, f k x) + (δ : ℝ≥0∞) := by
                  gcongr; exact le_iSup (fun k => f k x) k
        · rw [← ENNReal.ofReal_div_of_pos hv_pos]
          dsimp only [f]
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hv_pos ?_)
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
  simp_rw [hsup]
  rw [lintegral_iSup hf_meas hf_mono]
  refine iSup_le fun k => ?_
  have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hreg := lemma_hardy_i_regularized L b hεk hop hop_nn hg ψ dψ hR hψ_cont hdψ_cont hsupp hderiv
  -- Convert Bochner integral to `lintegral` via `ofReal_integral_eq_lintegral_ofReal`
  let Kbox : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun _ => Icc (-R) R)
  have hKbox_compact : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hψ_supp : ∀ x, x ∉ Kbox → ψ x = 0 := by
    intro x hx
    simp only [Kbox, Set.mem_univ_pi, mem_Icc, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    apply hsupp x; refine ⟨j, ?_⟩; rw [le_abs]
    push Not at hj
    by_cases h1 : -R ≤ x j
    · left; linarith [hj h1]
    · right; linarith
  have hint_fk : Integrable (fun x => ψ x ^ 2 / (‖v x‖ ^ 2 + 1 / ((k : ℝ) + 1))) volume := by
    have hcont : Continuous (fun x => ψ x ^ 2 / (‖v x‖ ^ 2 + 1 / ((k : ℝ) + 1))) :=
      (hψ_cont.pow 2).div ((hv_cont.norm.pow 2).add continuous_const) (fun x => by positivity)
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKbox_compact
        (fun x hx => by by_contra h; exact hx (by simp [hψ_supp x h])))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fk (ae_of_all _ fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal hreg

/-! ### 3. Corollary 8.3 (`cor:margin`, Section 8.2): Hardy margin algebraic assembly -/

/-- **Paper II, Corollary 8.3 (`cor:margin`)**:
combining `H_ee - E_0 ≥ ε_H (T_M - (1 + ε_H) ⟨T_M⟩_0)` (Lemma 8.2(iii)),
`T_M = (1/2) ∑ (a_j / a_max) E_j`, `E_j ≥ g_j² / (4 u'_j)` (Lemma 8.2(i)),
and `g_j ≥ κ_e ρ_m |Q|` (Lemma 8.2(ii)) yields the exact Hardy margin `V(A)` of Equation (8.2). -/
theorem cor_margin_assembly {ι : Type*} (s : Finset ι)
    {H_diff T_M T_M0 ε_H κ_e ρ_m volQ a_max e_star : ℝ}
    {a u' E_loc g_e : ι → ℝ}
    (hε : 0 ≤ ε_H) (hκ : 0 ≤ κ_e) (hρ : 0 ≤ ρ_m) (hQ : 0 ≤ volQ) (hamax : 0 < a_max)
    (ha_nn : ∀ j ∈ s, 0 ≤ a j)
    (hu'_pos : ∀ j ∈ s, 0 < u' j)
    (hiii : ε_H * (T_M - (1 + ε_H) * T_M0) ≤ H_diff)
    (hTM_ge : (1 / 2) * ∑ j ∈ s, (a j / a_max) * E_loc j ≤ T_M)
    (hi : ∀ j ∈ s, g_e j ^ 2 / (4 * u' j) ≤ E_loc j)
    (hii : ∀ j ∈ s, κ_e * ρ_m * volQ ≤ g_e j)
    (hTM0_le : T_M0 ≤ (e_star / 2) * ∑ j ∈ s, (a j / a_max) * volQ) :
    ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8) * (∑ j ∈ s, (a j / a_max) / u' j) -
      (1 + ε_H) * ((e_star / 2) * ∑ j ∈ s, (a j / a_max) * volQ)) ≤ H_diff := by
  have hsum_ge : (κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8) * (∑ j ∈ s, (a j / a_max) / u' j) ≤ T_M := by
    have h1 : (κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8) * (∑ j ∈ s, (a j / a_max) / u' j) =
        (1 / 2) * ∑ j ∈ s, (a j / a_max) * ((κ_e * ρ_m * volQ) ^ 2 / (4 * u' j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    refine le_trans ?_ hTM_ge
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (ha_nn j hj) hamax.le)
    have hg_sq : (κ_e * ρ_m * volQ) ^ 2 ≤ g_e j ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hii j hj) 2
    exact (div_le_div_of_nonneg_right hg_sq (by linarith [hu'_pos j hj])).trans (hi j hj)
  have h1ε : 0 ≤ 1 + ε_H := by linarith
  have hsub : (κ_e ^ 2 * ρ_m ^ 2 * volQ ^ 2 / 8) * (∑ j ∈ s, (a j / a_max) / u' j) -
      (1 + ε_H) * ((e_star / 2) * ∑ j ∈ s, (a j / a_max) * volQ) ≤
      T_M - (1 + ε_H) * T_M0 := by
    have := mul_le_mul_of_nonneg_left hTM0_le h1ε
    linarith
  exact (mul_le_mul_of_nonneg_left hsub hε).trans hiii

end PauliFierzUV.PaperII
