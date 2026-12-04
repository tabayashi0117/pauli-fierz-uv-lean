import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper I, Lemma 4.1 (`lem:hansen`) and Lemma 6.8 (`lem:weight`): Matrix Trace Inequalities

Paper I is arXiv:2610.34122. This module proves the finite-dimensional matrix trace and
operator-order inequalities used in Sections 4 and 6:
1. **Spectral trace formulas**: `trace_cfc_eq_sum_eigenvalues`, `cfc_sqrt_eq_hermitian_cfc`,
   `re_trace_sqrt_eq_sum_sqrt_eigenvalues`, and the diagonal shift bound
   `re_trace_sqrt_add_smul_one_bounds`.
2. **Lemma 4.1(a) (`lem:hansen`)**: For any concave `f : [0, ∞) → ℝ` with `f 0 = 0`, any
   positive semidefinite matrix `X`, and any contraction `K`,
   `Re Tr(Kᴴ f(X) K) ≤ Re Tr(f(Kᴴ X K))` (with the `sqrt` specialization).
3. **Trace square-root concavity**: For positive definite `X, Y`,
   `(1/2) Re Tr((Y - X) Y^{-1/2}) ≤ Re Tr(Y^{1/2} - X^{1/2}) ≤ (1/2) Re Tr((Y - X) X^{-1/2})`.
4. **Lemma 4.1(b) (`lem:hansen`)**: In finite dimensions, for fixed `C ≥ 0`,
   `A ↦ Re Tr((A + C)^{1/2} - A^{1/2})` is antitone on `A ≥ 0`, yielding the upper bound
   `Re Tr((A + C)^{1/2} - A^{1/2}) ≤ Re Tr(C^{1/2})` (Eq. (4.3) / `eq:Efield-upper`).
5. **Lemma 6.8 (`lem:weight`)**: For `ω² > 0`, `0 ≤ Θ ≤ θ₀ ω²` with `θ₀ ∈ [0, 1)`, and
   `ω_θ² = ω² - Θ`, we have `0 ≤ (1/2) Tr(ω - ω_θ) ≤ (1 / (4 √(1 - θ₀))) Tr(Θ ω⁻¹)`.
6. **Real symmetric lifts**: All order, Hansen, and `lem:weight` bounds transferred to
   `Matrix n n ℝ` via the complexification embedding `Matrix.map · Complex.ofReal`.
-/

open Matrix Unitary Filter Topology
open scoped MatrixOrder ComplexOrder

namespace PauliFierzUV.PaperI

section SpectralHelpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Trace of `hA.cfc f` equals the sum of `f` evaluated at the eigenvalues of `A`. -/
lemma trace_cfc_eq_sum_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i : n, (f (hA.eigenvalues i) : 𝕜) := by
  simp only [IsHermitian.cfc, conjStarAlgAut_apply, trace_mul_cycle,
    coe_star_mul_self, one_mul, trace_diagonal, Function.comp_apply]

/-- Real part of `trace (hA.cfc f)` equals `∑ i, f (hA.eigenvalues i)`. -/
lemma re_trace_cfc_eq_sum_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (hA.cfc f).trace = ∑ i : n, f (hA.eigenvalues i) := by
  rw [trace_cfc_eq_sum_eigenvalues, map_sum]
  simp

/-- `hA.cfc f` is positive semidefinite whenever `f ≥ 0` on the eigenvalues of `A`. -/
lemma posSemidef_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (hA.cfc f).PosSemidef := by
  rw [IsHermitian.cfc, conjStarAlgAut_apply]
  have hdiag : (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) : Matrix n n 𝕜).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    simpa [Function.comp_apply] using (RCLike.ofReal_nonneg (K := 𝕜)).2 (hf i)
  have h := hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n 𝕜)
  simpa [star_eq_conjTranspose] using h

/-- `hA.cfc f` is positive definite whenever `f > 0` on the eigenvalues of `A`. -/
lemma posDef_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (hA.cfc f).PosDef := by
  rw [IsHermitian.cfc, conjStarAlgAut_apply]
  have hdiag : (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) : Matrix n n 𝕜).PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    simpa [Function.comp_apply] using (RCLike.ofReal_pos (K := 𝕜)).2 (hf i)
  have hu : IsUnit (hA.eigenvectorUnitary : Matrix n n 𝕜) :=
    Unitary.isUnit_coe (U := hA.eigenvectorUnitary)
  exact (hu.posDef_star_right_conjugate_iff).2 hdiag

/-- Product law for `hA.cfc`. -/
lemma cfc_mul_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun t => f t * g t) := by
  simp only [IsHermitian.cfc, conjStarAlgAut_apply]
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  set Df : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)
  set Dg : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues)
  have hU : star U * U = 1 := coe_star_mul_self hA.eigenvectorUnitary
  calc U * Df * star U * (U * Dg * star U)
      = U * Df * ((star U * U) * Dg) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Df * Dg) * star U := by rw [hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (RCLike.ofReal ∘ (fun t => f t * g t) ∘ hA.eigenvalues) * star U := by
        congr 2
        rw [diagonal_mul_diagonal]
        congr 1; funext i; simp [Function.comp_apply]

/-- `hA.cfc id = A`. -/
lemma cfc_id_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) : hA.cfc id = A := by
  simpa [IsHermitian.cfc, Function.comp_def] using hA.spectral_theorem.symm

/-- For positive semidefinite `A`, `CFC.sqrt A` coincides with `hA.1.cfc Real.sqrt`. -/
lemma cfc_sqrt_eq_hermitian_cfc {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    CFC.sqrt A = hA.1.cfc Real.sqrt := by
  have hsq : hA.1.cfc Real.sqrt * hA.1.cfc Real.sqrt = A := by
    rw [cfc_mul_cfc]
    have hcongr : hA.1.cfc (fun t => Real.sqrt t * Real.sqrt t) = hA.1.cfc id := by
      simp only [IsHermitian.cfc]
      congr 2; funext i
      simp only [Function.comp_apply, id_eq]
      exact congrArg (RCLike.ofReal (K := 𝕜)) (Real.mul_self_sqrt (hA.eigenvalues_nonneg i))
    rw [hcongr, cfc_id_eq]
  have hpsd : 0 ≤ hA.1.cfc Real.sqrt :=
    (posSemidef_cfc hA.1 (f := Real.sqrt) fun i => Real.sqrt_nonneg _).nonneg
  exact CFC.sqrt_unique hsq hpsd

/-- `CFC.sqrt A` is positive definite whenever `A` is positive definite. -/
lemma posDef_cfc_sqrt {A : Matrix n n 𝕜} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  rw [cfc_sqrt_eq_hermitian_cfc hA.posSemidef]
  exact posDef_cfc hA.1 fun i => Real.sqrt_pos.2 (hA.eigenvalues_pos i)

/-- Trace of `CFC.sqrt A` equals the sum of square roots of eigenvalues of `A`. -/
lemma re_trace_sqrt_eq_sum_sqrt_eigenvalues {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    RCLike.re (CFC.sqrt A).trace = ∑ i : n, Real.sqrt (hA.1.eigenvalues i) := by
  rw [cfc_sqrt_eq_hermitian_cfc hA, re_trace_cfc_eq_sum_eigenvalues]

/-- `CFC.sqrt (A + (ε : 𝕜) • 1)` equals `hA.1.cfc (fun t => √(t + ε))` for `A ≥ 0`, `ε ≥ 0`. -/
lemma cfc_sqrt_add_smul_one {A : Matrix n n 𝕜} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    CFC.sqrt (A + (ε : 𝕜) • (1 : Matrix n n 𝕜)) = hA.1.cfc (fun t => Real.sqrt (t + ε)) := by
  set U : Matrix n n 𝕜 := (hA.1.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.prop
  have h1 : (ε : 𝕜) • (1 : Matrix n n 𝕜) = hA.1.cfc (fun _ => ε) := by
    simp only [IsHermitian.cfc, conjStarAlgAut_apply, Function.comp_def]
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    change (ε : 𝕜) • (1 : Matrix n n 𝕜) = (ε : 𝕜) • (U * star U)
    rw [hUU]
  have hshift : A + (ε : 𝕜) • (1 : Matrix n n 𝕜) = hA.1.cfc (fun t => t + ε) := by
    calc A + (ε : 𝕜) • (1 : Matrix n n 𝕜)
        = hA.1.cfc id + hA.1.cfc (fun _ => ε) := by rw [cfc_id_eq hA.1, h1]
      _ = hA.1.cfc (fun t => t + ε) := by
          simp only [IsHermitian.cfc, conjStarAlgAut_apply, ← Matrix.mul_add, ← Matrix.add_mul]
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij]
  have hsq : hA.1.cfc (fun t => Real.sqrt (t + ε)) * hA.1.cfc (fun t => Real.sqrt (t + ε))
      = A + (ε : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [cfc_mul_cfc, hshift]
    simp only [IsHermitian.cfc]
    congr 2; funext i
    simp only [Function.comp_apply]
    exact congrArg (RCLike.ofReal (K := 𝕜))
      (Real.mul_self_sqrt (add_nonneg (hA.eigenvalues_nonneg i) hε))
  have hpsd : 0 ≤ hA.1.cfc (fun t => Real.sqrt (t + ε)) :=
    (posSemidef_cfc hA.1 (f := fun t => Real.sqrt (t + ε)) fun i => Real.sqrt_nonneg _).nonneg
  exact CFC.sqrt_unique hsq hpsd

/-- Quantitative perturbation bound on `Tr √(A + ε I)` for `A ≥ 0` and `ε ≥ 0`:
`Tr √A ≤ Tr √(A + ε I) ≤ Tr √A + |n| √ε`. -/
lemma re_trace_sqrt_add_smul_one_bounds {A : Matrix n n 𝕜} (hA : A.PosSemidef) {ε : ℝ}
    (hε : 0 ≤ ε) :
    RCLike.re (CFC.sqrt A).trace ≤ RCLike.re (CFC.sqrt (A + (ε : 𝕜) • (1 : Matrix n n 𝕜))).trace ∧
    RCLike.re (CFC.sqrt (A + (ε : 𝕜) • (1 : Matrix n n 𝕜))).trace
      ≤ RCLike.re (CFC.sqrt A).trace + (Fintype.card n : ℝ) * Real.sqrt ε := by
  rw [cfc_sqrt_add_smul_one hA hε, re_trace_cfc_eq_sum_eigenvalues,
    re_trace_sqrt_eq_sum_sqrt_eigenvalues hA]
  constructor
  · refine Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt ?_
    linarith
  · calc ∑ i : n, Real.sqrt (hA.1.eigenvalues i + ε)
        ≤ ∑ i : n, (Real.sqrt (hA.1.eigenvalues i) + Real.sqrt ε) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hA.eigenvalues_nonneg i
          have hsq : Real.sqrt (hA.1.eigenvalues i + ε) ^ 2
              ≤ (Real.sqrt (hA.1.eigenvalues i) + Real.sqrt ε) ^ 2 := by
            rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt h1, Real.sq_sqrt hε]
            nlinarith [Real.sqrt_nonneg (hA.1.eigenvalues i), Real.sqrt_nonneg ε]
          nlinarith [Real.sqrt_nonneg (hA.1.eigenvalues i + ε),
            Real.sqrt_nonneg (hA.1.eigenvalues i), Real.sqrt_nonneg ε]
      _ = (∑ i : n, Real.sqrt (hA.1.eigenvalues i)) + (Fintype.card n : ℝ) * Real.sqrt ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Trace of `C * X` is monotone in `X` when `C ≥ 0`. -/
lemma re_trace_mul_le_of_le {C X Y : Matrix n n 𝕜} (hC : C.PosSemidef) (hXY : X ≤ Y) :
    RCLike.re (C * X).trace ≤ RCLike.re (C * Y).trace := by
  have hS : (CFC.sqrt C).IsHermitian := (CFC.sqrt_nonneg C).posSemidef.isHermitian
  have hYX : (Y - X).PosSemidef := hXY
  have hprod : (CFC.sqrt C * (Y - X) * CFC.sqrt C).PosSemidef := by
    have h := hYX.conjTranspose_mul_mul_same (CFC.sqrt C)
    rwa [hS.eq] at h
  have htr_nn : 0 ≤ RCLike.re (CFC.sqrt C * (Y - X) * CFC.sqrt C).trace :=
    (RCLike.nonneg_iff.1 hprod.trace_nonneg).1
  have htr_eq : (CFC.sqrt C * (Y - X) * CFC.sqrt C).trace = (C * Y).trace - (C * X).trace := by
    rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self C hC.nonneg, Matrix.mul_sub, trace_sub]
  rw [htr_eq, map_sub] at htr_nn
  linarith

/-- Real part of `Tr(C * X)` is nonnegative when `C ≥ 0` and `X ≥ 0`. -/
lemma re_trace_mul_nonneg {C X : Matrix n n 𝕜} (hC : C.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ RCLike.re (C * X).trace := by
  have h := re_trace_mul_le_of_le hC hX.nonneg
  simpa using h

end SpectralHelpers

section Lemma4_1a

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Concavity of `Real.sqrt` on `[0, ∞)`. -/
private lemma concaveOn_Ici_sqrt : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hdiff : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
  have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
    have h1 : (a * Real.sqrt x + b * Real.sqrt y) ^ 2
        = a ^ 2 * x + b ^ 2 * y + 2 * a * b * Real.sqrt x * Real.sqrt y := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
    have h2 : a * b * (Real.sqrt x - Real.sqrt y) ^ 2
        = a * b * x + a * b * y - 2 * a * b * Real.sqrt x * Real.sqrt y := by
      rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
    have h3 : a * x + b * y - (a ^ 2 * x + b ^ 2 * y) = a * b * x + a * b * y := by
      have ha1 : 1 - a = b := by linarith
      have hb1 : 1 - b = a := by linarith
      nlinarith
    linarith
  have hlhs_nn : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
  have hrhs_nn : 0 ≤ a * x + b * y := by positivity
  rw [← Real.sqrt_sq hlhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-- **Lemma 4.1(a) (`lem:hansen`, trace version)**:
For any concave `f : [0, ∞) → ℝ` with `f 0 = 0`, positive semidefinite `X : Matrix m m 𝕜`,
and contraction `K : Matrix m n 𝕜` (`Kᴴ * K ≤ 1`),
`Re Tr(Kᴴ f(X) K) ≤ Re Tr(f(Kᴴ X K))`. -/
theorem hansen_trace_concave_matrix {X : Matrix m m 𝕜} (hX : X.PosSemidef)
    {K : Matrix m n 𝕜} (hK : Kᴴ * K ≤ 1)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hf0 : f 0 = 0) :
    RCLike.re (Kᴴ * (hX.1.cfc f) * K).trace
      ≤ RCLike.re ((hX.conjTranspose_mul_mul_same K).1.cfc f).trace := by
  set Y : Matrix n n 𝕜 := Kᴴ * X * K
  have hY : Y.PosSemidef := hX.conjTranspose_mul_mul_same K
  set U : Matrix m m 𝕜 := (hX.1.eigenvectorUnitary : Matrix m m 𝕜)
  set V : Matrix n n 𝕜 := (hY.1.eigenvectorUnitary : Matrix n n 𝕜)
  -- Define `M := Uᴴ * K * V`, whose entries `M i j` give weights `‖M i j‖²`.
  set M : Matrix m n 𝕜 := Uᴴ * K * V
  have hM_col_sum : ∀ j : n, ∑ i : m, ‖M i j‖ ^ 2 ≤ 1 := by
    intro j
    have hMM : (Mᴴ * M) j j = ((∑ i : m, ‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        RCLike.conj_mul, map_sum, map_pow]
    have hle : Mᴴ * M ≤ 1 := by
      have h1 : (1 - Kᴴ * K).PosSemidef := hK
      have h2 := h1.conjTranspose_mul_mul_same V
      have hVunit : Vᴴ * V = 1 := by
        simpa [V, star_eq_conjTranspose] using coe_star_mul_self hY.1.eigenvectorUnitary
      have hUunit : U * Uᴴ = 1 := by
        simpa [U, star_eq_conjTranspose] using coe_mul_star_self hX.1.eigenvectorUnitary
      have hMHM : Mᴴ * M = Vᴴ * (Kᴴ * K) * V := by
        simp only [M, conjTranspose_mul, conjTranspose_conjTranspose]
        calc Vᴴ * (Kᴴ * U) * (Uᴴ * K * V)
            = Vᴴ * Kᴴ * (U * Uᴴ) * K * V := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (Kᴴ * K) * V := by rw [hUunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hdiff : Vᴴ * (1 - Kᴴ * K) * V = 1 - Mᴴ * M := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVunit, hMHM]
      rwa [hdiff] at h2
    have hdiag := hle.diag_nonneg (i := j)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, hMM] at hdiag
    have hre := (RCLike.nonneg_iff.1 hdiag).1
    simp only [map_sub, RCLike.one_re, RCLike.ofReal_re] at hre
    linarith
  -- Eigenvalues of `Y`: `μ_j = ∑ i, ‖M i j‖² * λ_i`.
  have hY_eig : ∀ j : n, hY.1.eigenvalues j = ∑ i : m, ‖M i j‖ ^ 2 * hX.1.eigenvalues i := by
    intro j
    have hV_spec : Vᴴ * Y * V = diagonal (RCLike.ofReal ∘ hY.1.eigenvalues) := by
      simpa [V, star_eq_conjTranspose, conjStarAlgAut_apply] using
        hY.1.conjStarAlgAut_star_eigenvectorUnitary
    have hX_spec : X = U * diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) * Uᴴ := by
      simpa [U, star_eq_conjTranspose, conjStarAlgAut_apply] using hX.1.spectral_theorem
    have hVYV_eq : Vᴴ * Y * V = Mᴴ * diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) * M := by
      simp only [Y, M, conjTranspose_mul, conjTranspose_conjTranspose]
      conv_lhs => rw [hX_spec]
      simp only [Matrix.mul_assoc]
    have hentry : (Vᴴ * Y * V) j j =
        (Mᴴ * diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) * M : Matrix n n 𝕜) j j := by
      rw [hVYV_eq]
    rw [hV_spec, diagonal_apply_eq] at hentry
    have hrhs : (Mᴴ * diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) * M : Matrix n n 𝕜) j j
        = ((∑ i : m, ‖M i j‖ ^ 2 * hX.1.eigenvalues i : ℝ) : 𝕜) := by
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        Function.comp_apply, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm, RCLike.conj_mul]
    rw [hrhs] at hentry
    exact RCLike.ofReal_injective hentry
  -- Trace of `Kᴴ (hX.1.cfc f) K` equals `∑ j, ∑ i, ‖M i j‖² * f(λ_i)`.
  have hlhs_eq : RCLike.re (Kᴴ * (hX.1.cfc f) * K).trace
      = ∑ j : n, ∑ i : m, ‖M i j‖ ^ 2 * f (hX.1.eigenvalues i) := by
    have hVunit : V * Vᴴ = 1 := by
      simpa [V, star_eq_conjTranspose] using coe_mul_star_self hY.1.eigenvectorUnitary
    have htr1 : (Kᴴ * (hX.1.cfc f) * K).trace
        = (Mᴴ * diagonal (RCLike.ofReal ∘ f ∘ hX.1.eigenvalues) * M).trace := by
      have hmat : Vᴴ * (Kᴴ * (hX.1.cfc f) * K * V)
          = Mᴴ * diagonal (RCLike.ofReal ∘ f ∘ hX.1.eigenvalues) * M := by
        simp only [M, IsHermitian.cfc, conjStarAlgAut_apply, U, star_eq_conjTranspose,
          conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_one (Kᴴ * (hX.1.cfc f) * K), ← hVunit, ← Matrix.mul_assoc,
        trace_mul_comm, hmat]
    rw [htr1]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hentry : (Mᴴ * diagonal (RCLike.ofReal ∘ f ∘ hX.1.eigenvalues) * M : Matrix n n 𝕜) j j
        = ((∑ i : m, ‖M i j‖ ^ 2 * f (hX.1.eigenvalues i) : ℝ) : 𝕜) := by
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        Function.comp_apply, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm, RCLike.conj_mul]
    rw [hentry, RCLike.ofReal_re]
  rw [hlhs_eq, re_trace_cfc_eq_sum_eigenvalues]
  refine Finset.sum_le_sum fun j _ => ?_
  -- Apply finite Jensen (`ConcaveOn.le_map_sum`) on `Option m` with `none ↦ 0` carrying weight `1 - ∑ i, ‖M i j‖²`.
  let w : Option m → ℝ := fun o => match o with
    | some i => ‖M i j‖ ^ 2
    | none => 1 - ∑ i : m, ‖M i j‖ ^ 2
  let p : Option m → ℝ := fun o => match o with
    | some i => hX.1.eigenvalues i
    | none => 0
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option m)), 0 ≤ w o := by
    intro o _
    cases o with
    | none => simp only [w]; linarith [hM_col_sum j]
    | some i => simp only [w]; positivity
  have hw_sum : ∑ o : Option m, w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w]; ring
  have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option m)), p o ∈ Set.Ici (0 : ℝ) := by
    intro o _
    cases o with
    | none => simp [p]
    | some i => exact hX.eigenvalues_nonneg i
  have hjensen := hf_conc.le_map_sum hw_nn hw_sum hp_mem
  rw [Fintype.sum_option, Fintype.sum_option] at hjensen
  simp only [w, p, smul_eq_mul, hf0, mul_zero, zero_add] at hjensen
  rwa [hY_eig j]

/-- Specialization of Lemma 4.1(a) (`lem:hansen`) to `f = Real.sqrt` (`CFC.sqrt`). -/
theorem hansen_trace_sqrt_matrix {X : Matrix m m 𝕜} (hX : X.PosSemidef)
    {K : Matrix m n 𝕜} (hK : Kᴴ * K ≤ 1) :
    RCLike.re (Kᴴ * CFC.sqrt X * K).trace
      ≤ RCLike.re (CFC.sqrt (Kᴴ * X * K)).trace := by
  have h := hansen_trace_concave_matrix hX hK concaveOn_Ici_sqrt Real.sqrt_zero
  rwa [← cfc_sqrt_eq_hermitian_cfc hX,
    ← cfc_sqrt_eq_hermitian_cfc (hX.conjTranspose_mul_mul_same K)] at h

end Lemma4_1a

section TraceConcavity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Trace square-root concavity (upper bound)** — core of Lemma 6.8 (`lem:weight`):
For positive definite `X, Y : Matrix n n 𝕜`,
`Re Tr(Y^{1/2} - X^{1/2}) ≤ (1/2) Re Tr((Y - X) X^{-1/2})`.

Proof: expand `0 ≤ Tr((Y^{1/2} - X^{1/2}) X^{-1/2} (Y^{1/2} - X^{1/2}))` by trace cyclicity. -/
theorem re_trace_sqrt_sub_le_half_re_trace_mul_inv_sqrt {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    RCLike.re (CFC.sqrt Y - CFC.sqrt X).trace
      ≤ (1 / 2 : ℝ) * RCLike.re ((Y - X) * (CFC.sqrt X)⁻¹).trace := by
  set SX : Matrix n n 𝕜 := CFC.sqrt X
  set SY : Matrix n n 𝕜 := CFC.sqrt Y
  have hSX_pd : SX.PosDef := posDef_cfc_sqrt hX
  have hSY_pd : SY.PosDef := posDef_cfc_sqrt hY
  have hSX_inv_pd : SX⁻¹.PosDef := hSX_pd.inv
  have hSX_det : IsUnit SX.det := (isUnit_iff_isUnit_det SX).1 hSX_pd.isUnit
  have hSX_inv_mul : SX⁻¹ * SX = 1 := nonsing_inv_mul SX hSX_det
  have hSX_mul_inv : SX * SX⁻¹ = 1 := mul_nonsing_inv SX hSX_det
  have hSX_sq : SX * SX = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hSY_sq : SY * SY = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have hD_herm : (SY - SX).IsHermitian := hSY_pd.isHermitian.sub hSX_pd.isHermitian
  have hM_psd : ((SY - SX) * SX⁻¹ * (SY - SX)).PosSemidef := by
    have h := hSX_inv_pd.posSemidef.conjTranspose_mul_mul_same (SY - SX)
    rwa [hD_herm.eq] at h
  have htr_nn : 0 ≤ RCLike.re ((SY - SX) * SX⁻¹ * (SY - SX)).trace :=
    (RCLike.nonneg_iff.1 hM_psd.trace_nonneg).1
  have htr1 : (SY * SX⁻¹ * SY).trace = (Y * SX⁻¹).trace := by
    rw [trace_mul_cycle, hSY_sq]
  have htr2 : (SY * SX⁻¹ * SX).trace = SY.trace := by
    rw [Matrix.mul_assoc, hSX_inv_mul, Matrix.mul_one]
  have htr3 : (SX * SX⁻¹ * SY).trace = SY.trace := by
    rw [hSX_mul_inv, Matrix.one_mul]
  have htr4 : (SX * SX⁻¹ * SX).trace = SX.trace := by
    rw [hSX_mul_inv, Matrix.one_mul]
  have htr5 : (X * SX⁻¹).trace = SX.trace := by
    rw [← hSX_sq, Matrix.mul_assoc, hSX_mul_inv, Matrix.mul_one]
  have hexpand : ((SY - SX) * SX⁻¹ * (SY - SX)).trace
      = ((Y - X) * SX⁻¹).trace - 2 * (SY - SX).trace := by
    have hmat : (SY - SX) * SX⁻¹ * (SY - SX)
        = (SY * SX⁻¹ * SY - SX * SX⁻¹ * SY) - (SY * SX⁻¹ * SX - SX * SX⁻¹ * SX) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    rw [hmat, trace_sub, trace_sub, trace_sub, htr1, htr2, htr3, htr4,
      Matrix.sub_mul, trace_sub, htr5, trace_sub]
    ring
  rw [hexpand, map_sub] at htr_nn
  have h2re : RCLike.re (2 : 𝕜) = 2 := by simp
  have h2im : RCLike.im (2 : 𝕜) = 0 := by simp
  have hmul_re : RCLike.re ((2 : 𝕜) * (SY - SX).trace) = 2 * RCLike.re (SY - SX).trace := by
    rw [RCLike.mul_re, h2re, h2im]; ring
  rw [hmul_re] at htr_nn
  linarith

/-- **Trace square-root concavity (lower bound)** by swapping `X` and `Y`:
`(1/2) Re Tr((Y - X) Y^{-1/2}) ≤ Re Tr(Y^{1/2} - X^{1/2})`. -/
theorem half_re_trace_mul_inv_sqrt_le_re_trace_sqrt_sub {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (1 / 2 : ℝ) * RCLike.re ((Y - X) * (CFC.sqrt Y)⁻¹).trace
      ≤ RCLike.re (CFC.sqrt Y - CFC.sqrt X).trace := by
  have h := re_trace_sqrt_sub_le_half_re_trace_mul_inv_sqrt hY hX
  have h1 : (CFC.sqrt X - CFC.sqrt Y).trace = -(CFC.sqrt Y - CFC.sqrt X).trace := by
    rw [← neg_sub, trace_neg]
  have h2 : ((X - Y) * (CFC.sqrt Y)⁻¹).trace = -((Y - X) * (CFC.sqrt Y)⁻¹).trace := by
    rw [← neg_sub Y X, Matrix.neg_mul, trace_neg]
  rw [h1, h2, map_neg, map_neg] at h
  linarith

end TraceConcavity

section ComplexL2OperatorPrimitives

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- Operator antitonicity of matrix inverse on positive definite complex matrices:
`0 < A ≤ B ⇒ B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  let uA : (Matrix n n ℂ)ˣ := hA.isUnit.unit
  let uB : (Matrix n n ℂ)ˣ := hB.isUnit.unit
  have huA : (uA : Matrix n n ℂ) = A := hA.isUnit.unit_spec
  have huB : (uB : Matrix n n ℂ) = B := hB.isUnit.unit_spec
  have hle : (uA : Matrix n n ℂ) ≤ (uB : Matrix n n ℂ) := by rwa [huA, huB]
  have hinv := CStarAlgebra.inv_le_inv (a := uA) (b := uB) (huA ▸ hA.posSemidef.nonneg) hle
  have hAinv : ((uA⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = A⁻¹ := by
    symm
    apply inv_eq_right_inv
    rw [← huA]; exact Units.mul_inv uA
  have hBinv : ((uB⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = B⁻¹ := by
    symm
    apply inv_eq_right_inv
    rw [← huB]; exact Units.mul_inv uB
  rwa [hAinv, hBinv] at hinv

private lemma sqrt_le_sqrt_l2 {A B : Matrix n n ℂ} (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B :=
  CFC.sqrt_le_sqrt A B hAB

end ComplexL2OperatorPrimitives

section ComplexOrderAndHansenB

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Operator monotonicity of `CFC.sqrt` on complex matrices (canonical `MatrixOrder` instance):
`A ≤ B ⇒ √A ≤ √B`. -/
theorem sqrt_le_sqrt_of_le {A B : Matrix n n ℂ} (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B :=
  sqrt_le_sqrt_l2 hAB

/-- Operator antitonicity of `A ↦ A^{-1/2}` on positive definite complex matrices:
`0 < A ≤ B ⇒ (√B)⁻¹ ≤ (√A)⁻¹`. -/
theorem inv_sqrt_le_inv_sqrt_of_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) :
    (CFC.sqrt B)⁻¹ ≤ (CFC.sqrt A)⁻¹ :=
  inv_le_inv_of_posDef (posDef_cfc_sqrt hA) (posDef_cfc_sqrt hB) (sqrt_le_sqrt_of_le hAB)

/-- **Lemma 4.1(b) (`lem:hansen`), strictly positive case (`0 < A ≤ B`)**:
Telescoping `N`-step Riemann comparison using trace square-root concavity and operator antitonicity
of `X ↦ X^{-1/2}`. Zero matrix calculus required. -/
theorem hansen_trace_sqrt_sub_antitone_posDef {A B C : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosSemidef) (hAB : A ≤ B) :
    ((CFC.sqrt (B + C) - CFC.sqrt B).trace).re
      ≤ ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re := by
  have hbound : ∀ N : ℕ, 0 < N →
      ((CFC.sqrt (B + C) - CFC.sqrt B).trace).re
        ≤ ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re
          + (1 / (2 * (N : ℝ))) * ((C * (CFC.sqrt A)⁻¹).trace).re := by
    intro N hN
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    let Ak : ℕ → Matrix n n ℂ := fun k => A + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • C
    let Bk : ℕ → Matrix n n ℂ := fun k => B + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • C
    have hAk_pd : ∀ k : ℕ, (Ak k).PosDef := fun k =>
      hA.add_posSemidef (hC.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 (div_nonneg (Nat.cast_nonneg k) hNr.le)))
    have hBk_pd : ∀ k : ℕ, (Bk k).PosDef := fun k =>
      hB.add_posSemidef (hC.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 (div_nonneg (Nat.cast_nonneg k) hNr.le)))
    have hAk_le_Bk : ∀ k : ℕ, Ak k ≤ Bk k := fun k => by
      change (Bk k - Ak k).PosSemidef
      have : Bk k - Ak k = B - A := by simp only [Ak, Bk]; abel
      rw [this]; exact hAB
    have hstep_diff : ∀ (M : Matrix n n ℂ) (k : ℕ),
        (M + ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • C)
          - (M + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • C)
          = (((1 / (N : ℝ) : ℝ) : ℂ)) • C := by
      intro M k
      have hsc : ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) - (((k : ℝ) / (N : ℝ) : ℝ) : ℂ)
          = ((1 / (N : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub]; congr 1
        push_cast; field_simp; ring
      calc (M + ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • C)
            - (M + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • C)
          = ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • C - (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • C := by
              abel
        _ = (((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) - (((k : ℝ) / (N : ℝ) : ℝ) : ℂ)) • C := by
              rw [sub_smul]
        _ = ((1 / (N : ℝ) : ℝ) : ℂ) • C := by rw [hsc]
    -- Step-by-step bounds for `Bk` (upper) and `Ak` (lower).
    have hB_step : ∀ k : ℕ,
        ((CFC.sqrt (Bk (k + 1))).trace).re - ((CFC.sqrt (Bk k)).trace).re
          ≤ (1 / (2 * (N : ℝ))) * ((C * (CFC.sqrt (Ak k))⁻¹).trace).re := by
      intro k
      have h1 := re_trace_sqrt_sub_le_half_re_trace_mul_inv_sqrt (hBk_pd k) (hBk_pd (k + 1))
      have hdiff : Bk (k + 1) - Bk k = ((1 / (N : ℝ) : ℝ) : ℂ) • C := hstep_diff B k
      rw [hdiff, Matrix.smul_mul, trace_smul, smul_eq_mul] at h1
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, trace_sub, Complex.sub_re] at h1
      have h2 := re_trace_mul_le_of_le hC
        (inv_sqrt_le_inv_sqrt_of_posDef (hAk_pd k) (hBk_pd k) (hAk_le_Bk k))
      simp only [RCLike.re_to_complex] at h2
      have hcoef : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (N : ℝ)) := by positivity
      have h3 : (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ((C * (CFC.sqrt (Bk k))⁻¹).trace).re)
          ≤ (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ((C * (CFC.sqrt (Ak k))⁻¹).trace).re) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 hcoef
      have h4 : (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ((C * (CFC.sqrt (Ak k))⁻¹).trace).re)
          = (1 / (2 * (N : ℝ))) * ((C * (CFC.sqrt (Ak k))⁻¹).trace).re := by ring
      linarith
    have hA_step : ∀ k : ℕ,
        (1 / (2 * (N : ℝ))) * ((C * (CFC.sqrt (Ak (k + 1)))⁻¹).trace).re
          ≤ ((CFC.sqrt (Ak (k + 1))).trace).re - ((CFC.sqrt (Ak k)).trace).re := by
      intro k
      have h1 := half_re_trace_mul_inv_sqrt_le_re_trace_sqrt_sub (hAk_pd k) (hAk_pd (k + 1))
      have hdiff : Ak (k + 1) - Ak k = ((1 / (N : ℝ) : ℝ) : ℂ) • C := hstep_diff A k
      rw [hdiff, Matrix.smul_mul, trace_smul, smul_eq_mul] at h1
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, trace_sub, Complex.sub_re] at h1
      have h4 : (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ((C * (CFC.sqrt (Ak (k + 1)))⁻¹).trace).re)
          = (1 / (2 * (N : ℝ))) * ((C * (CFC.sqrt (Ak (k + 1)))⁻¹).trace).re := by ring
      linarith
    -- Telescope both sums over `k ∈ Finset.range N`.
    have hB_tel : ∑ k ∈ Finset.range N,
          (((CFC.sqrt (Bk (k + 1))).trace).re - ((CFC.sqrt (Bk k)).trace).re)
        = ((CFC.sqrt (B + C) - CFC.sqrt B).trace).re := by
      rw [Finset.sum_range_sub (fun k => ((CFC.sqrt (Bk k)).trace).re) N]
      have hBN : Bk N = B + C := by
        simp only [Bk, div_self hNr.ne', Complex.ofReal_one, one_smul]
      have hB0 : Bk 0 = B := by simp [Bk]
      rw [hBN, hB0, trace_sub, Complex.sub_re]
    have hA_tel : ∑ k ∈ Finset.range N,
          (((CFC.sqrt (Ak (k + 1))).trace).re - ((CFC.sqrt (Ak k)).trace).re)
        = ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re := by
      rw [Finset.sum_range_sub (fun k => ((CFC.sqrt (Ak k)).trace).re) N]
      have hAN : Ak N = A + C := by
        simp only [Ak, div_self hNr.ne', Complex.ofReal_one, one_smul]
      have hA0 : Ak 0 = A := by simp [Ak]
      rw [hAN, hA0, trace_sub, Complex.sub_re]
    have hsum_B : ((CFC.sqrt (B + C) - CFC.sqrt B).trace).re
        ≤ (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.range N, ((C * (CFC.sqrt (Ak k))⁻¹).trace).re := by
      rw [← hB_tel, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hB_step k
    have hsum_A : (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.range N,
          ((C * (CFC.sqrt (Ak (k + 1)))⁻¹).trace).re
        ≤ ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re := by
      rw [← hA_tel, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hA_step k
    -- Telescope the difference of the two `Ak` sums!
    have hdiff_tel :
        (∑ k ∈ Finset.range N, ((C * (CFC.sqrt (Ak k))⁻¹).trace).re)
          - (∑ k ∈ Finset.range N, ((C * (CFC.sqrt (Ak (k + 1)))⁻¹).trace).re)
        = ((C * (CFC.sqrt (Ak 0))⁻¹).trace).re - ((C * (CFC.sqrt (Ak N))⁻¹).trace).re := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k => ((C * (CFC.sqrt (Ak k))⁻¹).trace).re) N]
    have hAN_nn : 0 ≤ ((C * (CFC.sqrt (Ak N))⁻¹).trace).re :=
      re_trace_mul_nonneg hC (posDef_cfc_sqrt (hAk_pd N)).inv.posSemidef
    have hA0_eq : Ak 0 = A := by simp [Ak]
    have hsum_diff_le :
        (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.range N, ((C * (CFC.sqrt (Ak k))⁻¹).trace).re
          - (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.range N, ((C * (CFC.sqrt (Ak (k + 1)))⁻¹).trace).re
        ≤ (1 / (2 * (N : ℝ))) * ((C * (CFC.sqrt A)⁻¹).trace).re := by
      rw [← mul_sub, hdiff_tel, hA0_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- Let `N → ∞`.
  have htend : Tendsto (fun m : ℕ =>
      ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re
        + (1 / (2 * (((m + 1 : ℕ) : ℝ)))) * ((C * (CFC.sqrt A)⁻¹).trace).re)
      atTop (nhds (((CFC.sqrt (A + C) - CFC.sqrt A).trace).re)) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun m : ℕ =>
        (1 / (2 * (((m + 1 : ℕ) : ℝ)))) * ((C * (CFC.sqrt A)⁻¹).trace).re)
        atTop (nhds 0) := by
      have hrew : (fun m : ℕ => (1 / (2 * (((m + 1 : ℕ) : ℝ)))) * ((C * (CFC.sqrt A)⁻¹).trace).re)
          = fun m : ℕ => (1 / ((m : ℝ) + 1)) * (((C * (CFC.sqrt A)⁻¹).trace).re / 2) := by
        funext m; push_cast; field_simp
      rw [hrew]
      have h := h0.mul_const (((C * (CFC.sqrt A)⁻¹).trace).re / 2)
      rwa [zero_mul] at h
    have h2 := tendsto_const_nhds (x := ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re).add h1
    rwa [add_zero] at h2
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun m => hbound (m + 1) (Nat.succ_pos m))

/-- **Lemma 4.1(b) (`lem:hansen`), full positive semidefinite case (`0 ≤ A ≤ B`, `C ≥ 0`)**:
For fixed `C ≥ 0`, `A ↦ Re Tr((A + C)^{1/2} - A^{1/2})` is decreasing on `A ≥ 0`. -/
theorem hansen_trace_sqrt_sub_antitone {A B C : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (hAB : A ≤ B) :
    ((CFC.sqrt (B + C) - CFC.sqrt B).trace).re
      ≤ ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re := by
  -- Apply `hansen_trace_sqrt_sub_antitone_posDef` to `A + ε I` and `B + ε I`, then let `ε ↓ 0`.
  have hstep : ∀ m : ℕ,
      ((CFC.sqrt (B + C) - CFC.sqrt B).trace).re
        ≤ ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re
          + 2 * (Fintype.card n : ℝ) * (1 / ((m : ℝ) + 1)) := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1)
    set ε : ℝ := δ ^ 2
    have hδ_pos : 0 < δ := by simp only [δ]; positivity
    have hε_pos : 0 < ε := by simp only [ε]; positivity
    have hsqrt_ε : Real.sqrt ε = δ := Real.sqrt_sq hδ_pos.le
    set Aε : Matrix n n ℂ := A + (ε : ℂ) • (1 : Matrix n n ℂ)
    set Bε : Matrix n n ℂ := B + (ε : ℂ) • (1 : Matrix n n ℂ)
    have hI_pd : ((ε : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
      PosDef.one.smul ((RCLike.ofReal_pos (K := ℂ)).2 hε_pos)
    have hAε : Aε.PosDef := PosDef.posSemidef_add hA hI_pd
    have hBε : Bε.PosDef := PosDef.posSemidef_add hB hI_pd
    have hABε : Aε ≤ Bε := by
      change (Bε - Aε).PosSemidef
      have : Bε - Aε = B - A := by simp only [Aε, Bε]; abel
      rw [this]; exact hAB
    have hmain := hansen_trace_sqrt_sub_antitone_posDef hAε hBε hC hABε
    rw [trace_sub, Complex.sub_re, trace_sub, Complex.sub_re] at hmain
    have hAC_eq : Aε + C = (A + C) + (ε : ℂ) • (1 : Matrix n n ℂ) := by simp only [Aε]; abel
    have hBC_eq : Bε + C = (B + C) + (ε : ℂ) • (1 : Matrix n n ℂ) := by simp only [Bε]; abel
    rw [hAC_eq, hBC_eq] at hmain
    have hbA := re_trace_sqrt_add_smul_one_bounds hA hε_pos.le
    have hbAC := re_trace_sqrt_add_smul_one_bounds (hA.add hC) hε_pos.le
    have hbB := re_trace_sqrt_add_smul_one_bounds hB hε_pos.le
    have hbBC := re_trace_sqrt_add_smul_one_bounds (hB.add hC) hε_pos.le
    simp only [RCLike.re_to_complex, Complex.coe_algebraMap, hsqrt_ε] at hbA hbAC hbB hbBC
    simp only [Aε, Bε] at hmain
    rw [trace_sub, Complex.sub_re, trace_sub, Complex.sub_re]
    have h2 : 2 * (Fintype.card n : ℝ) * δ = (Fintype.card n : ℝ) * δ + (Fintype.card n : ℝ) * δ := by ring
    linarith [hbA.1, hbAC.2, hbB.2, hbBC.1, h2]
  have htend : Tendsto (fun m : ℕ =>
      ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re
        + 2 * (Fintype.card n : ℝ) * (1 / ((m : ℝ) + 1)))
      atTop (nhds (((CFC.sqrt (A + C) - CFC.sqrt A).trace).re)) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := h0.const_mul (2 * (Fintype.card n : ℝ))
    rw [mul_zero] at h1
    have h2 := tendsto_const_nhds (x := ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re).add h1
    rwa [add_zero] at h2
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep)

/-- **Paper I Eq. (4.3) (`eq:Efield-upper`, matrix core)**:
Comparing with `A = 0` in Lemma 4.1(b), for all `A, C ≥ 0`,
`Re Tr((A + C)^{1/2} - A^{1/2}) ≤ Re Tr(C^{1/2})`. -/
theorem re_trace_sqrt_add_sub_le_re_trace_sqrt {A C : Matrix n n ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ((CFC.sqrt (A + C) - CFC.sqrt A).trace).re ≤ (CFC.sqrt C).trace.re := by
  have h := hansen_trace_sqrt_sub_antitone PosSemidef.zero hA hC hA.nonneg
  simpa only [zero_add, CFC.sqrt_zero, sub_zero] using h

/-- **Paper I, Lemma 6.8 (`lem:weight`, matrix core over `ℂ`)**:
For `ω2 > 0`, `0 ≤ Θ ≤ θ₀ ω2` with `θ₀ < 1`, and `ω2_θ := ω2 - Θ`,
we have `ω2_θ > 0` and
`0 ≤ (1/2) Re Tr(ω - ω_θ) ≤ (1 / (4 √(1 - θ₀))) Re Tr(Θ ω⁻¹)`. -/
theorem lem_weight_matrix {ω2 Θ : Matrix n n ℂ} {θ₀ : ℝ}
    (hω2 : ω2.PosDef) (hΘ : Θ.PosSemidef) (hθ₀_lt : θ₀ < 1)
    (hΘ_le : Θ ≤ (θ₀ : ℂ) • ω2) :
    (ω2 - Θ).PosDef ∧
    0 ≤ (1 / 2 : ℝ) * ((CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace).re ∧
    (1 / 2 : ℝ) * ((CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace).re
      ≤ (1 / (4 * Real.sqrt (1 - θ₀))) * ((Θ * (CFC.sqrt ω2)⁻¹).trace).re := by
  have h1θ : 0 < 1 - θ₀ := by linarith
  have hlow : ((1 - θ₀ : ℝ) : ℂ) • ω2 ≤ ω2 - Θ := by
    change ((ω2 - Θ) - ((1 - θ₀ : ℝ) : ℂ) • ω2).PosSemidef
    have hEq : (ω2 - Θ) - ((1 - θ₀ : ℝ) : ℂ) • ω2 = (θ₀ : ℂ) • ω2 - Θ := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    rw [hEq]; exact hΘ_le
  have hlow_pd : (((1 - θ₀ : ℝ) : ℂ) • ω2).PosDef :=
    hω2.smul ((RCLike.ofReal_pos (K := ℂ)).2 h1θ)
  have hωθ_pd : (ω2 - Θ).PosDef := by
    have : ω2 - Θ = ((1 - θ₀ : ℝ) : ℂ) • ω2 + ((ω2 - Θ) - ((1 - θ₀ : ℝ) : ℂ) • ω2) := by abel
    rw [this]; exact hlow_pd.add_posSemidef hlow
  -- `ω2 - Θ ≤ ω2`, hence `√(ω2 - Θ) ≤ √ω2`, hence `Tr(√ω2 - √(ω2 - Θ)) ≥ 0`.
  have hωθ_le_ω : ω2 - Θ ≤ ω2 := by
    change (ω2 - (ω2 - Θ)).PosSemidef
    simpa [sub_sub_cancel] using hΘ
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace).re := by
    have hsq_le : (CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).PosSemidef := sqrt_le_sqrt_of_le hωθ_le_ω
    have htr := (RCLike.nonneg_iff.1 hsq_le.trace_nonneg).1
    simp only [RCLike.re_to_complex] at htr
    linarith
  -- Upper bound: `(1/2) Tr(√ω2 - √(ω2 - Θ)) ≤ (1/4) Tr(Θ (√(ω2 - Θ))⁻¹) ≤ (1 / (4 √(1-θ₀))) Tr(Θ (√ω2)⁻¹)`.
  have hconc := re_trace_sqrt_sub_le_half_re_trace_mul_inv_sqrt hωθ_pd hω2
  have hsub_eq : ω2 - (ω2 - Θ) = Θ := sub_sub_cancel ω2 Θ
  rw [hsub_eq] at hconc
  simp only [RCLike.re_to_complex] at hconc
  -- Compute `CFC.sqrt ((1 - θ₀) • ω2) = √(1 - θ₀) • CFC.sqrt ω2`.
  have hsqrt_smul : CFC.sqrt (((1 - θ₀ : ℝ) : ℂ) • ω2)
      = ((Real.sqrt (1 - θ₀) : ℝ) : ℂ) • CFC.sqrt ω2 := by
    apply CFC.sqrt_unique
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt h1θ.le, CFC.sqrt_mul_sqrt_self ω2 hω2.posSemidef.nonneg]
    · exact ((posDef_cfc_sqrt hω2).posSemidef.smul
        ((RCLike.ofReal_nonneg (K := ℂ)).2 (Real.sqrt_nonneg _))).nonneg
  have hinv_smul : (CFC.sqrt (((1 - θ₀ : ℝ) : ℂ) • ω2))⁻¹
      = (((Real.sqrt (1 - θ₀))⁻¹ : ℝ) : ℂ) • (CFC.sqrt ω2)⁻¹ := by
    rw [hsqrt_smul]
    apply inv_eq_right_inv
    have hdet : IsUnit (CFC.sqrt ω2).det :=
      (isUnit_iff_isUnit_det _).1 (posDef_cfc_sqrt hω2).isUnit
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h1θ).ne', Complex.ofReal_one, one_smul,
      mul_nonsing_inv _ hdet]
  have hinv_le : (CFC.sqrt (ω2 - Θ))⁻¹
      ≤ (((Real.sqrt (1 - θ₀))⁻¹ : ℝ) : ℂ) • (CFC.sqrt ω2)⁻¹ := by
    rw [← hinv_smul]
    exact inv_sqrt_le_inv_sqrt_of_posDef hlow_pd hωθ_pd hlow
  have htr_le := re_trace_mul_le_of_le hΘ hinv_le
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at htr_le
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at htr_le
  refine ⟨hωθ_pd, hnonneg, ?_⟩
  have hstep1 : (1 / 2 : ℝ) * ((CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace).re
      ≤ (1 / 4 : ℝ) * ((Θ * (CFC.sqrt (ω2 - Θ))⁻¹).trace).re := by linarith
  have hstep2 : (1 / 4 : ℝ) * ((Θ * (CFC.sqrt (ω2 - Θ))⁻¹).trace).re
      ≤ (1 / (4 * Real.sqrt (1 - θ₀))) * ((Θ * (CFC.sqrt ω2)⁻¹).trace).re := by
    have : (1 / (4 * Real.sqrt (1 - θ₀))) * ((Θ * (CFC.sqrt ω2)⁻¹).trace).re
        = (1 / 4 : ℝ) * ((Real.sqrt (1 - θ₀))⁻¹ * ((Θ * (CFC.sqrt ω2)⁻¹).trace).re) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left htr_le (by norm_num)
  exact le_trans hstep1 hstep2

end ComplexOrderAndHansenB

section RealSymmetricBasic

variable {n : Type*}

/-- Complexification of a real matrix `A : Matrix n n ℝ`. -/
noncomputable def ofRealMatrix (A : Matrix n n ℝ) : Matrix n n ℂ :=
  A.map Complex.ofReal

lemma ofRealMatrix_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (ofRealMatrix A).IsHermitian := by
  ext i j
  simp only [ofRealMatrix, conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun hA i) j
  simpa [conjTranspose_apply] using congrArg Complex.ofReal h

lemma ofRealMatrix_add (A B : Matrix n n ℝ) :
    ofRealMatrix (A + B) = ofRealMatrix A + ofRealMatrix B := by
  ext i j; simp [ofRealMatrix]

lemma ofRealMatrix_sub (A B : Matrix n n ℝ) :
    ofRealMatrix (A - B) = ofRealMatrix A - ofRealMatrix B := by
  ext i j; simp [ofRealMatrix]

lemma ofRealMatrix_smul (c : ℝ) (A : Matrix n n ℝ) :
    ofRealMatrix (c • A) = (c : ℂ) • ofRealMatrix A := by
  ext i j; simp [ofRealMatrix]

lemma ofRealMatrix_mul [Fintype n] (A B : Matrix n n ℝ) :
    ofRealMatrix (A * B) = ofRealMatrix A * ofRealMatrix B := by
  ext i j; simp [ofRealMatrix, Matrix.mul_apply]

lemma ofRealMatrix_trace [Fintype n] (A : Matrix n n ℝ) :
    (ofRealMatrix A).trace = (A.trace : ℂ) := by
  simp [ofRealMatrix, Matrix.trace]

lemma ofRealMatrix_one [DecidableEq n] :
    ofRealMatrix (1 : Matrix n n ℝ) = (1 : Matrix n n ℂ) := by
  ext i j; by_cases h : i = j <;> simp [ofRealMatrix, Matrix.one_apply, h]

end RealSymmetricBasic

section RealSymmetricLifts

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma ofRealMatrix_dotProduct_mulVec {A : Matrix n n ℝ} (hA : A.IsHermitian) (z : n → ℂ) :
    star z ⬝ᵥ (ofRealMatrix A *ᵥ z)
      = (((fun i => (z i).re) ⬝ᵥ (A *ᵥ fun i => (z i).re)
          + (fun i => (z i).im) ⬝ᵥ (A *ᵥ fun i => (z i).im) : ℝ) : ℂ) := by
  have hsym : ∀ i j, A i j = A j i := fun i j => by
    have h := congrFun (congrFun hA j) i
    simpa [conjTranspose_apply] using h
  have hcross : ∑ i : n, ∑ j : n, (z i).re * (A i j * (z j).im)
      = ∑ i : n, ∑ j : n, (z i).im * (A i j * (z j).re) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i j]; ring
  apply Complex.ext
  · simp only [dotProduct, mulVec, ofRealMatrix, map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      neg_mul, sub_neg_eq_add, Complex.ofReal_add, Complex.add_re, Finset.sum_add_distrib]
  · simp only [dotProduct, mulVec, ofRealMatrix, map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, zero_mul, sub_zero, add_zero,
      neg_mul]
    have hrew : (∑ i : n, ∑ j : n,
        ((z i).re * (A i j * (z j).im) + -((z i).im * (A i j * (z j).re)))) = 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hcross, add_neg_cancel]
    exact hrew

omit [DecidableEq n] in
lemma ofRealMatrix_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (ofRealMatrix A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨ofRealMatrix_isHermitian hA.isHermitian, fun z => ?_⟩
  rw [ofRealMatrix_dotProduct_mulVec hA.isHermitian z]
  exact (RCLike.ofReal_nonneg (K := ℂ)).2 (add_nonneg (hA.dotProduct_mulVec_nonneg _)
    (hA.dotProduct_mulVec_nonneg _))

omit [DecidableEq n] in
lemma ofRealMatrix_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    (ofRealMatrix A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨ofRealMatrix_isHermitian hA.isHermitian, fun z hz => ?_⟩
  rw [ofRealMatrix_dotProduct_mulVec hA.isHermitian z]
  apply (RCLike.ofReal_pos (K := ℂ)).2
  by_cases hre : (fun i => (z i).re) = 0
  · have him : (fun i => (z i).im) ≠ 0 := by
      intro h
      apply hz
      funext i
      apply Complex.ext
      · exact congrFun hre i
      · exact congrFun h i
    have h1 := hA.posSemidef.dotProduct_mulVec_nonneg (fun i => (z i).re)
    have h2 := hA.dotProduct_mulVec_pos him
    simp only [star_trivial] at h1 h2
    exact add_pos_of_nonneg_of_pos h1 h2
  · have h1 := hA.dotProduct_mulVec_pos hre
    have h2 := hA.posSemidef.dotProduct_mulVec_nonneg (fun i => (z i).im)
    simp only [star_trivial] at h1 h2
    exact add_pos_of_pos_of_nonneg h1 h2

omit [DecidableEq n] in
lemma posSemidef_of_ofRealMatrix {A : Matrix n n ℝ} (hA : (ofRealMatrix A).PosSemidef) :
    A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := congrFun (congrFun hA.isHermitian i) j
    simp only [ofRealMatrix, conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  · have h := hA.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hEq : star (fun i => (x i : ℂ)) ⬝ᵥ (ofRealMatrix A *ᵥ fun i => (x i : ℂ))
        = ((x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct, mulVec, ofRealMatrix]
    rw [hEq] at h
    exact (RCLike.ofReal_nonneg (K := ℂ)).1 h

lemma ofRealMatrix_inv {A : Matrix n n ℝ} (hA : A.PosDef) :
    ofRealMatrix A⁻¹ = (ofRealMatrix A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  rw [← ofRealMatrix_mul, mul_nonsing_inv A hdet, ofRealMatrix_one]

lemma ofRealMatrix_sqrt {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ofRealMatrix (CFC.sqrt A) = CFC.sqrt (ofRealMatrix A) := by
  symm
  apply CFC.sqrt_unique
  · rw [← ofRealMatrix_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  · exact (ofRealMatrix_posSemidef (CFC.sqrt_nonneg A).posSemidef).nonneg

omit [DecidableEq n] in
lemma ofRealMatrix_le {A B : Matrix n n ℝ} (hAB : A ≤ B) :
    ofRealMatrix A ≤ ofRealMatrix B := by
  change (ofRealMatrix B - ofRealMatrix A).PosSemidef
  rw [← ofRealMatrix_sub]
  exact ofRealMatrix_posSemidef hAB

/-- Operator monotonicity of `CFC.sqrt` for real symmetric matrices (`Matrix n n ℝ`). -/
theorem sqrt_le_sqrt_real {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  have h : (ofRealMatrix (CFC.sqrt B) - ofRealMatrix (CFC.sqrt A)).PosSemidef := by
    rw [ofRealMatrix_sqrt hB, ofRealMatrix_sqrt hA]
    exact sqrt_le_sqrt_of_le (ofRealMatrix_le hAB)
  rw [← ofRealMatrix_sub] at h
  exact posSemidef_of_ofRealMatrix h

/-- Operator antitonicity of matrix inverse for real symmetric positive definite matrices. -/
theorem inv_le_inv_real {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have h : (ofRealMatrix A⁻¹ - ofRealMatrix B⁻¹).PosSemidef := by
    rw [ofRealMatrix_inv hA, ofRealMatrix_inv hB]
    exact inv_le_inv_of_posDef (ofRealMatrix_posDef hA) (ofRealMatrix_posDef hB)
      (ofRealMatrix_le hAB)
  rw [← ofRealMatrix_sub] at h
  exact posSemidef_of_ofRealMatrix h

/-- **Lemma 4.1(b) (`lem:hansen`), real symmetric matrices**:
For fixed `C ≥ 0`, `A ↦ Tr((A + C)^{1/2} - A^{1/2})` is decreasing on `A ≥ 0`. -/
theorem hansen_trace_sqrt_sub_antitone_real {A B C : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (hAB : A ≤ B) :
    (CFC.sqrt (B + C) - CFC.sqrt B).trace ≤ (CFC.sqrt (A + C) - CFC.sqrt A).trace := by
  have h := hansen_trace_sqrt_sub_antitone (ofRealMatrix_posSemidef hA)
    (ofRealMatrix_posSemidef hB) (ofRealMatrix_posSemidef hC) (ofRealMatrix_le hAB)
  rw [← ofRealMatrix_add, ← ofRealMatrix_add, ← ofRealMatrix_sqrt (hB.add hC),
    ← ofRealMatrix_sqrt hB, ← ofRealMatrix_sqrt (hA.add hC), ← ofRealMatrix_sqrt hA,
    ← ofRealMatrix_sub, ← ofRealMatrix_sub, ofRealMatrix_trace, ofRealMatrix_trace,
    Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

/-- **Paper I Eq. (4.3) (`eq:Efield-upper`, real symmetric matrix core)**:
`Tr((A + C)^{1/2} - A^{1/2}) ≤ Tr(C^{1/2})` for all real `A, C ≥ 0`. -/
theorem trace_sqrt_add_sub_le_trace_sqrt_real {A C : Matrix n n ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (CFC.sqrt (A + C) - CFC.sqrt A).trace ≤ (CFC.sqrt C).trace := by
  have h := hansen_trace_sqrt_sub_antitone_real PosSemidef.zero hA hC hA.nonneg
  simpa only [zero_add, CFC.sqrt_zero, sub_zero] using h

/-- **Paper I, Lemma 6.8 (`lem:weight`, real symmetric matrix core)**:
For real symmetric `ω2 > 0`, `0 ≤ Θ ≤ θ₀ ω2` (`θ₀ < 1`), and `ω2_θ := ω2 - Θ`,
we have `ω2_θ > 0` and
`0 ≤ (1/2) Tr(√ω2 - √ω2_θ) ≤ (1 / (4 √(1 - θ₀))) Tr(Θ (√ω2)⁻¹)`. -/
theorem lem_weight_matrix_real {ω2 Θ : Matrix n n ℝ} {θ₀ : ℝ}
    (hω2 : ω2.PosDef) (hΘ : Θ.PosSemidef) (hθ₀_lt : θ₀ < 1)
    (hΘ_le : Θ ≤ θ₀ • ω2) :
    (ω2 - Θ).PosDef ∧
    0 ≤ (1 / 2 : ℝ) * (CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace ∧
    (1 / 2 : ℝ) * (CFC.sqrt ω2 - CFC.sqrt (ω2 - Θ)).trace
      ≤ (1 / (4 * Real.sqrt (1 - θ₀))) * (Θ * (CFC.sqrt ω2)⁻¹).trace := by
  have hΘ_le_C : ofRealMatrix Θ ≤ (θ₀ : ℂ) • ofRealMatrix ω2 := by
    rw [← ofRealMatrix_smul]; exact ofRealMatrix_le hΘ_le
  obtain ⟨_, hnnC, hubC⟩ :=
    lem_weight_matrix (ofRealMatrix_posDef hω2) (ofRealMatrix_posSemidef hΘ) hθ₀_lt hΘ_le_C
  have h1θ : 0 < 1 - θ₀ := by linarith
  have hlow : (1 - θ₀) • ω2 ≤ ω2 - Θ := by
    change ((ω2 - Θ) - (1 - θ₀) • ω2).PosSemidef
    have hEq : (ω2 - Θ) - (1 - θ₀) • ω2 = θ₀ • ω2 - Θ := by
      rw [sub_smul, one_smul]; abel
    rw [hEq]; exact hΘ_le
  have hωθ_pd : (ω2 - Θ).PosDef := by
    have : ω2 - Θ = (1 - θ₀) • ω2 + ((ω2 - Θ) - (1 - θ₀) • ω2) := by abel
    rw [this]; exact (hω2.smul h1θ).add_posSemidef hlow
  rw [← ofRealMatrix_sub, ← ofRealMatrix_sqrt hω2.posSemidef,
    ← ofRealMatrix_sqrt hωθ_pd.posSemidef, ← ofRealMatrix_sub, ofRealMatrix_trace,
    Complex.ofReal_re] at hnnC hubC
  rw [← ofRealMatrix_inv (posDef_cfc_sqrt hω2), ← ofRealMatrix_mul,
    ofRealMatrix_trace, Complex.ofReal_re] at hubC
  exact ⟨hωθ_pd, hnnC, hubC⟩

end RealSymmetricLifts

end PauliFierzUV.PaperI
