import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Gaussian.FiniteSchrodinger
import PauliFierzUV.PaperI.MatrixTraceBounds
import PauliFierzUV.PaperI.TorusGeometry
import PauliFierzUV.PaperI.TorusWeights

/-!
# Paper I, Section 6.1 & Lemma 6.8 (`lem:weight`): Finite-Mode Torus Model and Vacuum Mismatch

Paper I is arXiv:2610.34122. This module builds the concrete finite-mode torus oscillator model
on `𝕋_L = (ℝ / L ℤ)³` for odd integers `L` (Sections 4.1, 6.1, and Remark 3.2):
1. **Transverse projection matrix `transverseProjMat`**: real symmetric `3 × 3` projection
   `P_⊥(k) = I - k kᵀ / ‖k‖²` (`P_⊥(0) = 0`), with `P_⊥² = P_⊥`, `Tr(P_⊥(k)) = 2` (`k ≠ 0`),
   and evenness `P_⊥(-k) = P_⊥(k)`.
2. **Unitary cubic-band DFT & sinc/Fourier mode spaces**: `torusFieldDFT L τ` mapping real sinc
   coordinates `SincIdx L = (Fin 3 → Fin L) × Fin 3` to cubic Fourier modes
   `CubicModeIdx L = (cubicModes L) × Fin 3`, satisfying `Uᴴ U = 1`, `U Uᴴ = 1`, and conjugation
   symmetry `conj (U (k, a) (m, i)) = U (-k, a) (m, i)`.
3. **Physical and auxiliary frequency matrices**: `freqMode L` (`|κ|` on transverse ball modes
   `0 < |κ| < π`, and `π` on all auxiliary longitudinal, `k = 0`, and cube-minus-ball modes)
   conjugated to real symmetric `freqSinc L τ` and `freqSqSinc L τ`, proving strict positivity,
   translation invariance (`freqSinc L τ = freqSinc L 0`), and the zero-point bound
   `(1/2) Tr(P_in ω P_in) ≤ (3 π / 2) n_b³ ≤ (3 √3 π / 2) n_b³` (Proposition 6.9(ii)).
4. **Physical magnetic field `torusPhysField` and weight matrix `weightMatSinc`**:
   real-valued `B_q(x) = Π' X q (x)`, exact spatial derivative `torusPhysFieldGrad`,
   shift covariance `B_{q,τ}(x + τ) = B_{q,0}(x)`, quadratic-form identity
   `q · Θ q = ∫_{(0,L)³} θ(x) |∇ B_q(x)|² dx`, operator bound `0 ≤ Θ ≤ θ₀ ω²`, and exact trace
   `Tr(Θ ω⁻¹) = ρ'_m^L ∫_{(0,L)³} θ`.
5. **Lemma 6.8 (`lem:weight`, `paperI_lemma_6_8_weight`)**:
   `ω_θ² := ω² - Θ > 0` and
   `0 ≤ 𝒟_θ := (1/2) Tr(ω - ω_θ) ≤ (ρ'_m^L / (4 √(1 - θ₀))) ∫_{(0,L)³} θ ≤ (π² / (2 √(1 - θ₀))) ∫ θ`.
6. **Uniform `L¹` cube-weight bound (`∫_{(0,L)³} w_Q ≤ 343 s³`) & Proposition 6.9(ii) bound**:
   for the Section 6.1 block-box weight `θ = (1/2) ∑_Q w_Q / C_w`, `0 ≤ 𝒟_θ ≤ 30 n_b³`
   independently of `L` and `s`.
7. **Remark 3.2 (`rem:Qrep`) Schrödinger-representation Born–Oppenheimer hook** wiring
   `Foundations.Gaussian.bornOppenheimer_formInf_le`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set Matrix
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Matrix MatrixOrder ComplexOrder

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### Part 1: Transverse Projection Matrix `P_⊥(k)` on `ℝ³` -/

section TransverseProjMatrix

/-- Real symmetric `3 × 3` transverse projection matrix `P_⊥(k) = I - k kᵀ / ‖k‖²` (`P_⊥(0) = 0`). -/
def transverseProjMat (k : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k = 0 then 0 else (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.of fun i j => k i * k j / ‖k‖ ^ 2

lemma transverseProjMat_zero : transverseProjMat 0 = 0 := by
  simp [transverseProjMat]

lemma transverseProjMat_of_ne_zero {k : Vec3} (hk : k ≠ 0) :
    transverseProjMat k = (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.of fun i j => k i * k j / ‖k‖ ^ 2 := by
  simp [transverseProjMat, hk]

lemma transverseProjMat_neg (k : Vec3) : transverseProjMat (-k) = transverseProjMat k := by
  by_cases hk : k = 0
  · subst hk; simp [transverseProjMat]
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
    ext i j
    simp [transverseProjMat, hk, hnk, PiLp.neg_apply, norm_neg]

lemma transverseProjMat_isHermitian (k : Vec3) : (transverseProjMat k).IsHermitian := by
  by_cases hk : k = 0
  · subst hk; simp [transverseProjMat]
  · ext i j
    simp only [transverseProjMat, hk, ↓reduceIte, conjTranspose_apply, star_trivial,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring

lemma transverseProjMat_symm (k : Vec3) (i j : Fin 3) :
    transverseProjMat k j i = transverseProjMat k i j := by
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (transverseProjMat_isHermitian k) i) j

lemma transverseProjMat_mul_self (k : Vec3) :
    transverseProjMat k * transverseProjMat k = transverseProjMat k := by
  by_cases hk : k = 0
  · subst hk; simp [transverseProjMat]
  · have hk2 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
    ext i j
    simp only [transverseProjMat, hk, ↓reduceIte, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply]
    have hnorm : ∑ r : Fin 3, k r * k r = ‖k‖ ^ 2 := by
      rw [norm_sq_vec]
      refine Finset.sum_congr rfl fun r _ => (sq (k r)).symm
    have hsum : ∑ r : Fin 3,
          ((if i = r then (1 : ℝ) else 0) - k i * k r / ‖k‖ ^ 2) *
          ((if r = j then (1 : ℝ) else 0) - k r * k j / ‖k‖ ^ 2)
        = (if i = j then (1 : ℝ) else 0) - 2 * (k i * k j / ‖k‖ ^ 2)
          + (k i * k j / (‖k‖ ^ 2) ^ 2) * ∑ r : Fin 3, k r * k r := by
      have hexp : ∀ r : Fin 3,
          ((if i = r then (1 : ℝ) else 0) - k i * k r / ‖k‖ ^ 2) *
          ((if r = j then (1 : ℝ) else 0) - k r * k j / ‖k‖ ^ 2)
          = (if i = r then (if r = j then (1 : ℝ) else 0) else 0)
            - (if i = r then k r * k j / ‖k‖ ^ 2 else 0)
            - (if r = j then k i * k r / ‖k‖ ^ 2 else 0)
            + (k i * k j / (‖k‖ ^ 2) ^ 2) * (k r * k r) := by
        intro r
        by_cases hir : i = r <;> by_cases hrj : r = j
        · subst hir; subst hrj; simp only [↓reduceIte]; ring
        · subst hir; simp only [hrj, ↓reduceIte]; ring
        · subst hrj; simp only [hir, ↓reduceIte]; ring
        · simp only [hir, hrj, ↓reduceIte]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum, hnorm]
    field_simp [hk2]
    ring

lemma transverseProjMat_posSemidef (k : Vec3) : (transverseProjMat k).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (transverseProjMat k)
  rwa [(transverseProjMat_isHermitian k).eq, transverseProjMat_mul_self k] at h

lemma transverseProjMat_le_one (k : Vec3) :
    transverseProjMat k ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  change ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transverseProjMat k).PosSemidef
  have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transverseProjMat k).IsHermitian :=
    Matrix.isHermitian_one.sub (transverseProjMat_isHermitian k)
  have hidem : (1 - transverseProjMat k) * (1 - transverseProjMat k) = 1 - transverseProjMat k := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, transverseProjMat_mul_self]
    abel
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transverseProjMat k)
  rwa [h1.eq, hidem] at h

lemma transverseProjMat_trace {k : Vec3} (hk : k ≠ 0) :
    (transverseProjMat k).trace = 2 := by
  have hk2 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
  simp only [Matrix.trace, Matrix.diag_apply, transverseProjMat, hk, ↓reduceIte,
    Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have hnorm : ∑ i : Fin 3, k i * k i = ‖k‖ ^ 2 := by
    rw [norm_sq_vec]
    refine Finset.sum_congr rfl fun i _ => (sq (k i)).symm
  rw [hnorm, div_self hk2]
  norm_num

lemma transverseProjMat_mul_one_sub (k : Vec3) :
    transverseProjMat k * (1 - transverseProjMat k) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, transverseProjMat_mul_self, sub_self]

lemma one_sub_transverseProjMat_mul (k : Vec3) :
    (1 - transverseProjMat k) * transverseProjMat k = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, transverseProjMat_mul_self, sub_self]

lemma one_sub_transverseProjMat_mul_self (k : Vec3) :
    (1 - transverseProjMat k) * (1 - transverseProjMat k) = 1 - transverseProjMat k := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, transverseProjMat_mul_self]
  abel

end TransverseProjMatrix

/-! ### Part 2: Odd-`L` Unitary Field DFT and Sinc/Fourier Coordinate Spaces -/

section FieldDFT

/-- Real sinc-basis index set `(Fin 3 → Fin L) × Fin 3` (`3 L³` coordinates on `𝕋_L`). -/
abbrev SincIdx (L : ℕ) := (Fin 3 → Fin L) × Fin 3

/-- Complex cubic-band Fourier index set `(cubicModes L) × Fin 3` (`3 L³` coordinates for odd `L`). -/
abbrev CubicModeIdx (L : ℕ) := (cubicModes L) × Fin 3

/-- Negation involution on `cubicModes L` (`k ↦ -k`). -/
def negCubicMode {L : ℕ} (k : cubicModes L) : cubicModes L :=
  ⟨-k.1, neg_mem_cubicModes k.2⟩

lemma negCubicMode_involutive {L : ℕ} : Function.Involutive (@negCubicMode L) := fun k => by
  ext i; simp [negCubicMode]

/-- Right-unitarity of the scalar cubic-band DFT matrix `torusDFTMatrix L τ` for odd `L`. -/
theorem torusDFTMatrix_mul_conjTranspose {L : ℕ} (hL : Odd L) (τ : Vec3) :
    torusDFTMatrix L τ * (torusDFTMatrix L τ)ᴴ = 1 := by
  have hcard : Fintype.card (cubicModes L) = Fintype.card (Fin 3 → Fin L) := by
    rw [Fintype.card_coe, card_cubicModes_of_odd hL, Fintype.card_pi]
    simp
  let e : cubicModes L ≃ (Fin 3 → Fin L) := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin 3 → Fin L) (Fin 3 → Fin L) ℂ :=
    (torusDFTMatrix L τ).submatrix e.symm id
  have hAA : Aᴴ * A = 1 := by
    ext m n
    have h := congrFun (congrFun (torusDFTMatrix_conjTranspose_mul_self hL τ) m) n
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    rw [← h, Matrix.mul_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hAA' : A * Aᴴ = 1 := by
    have hmul : A.det * Aᴴ.det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hAA, Matrix.det_one]
    have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hmul)
    have hinv : A⁻¹ = Aᴴ := Matrix.inv_eq_left_inv hAA
    rw [← hinv]
    exact Matrix.mul_nonsing_inv A hdet
  ext k₁ k₂
  have h := congrFun (congrFun hAA' (e k₁)) (e k₂)
  simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, Matrix.one_apply, e.apply_eq_iff_eq] at h
  exact h

/-- Block-diagonal field DFT matrix `U_τ := torusDFTMatrix L τ ⊗ I_3` mapping `SincIdx L` to
`CubicModeIdx L`. -/
def torusFieldDFT (L : ℕ) (τ : Vec3) : Matrix (CubicModeIdx L) (SincIdx L) ℂ :=
  fun k m => if k.2 = m.2 then torusDFTMatrix L τ k.1 m.1 else 0

theorem torusFieldDFT_conjTranspose_mul_self {L : ℕ} (hL : Odd L) (τ : Vec3) :
    (torusFieldDFT L τ)ᴴ * torusFieldDFT L τ = 1 := by
  ext ⟨m, i⟩ ⟨n, j⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, torusFieldDFT, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [and_true]
    have hinner : ∀ k : cubicModes L,
        ∑ a : Fin 3, star (if a = i then torusDFTMatrix L τ k m else 0) *
          (if a = i then torusDFTMatrix L τ k n else 0)
        = star (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k n := by
      intro k
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hinner]
    have h := congrFun (congrFun (torusDFTMatrix_conjTranspose_mul_self hL τ) m) n
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · simp only [hij, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hai : a = i
    · subst hai; simp [hij]
    · simp [hai]

theorem torusFieldDFT_mul_conjTranspose {L : ℕ} (hL : Odd L) (τ : Vec3) :
    torusFieldDFT L τ * (torusFieldDFT L τ)ᴴ = 1 := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, torusFieldDFT, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    simp only [and_true]
    have hinner : ∀ m : Fin 3 → Fin L,
        ∑ i : Fin 3, (if a = i then torusDFTMatrix L τ k₁ m else 0) *
          star (if a = i then torusDFTMatrix L τ k₂ m else 0)
        = torusDFTMatrix L τ k₁ m * star (torusDFTMatrix L τ k₂ m) := by
      intro m
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    simp_rw [hinner]
    have h := congrFun (congrFun (torusDFTMatrix_mul_conjTranspose hL τ) k₁) k₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · simp only [hab, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases hai : a = i
    · subst hai; simp [Ne.symm hab]
    · simp [hai]

/-- Conjugation symmetry of `torusDFTMatrix L τ`: `conj (U_{k, m}) = U_{-k, m}`. -/
lemma star_torusDFTMatrix (L : ℕ) (τ : Vec3) (k : cubicModes L) (m : Fin 3 → Fin L) :
    starRingEnd ℂ (torusDFTMatrix L τ k m) = torusDFTMatrix L τ (negCubicMode k) m := by
  unfold torusDFTMatrix negCubicMode
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, torusLatticeWaveVec,
    intVec_neg, smul_neg, inner_neg_left, Complex.ofReal_neg]
  ring

lemma star_torusFieldDFT (L : ℕ) (τ : Vec3) (k : CubicModeIdx L) (m : SincIdx L) :
    starRingEnd ℂ (torusFieldDFT L τ k m) = torusFieldDFT L τ (negCubicMode k.1, k.2) m := by
  unfold torusFieldDFT
  split_ifs
  · exact star_torusDFTMatrix L τ k.1 m.1
  · simp

/-- Shift factorization of the DFT: `U_τ = D_τ * U_0`, where `D_τ` is diagonal with entries
`exp(-i κ · τ)`. -/
def torusShiftDiag (L : ℕ) (τ : Vec3) : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ :=
  Matrix.diagonal fun k => Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1.1, τ⟫_ℝ : ℂ))

lemma torusFieldDFT_eq_shiftDiag_mul (L : ℕ) (τ : Vec3) :
    torusFieldDFT L τ = torusShiftDiag L τ * torusFieldDFT L 0 := by
  ext ⟨k, a⟩ ⟨m, i⟩
  simp only [torusShiftDiag, Matrix.diagonal_mul, torusFieldDFT]
  split_ifs with h
  · simp only [torusDFTMatrix, add_zero, inner_add_right, Complex.ofReal_add]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  · simp

lemma torusShiftDiag_conjTranspose_mul_self (L : ℕ) (τ : Vec3) :
    (torusShiftDiag L τ)ᴴ * torusShiftDiag L τ = 1 := by
  ext ⟨k, a⟩ ⟨k', b⟩
  simp only [torusShiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
  split_ifs with h
  · rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : (starRingEnd ℂ) (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) +
        -Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ) = 0 := by
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  · rfl

lemma torusShiftDiag_mul_conjTranspose (L : ℕ) (τ : Vec3) :
    torusShiftDiag L τ * (torusShiftDiag L τ)ᴴ = 1 := by
  ext ⟨k, a⟩ ⟨k', b⟩
  simp only [torusShiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
  split_ifs with h
  · rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : -Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ) +
        (starRingEnd ℂ) (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) = 0 := by
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  · rfl

/-- Any complex matrix `M` on `CubicModeIdx L` with conjugation-reflection symmetry
`conj (M (k, a) (k', b)) = M (-k, a) (-k', b)` maps to a purely real matrix under `U_τᴴ M U_τ`. -/
lemma conjTranspose_torusFieldDFT_mul_im_eq_zero {L : ℕ} (τ : Vec3)
    {M : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ}
    (hsym : ∀ k₁ k₂ : CubicModeIdx L,
      starRingEnd ℂ (M k₁ k₂) = M (negCubicMode k₁.1, k₁.2) (negCubicMode k₂.1, k₂.2))
    (m n : SincIdx L) :
    (((torusFieldDFT L τ)ᴴ * M * torusFieldDFT L τ) m n).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, map_sum, map_mul,
    starRingEnd_self_apply, Fintype.sum_prod_type]
  refine Finset.sum_bij (fun k₂ _ => negCubicMode k₂) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => negCubicMode_involutive.injective h)
    (fun k₂ _ => ⟨negCubicMode k₂, Finset.mem_univ _, negCubicMode_involutive k₂⟩)
    fun k₂ _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_torusFieldDFT L τ (k₂, b) n]
  congr 1
  refine Finset.sum_bij (fun k₁ _ => negCubicMode k₁) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => negCubicMode_involutive.injective h)
    (fun k₁ _ => ⟨negCubicMode k₁, Finset.mem_univ _, negCubicMode_involutive k₁⟩)
    fun k₁ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hsym (k₁, a) (k₂, b), star_torusFieldDFT L τ (negCubicMode k₁, a) m, negCubicMode_involutive]

/-- Real matrix extraction `re (U_τᴴ M U_τ)` for a conjugation-reflection symmetric matrix `M`. -/
def toSincRealMat (L : ℕ) (τ : Vec3) (M : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) :
    Matrix (SincIdx L) (SincIdx L) ℝ :=
  ((torusFieldDFT L τ)ᴴ * M * torusFieldDFT L τ).map Complex.re

lemma ofRealMatrix_toSincRealMat {L : ℕ} (τ : Vec3)
    {M : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ}
    (hsym : ∀ k₁ k₂ : CubicModeIdx L,
      starRingEnd ℂ (M k₁ k₂) = M (negCubicMode k₁.1, k₁.2) (negCubicMode k₂.1, k₂.2)) :
    ofRealMatrix (toSincRealMat L τ M) = (torusFieldDFT L τ)ᴴ * M * torusFieldDFT L τ := by
  ext m n
  simp only [ofRealMatrix, toSincRealMat, Matrix.map_apply]
  exact Complex.ext rfl (conjTranspose_torusFieldDFT_mul_im_eq_zero τ hsym m n).symm

end FieldDFT

/-! ### Part 3: Mode-Space and Sinc-Space Frequency Matrices (`ω`, `ω²`, `Π'`) -/

section FrequencyMatrices

/-- Mode-space physical transverse projection `Π'` on `CubicModeIdx L`: block-diagonal `P_⊥(κ)` on
`k ∈ torusBallModes L` and `0` on auxiliary modes (`k = 0` and cube-minus-ball). -/
def physProjMode (L : ℕ) : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ :=
  fun k₁ k₂ =>
    if k₁.1 = k₂.1 ∧ k₁.1.1 ∈ torusBallModes L then
      ((transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2 : ℝ) : ℂ)
    else 0

/-- Mode-space frequency matrix `ω` on `CubicModeIdx L` (Section 6.1):
`|κ| P_⊥(κ) + π (I - P_⊥(κ))` on `k ∈ torusBallModes L`, and `π I` on all auxiliary modes
(`k = 0` and cube-minus-ball). -/
def freqMode (L : ℕ) : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ :=
  fun k₁ k₂ =>
    if k₁.1 = k₂.1 then
      if k₁.1.1 ∈ torusBallModes L then
        ((‖torusLatticeWaveVec L k₁.1.1‖ *
            transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2 +
          π * ((1 : Matrix (Fin 3) (Fin 3) ℝ) k₁.2 k₂.2 -
            transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2) : ℝ) : ℂ)
      else
        if k₁.2 = k₂.2 then (π : ℂ) else 0
    else 0

/-- Mode-space squared frequency matrix `ω²` on `CubicModeIdx L`. -/
def freqModeSq (L : ℕ) : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ :=
  freqMode L * freqMode L

/-- Explicit block-diagonal inverse `(freqMode L)⁻¹` on `CubicModeIdx L`. -/
def freqModeInv (L : ℕ) : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ :=
  fun k₁ k₂ =>
    if k₁.1 = k₂.1 then
      if k₁.1.1 ∈ torusBallModes L then
        ((‖torusLatticeWaveVec L k₁.1.1‖⁻¹ *
            transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2 +
          π⁻¹ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) k₁.2 k₂.2 -
            transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2) : ℝ) : ℂ)
      else
        if k₁.2 = k₂.2 then ((π⁻¹ : ℝ) : ℂ) else 0
    else 0

lemma neg_mem_torusBallModes {L : ℕ} {m : Fin 3 → ℤ} (hm : m ∈ torusBallModes L) :
    -m ∈ torusBallModes L := by
  rw [mem_torusBallModes] at hm ⊢
  exact ⟨neg_ne_zero.2 hm.1, by simpa [intVec_neg, norm_neg] using hm.2⟩

lemma torusLatticeWaveVec_neg (L : ℕ) (k : Fin 3 → ℤ) :
    torusLatticeWaveVec L (-k) = -torusLatticeWaveVec L k := by
  simp [torusLatticeWaveVec, intVec_neg, smul_neg]

lemma norm_torusLatticeWaveVec_ge_two_pi_div {L : ℕ} (hL : 0 < L) {m : Fin 3 → ℤ}
    (hm : m ≠ 0) : 2 * π / (L : ℝ) ≤ ‖torusLatticeWaveVec L m‖ := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hge1 : (1 : ℝ) ≤ ‖intVec m‖ := by
    have hex : ∃ i : Fin 3, m i ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    rcases hex with ⟨i, hi⟩
    have habs : (1 : ℝ) ≤ |(m i : ℝ)| := by
      have : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
      exact_mod_cast this
    exact le_trans habs (by simpa [intVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec m) i)
  unfold torusLatticeWaveVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpos : 0 < 2 * π / (L : ℝ) := by positivity
  nlinarith

lemma torusLatticeWaveVec_ne_zero {L : ℕ} (hL : 0 < L) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    torusLatticeWaveVec L m ≠ 0 := by
  have h := norm_torusLatticeWaveVec_ge_two_pi_div hL hm
  have hpos : 0 < ‖torusLatticeWaveVec L m‖ := lt_of_lt_of_le (by positivity) h
  exact norm_pos_iff.1 hpos

lemma freqMode_isHermitian (L : ℕ) : (freqMode L).IsHermitian := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  simp only [Matrix.conjTranspose_apply, freqMode, RCLike.star_def]
  by_cases hk : k₂ = k₁
  · subst hk
    simp only [↓reduceIte]
    by_cases hb : k₂.1 ∈ torusBallModes L
    · simp only [hb, ↓reduceIte, Complex.conj_ofReal, transverseProjMat_symm]
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) b a = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
        simp [Matrix.one_apply, eq_comm]
      rw [h1]
    · simp only [hb, ↓reduceIte]
      by_cases hab : b = a
      · subst hab; simp
      · have hba : a ≠ b := Ne.symm hab
        simp [hab, hba]
  · have hk' : k₁ ≠ k₂ := Ne.symm hk
    simp [hk, hk']

lemma freqMode_conj_neg (L : ℕ) (k₁ k₂ : CubicModeIdx L) :
    starRingEnd ℂ (freqMode L k₁ k₂) = freqMode L (negCubicMode k₁.1, k₁.2) (negCubicMode k₂.1, k₂.2) := by
  rcases k₁ with ⟨k₁, a⟩
  rcases k₂ with ⟨k₂, b⟩
  simp only [freqMode, negCubicMode, Subtype.mk.injEq, neg_inj]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    have hiff : (-k₁.1) ∈ torusBallModes L ↔ k₁.1 ∈ torusBallModes L :=
      ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
    by_cases hb : k₁.1 ∈ torusBallModes L
    · have hb' : -k₁.1 ∈ torusBallModes L := hiff.2 hb
      simp only [hb, hb', ↓reduceIte, Complex.conj_ofReal, torusLatticeWaveVec_neg, norm_neg,
        transverseProjMat_neg]
    · have hb' : -k₁.1 ∉ torusBallModes L := mt hiff.1 hb
      simp only [hb, hb', ↓reduceIte]
      split_ifs <;> simp
  · have hne : k₁.1 ≠ k₂.1 := fun h => hk (Subtype.ext h)
    simp [hk, hne]

lemma freqModeSq_conj_neg (L : ℕ) (k₁ k₂ : CubicModeIdx L) :
    starRingEnd ℂ (freqModeSq L k₁ k₂) =
      freqModeSq L (negCubicMode k₁.1, k₁.2) (negCubicMode k₂.1, k₂.2) := by
  unfold freqModeSq
  simp only [Matrix.mul_apply, map_sum, map_mul]
  let σ : CubicModeIdx L ≃ CubicModeIdx L :=
    Equiv.prodCongr negCubicMode_involutive.toPerm (Equiv.refl (Fin 3))
  have hσ : ∀ k : CubicModeIdx L, σ k = (negCubicMode k.1, k.2) := fun _ => rfl
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  rw [hσ, freqMode_conj_neg, freqMode_conj_neg]

lemma freqMode_comm_shiftDiag (L : ℕ) (τ : Vec3) :
    (torusShiftDiag L τ)ᴴ * freqMode L * torusShiftDiag L τ = freqMode L := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  simp only [torusShiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def, freqMode]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    have hunit : (starRingEnd ℂ) (Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ))) *
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ)) +
          -Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ) = 0 := by
        simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    calc (starRingEnd ℂ) (Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ))) *
            (if k₁.1 ∈ torusBallModes L then _ else _) *
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ))
        = ((starRingEnd ℂ) (Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ))) *
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k₁.1, τ⟫_ℝ : ℂ))) *
            (if k₁.1 ∈ torusBallModes L then _ else _) := by ring
      _ = if k₁.1 ∈ torusBallModes L then _ else _ := by rw [hunit, one_mul]
  · simp [hk]

/-- Explicit block-diagonal product `freqMode L * freqModeInv L = 1` for `L > 0`. -/
lemma freqMode_mul_freqModeInv {L : ℕ} (hL : 0 < L) :
    freqMode L * freqModeInv L = 1 := by
  have hpi := pi_pos
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [true_and]
    rw [Finset.sum_eq_single k₁]
    · by_cases hb : k₁.1 ∈ torusBallModes L
      · have hne : torusLatticeWaveVec L k₁.1 ≠ 0 :=
          torusLatticeWaveVec_ne_zero hL (mem_torusBallModes.1 hb).1
        have hkn : ‖torusLatticeWaveVec L k₁.1‖ ≠ 0 := norm_ne_zero_iff.2 hne
        set P : Matrix (Fin 3) (Fin 3) ℝ := transverseProjMat (torusLatticeWaveVec L k₁.1)
        set r : ℝ := ‖torusLatticeWaveVec L k₁.1‖
        have hP2 : P * P = P := transverseProjMat_mul_self _
        have hP1 : P * (1 - P) = 0 := transverseProjMat_mul_one_sub _
        have h1P : (1 - P) * P = 0 := one_sub_transverseProjMat_mul _
        have h11 : (1 - P) * (1 - P) = 1 - P := one_sub_transverseProjMat_mul_self _
        have hmat : (r • P + π • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P)) *
            (r⁻¹ • P + π⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P)) = 1 := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, hP1, h1P, h11, smul_zero,
            add_zero, zero_add, inv_mul_cancel₀ hkn, inv_mul_cancel₀ hpi.ne', one_smul]
          abel
        have hentry := congrArg (Complex.ofReal) (congrFun (congrFun hmat a) b)
        simpa only [freqMode, freqModeInv, hb, ↓reduceIte, Matrix.mul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, P, r,
          apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hentry
      · simp only [freqMode, freqModeInv, hb, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte]
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpi.ne', Complex.ofReal_one]
          · simp [hab]
        · intro c _ hca; simp [Ne.symm hca]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun c _ => by simp [freqMode, Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k₁)).elim
  · simp only [hk, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hk1 : k₁ = k'
    · subst hk1; simp [freqModeInv, hk]
    · simp [freqMode, hk1]

lemma freqMode_inv_eq {L : ℕ} (hL : 0 < L) : (freqMode L)⁻¹ = freqModeInv L :=
  Matrix.inv_eq_right_inv (freqMode_mul_freqModeInv hL)

/-- Helper: quadratic form of `freqMode L` splits as a sum over `k : cubicModes L`. -/
lemma freqMode_dotProduct_mulVec (L : ℕ) (z : CubicModeIdx L → ℂ) :
    star z ⬝ᵥ (freqMode L *ᵥ z) =
      ∑ k : cubicModes L,
        if k.1 ∈ torusBallModes L then
          let P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
          let zk : Fin 3 → ℂ := fun a => z (k, a)
          ((‖torusLatticeWaveVec L k.1‖ : ℝ) : ℂ) * (star zk ⬝ᵥ (P *ᵥ zk)) +
            (π : ℂ) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk))
        else
          (π : ℂ) * ∑ a : Fin 3, star (z (k, a)) * z (k, a) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ∀ a : Fin 3,
      ∑ k' : cubicModes L, ∑ b : Fin 3, freqMode L (k, a) (k', b) * z (k', b)
      = ∑ b : Fin 3, freqMode L (k, a) (k, b) * z (k, b) := by
    intro a
    rw [Finset.sum_eq_single k]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun b _ => by simp [freqMode, Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hinner]
  by_cases hb : k.1 ∈ torusBallModes L
  · simp only [hb, ↓reduceIte, freqMode, ofRealMatrix, Matrix.sub_apply, Matrix.one_apply,
      Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero] <;> ring
  · simp only [hb, ↓reduceIte, freqMode, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Pi.star_apply]; ring
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Exact quadratic form of `freqModeSq L`: sum of `‖κ‖² ‖P_⊥ z_k‖² + π² ‖(1 - P_⊥) z_k‖²` on ball
modes and `π² ‖z_k‖²` on auxiliary modes. -/
lemma freqModeSq_dotProduct_mulVec (L : ℕ) (z : CubicModeIdx L → ℂ) :
    star z ⬝ᵥ (freqModeSq L *ᵥ z) =
      ∑ k : cubicModes L,
        if k.1 ∈ torusBallModes L then
          let P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
          let zk : Fin 3 → ℂ := fun a => z (k, a)
          ((‖torusLatticeWaveVec L k.1‖ ^ 2 : ℝ) : ℂ) * (star zk ⬝ᵥ (P *ᵥ zk)) +
            ((π ^ 2 : ℝ) : ℂ) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk))
        else
          ((π ^ 2 : ℝ) : ℂ) * ∑ a : Fin 3, star (z (k, a)) * z (k, a) := by
  have hsq_entry : ∀ k₁ k₂ : CubicModeIdx L,
      freqModeSq L k₁ k₂ =
        if k₁.1 = k₂.1 then
          if k₁.1.1 ∈ torusBallModes L then
            ((‖torusLatticeWaveVec L k₁.1.1‖ ^ 2 *
                transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2 +
              π ^ 2 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) k₁.2 k₂.2 -
                transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2) : ℝ) : ℂ)
          else
            if k₁.2 = k₂.2 then ((π ^ 2 : ℝ) : ℂ) else 0
        else 0 := by
    intro ⟨k₁, a⟩ ⟨k₂, b⟩
    unfold freqModeSq
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single k₁]
      · by_cases hb : k₁.1 ∈ torusBallModes L
        · set P : Matrix (Fin 3) (Fin 3) ℝ := transverseProjMat (torusLatticeWaveVec L k₁.1)
          set r : ℝ := ‖torusLatticeWaveVec L k₁.1‖
          have hP2 : P * P = P := transverseProjMat_mul_self _
          have hP1 : P * (1 - P) = 0 := transverseProjMat_mul_one_sub _
          have h1P : (1 - P) * P = 0 := one_sub_transverseProjMat_mul _
          have h11 : (1 - P) * (1 - P) = 1 - P := one_sub_transverseProjMat_mul_self _
          have hmat : (r • P + π • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P)) *
              (r • P + π • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P))
              = (r ^ 2) • P + (π ^ 2) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, hP1, h1P, h11, smul_zero,
              add_zero, zero_add, sq]
          have hentry := congrArg (Complex.ofReal) (congrFun (congrFun hmat a) b)
          simpa only [freqMode, hb, ↓reduceIte, Matrix.mul_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Complex.ofReal_sum,
            Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, P, r] using hentry
        · simp only [freqMode, hb, ↓reduceIte]
          rw [Finset.sum_eq_single a]
          · by_cases hab : a = b
            · subst hab; simp [sq]
            · simp [hab]
          · intro c _ hca; simp [Ne.symm hca]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun c _ => by simp [freqMode, Ne.symm hk']
      · intro hk; exact (hk (Finset.mem_univ k₁)).elim
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hk1 : k₁ = k'
      · subst hk1; simp [freqMode, hk]
      · simp [freqMode, hk1]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ∀ a : Fin 3,
      ∑ k' : cubicModes L, ∑ b : Fin 3, freqModeSq L (k, a) (k', b) * z (k', b)
      = ∑ b : Fin 3, freqModeSq L (k, a) (k, b) * z (k, b) := by
    intro a
    rw [Finset.sum_eq_single k]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun b _ => by simp [hsq_entry, Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hinner, hsq_entry]
  by_cases hb : k.1 ∈ torusBallModes L
  · simp only [hb, ↓reduceIte, ofRealMatrix, Matrix.sub_apply, Matrix.one_apply,
      Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero] <;> ring
  · simp only [hb, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Pi.star_apply]; ring
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Spectral bounds on `freqMode L`: `min (2π / L) π • I ≤ freqMode L ≤ π • I` for every `L > 0`. -/
theorem freqMode_bounds {L : ℕ} (hL : 0 < L) :
    ((min (2 * π / (L : ℝ)) π : ℝ) : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ)
      ≤ freqMode L ∧
    freqMode L ≤ (π : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set c : ℝ := min (2 * π / (L : ℝ)) π
  have hcm_le_pi : c ≤ π := min_le_right _ _
  have hcm_le_2piL : c ≤ 2 * π / (L : ℝ) := min_le_left _ _
  have hdot_one : ∀ z : CubicModeIdx L → ℂ,
      star z ⬝ᵥ ((1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) *ᵥ z)
        = ∑ k : cubicModes L, ∑ a : Fin 3, star (z (k, a)) * z (k, a) := by
    intro z
    simp [dotProduct, Matrix.one_mulVec, Fintype.sum_prod_type]
  have hsplit_P : ∀ (k : cubicModes L) (zk : Fin 3 → ℂ),
      let P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
      (star zk ⬝ᵥ (P *ᵥ zk)) + (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk))
        = ∑ a : Fin 3, star (zk a) * zk a := by
    intro k zk P
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rfl
  have hsmul_herm : ∀ (r : ℝ), ((r : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ)).IsHermitian := fun r => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one]
  constructor
  · change (freqMode L - (c : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ)).PosSemidef
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨(freqMode_isHermitian L).sub (hsmul_herm c), fun z => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      freqMode_dotProduct_mulVec, hdot_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hb : k.1 ∈ torusBallModes L
    · simp only [hb, ↓reduceIte]
      set P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
      set zk : Fin 3 → ℂ := fun a => z (k, a)
      have hP_psd : P.PosSemidef := ofRealMatrix_posSemidef (transverseProjMat_posSemidef _)
      have hQ_psd : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - P).PosSemidef := by
        rw [← ofRealMatrix_one, ← ofRealMatrix_sub]
        exact ofRealMatrix_posSemidef (transverseProjMat_le_one _)
      rw [← hsplit_P k zk, mul_add]
      have hrew : ((‖torusLatticeWaveVec L k.1‖ : ℝ) : ℂ) * (star zk ⬝ᵥ (P *ᵥ zk)) +
            (π : ℂ) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk)) -
            ((c : ℂ) * (star zk ⬝ᵥ (P *ᵥ zk)) +
              (c : ℂ) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk)))
          = (((‖torusLatticeWaveVec L k.1‖ - c : ℝ) : ℂ)) * (star zk ⬝ᵥ (P *ᵥ zk)) +
            (((π - c : ℝ) : ℂ)) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk)) := by
        push_cast; ring
      rw [hrew]
      have hk_ge : c ≤ ‖torusLatticeWaveVec L k.1‖ :=
        le_trans hcm_le_2piL (norm_torusLatticeWaveVec_ge_two_pi_div hL (mem_torusBallModes.1 hb).1)
      exact add_nonneg
        (mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (sub_nonneg.2 hk_ge))
          (hP_psd.dotProduct_mulVec_nonneg zk))
        (mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (sub_nonneg.2 hcm_le_pi))
          (hQ_psd.dotProduct_mulVec_nonneg zk))
    · simp only [hb, ↓reduceIte]
      have hrew : (π : ℂ) * (∑ a : Fin 3, star (z (k, a)) * z (k, a)) -
            (c : ℂ) * (∑ a : Fin 3, star (z (k, a)) * z (k, a))
          = ((π - c : ℝ) : ℂ) * (∑ a : Fin 3, star (z (k, a)) * z (k, a)) := by
        push_cast; ring
      rw [hrew]
      exact mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (sub_nonneg.2 hcm_le_pi))
        (Finset.sum_nonneg fun a _ => star_mul_self_nonneg _)
  · change ((π : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) - freqMode L).PosSemidef
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hsmul_herm π).sub (freqMode_isHermitian L), fun z => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      freqMode_dotProduct_mulVec, hdot_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hb : k.1 ∈ torusBallModes L
    · simp only [hb, ↓reduceIte]
      set P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
      set zk : Fin 3 → ℂ := fun a => z (k, a)
      have hP_psd : P.PosSemidef := ofRealMatrix_posSemidef (transverseProjMat_posSemidef _)
      rw [← hsplit_P k zk, mul_add]
      have hrew : ((π : ℂ) * (star zk ⬝ᵥ (P *ᵥ zk)) +
            (π : ℂ) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk))) -
            (((‖torusLatticeWaveVec L k.1‖ : ℝ) : ℂ) * (star zk ⬝ᵥ (P *ᵥ zk)) +
              (π : ℂ) * (star zk ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ zk)))
          = (((π - ‖torusLatticeWaveVec L k.1‖ : ℝ) : ℂ)) * (star zk ⬝ᵥ (P *ᵥ zk)) := by
        push_cast; ring
      rw [hrew]
      have hk_lt := norm_torusLatticeWaveVec_lt_pi_of_ball hL hb
      exact mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (sub_nonneg.2 hk_lt.le))
        (hP_psd.dotProduct_mulVec_nonneg zk)
    · simp only [hb, ↓reduceIte, sub_self, le_rfl]

theorem freqMode_posDef {L : ℕ} (hL : 0 < L) : (freqMode L).PosDef := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hc : 0 < min (2 * π / (L : ℝ)) π := lt_min (by positivity) hpi
  have hlo := (freqMode_bounds hL).1
  have h1 : (((min (2 * π / (L : ℝ)) π : ℝ) : ℂ) •
      (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ)).PosDef :=
    Matrix.PosDef.one.smul ((RCLike.ofReal_pos (K := ℂ)).2 hc)
  have heq : freqMode L =
      ((min (2 * π / (L : ℝ)) π : ℝ) : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) +
      (freqMode L - ((min (2 * π / (L : ℝ)) π : ℝ) : ℂ) • 1) := by abel
  rw [heq]
  exact h1.add_posSemidef hlo

theorem freqModeSq_posDef {L : ℕ} (hL : 0 < L) : (freqModeSq L).PosDef := by
  unfold freqModeSq
  have h := (freqMode_posDef hL).posSemidef.isHermitian
  have hpd := freqMode_posDef hL
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h.eq], fun z hz => ?_⟩
  have hnz : freqMode L *ᵥ z ≠ 0 := by
    intro h0
    have := hpd.dotProduct_mulVec_pos hz
    rw [h0, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hrew : star z ⬝ᵥ ((freqMode L * freqMode L) *ᵥ z)
      = star (freqMode L *ᵥ z) ⬝ᵥ (freqMode L *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hst : star (freqMode L *ᵥ z) = star z ᵥ* (freqMode L)ᴴ := by
      ext i
      simp [mulVec, vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hst, h.eq]
  rw [hrew]
  obtain ⟨i₀, hi₀⟩ : ∃ i, (freqMode L *ᵥ z) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hnz (funext hall)
  have hpos_i : 0 < star ((freqMode L *ᵥ z) i₀) * (freqMode L *ᵥ z) i₀ := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    exact (RCLike.ofReal_pos (K := ℂ)).2 (sq_pos_of_pos (norm_pos_iff.2 hi₀))
  exact Finset.sum_pos' (fun i _ => star_mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, hpos_i⟩

lemma cfc_sqrt_freqModeSq {L : ℕ} (hL : 0 < L) :
    CFC.sqrt (freqModeSq L) = freqMode L := by
  apply CFC.sqrt_unique
  · rfl
  · exact (freqMode_posDef hL).posSemidef.nonneg

/-- Real symmetric frequency matrix `ω` in sinc coordinates `SincIdx L`. -/
def freqSinc (L : ℕ) (τ : Vec3) : Matrix (SincIdx L) (SincIdx L) ℝ :=
  toSincRealMat L τ (freqMode L)

/-- Real symmetric squared frequency matrix `ω²` in sinc coordinates `SincIdx L`. -/
def freqSqSinc (L : ℕ) (τ : Vec3) : Matrix (SincIdx L) (SincIdx L) ℝ :=
  toSincRealMat L τ (freqModeSq L)

lemma ofRealMatrix_freqSinc (L : ℕ) (τ : Vec3) :
    ofRealMatrix (freqSinc L τ) = (torusFieldDFT L τ)ᴴ * freqMode L * torusFieldDFT L τ :=
  ofRealMatrix_toSincRealMat τ (freqMode_conj_neg L)

lemma ofRealMatrix_freqSqSinc (L : ℕ) (τ : Vec3) :
    ofRealMatrix (freqSqSinc L τ) = (torusFieldDFT L τ)ᴴ * freqModeSq L * torusFieldDFT L τ :=
  ofRealMatrix_toSincRealMat τ (freqModeSq_conj_neg L)

/-- **Proposition 6.9(iv) (frequency shift invariance)**: `freqSinc L τ` and `freqSqSinc L τ` are
independent of the lattice translation `τ ∈ ℝ³`. -/
theorem freqSinc_shift_invariant (L : ℕ) (τ : Vec3) :
    freqSinc L τ = freqSinc L 0 ∧ freqSqSinc L τ = freqSqSinc L 0 := by
  have h1 : (torusFieldDFT L τ)ᴴ * freqMode L * torusFieldDFT L τ
      = (torusFieldDFT L 0)ᴴ * freqMode L * torusFieldDFT L 0 := by
    rw [torusFieldDFT_eq_shiftDiag_mul L τ, Matrix.conjTranspose_mul]
    calc (torusFieldDFT L 0)ᴴ * (torusShiftDiag L τ)ᴴ * freqMode L *
            (torusShiftDiag L τ * torusFieldDFT L 0)
        = (torusFieldDFT L 0)ᴴ * ((torusShiftDiag L τ)ᴴ * freqMode L * torusShiftDiag L τ) *
            torusFieldDFT L 0 := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L 0)ᴴ * freqMode L * torusFieldDFT L 0 := by
            rw [freqMode_comm_shiftDiag]
  have h2 : (torusFieldDFT L τ)ᴴ * freqModeSq L * torusFieldDFT L τ
      = (torusFieldDFT L 0)ᴴ * freqModeSq L * torusFieldDFT L 0 := by
    unfold freqModeSq
    rw [torusFieldDFT_eq_shiftDiag_mul L τ, Matrix.conjTranspose_mul]
    have hsq_comm : (torusShiftDiag L τ)ᴴ * (freqMode L * freqMode L) * torusShiftDiag L τ
        = freqMode L * freqMode L := by
      calc (torusShiftDiag L τ)ᴴ * (freqMode L * freqMode L) * torusShiftDiag L τ
          = ((torusShiftDiag L τ)ᴴ * freqMode L * torusShiftDiag L τ) *
              ((torusShiftDiag L τ)ᴴ * freqMode L * torusShiftDiag L τ) := by
                simp only [Matrix.mul_assoc]
                have hmid : torusShiftDiag L τ * ((torusShiftDiag L τ)ᴴ * (freqMode L * torusShiftDiag L τ))
                    = freqMode L * torusShiftDiag L τ := by
                  rw [← Matrix.mul_assoc (torusShiftDiag L τ), torusShiftDiag_mul_conjTranspose,
                    Matrix.one_mul]
                rw [hmid]
        _ = freqMode L * freqMode L := by rw [freqMode_comm_shiftDiag]
    calc (torusFieldDFT L 0)ᴴ * (torusShiftDiag L τ)ᴴ * (freqMode L * freqMode L) *
            (torusShiftDiag L τ * torusFieldDFT L 0)
        = (torusFieldDFT L 0)ᴴ * ((torusShiftDiag L τ)ᴴ * (freqMode L * freqMode L) *
            torusShiftDiag L τ) * torusFieldDFT L 0 := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L 0)ᴴ * (freqMode L * freqMode L) * torusFieldDFT L 0 := by rw [hsq_comm]
  constructor <;> simp only [freqSinc, freqSqSinc, toSincRealMat, h1, h2]

lemma freqSinc_mul_self {L : ℕ} (hL : Odd L) (τ : Vec3) :
    freqSinc L τ * freqSinc L τ = freqSqSinc L τ := by
  have hC : ofRealMatrix (freqSinc L τ * freqSinc L τ) = ofRealMatrix (freqSqSinc L τ) := by
    rw [ofRealMatrix_mul, ofRealMatrix_freqSinc, ofRealMatrix_freqSqSinc, freqModeSq]
    calc ((torusFieldDFT L τ)ᴴ * freqMode L * torusFieldDFT L τ) *
            ((torusFieldDFT L τ)ᴴ * freqMode L * torusFieldDFT L τ)
        = (torusFieldDFT L τ)ᴴ * freqMode L * (torusFieldDFT L τ * (torusFieldDFT L τ)ᴴ) *
            freqMode L * torusFieldDFT L τ := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L τ)ᴴ * (freqMode L * freqMode L) * torusFieldDFT L τ := by
            rw [torusFieldDFT_mul_conjTranspose hL τ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  ext m n
  exact Complex.ofReal_injective (congrFun (congrFun hC m) n)

lemma freqSinc_posDef {L : ℕ} (hL : Odd L) (τ : Vec3) : (freqSinc L τ).PosDef := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hU_inj : Function.Injective (torusFieldDFT L τ).mulVec := fun x y hxy => by
    have h1 := congrArg (torusFieldDFT L τ)ᴴ.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, torusFieldDFT_conjTranspose_mul_self hL τ,
      Matrix.one_mulVec] using h1
  have hpdC : (ofRealMatrix (freqSinc L τ)).PosDef := by
    rw [ofRealMatrix_freqSinc]
    exact (freqMode_posDef hLpos).conjTranspose_mul_mul_same hU_inj
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_of_ofRealMatrix hpdC.posSemidef).isHermitian, fun x hx => ?_⟩
  have hxC : (fun i => (x i : ℂ)) ≠ 0 := by
    intro h0; apply hx; funext i; exact Complex.ofReal_injective (congrFun h0 i)
  have hpos := hpdC.dotProduct_mulVec_pos hxC
  have heq : star (fun i => (x i : ℂ)) ⬝ᵥ (ofRealMatrix (freqSinc L τ) *ᵥ fun i => (x i : ℂ))
      = ((x ⬝ᵥ (freqSinc L τ *ᵥ x) : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, ofRealMatrix]
  rw [heq] at hpos
  exact (RCLike.ofReal_pos (K := ℂ)).1 hpos

lemma freqSqSinc_posDef {L : ℕ} (hL : Odd L) (τ : Vec3) : (freqSqSinc L τ).PosDef := by
  rw [← freqSinc_mul_self hL τ]
  have hpd := freqSinc_posDef hL τ
  have h := hpd.isHermitian
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h.eq], fun x hx => ?_⟩
  have hnz : freqSinc L τ *ᵥ x ≠ 0 := by
    intro h0
    have := hpd.dotProduct_mulVec_pos hx
    rw [h0, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hrew : star x ⬝ᵥ ((freqSinc L τ * freqSinc L τ) *ᵥ x)
      = star (freqSinc L τ *ᵥ x) ⬝ᵥ (freqSinc L τ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hst : star (freqSinc L τ *ᵥ x) = star x ᵥ* (freqSinc L τ)ᴴ := by
      ext i
      simp [mulVec, vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hst, h.eq]
  rw [hrew]
  obtain ⟨i₀, hi₀⟩ : ∃ i, (freqSinc L τ *ᵥ x) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hnz (funext hall)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.2 hi₀⟩

lemma cfc_sqrt_freqSqSinc {L : ℕ} (hL : Odd L) (τ : Vec3) :
    CFC.sqrt (freqSqSinc L τ) = freqSinc L τ := by
  apply CFC.sqrt_unique
  · exact freqSinc_mul_self hL τ
  · exact (freqSinc_posDef hL τ).posSemidef.nonneg

lemma ofRealMatrix_freqSinc_inv {L : ℕ} (hL : Odd L) (τ : Vec3) :
    ofRealMatrix (freqSinc L τ)⁻¹ = (torusFieldDFT L τ)ᴴ * freqModeInv L * torusFieldDFT L τ := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  rw [ofRealMatrix_inv (freqSinc_posDef hL τ), ofRealMatrix_freqSinc]
  apply Matrix.inv_eq_right_inv
  calc ((torusFieldDFT L τ)ᴴ * freqMode L * torusFieldDFT L τ) *
        ((torusFieldDFT L τ)ᴴ * freqModeInv L * torusFieldDFT L τ)
      = (torusFieldDFT L τ)ᴴ * freqMode L * (torusFieldDFT L τ * (torusFieldDFT L τ)ᴴ) *
          freqModeInv L * torusFieldDFT L τ := by simp only [Matrix.mul_assoc]
    _ = (torusFieldDFT L τ)ᴴ * (freqMode L * freqModeInv L) * torusFieldDFT L τ := by
          rw [torusFieldDFT_mul_conjTranspose hL τ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [freqMode_mul_freqModeInv hLpos, Matrix.mul_one,
            torusFieldDFT_conjTranspose_mul_self hL τ]

/-- Spectral upper bound `freqSinc L τ ≤ π • I` (hence `≤ √3 π • I`) for odd `L`. -/
theorem freqSinc_le_pi {L : ℕ} (hL : Odd L) (τ : Vec3) :
    freqSinc L τ ≤ π • (1 : Matrix (SincIdx L) (SincIdx L) ℝ) := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hC : ((π : ℂ) • (1 : Matrix (SincIdx L) (SincIdx L) ℂ) - ofRealMatrix (freqSinc L τ)).PosSemidef := by
    have hdiff : ((π : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) - freqMode L).PosSemidef :=
      (freqMode_bounds hLpos).2
    have hconj := hdiff.conjTranspose_mul_mul_same (torusFieldDFT L τ)
    have hrew : (torusFieldDFT L τ)ᴴ * ((π : ℂ) • (1 : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ) - freqMode L) *
          torusFieldDFT L τ
        = (π : ℂ) • (1 : Matrix (SincIdx L) (SincIdx L) ℂ) - ofRealMatrix (freqSinc L τ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        torusFieldDFT_conjTranspose_mul_self hL τ, ofRealMatrix_freqSinc]
    rwa [hrew] at hconj
  change (π • (1 : Matrix (SincIdx L) (SincIdx L) ℝ) - freqSinc L τ).PosSemidef
  apply posSemidef_of_ofRealMatrix
  simpa [ofRealMatrix_sub, ofRealMatrix_smul, ofRealMatrix_one] using hC

/-- **Proposition 6.9(ii), concrete zero-point energy bound**: for any subset `S ⊆ (Fin 3 → Fin L)`
of `n_b³` sites and the corresponding block-box coordinate projection `P_in` on `SincIdx L`,
`0 ≤ (1 / 2) Tr(P_in ω P_in) ≤ (3 π / 2) n_b³ ≤ (3 √3 π / 2) n_b³`. -/
theorem finiteMode_zero_point_bound {L : ℕ} (hL : Odd L) (τ : Vec3)
    (S : Finset (Fin 3 → Fin L)) {n_b : ℕ} (hS : S.card = n_b ^ 3) :
    let P_in : Matrix (SincIdx L) (SincIdx L) ℝ :=
      Matrix.diagonal fun p => if p.1 ∈ S then 1 else 0
    0 ≤ (1 / 2 : ℝ) * (P_in * freqSinc L τ * P_in).trace ∧
    (1 / 2 : ℝ) * (P_in * freqSinc L τ * P_in).trace ≤ 3 * π / 2 * (n_b : ℝ) ^ 3 ∧
    3 * π / 2 * (n_b : ℝ) ^ 3 ≤ 3 * √3 * π / 2 * (n_b : ℝ) ^ 3 := by
  intro P_in
  have hpi := pi_pos
  have hP_herm : P_in.IsHermitian := Matrix.isHermitian_diagonal _
  have hP_idem : P_in * P_in = P_in := by
    ext p q
    simp only [P_in, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hP_tr : P_in.trace = 3 * (n_b : ℝ) ^ 3 := by
    simp only [P_in, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin, hS]
    push_cast; ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (P_in * freqSinc L τ * P_in).trace := by
    have hpsd : (P_in * freqSinc L τ * P_in).PosSemidef := by
      have h := (freqSinc_posDef hL τ).posSemidef.conjTranspose_mul_mul_same P_in
      rwa [hP_herm.eq] at h
    exact mul_nonneg (by norm_num) hpsd.trace_nonneg
  have hub : (1 / 2 : ℝ) * (P_in * freqSinc L τ * P_in).trace ≤ 3 * π / 2 * (n_b : ℝ) ^ 3 := by
    have hdiff : (π • (1 : Matrix (SincIdx L) (SincIdx L) ℝ) - freqSinc L τ).PosSemidef :=
      freqSinc_le_pi hL τ
    have hconj := hdiff.conjTranspose_mul_mul_same P_in
    have htr_nn : 0 ≤ (P_inᴴ * (π • 1 - freqSinc L τ) * P_in).trace := hconj.trace_nonneg
    have hrew : P_inᴴ * (π • (1 : Matrix (SincIdx L) (SincIdx L) ℝ) - freqSinc L τ) * P_in
        = π • P_in - P_in * freqSinc L τ * P_in := by
      rw [hP_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hP_idem]
    rw [hrew, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hP_tr] at htr_nn
    linarith
  have hsqrt3 : (1 : ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hcmp : 3 * π / 2 * (n_b : ℝ) ^ 3 ≤ 3 * √3 * π / 2 * (n_b : ℝ) ^ 3 := by
    have hcoeff : 3 * π / 2 ≤ 3 * √3 * π / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  exact ⟨hnn, hub, hcmp⟩

end FrequencyMatrices

/-! ### Part 4: Physical Torus Magnetic Field `B_q`, Gradient `∇ B_q`, and Weight Matrix `Θ` -/

section PhysicalFieldAndWeight

/-- Fourier coefficients `c = U_τ *ᵥ q` of a real sinc configuration `q : SincIdx L → ℝ`. -/
def sincToModeVec (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) : CubicModeIdx L → ℂ :=
  torusFieldDFT L τ *ᵥ fun m => (q m : ℂ)

lemma sincToModeVec_conj_neg (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (k : cubicModes L) (a : Fin 3) :
    starRingEnd ℂ (sincToModeVec L τ q (k, a)) = sincToModeVec L τ q (negCubicMode k, a) := by
  simp only [sincToModeVec, mulVec, dotProduct, map_sum, map_mul, Complex.conj_ofReal,
    star_torusFieldDFT]

/-- Physical torus magnetic field `B_q(x) = (Π' X q)(x)` for real sinc coordinates `q`. -/
def torusPhysField (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (i : Fin 3) : ℂ :=
  ∑ k : cubicModes L,
    if k.1 ∈ torusBallModes L then
      torusPlaneWave L k.1 x *
        ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
          sincToModeVec L τ q (k, a)
    else 0

/-- Spatial partial derivative `∂_α (B_q)_i(x)` of `torusPhysField`. -/
def torusPhysFieldGrad (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (α i : Fin 3) : ℂ :=
  ∑ k : cubicModes L,
    if k.1 ∈ torusBallModes L then
      (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
        ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
          sincToModeVec L τ q (k, a)
    else 0

lemma star_torusPlaneWave (L : ℕ) (k : Fin 3 → ℤ) (x : Vec3) :
    starRingEnd ℂ (torusPlaneWave L k x) = torusPlaneWave L (-k) x := by
  unfold torusPlaneWave
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, torusLatticeWaveVec_neg,
    inner_neg_left, Complex.ofReal_neg]
  ring

/-- For odd `L`, `torusPhysField L τ q x` is strictly real-valued. -/
theorem torusPhysField_im_eq_zero (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (i : Fin 3) :
    (torusPhysField L τ q x i).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold torusPhysField
  rw [map_sum]
  refine Finset.sum_bij (fun k _ => negCubicMode k) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => negCubicMode_involutive.injective h)
    (fun k _ => ⟨negCubicMode k, Finset.mem_univ _, negCubicMode_involutive k⟩) fun k _ => ?_
  have hiff : (-k.1) ∈ torusBallModes L ↔ k.1 ∈ torusBallModes L :=
    ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
  by_cases hb : k.1 ∈ torusBallModes L
  · have hb' : -k.1 ∈ torusBallModes L := hiff.2 hb
    simp only [negCubicMode, hb, hb', ↓reduceIte, map_mul, map_sum, Complex.conj_ofReal,
      star_torusPlaneWave, sincToModeVec_conj_neg, torusLatticeWaveVec_neg, transverseProjMat_neg]
  · have hb' : -k.1 ∉ torusBallModes L := mt hiff.1 hb
    simp [negCubicMode, hb, hb']

/-- For odd `L`, `torusPhysFieldGrad L τ q x α i` is strictly real-valued. -/
theorem torusPhysFieldGrad_im_eq_zero (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (α i : Fin 3) :
    (torusPhysFieldGrad L τ q x α i).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold torusPhysFieldGrad
  rw [map_sum]
  refine Finset.sum_bij (fun k _ => negCubicMode k) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => negCubicMode_involutive.injective h)
    (fun k _ => ⟨negCubicMode k, Finset.mem_univ _, negCubicMode_involutive k⟩) fun k _ => ?_
  have hiff : (-k.1) ∈ torusBallModes L ↔ k.1 ∈ torusBallModes L :=
    ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
  by_cases hb : k.1 ∈ torusBallModes L
  · have hb' : -k.1 ∈ torusBallModes L := hiff.2 hb
    simp only [negCubicMode, hb, hb', ↓reduceIte, map_mul, map_sum, Complex.conj_I,
      Complex.conj_ofReal, star_torusPlaneWave, sincToModeVec_conj_neg, torusLatticeWaveVec_neg,
      PiLp.neg_apply, Complex.ofReal_neg, transverseProjMat_neg]
    ring
  · have hb' : -k.1 ∉ torusBallModes L := mt hiff.1 hb
    simp [negCubicMode, hb, hb']

/-- Exact spatial directional derivative of `torusPhysField`:
`d/dt|_{t=0} (B_q)_i(x + t e_α) = torusPhysFieldGrad L τ q x α i`. -/
theorem hasDerivAt_torusPhysField (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (α i : Fin 3) :
    HasDerivAt (fun t : ℝ => torusPhysField L τ q (x + t • Foundations.Analysis.stdBasis α) i)
      (torusPhysFieldGrad L τ q x α i) 0 := by
  unfold torusPhysField torusPhysFieldGrad
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (k : cubicModes L) (t : ℝ) =>
      if k.1 ∈ torusBallModes L then
        torusPlaneWave L k.1 (x + t • Foundations.Analysis.stdBasis α) *
          ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
            sincToModeVec L τ q (k, a)
      else 0)
    (A' := fun k : cubicModes L =>
      if k.1 ∈ torusBallModes L then
        (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
          ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
            sincToModeVec L τ q (k, a)
      else 0)
    (x := (0 : ℝ)) fun k _ => by
      by_cases hb : k.1 ∈ torusBallModes L
      · simp only [hb, ↓reduceIte]
        have hlin : ∀ t : ℝ,
            ⟪torusLatticeWaveVec L k.1, x + t • Foundations.Analysis.stdBasis α⟫_ℝ =
              ⟪torusLatticeWaveVec L k.1, x⟫_ℝ + t * torusLatticeWaveVec L k.1 α := by
          intro t
          rw [inner_add_right, inner_smul_right]
          have hstd : ⟪torusLatticeWaveVec L k.1, Foundations.Analysis.stdBasis α⟫_ℝ
              = torusLatticeWaveVec L k.1 α := by
            rw [real_inner_comm]
            simp [Foundations.Analysis.stdBasis, PiLp.inner_apply]
          rw [hstd]
        have hd_arg : HasDerivAt
            (fun t : ℝ => Complex.I * (⟪torusLatticeWaveVec L k.1,
              x + t • Foundations.Analysis.stdBasis α⟫_ℝ : ℂ))
            (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) 0 := by
          have hfn : (fun t : ℝ => Complex.I * (⟪torusLatticeWaveVec L k.1,
                x + t • Foundations.Analysis.stdBasis α⟫_ℝ : ℂ))
              = fun t : ℝ => Complex.I * ((⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ) +
                  (t : ℂ) * (torusLatticeWaveVec L k.1 α : ℂ)) := by
            funext t; rw [hlin t, Complex.ofReal_add, Complex.ofReal_mul]
          rw [hfn]
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (torusLatticeWaveVec L k.1 α : ℂ))
              (torusLatticeWaveVec L k.1 α : ℂ) 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
              (torusLatticeWaveVec L k.1 α : ℂ)
          have h2 := (h1.const_add (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ)).const_mul Complex.I
          exact h2
        have hd_exp : HasDerivAt
            (fun t : ℝ => torusPlaneWave L k.1 (x + t • Foundations.Analysis.stdBasis α))
            ((Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x) 0 := by
          unfold torusPlaneWave
          have hexp := hd_arg.cexp
          have hmul := hexp.const_mul (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
          simp only [zero_smul, add_zero] at hmul
          convert hmul using 1
          ring
        exact hd_exp.mul_const _
      · simp only [hb, ↓reduceIte]
        exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  simpa using hsum

/-- **Proposition 6.9(iv) (field shift covariance)**: translating both the sinc lattice and the
evaluation point by `τ` leaves `B_q` and `∇ B_q` unchanged: `B_{q,τ}(x + τ) = B_{q,0}(x)`. -/
theorem torusPhysField_shift_invariant (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) :
    (∀ i, torusPhysField L τ q (x + τ) i = torusPhysField L 0 q x i) ∧
    (∀ α i, torusPhysFieldGrad L τ q (x + τ) α i = torusPhysFieldGrad L 0 q x α i) := by
  have hmode : ∀ k : cubicModes L, ∀ a : Fin 3,
      sincToModeVec L τ q (k, a) =
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) *
          sincToModeVec L 0 q (k, a) := by
    intro k a
    unfold sincToModeVec
    rw [torusFieldDFT_eq_shiftDiag_mul L τ, ← Matrix.mulVec_mulVec]
    simp [torusShiftDiag, Matrix.mulVec_diagonal]
  have hpw : ∀ k : cubicModes L,
      torusPlaneWave L k.1 (x + τ) *
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ))
      = torusPlaneWave L k.1 x := by
    intro k
    unfold torusPlaneWave
    rw [mul_assoc, ← Complex.exp_add, inner_add_right, Complex.ofReal_add]
    congr 2; ring
  constructor
  · intro i
    unfold torusPhysField
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp_rw [hmode k]
      have hpull : ∑ a : Fin 3,
            ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) *
                sincToModeVec L 0 q (k, a))
          = Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                sincToModeVec L 0 q (k, a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull, ← mul_assoc, hpw k]
    · rfl
  · intro α i
    unfold torusPhysFieldGrad
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp_rw [hmode k]
      have hpull : ∑ a : Fin 3,
            ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) *
                sincToModeVec L 0 q (k, a))
          = Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                sincToModeVec L 0 q (k, a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull]
      calc (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 (x + τ) *
              (Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ)) *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  sincToModeVec L 0 q (k, a))
          = (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) *
              (torusPlaneWave L k.1 (x + τ) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, τ⟫_ℝ : ℂ))) *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                sincToModeVec L 0 q (k, a) := by ring
        _ = (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                sincToModeVec L 0 q (k, a) := by rw [hpw k]
    · rfl

/-- Mode-space weight matrix `Θ_mode := Π' (-∇ · θ ∇) Π'` on `CubicModeIdx L` (Lemma 6.8). -/
def weightMatMode (L : ℕ) (θ : Vec3 → ℝ) : Matrix (CubicModeIdx L) (CubicModeIdx L) ℂ :=
  fun k₁ k₂ =>
    if k₁.1.1 ∈ torusBallModes L ∧ k₂.1.1 ∈ torusBallModes L then
      ((⟪torusLatticeWaveVec L k₁.1.1, torusLatticeWaveVec L k₂.1.1⟫_ℝ : ℝ) : ℂ) *
        (∫ x in openOriginCube (L : ℝ),
          ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1.1 x) * torusPlaneWave L k₂.1.1 x) *
        (((transverseProjMat (torusLatticeWaveVec L k₁.1.1) *
          transverseProjMat (torusLatticeWaveVec L k₂.1.1)) k₁.2 k₂.2 : ℝ) : ℂ)
    else 0

/-- Real symmetric weight matrix `Θ := X^* Π' (-∇ · θ ∇) Π' X` in sinc coordinates `SincIdx L`. -/
def weightMatSinc (L : ℕ) (τ : Vec3) (θ : Vec3 → ℝ) : Matrix (SincIdx L) (SincIdx L) ℝ :=
  toSincRealMat L τ (weightMatMode L θ)

lemma weightMatMode_isHermitian (L : ℕ) (θ : Vec3 → ℝ) :
    (weightMatMode L θ).IsHermitian := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  simp only [Matrix.conjTranspose_apply, weightMatMode, RCLike.star_def]
  by_cases h : k₂.1 ∈ torusBallModes L ∧ k₁.1 ∈ torusBallModes L
  · simp only [h.1, h.2, and_self, ↓reduceIte, map_mul, Complex.conj_ofReal]
    have h1 : ⟪torusLatticeWaveVec L k₂.1, torusLatticeWaveVec L k₁.1⟫_ℝ =
        ⟪torusLatticeWaveVec L k₁.1, torusLatticeWaveVec L k₂.1⟫_ℝ := real_inner_comm _ _
    have h2 : (transverseProjMat (torusLatticeWaveVec L k₂.1) *
          transverseProjMat (torusLatticeWaveVec L k₁.1)) b a
        = (transverseProjMat (torusLatticeWaveVec L k₁.1) *
          transverseProjMat (torusLatticeWaveVec L k₂.1)) a b := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [transverseProjMat_symm _ r b, transverseProjMat_symm _ a r, mul_comm]
    have h3 : starRingEnd ℂ (∫ x in openOriginCube (L : ℝ),
          ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₂.1 x) * torusPlaneWave L k₁.1 x)
        = ∫ x in openOriginCube (L : ℝ),
          ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x := by
      have hcomm := Complex.conjCLE.integral_comp_comm
        (μ := volume.restrict (openOriginCube (L : ℝ)))
        (φ := fun x => ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₂.1 x) *
          torusPlaneWave L k₁.1 x)
      change Complex.conjCLE _ = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    rw [h1, h2, h3]
  · have h' : ¬(k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

lemma weightMatMode_conj_neg (L : ℕ) (θ : Vec3 → ℝ) (k₁ k₂ : CubicModeIdx L) :
    starRingEnd ℂ (weightMatMode L θ k₁ k₂) =
      weightMatMode L θ (negCubicMode k₁.1, k₁.2) (negCubicMode k₂.1, k₂.2) := by
  rcases k₁ with ⟨k₁, a⟩
  rcases k₂ with ⟨k₂, b⟩
  simp only [weightMatMode, negCubicMode]
  have hiff1 : (-k₁.1) ∈ torusBallModes L ↔ k₁.1 ∈ torusBallModes L :=
    ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
  have hiff2 : (-k₂.1) ∈ torusBallModes L ↔ k₂.1 ∈ torusBallModes L :=
    ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
  by_cases h : k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L
  · have h1' : -k₁.1 ∈ torusBallModes L := hiff1.2 h.1
    have h2' : -k₂.1 ∈ torusBallModes L := hiff2.2 h.2
    simp only [h.1, h.2, h1', h2', and_self, ↓reduceIte, map_mul, Complex.conj_ofReal,
      torusLatticeWaveVec_neg, inner_neg_left, inner_neg_right, neg_neg, transverseProjMat_neg]
    congr 2
    have hcomm := Complex.conjCLE.integral_comp_comm
      (μ := volume.restrict (openOriginCube (L : ℝ)))
      (φ := fun x => ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) *
        torusPlaneWave L k₂.1 x)
    change Complex.conjCLE _ = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [star_torusPlaneWave L k₂.1 x, star_torusPlaneWave L (-k₁.1) x, neg_neg]
  · have h' : ¬((-k₁.1) ∈ torusBallModes L ∧ (-k₂.1) ∈ torusBallModes L) :=
      fun ⟨h1, h2⟩ => h ⟨hiff1.1 h1, hiff2.1 h2⟩
    simp [h, h']

lemma ofRealMatrix_weightMatSinc (L : ℕ) (τ : Vec3) (θ : Vec3 → ℝ) :
    ofRealMatrix (weightMatSinc L τ θ) =
      (torusFieldDFT L τ)ᴴ * weightMatMode L θ * torusFieldDFT L τ :=
  ofRealMatrix_toSincRealMat τ (weightMatMode_conj_neg L θ)

/-- Helper: quadratic form of `weightMatMode L θ` equals the weighted field gradient energy
`∫_{(0,L)³} θ(x) |∇ B_c(x)|² dx`. -/
lemma weightMatMode_dotProduct_mulVec {L : ℕ} {θ : Vec3 → ℝ}
    (hθ_int : IntegrableOn θ (openOriginCube (L : ℝ)) volume)
    (c : CubicModeIdx L → ℂ) :
    star c ⬝ᵥ (weightMatMode L θ *ᵥ c) =
      ((∫ x in openOriginCube (L : ℝ),
        θ x * ∑ α : Fin 3, ∑ i : Fin 3,
          ‖∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  c (k, a)
            else 0‖ ^ 2 : ℝ) : ℂ) := by
  have hint_pair : ∀ k₁ k₂ : cubicModes L,
      IntegrableOn (fun x : Vec3 =>
        ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
        (openOriginCube (L : ℝ)) volume := by
    intro k₁ k₂
    have hcont : Continuous (fun x : Vec3 =>
        starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x) := by
      unfold torusPlaneWave; fun_prop
    have hbdd : ∀ x : Vec3, ‖starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x‖
        ≤ ((L : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 := by
      intro x
      unfold torusPlaneWave
      rw [norm_mul, RingHomIsometric.norm_map, norm_mul, norm_mul,
        Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _),
        mul_one, sq]
    have hdom := (hθ_int.norm.const_mul (((L : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2))
    have hmeas : AEStronglyMeasurable
        (fun x : Vec3 => ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) *
          torusPlaneWave L k₂.1 x) (volume.restrict (openOriginCube (L : ℝ))) := by
      have h1 : AEStronglyMeasurable (fun x : Vec3 => ((θ x : ℝ) : ℂ))
          (volume.restrict (openOriginCube (L : ℝ))) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hθ_int.aestronglyMeasurable
      exact (h1.mul hcont.aestronglyMeasurable).congr (Eventually.of_forall fun x => (mul_assoc ..).symm)
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [mul_assoc, norm_mul, Complex.norm_real]
    have hle := mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg (θ x))
    simpa [mul_comm] using hle
  -- Expand the pointwise integrand as a double sum over `k₁, k₂ : CubicModeIdx L`.
  have hpt : ∀ x : Vec3,
      ((θ x * ∑ α : Fin 3, ∑ i : Fin 3,
          ‖∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  c (k, a)
            else 0‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ : CubicModeIdx L, ∑ k₂ : CubicModeIdx L,
          if k₁.1.1 ∈ torusBallModes L ∧ k₂.1.1 ∈ torusBallModes L then
            (star (c k₁) * c k₂ *
              ((⟪torusLatticeWaveVec L k₁.1.1, torusLatticeWaveVec L k₂.1.1⟫_ℝ : ℝ) : ℂ) *
              (((transverseProjMat (torusLatticeWaveVec L k₁.1.1) *
                transverseProjMat (torusLatticeWaveVec L k₂.1.1)) k₁.2 k₂.2 : ℝ) : ℂ)) *
              (((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1.1 x) *
                torusPlaneWave L k₂.1.1 x)
          else 0 := by
    intro x
    push_cast
    have hnorm_sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ w * w := fun w => by
      rw [mul_comm, Complex.mul_conj']; norm_cast
    have hnorm_sq' : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = starRingEnd ℂ w * w := fun w => by
      simpa only [Complex.ofReal_pow] using hnorm_sq w
    simp_rw [hnorm_sq']
    have hstep1 : ∑ α : Fin 3, ∑ i : Fin 3,
        starRingEnd ℂ (∑ k : cubicModes L,
          if k.1 ∈ torusBallModes L then
            (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) * c (k, a)
          else 0) *
        (∑ k : cubicModes L,
          if k.1 ∈ torusBallModes L then
            (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
              ∑ b : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i b : ℝ) : ℂ) * c (k, b)
          else 0)
        = ∑ k₁ : cubicModes L, ∑ k₂ : cubicModes L,
            if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
              ∑ a : Fin 3, ∑ b : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b) *
                  ((⟪torusLatticeWaveVec L k₁.1, torusLatticeWaveVec L k₂.1⟫_ℝ : ℝ) : ℂ) *
                  (((transverseProjMat (torusLatticeWaveVec L k₁.1) *
                    transverseProjMat (torusLatticeWaveVec L k₂.1)) a b : ℝ) : ℂ)) *
                  (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
            else 0 := by
      have hexp : ∀ α i : Fin 3,
          starRingEnd ℂ (∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) * c (k, a)
            else 0) *
          (∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ b : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i b : ℝ) : ℂ) * c (k, b)
            else 0)
          = ∑ k₁ : cubicModes L, ∑ k₂ : cubicModes L,
              if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
                ∑ a : Fin 3, ∑ b : Fin 3,
                  (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                  ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                  (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                    ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                  (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
              else 0 := by
        intro α i
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases h1 : k₁.1 ∈ torusBallModes L <;> by_cases h2 : k₂.1 ∈ torusBallModes L
        · simp only [h1, h2, and_self, ↓reduceIte, map_mul, map_sum, Complex.conj_I,
            Complex.conj_ofReal]
          have hpull : ∀ f g : Fin 3 → ℂ, (∑ a, f a) * (∑ b, g b) = ∑ a, ∑ b, f a * g b := by
            intro f g; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
          have h1' : (-Complex.I * (torusLatticeWaveVec L k₁.1 α : ℂ)) *
                starRingEnd ℂ (torusPlaneWave L k₁.1 x) *
                (∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₁.1) i a : ℝ) : ℂ) *
                  starRingEnd ℂ (c (k₁, a))) *
                ((Complex.I * (torusLatticeWaveVec L k₂.1 α : ℂ)) * torusPlaneWave L k₂.1 x *
                  (∑ b : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ) *
                    c (k₂, b)))
              = (((-Complex.I * Complex.I) * ((torusLatticeWaveVec L k₁.1 α : ℂ) *
                  (torusLatticeWaveVec L k₂.1 α : ℂ))) *
                  (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)) *
                ((∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₁.1) i a : ℝ) : ℂ) *
                    starRingEnd ℂ (c (k₁, a))) *
                  (∑ b : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ) *
                    c (k₂, b))) := by ring
          rw [h1', show (-Complex.I * Complex.I : ℂ) = 1 by simp, one_mul, hpull, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [transverseProjMat_symm (torusLatticeWaveVec L k₁.1) a i]
          ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hexp]
      -- Swap `∑ α, ∑ i, ∑ k₁, ∑ k₂` to `∑ k₁, ∑ k₂, ∑ α, ∑ i`.
      have hswap_outer :
          (∑ α : Fin 3, ∑ i : Fin 3, ∑ k₁ : cubicModes L, ∑ k₂ : cubicModes L,
            if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
              ∑ a : Fin 3, ∑ b : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                  ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
            else 0)
          = ∑ k₁ : cubicModes L, ∑ k₂ : cubicModes L, ∑ α : Fin 3, ∑ i : Fin 3,
            if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
              ∑ a : Fin 3, ∑ b : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                  ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
            else 0 := by
        have hstepA : ∀ α : Fin 3,
            (∑ i : Fin 3, ∑ k₁ : cubicModes L, ∑ k₂ : cubicModes L,
              if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
                ∑ a : Fin 3, ∑ b : Fin 3,
                  (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                  ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                  (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                    ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                  (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
              else 0)
            = ∑ k₁ : cubicModes L, ∑ k₂ : cubicModes L, ∑ i : Fin 3,
              if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
                ∑ a : Fin 3, ∑ b : Fin 3,
                  (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                  ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                  (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                    ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                  (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
              else 0 := fun α => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
        simp_rw [hstepA]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      rw [hswap_outer]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h : k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L
      · simp only [h.1, h.2, and_self, ↓reduceIte]
        have hswap1 : ∑ α : Fin 3, ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
              ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
              (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
              (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
            = ∑ a : Fin 3, ∑ b : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                (∑ α : Fin 3, (torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                (∑ i : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                  ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x) := by
          have hs : ∀ a b : Fin 3,
              (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
              (∑ α : Fin 3, (torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
              (∑ i : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
              (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
              = ∑ α : Fin 3, ∑ i : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                  ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x) := by
            intro a b
            have h1 : (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                (∑ α : Fin 3, (torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ))
                = ∑ α : Fin 3, (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                    ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) :=
              Finset.mul_sum ..
            rw [h1, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
          simp_rw [hs]
          have hstepB : ∀ α : Fin 3,
              (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                  ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x))
              = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3,
                (starRingEnd ℂ (c (k₁, a)) * c (k₂, b)) *
                ((torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)) *
                (((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
                  ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)) *
                (starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x) := fun α => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [hstepB]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hdot : ∑ α : Fin 3, (torusLatticeWaveVec L k₁.1 α : ℂ) * (torusLatticeWaveVec L k₂.1 α : ℂ)
            = ((⟪torusLatticeWaveVec L k₁.1, torusLatticeWaveVec L k₂.1⟫_ℝ : ℝ) : ℂ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun α _ => by simp [mul_comm]
        have hmul : ∑ i : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k₁.1) a i : ℝ) : ℂ) *
              ((transverseProjMat (torusLatticeWaveVec L k₂.1) i b : ℝ) : ℂ)
            = (((transverseProjMat (torusLatticeWaveVec L k₁.1) *
              transverseProjMat (torusLatticeWaveVec L k₂.1)) a b : ℝ) : ℂ) := by
          rw [Matrix.mul_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
        rw [hdot, hmul]
      · simp [h]
    rw [hstep1, Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    trans (∑ a : Fin 3, ∑ k₂ : cubicModes L, ∑ b : Fin 3,
      if k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L then
        (star (c (k₁, a)) * c (k₂, b) *
          ((⟪torusLatticeWaveVec L k₁.1, torusLatticeWaveVec L k₂.1⟫_ℝ : ℝ) : ℂ) *
          (((transverseProjMat (torusLatticeWaveVec L k₁.1) *
            transverseProjMat (torusLatticeWaveVec L k₂.1)) a b : ℝ) : ℂ)) *
          (((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x)
      else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h : k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L
      · simp only [h.1, h.2, and_self, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [RCLike.star_def]; ring
      · simp [h]
    · rfl
  -- Integrate `hpt` over `openOriginCube L` and pull out the finite double sum.
  have hcomp := Complex.ofRealCLM.integral_comp_comm
    (μ := volume.restrict (openOriginCube (L : ℝ)))
    (φ := fun x => θ x * ∑ α : Fin 3, ∑ i : Fin 3,
      ‖∑ k : cubicModes L,
        if k.1 ∈ torusBallModes L then
          (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
            ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
              c (k, a)
        else 0‖ ^ 2)
  have hint_tot : IntegrableOn (fun x : Vec3 =>
      θ x * ∑ α : Fin 3, ∑ i : Fin 3,
        ‖∑ k : cubicModes L,
          if k.1 ∈ torusBallModes L then
            (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                c (k, a)
          else 0‖ ^ 2) (openOriginCube (L : ℝ)) volume := by
    have hcont : Continuous (fun x : Vec3 => ∑ α : Fin 3, ∑ i : Fin 3,
        ‖∑ k : cubicModes L,
          if k.1 ∈ torusBallModes L then
            (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
              ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                c (k, a)
          else 0‖ ^ 2) := by
      refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ => ?_
      refine (continuous_finsetSum _ fun k _ => ?_).norm.pow 2
      split_ifs
      · unfold torusPlaneWave; fun_prop
      · exact continuous_const
    obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (L : ℝ))).exists_bound_of_continuousOn
      hcont.continuousOn
    refine (hθ_int.norm.const_mul (max M 0)).mono'
      (hθ_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with x hx
    have hxc : x ∈ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (L : ℝ)) :=
      openBox_subset_closedBox _ _ hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM x hxc).trans (le_max_left M 0)) (norm_nonneg _)
  have hL_eq : ((∫ x in openOriginCube (L : ℝ),
        θ x * ∑ α : Fin 3, ∑ i : Fin 3,
          ‖∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  c (k, a)
            else 0‖ ^ 2 : ℝ) : ℂ)
      = ∫ x in openOriginCube (L : ℝ),
        ((θ x * ∑ α : Fin 3, ∑ i : Fin 3,
          ‖∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  c (k, a)
            else 0‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using (hcomp hint_tot).symm
  rw [hL_eq]
  simp_rw [hpt]
  have hint_term : ∀ k₁ k₂ : CubicModeIdx L,
      IntegrableOn (fun x : Vec3 =>
        if k₁.1.1 ∈ torusBallModes L ∧ k₂.1.1 ∈ torusBallModes L then
          (star (c k₁) * c k₂ *
            ((⟪torusLatticeWaveVec L k₁.1.1, torusLatticeWaveVec L k₂.1.1⟫_ℝ : ℝ) : ℂ) *
            (((transverseProjMat (torusLatticeWaveVec L k₁.1.1) *
              transverseProjMat (torusLatticeWaveVec L k₂.1.1)) k₁.2 k₂.2 : ℝ) : ℂ)) *
            (((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1.1 x) *
              torusPlaneWave L k₂.1.1 x)
        else 0) (openOriginCube (L : ℝ)) volume := by
    intro k₁ k₂
    split_ifs
    · exact (hint_pair k₁.1 k₂.1).const_mul _
    · exact integrableOn_zero
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ => hint_term k₁ k₂]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => hint_term k₁ k₂]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  unfold weightMatMode
  split_ifs
  · rw [integral_const_mul, Pi.star_apply]; ring
  · simp

/-- Exact quadratic-form identity in sinc coordinates (Lemma 6.8):
`q · Θ q = ∫_{(0,L)³} θ(x) |∇ B_q(x)|² dx`. -/
theorem weightMatSinc_quadratic_form {L : ℕ} (τ : Vec3) {θ : Vec3 → ℝ}
    (hθ_int : IntegrableOn θ (openOriginCube (L : ℝ)) volume) (q : SincIdx L → ℝ) :
    q ⬝ᵥ (weightMatSinc L τ θ *ᵥ q) =
      ∫ x in openOriginCube (L : ℝ),
        θ x * ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ q x α i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : ((q ⬝ᵥ (weightMatSinc L τ θ *ᵥ q) : ℝ) : ℂ)
      = star (sincToModeVec L τ q) ⬝ᵥ (weightMatMode L θ *ᵥ sincToModeVec L τ q) := by
    have hqC : ((q ⬝ᵥ (weightMatSinc L τ θ *ᵥ q) : ℝ) : ℂ)
        = star (fun m => (q m : ℂ)) ⬝ᵥ (ofRealMatrix (weightMatSinc L τ θ) *ᵥ fun m => (q m : ℂ)) := by
      simp [dotProduct, mulVec, ofRealMatrix]
    rw [hqC, ofRealMatrix_weightMatSinc]
    simp only [sincToModeVec]
    have hst : star (torusFieldDFT L τ *ᵥ fun m => (q m : ℂ))
        = star (fun m => (q m : ℂ)) ᵥ* (torusFieldDFT L τ)ᴴ := by
      ext k
      simp [mulVec, vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [h1, weightMatMode_dotProduct_mulVec hθ_int (sincToModeVec L τ q)]
  rfl

/-- **Lemma 6.8 operator bounds (`0 ≤ Θ ≤ θ₀ ω²`)** in mode space. -/
theorem weightMatMode_posSemidef_and_le {L : ℕ} (hL : 0 < L) {θ : Vec3 → ℝ} {θ₀ : ℝ}
    (hθ_int : IntegrableOn θ (openOriginCube (L : ℝ)) volume)
    (hθ_nn : ∀ x ∈ openOriginCube (L : ℝ), 0 ≤ θ x)
    (hθ_le : ∀ x ∈ openOriginCube (L : ℝ), θ x ≤ θ₀) :
    (weightMatMode L θ).PosSemidef ∧
    weightMatMode L θ ≤ (θ₀ : ℂ) • freqModeSq L := by
  have hθ₀_nn : 0 ≤ θ₀ := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    let x0 : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun _ => (L : ℝ) / 2
    have hx0 : x0 ∈ openOriginCube (L : ℝ) := by
      intro i; exact ⟨by change (0 : ℝ) < (L : ℝ) / 2; linarith,
        by change (L : ℝ) / 2 < (L : ℝ); linarith⟩
    exact (hθ_nn x0 hx0).trans (hθ_le x0 hx0)
  have hconst_int : IntegrableOn (fun _ : Vec3 => θ₀) (openOriginCube (L : ℝ)) volume :=
    integrableOn_const (by rw [volume_openOriginCube (Nat.cast_nonneg L)]; exact ENNReal.ofReal_ne_top)
  -- Helper: when `θ ≡ θ₀`, `star c ⬝ᵥ (weightMatMode L (fun _ => θ₀) *ᵥ c) ≤ θ₀ * (star c ⬝ᵥ (freqModeSq L *ᵥ c))`.
  have hconst_le : ∀ c : CubicModeIdx L → ℂ,
      star c ⬝ᵥ (weightMatMode L (fun _ => θ₀) *ᵥ c) ≤
        (θ₀ : ℂ) * (star c ⬝ᵥ (freqModeSq L *ᵥ c)) := by
    intro c
    have hdiag : ∀ k₁ k₂ : CubicModeIdx L,
        weightMatMode L (fun _ => θ₀) k₁ k₂ =
          if k₁.1 = k₂.1 ∧ k₁.1.1 ∈ torusBallModes L then
            (θ₀ : ℂ) * ((‖torusLatticeWaveVec L k₁.1.1‖ ^ 2 : ℝ) : ℂ) *
              ((transverseProjMat (torusLatticeWaveVec L k₁.1.1) k₁.2 k₂.2 : ℝ) : ℂ)
          else 0 := by
      intro ⟨k₁, a⟩ ⟨k₂, b⟩
      unfold weightMatMode
      by_cases h : k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L
      · simp only [h.1, h.2, and_self, ↓reduceIte, mul_assoc, integral_const_mul,
          torusPlaneWave_orthonormal_box hL]
        by_cases hk : k₁ = k₂
        · subst hk
          simp only [↓reduceIte, real_inner_self_eq_norm_sq, transverseProjMat_mul_self,
            and_self]
          ring
        · have hne : k₁.1 ≠ k₂.1 := fun heq => hk (Subtype.ext heq)
          simp [hk, hne]
      · simp only [h, ↓reduceIte]
        by_cases hk : k₁ = k₂
        · subst hk
          have hb : k₁.1 ∉ torusBallModes L := fun hm => h ⟨hm, hm⟩
          simp [hb]
        · simp [hk]
    have hquad_const : star c ⬝ᵥ (weightMatMode L (fun _ => θ₀) *ᵥ c) =
        ∑ k : cubicModes L,
          if k.1 ∈ torusBallModes L then
            let P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
            let ck : Fin 3 → ℂ := fun a => c (k, a)
            (θ₀ : ℂ) * (((‖torusLatticeWaveVec L k.1‖ ^ 2 : ℝ) : ℂ) * (star ck ⬝ᵥ (P *ᵥ ck)))
          else 0 := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner : ∀ a : Fin 3,
          ∑ k' : cubicModes L, ∑ b : Fin 3, weightMatMode L (fun _ => θ₀) (k, a) (k', b) * c (k', b)
          = ∑ b : Fin 3, weightMatMode L (fun _ => θ₀) (k, a) (k, b) * c (k, b) := by
        intro a
        rw [Finset.sum_eq_single k]
        · intro k' _ hk'
          exact Finset.sum_eq_zero fun b _ => by simp [hdiag, Ne.symm hk']
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      simp_rw [hinner, hdiag]
      by_cases hb : k.1 ∈ torusBallModes L
      · simp only [hb, and_self, ↓reduceIte, ofRealMatrix, Matrix.map_apply, Pi.star_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · simp [hb]
    rw [hquad_const, freqModeSq_dotProduct_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hb : k.1 ∈ torusBallModes L
    · simp only [hb, ↓reduceIte, mul_add]
      set P := ofRealMatrix (transverseProjMat (torusLatticeWaveVec L k.1))
      set ck : Fin 3 → ℂ := fun a => c (k, a)
      have hQ_psd : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - P).PosSemidef := by
        rw [← ofRealMatrix_one, ← ofRealMatrix_sub]
        exact ofRealMatrix_posSemidef (transverseProjMat_le_one _)
      have hnn : 0 ≤ (θ₀ : ℂ) * (((π ^ 2 : ℝ) : ℂ) *
          (star ck ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) *ᵥ ck))) :=
        mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 hθ₀_nn)
          (mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (sq_nonneg π))
            (hQ_psd.dotProduct_mulVec_nonneg ck))
      exact le_add_of_nonneg_right hnn
    · simp only [hb, ↓reduceIte]
      exact mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 hθ₀_nn)
        (mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (sq_nonneg π))
          (Finset.sum_nonneg fun a _ => star_mul_self_nonneg _))
  constructor
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨weightMatMode_isHermitian L θ, fun c => ?_⟩
    rw [weightMatMode_dotProduct_mulVec hθ_int c]
    apply (RCLike.ofReal_nonneg (K := ℂ)).2
    refine setIntegral_nonneg (measurableSet_openBox _ _) fun x hx => ?_
    exact mul_nonneg (hθ_nn x hx)
      (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  · change ((θ₀ : ℂ) • freqModeSq L - weightMatMode L θ).PosSemidef
    rw [posSemidef_iff_dotProduct_mulVec]
    have hsmul_h : ((θ₀ : ℂ) • freqModeSq L).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        (freqModeSq_posDef hL).isHermitian.eq]
    refine ⟨hsmul_h.sub (weightMatMode_isHermitian L θ), fun c => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    refine le_trans ?_ (hconst_le c)
    rw [weightMatMode_dotProduct_mulVec hθ_int c, weightMatMode_dotProduct_mulVec hconst_int c,
      ← sub_nonneg, ← Complex.ofReal_sub]
    apply (RCLike.ofReal_nonneg (K := ℂ)).2
    refine sub_nonneg.2 ?_
    -- Compare the two real integrals over `openOriginCube L`.
    have hint_g : ∀ f : Vec3 → ℝ, IntegrableOn f (openOriginCube (L : ℝ)) volume →
        IntegrableOn (fun x : Vec3 => f x * ∑ α : Fin 3, ∑ i : Fin 3,
          ‖∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  c (k, a)
            else 0‖ ^ 2) (openOriginCube (L : ℝ)) volume := by
      intro f hf
      have hcont : Continuous (fun x : Vec3 => ∑ α : Fin 3, ∑ i : Fin 3,
          ‖∑ k : cubicModes L,
            if k.1 ∈ torusBallModes L then
              (Complex.I * (torusLatticeWaveVec L k.1 α : ℂ)) * torusPlaneWave L k.1 x *
                ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
                  c (k, a)
            else 0‖ ^ 2) := by
        refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ => ?_
        refine (continuous_finsetSum _ fun k _ => ?_).norm.pow 2
        split_ifs
        · unfold torusPlaneWave; fun_prop
        · exact continuous_const
      obtain ⟨M, hM⟩ := (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (L : ℝ))).exists_bound_of_continuousOn
        hcont.continuousOn
      refine (hf.norm.const_mul (max M 0)).mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM x (openBox_subset_closedBox _ _ hx)).trans (le_max_left M 0))
        (norm_nonneg _)
    refine setIntegral_mono_on (hint_g θ hθ_int) (hint_g (fun _ => θ₀) hconst_int)
      (measurableSet_openBox _ _) fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (hθ_le x hx)
      (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Exact trace identity (Lemma 6.8):
`Tr(Θ_mode * ω_mode⁻¹) = rhoMPrimeTorus L * ∫_{(0,L)³} θ(x) dx` for odd `L`. -/
theorem trace_weightMatMode_mul_freqModeInv {L : ℕ} (hL : Odd L) (θ : Vec3 → ℝ) :
    (weightMatMode L θ * freqModeInv L).trace =
      ((rhoMPrimeTorus L * ∫ x in openOriginCube (L : ℝ), θ x : ℝ) : ℂ) := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hdiag_pw : ∀ (k : Fin 3 → ℤ) (x : Vec3),
      starRingEnd ℂ (torusPlaneWave L k x) * torusPlaneWave L k x = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    intro k x
    unfold torusPlaneWave
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hexp : Complex.exp ((starRingEnd ℂ) (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ))) *
        Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ)) +
          Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    have hpre : (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
        = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add hLr, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg hLr.le]
      norm_cast
    calc (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((starRingEnd ℂ) (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ))) *
          ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ)))
        = ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
          (Complex.exp ((starRingEnd ℂ) (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ))) *
            Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ))) := by ring
      _ = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by rw [hpre, hexp, mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hblock : ∀ k : cubicModes L,
      ∑ a : Fin 3, ∑ k' : cubicModes L, ∑ b : Fin 3,
        weightMatMode L θ (k, a) (k', b) * freqModeInv L (k', b) (k, a)
      = if k.1 ∈ torusBallModes L then
          ((2 / (L : ℝ) ^ 3 * ‖torusLatticeWaveVec L k.1‖ * ∫ x in openOriginCube (L : ℝ), θ x : ℝ) : ℂ)
        else 0 := by
    intro k
    have hkill : ∀ a : Fin 3,
        ∑ k' : cubicModes L, ∑ b : Fin 3,
          weightMatMode L θ (k, a) (k', b) * freqModeInv L (k', b) (k, a)
        = ∑ b : Fin 3, weightMatMode L θ (k, a) (k, b) * freqModeInv L (k, b) (k, a) := by
      intro a
      rw [Finset.sum_eq_single k]
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun b _ => by simp [freqModeInv, hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [hkill]
    by_cases hb : k.1 ∈ torusBallModes L
    · simp only [hb, ↓reduceIte, weightMatMode, freqModeInv, and_self]
      have hne : torusLatticeWaveVec L k.1 ≠ 0 :=
        torusLatticeWaveVec_ne_zero hLpos (mem_torusBallModes.1 hb).1
      have hkn : ‖torusLatticeWaveVec L k.1‖ ≠ 0 := norm_ne_zero_iff.2 hne
      have hint_eq : ∫ x in openOriginCube (L : ℝ),
            ((θ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k.1 x
          = ((((L : ℝ) ^ 3)⁻¹ * ∫ x in openOriginCube (L : ℝ), θ x : ℝ) : ℂ) := by
        simp_rw [mul_assoc, hdiag_pw k.1]
        rw [integral_mul_const, integral_complex_ofReal]
        push_cast; ring
      simp_rw [hint_eq, real_inner_self_eq_norm_sq, transverseProjMat_mul_self]
      set P : Matrix (Fin 3) (Fin 3) ℝ := transverseProjMat (torusLatticeWaveVec L k.1)
      set r : ℝ := ‖torusLatticeWaveVec L k.1‖
      set Iθ : ℝ := ∫ x in openOriginCube (L : ℝ), θ x
      have hsum_P : ∑ a : Fin 3, ∑ b : Fin 3,
            P a b * (r⁻¹ * P b a + π⁻¹ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) b a - P b a))
          = r⁻¹ * 2 := by
        have hmat : P * (r⁻¹ • P + π⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P)) = r⁻¹ • P := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            transverseProjMat_mul_self, transverseProjMat_mul_one_sub, smul_zero, add_zero]
        have htr : (P * (r⁻¹ • P + π⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P))).trace
            = r⁻¹ * 2 := by
          rw [hmat, Matrix.trace_smul, smul_eq_mul, transverseProjMat_trace hne]
        simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] using htr
      have hpull : ∑ a : Fin 3, ∑ b : Fin 3,
            ((r ^ 2 : ℝ) : ℂ) * ((((L : ℝ) ^ 3)⁻¹ * Iθ : ℝ) : ℂ) * ((P a b : ℝ) : ℂ) *
              ((r⁻¹ * P b a + π⁻¹ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) b a - P b a) : ℝ) : ℂ)
          = ((r ^ 2 * (((L : ℝ) ^ 3)⁻¹ * Iθ) * (r⁻¹ * 2) : ℝ) : ℂ) := by
        rw [← hsum_P]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hpull]
      congr 1
      field_simp [hkn, hLr.ne']
    · simp [hb, weightMatMode]
  simp_rw [hblock]
  rw [← Finset.sum_filter, ← Complex.ofReal_sum]
  congr 1
  unfold rhoMPrimeTorus
  have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : cubicModes L => k.1 ∈ torusBallModes L),
        (2 / (L : ℝ) ^ 3 * ‖torusLatticeWaveVec L k.1‖ * ∫ x in openOriginCube (L : ℝ), θ x)
      = ∑ m ∈ torusBallModes L,
        (2 / (L : ℝ) ^ 3 * ‖torusLatticeWaveVec L m‖ * ∫ x in openOriginCube (L : ℝ), θ x) := by
    refine Finset.sum_bij (fun k _ => k.1) (fun k hk => (Finset.mem_filter.1 hk).2)
      (fun a _ b _ h => Subtype.ext h)
      (fun m hm => ⟨⟨m, torusBallModes_subset_cubicModes hL hm⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩) fun _ _ => rfl
  rw [hsum_eq, ← Finset.sum_mul, ← Finset.mul_sum]
  have hnorm : ∀ m ∈ torusBallModes L, ‖torusLatticeWaveVec L m‖ = (2 * π / (L : ℝ)) * ‖intVec m‖ := by
    intro m _
    unfold torusLatticeWaveVec
    have hpi := pi_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [Finset.sum_congr rfl hnorm]

/-- Exact trace identity in sinc coordinates: `Tr(Θ * ω⁻¹) = rhoMPrimeTorus L * ∫_{(0,L)³} θ`. -/
theorem trace_weightMatSinc_mul_inv_freqSinc {L : ℕ} (hL : Odd L) (τ : Vec3) (θ : Vec3 → ℝ) :
    (weightMatSinc L τ θ * (freqSinc L τ)⁻¹).trace =
      rhoMPrimeTorus L * ∫ x in openOriginCube (L : ℝ), θ x := by
  apply Complex.ofReal_injective
  rw [← ofRealMatrix_trace, ofRealMatrix_mul, ofRealMatrix_weightMatSinc,
    ofRealMatrix_freqSinc_inv hL τ]
  have htr : ((torusFieldDFT L τ)ᴴ * weightMatMode L θ * torusFieldDFT L τ *
        ((torusFieldDFT L τ)ᴴ * freqModeInv L * torusFieldDFT L τ)).trace
      = (weightMatMode L θ * freqModeInv L).trace := by
    calc ((torusFieldDFT L τ)ᴴ * weightMatMode L θ * torusFieldDFT L τ *
            ((torusFieldDFT L τ)ᴴ * freqModeInv L * torusFieldDFT L τ)).trace
        = ((torusFieldDFT L τ)ᴴ * weightMatMode L θ *
            (torusFieldDFT L τ * (torusFieldDFT L τ)ᴴ) * freqModeInv L *
            torusFieldDFT L τ).trace := by simp only [Matrix.mul_assoc]
      _ = ((torusFieldDFT L τ)ᴴ * (weightMatMode L θ * freqModeInv L) *
            torusFieldDFT L τ).trace := by
          rw [torusFieldDFT_mul_conjTranspose hL τ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L τ * ((torusFieldDFT L τ)ᴴ *
            (weightMatMode L θ * freqModeInv L))).trace :=
          Matrix.trace_mul_comm _ _
      _ = (weightMatMode L θ * freqModeInv L).trace := by
          rw [← Matrix.mul_assoc (torusFieldDFT L τ), torusFieldDFT_mul_conjTranspose hL τ,
            Matrix.one_mul]
  rw [htr, trace_weightMatMode_mul_freqModeInv hL θ]

/-- **Paper I, Lemma 6.8 (`lem:weight`, Vacuum mismatch of the weight)**:
For odd `L`, `0 ≤ θ ≤ θ₀ < 1` on `(0, L)³`, `Θ := weightMatSinc L τ θ`, `ω := freqSinc L τ`,
and `ω_θ² := ω² - Θ`:
1. `0 ≤ Θ ≤ θ₀ • ω²` and `ω_θ²` is strictly positive definite;
2. `0 ≤ 𝒟_θ := (1 / 2) Tr(ω - √(ω² - Θ)) ≤ (ρ'_m^L / (4 √(1 - θ₀))) ∫_{(0,L)³} θ`;
3. If `L ≥ 4` (i.e. `L ≥ 5` odd), then `𝒟_θ ≤ (π² / (2 √(1 - θ₀))) ∫_{(0,L)³} θ`. -/
theorem paperI_lemma_6_8_weight {L : ℕ} (hL : Odd L) (τ : Vec3)
    {θ : Vec3 → ℝ} {θ₀ : ℝ} (hθ₀_lt : θ₀ < 1)
    (hθ_int : IntegrableOn θ (openOriginCube (L : ℝ)) volume)
    (hθ_nn : ∀ x ∈ openOriginCube (L : ℝ), 0 ≤ θ x)
    (hθ_le : ∀ x ∈ openOriginCube (L : ℝ), θ x ≤ θ₀) :
    let ω := freqSinc L τ
    let ω2 := freqSqSinc L τ
    let Θ := weightMatSinc L τ θ
    Θ.PosSemidef ∧
    Θ ≤ θ₀ • ω2 ∧
    (ω2 - Θ).PosDef ∧
    0 ≤ (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace ∧
    (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace
      ≤ (rhoMPrimeTorus L / (4 * Real.sqrt (1 - θ₀))) * ∫ x in openOriginCube (L : ℝ), θ x ∧
    (4 ≤ L →
      (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace
        ≤ (π ^ 2 / (2 * Real.sqrt (1 - θ₀))) * ∫ x in openOriginCube (L : ℝ), θ x) := by
  intro ω ω2 Θ
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  obtain ⟨hΘm_psd, hΘm_le⟩ := weightMatMode_posSemidef_and_le hLpos hθ_int hθ_nn hθ_le
  have hΘ_psd : Θ.PosSemidef := by
    apply posSemidef_of_ofRealMatrix
    rw [ofRealMatrix_weightMatSinc]
    exact hΘm_psd.conjTranspose_mul_mul_same (torusFieldDFT L τ)
  have hΘ_le : Θ ≤ θ₀ • ω2 := by
    change (θ₀ • ω2 - Θ).PosSemidef
    apply posSemidef_of_ofRealMatrix
    rw [ofRealMatrix_sub, ofRealMatrix_smul, ofRealMatrix_freqSqSinc, ofRealMatrix_weightMatSinc]
    have hconj := hΘm_le.conjTranspose_mul_mul_same (torusFieldDFT L τ)
    have hrew : (torusFieldDFT L τ)ᴴ * ((θ₀ : ℂ) • freqModeSq L - weightMatMode L θ) * torusFieldDFT L τ
        = (θ₀ : ℂ) • ((torusFieldDFT L τ)ᴴ * freqModeSq L * torusFieldDFT L τ) -
            (torusFieldDFT L τ)ᴴ * weightMatMode L θ * torusFieldDFT L τ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rwa [hrew] at hconj
  obtain ⟨hpd, hnn, hub⟩ := lem_weight_matrix_real (freqSqSinc_posDef hL τ) hΘ_psd hθ₀_lt hΘ_le
  rw [cfc_sqrt_freqSqSinc hL τ] at hnn hub
  rw [trace_weightMatSinc_mul_inv_freqSinc hL τ θ] at hub
  have hub' : (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace
      ≤ (rhoMPrimeTorus L / (4 * Real.sqrt (1 - θ₀))) * ∫ x in openOriginCube (L : ℝ), θ x := by
    have heq : (1 / (4 * Real.sqrt (1 - θ₀))) * (rhoMPrimeTorus L * ∫ x in openOriginCube (L : ℝ), θ x)
        = (rhoMPrimeTorus L / (4 * Real.sqrt (1 - θ₀))) * ∫ x in openOriginCube (L : ℝ), θ x := by
      ring
    linarith
  refine ⟨hΘ_psd, hΘ_le, hpd, hnn, hub', fun hL4 => ?_⟩
  have hrho := (rhoMPrimeTorus_le hL4).1.trans (rhoMPrimeTorus_le hL4).2
  have hint_nn : 0 ≤ ∫ x in openOriginCube (L : ℝ), θ x :=
    setIntegral_nonneg (measurableSet_openBox _ _) hθ_nn
  have h1θ : 0 < 1 - θ₀ := by linarith
  have hfrac : rhoMPrimeTorus L / (4 * Real.sqrt (1 - θ₀)) ≤ π ^ 2 / (2 * Real.sqrt (1 - θ₀)) := by
    have hrew : π ^ 2 / (2 * Real.sqrt (1 - θ₀)) = (2 * π ^ 2) / (4 * Real.sqrt (1 - θ₀)) := by
      have hrt : Real.sqrt (1 - θ₀) ≠ 0 := (Real.sqrt_pos.2 h1θ).ne'
      field_simp [hrt]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hrho (by positivity)
  exact hub'.trans (mul_le_mul_of_nonneg_right hfrac hint_nn)

end PhysicalFieldAndWeight

/-! ### Part 5: Uniform `L¹` Torus Cube-Weight Bound (`∫ w_Q ≤ 343 s³`) & Prop. 6.9(ii) `𝒟_θ ≤ 30 n_b³` -/

section TorusWeightIntegral

private lemma wrapMod_add_int_mul {L : ℝ} (hL : 0 < L) (x : ℝ) (k : ℤ) :
    wrapMod L (x + (k : ℝ) * L) = wrapMod L x := by
  unfold wrapMod
  have hdiv : (x + (k : ℝ) * L) / L + 1 / 2 = (x / L + 1 / 2) + (k : ℝ) := by
    field_simp [hL.ne']; ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast; ring

private lemma torusDist1D_add_left {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    torusDist1D L (a + L) b = torusDist1D L a b := by
  unfold torusDist1D
  have h : (a + L) - b = (a - b) + ((1 : ℤ) : ℝ) * L := by push_cast; ring
  rw [h, wrapMod_add_int_mul hL]

private lemma torusArcDist1D_periodic {L : ℝ} (hL : 0 < L) (c s : ℝ) :
    Function.Periodic (fun z => torusArcDist1D L z c s) L := by
  intro z
  simp only [torusArcDist1D, torusDist1D_add_left hL]

private lemma torusArcDist1D_lipschitz {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    LipschitzWith 1 (fun z => torusArcDist1D L z c s) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hstep : ∀ u v : ℝ, torusArcDist1D L u c s - torusArcDist1D L v c s ≤ |u - v| := by
    intro u v
    have hbdd : BddBelow (Set.image (fun y => torusDist1D L v y) (Set.Icc c (c + s))) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact torusDist1D_nonneg L v y⟩
    have hne : (Set.image (fun y => torusDist1D L v y) (Set.Icc c (c + s))).Nonempty :=
      ⟨torusDist1D L v c, c, ⟨le_rfl, by linarith⟩, rfl⟩
    rw [sub_le_iff_le_add]
    have hle : ∀ y ∈ Set.Icc c (c + s),
        torusArcDist1D L u c s - |u - v| ≤ torusDist1D L v y := by
      intro y hy
      have h1 : torusArcDist1D L u c s ≤ torusDist1D L u y :=
        csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact torusDist1D_nonneg L u w⟩ ⟨y, hy, rfl⟩
      have h2 : torusDist1D L u y ≤ torusDist1D L u v + torusDist1D L v y :=
        torusDist1D_triangle hL u v y
      have h3 : torusDist1D L u v ≤ |u - v| := torusDist1D_le_abs_sub hL u v
      linarith
    have hinf : torusArcDist1D L u c s - |u - v| ≤ torusArcDist1D L v c s :=
      le_csInf hne fun _ ⟨y, hy, hyeq⟩ => hyeq ▸ hle y hy
    linarith
  exact abs_le.2 ⟨by have := hstep z₂ z₁; rw [abs_sub_comm] at this; linarith, hstep z₁ z₂⟩

private lemma torusArcDist1D_ge_right {L s c z : ℝ} (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hz1 : c + s ≤ z) (hz2 : z ≤ c + s + (L - s) / 2) :
    z - (c + s) ≤ torusArcDist1D L z c s := by
  refine le_torusArcDist1D hs.le fun y hy => ?_
  unfold torusDist1D wrapMod
  set n : ℤ := ⌊(z - y) / L + 1 / 2⌋
  rcases Int.lt_trichotomy n 0 with hn | hn | hn
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hpos : 0 ≤ z - y - (n : ℝ) * L := by nlinarith [hy.1, hy.2]
    rw [abs_of_nonneg hpos]; nlinarith [hy.1, hy.2]
  · rw [hn]; simp only [Int.cast_zero, zero_mul, sub_zero]
    rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2]
  · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with hn1 | hn2
    · rw [← hn1]; simp only [Int.cast_one, one_mul]
      have hneg : z - y - L ≤ 0 := by linarith [hy.1]
      rw [abs_of_nonpos hneg]; linarith [hy.1]
    · have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
      have hneg : z - y - (n : ℝ) * L ≤ 0 := by nlinarith [hy.1]
      rw [abs_of_nonpos hneg]; nlinarith [hy.1]

private lemma torusArcDist1D_ge_left {L s c z : ℝ} (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hz1 : c - (L - s) / 2 ≤ z) (hz2 : z ≤ c) :
    c - z ≤ torusArcDist1D L z c s := by
  refine le_torusArcDist1D hs.le fun y hy => ?_
  rw [torusDist1D_symm hL]
  unfold torusDist1D wrapMod
  set n : ℤ := ⌊(y - z) / L + 1 / 2⌋
  rcases Int.lt_trichotomy n 0 with hn | hn | hn
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hpos : 0 ≤ y - z - (n : ℝ) * L := by nlinarith [hy.1, hy.2]
    rw [abs_of_nonneg hpos]; nlinarith [hy.1, hy.2]
  · rw [hn]; simp only [Int.cast_zero, zero_mul, sub_zero]
    rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1]
  · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with hn1 | hn2
    · rw [← hn1]; simp only [Int.cast_one, one_mul]
      have hneg : y - z - L ≤ 0 := by linarith [hy.2]
      rw [abs_of_nonpos hneg]; linarith [hy.2]
    · have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
      have hneg : y - z - (n : ℝ) * L ≤ 0 := by nlinarith [hy.2]
      rw [abs_of_nonpos hneg]; nlinarith [hy.2]

private lemma integral_one_add_div_rpow_le {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) :
    ∫ u in (0 : ℝ)..M, (1 + u / s) ^ (-(4 / 3 : ℝ)) ≤ 3 * s := by
  let F : ℝ → ℝ := fun u => -3 * s * (1 + u / s) ^ (-(1 / 3 : ℝ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt F ((1 + u / s) ^ (-(4 / 3 : ℝ))) u := by
    intro u hu
    rw [Set.uIcc_of_le hM] at hu
    have hbase : 0 < 1 + u / s := by have := hu.1; positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t / s) (1 / s) u := by
      simpa using ((hasDerivAt_id' u).div_const s).const_add 1
    have h2 := h1.rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hbase.ne')
    have h3 := h2.const_mul (-3 * s)
    convert h3 using 1
    have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
    rw [hexp]
    field_simp [hs.ne']
  have hint : IntervalIntegrable (fun u : ℝ => (1 + u / s) ^ (-(4 / 3 : ℝ))) volume 0 M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hM]
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl ?_
    have := hu.1; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_div, add_zero, Real.one_rpow, mul_one]
  have hnn : 0 ≤ 3 * s * (1 + M / s) ^ (-(1 / 3 : ℝ)) := by positivity
  linarith

private lemma integral_torusArcWeight1D_le {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (c : ℝ) :
    ∫ z in (0 : ℝ)..L, (1 + torusArcDist1D L z c s / s) ^ (-(4 / 3 : ℝ)) ≤ 7 * s := by
  let f : ℝ → ℝ := fun z => (1 + torusArcDist1D L z c s / s) ^ (-(4 / 3 : ℝ))
  have hf_per : Function.Periodic f L := fun z => by
    simp only [f, torusArcDist1D_periodic hL c s z]
  have hf_cont : Continuous f := by
    refine Continuous.rpow_const ?_ fun z => Or.inl ?_
    · exact continuous_const.add ((torusArcDist1D_lipschitz hL hs.le c).continuous.div_const s)
    · have := torusArcDist1D_nonneg (L := L) (z := z) (c := c) hs.le
      positivity
  set a : ℝ := c - (L - s) / 2
  set b : ℝ := c + s + (L - s) / 2
  have hab : a + L = b := by simp only [a, b]; ring
  have hshift : ∫ z in (0 : ℝ)..L, f z = ∫ z in a..b, f z := by
    have h := hf_per.intervalIntegral_add_eq a 0
    simpa only [zero_add, hab] using h.symm
  rw [hshift]
  have hac : a ≤ c := by simp only [a]; linarith
  have hcs : c ≤ c + s := by linarith
  have hsb : c + s ≤ b := by simp only [b]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable a c) (hf_cont.intervalIntegrable c b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable c (c + s)) (hf_cont.intervalIntegrable (c + s) b)]
  -- Piece 1: `[a, c]` ≤ `3 s`
  have h1 : ∫ z in a..c, f z ≤ 3 * s := by
    have hdom_cont : ContinuousOn (fun z => (1 + (c - z) / s) ^ (-(4 / 3 : ℝ))) (Set.Icc a c) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl ?_
      have : 0 ≤ c - z := sub_nonneg.2 hz.2; positivity
    have hmono : ∫ z in a..c, f z ≤ ∫ z in a..c, (1 + (c - z) / s) ^ (-(4 / 3 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hac (hf_cont.intervalIntegrable a c)
        (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hac])) fun z hz => ?_
      have hd := torusArcDist1D_ge_left hL hs hsL hz.1 hz.2
      have hbase_le : 1 + (c - z) / s ≤ 1 + torusArcDist1D L z c s / s := by
        gcongr
      have hpos : 0 < 1 + (c - z) / s := by have : 0 ≤ c - z := sub_nonneg.2 hz.2; positivity
      exact Real.rpow_le_rpow_of_nonpos hpos hbase_le (by norm_num)
    have hsub : ∫ z in a..c, (1 + (c - z) / s) ^ (-(4 / 3 : ℝ))
        = ∫ u in (0 : ℝ)..((L - s) / 2), (1 + u / s) ^ (-(4 / 3 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (1 + u / s) ^ (-(4 / 3 : ℝ))) c (a := a) (b := c)
      simpa only [sub_self, show c - a = (L - s) / 2 by simp only [a]; ring] using h
    exact hmono.trans (hsub ▸ integral_one_add_div_rpow_le hs (by linarith))
  -- Piece 2: `[c, c + s]` ≤ `s`
  have h2 : ∫ z in c..(c + s), f z ≤ s := by
    have hmono : ∫ z in c..(c + s), f z ≤ ∫ _z in c..(c + s), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hcs (hf_cont.intervalIntegrable c (c + s))
        intervalIntegrable_const fun z _ => ?_
      have hge1 : 1 ≤ 1 + torusArcDist1D L z c s / s :=
        le_add_of_nonneg_right (div_nonneg (torusArcDist1D_nonneg (L := L) (z := z) (c := c) hs.le) hs.le)
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
    simpa [intervalIntegral.integral_const] using hmono
  -- Piece 3: `[c + s, b]` ≤ `3 s`
  have h3 : ∫ z in (c + s)..b, f z ≤ 3 * s := by
    have hdom_cont : ContinuousOn (fun z => (1 + (z - (c + s)) / s) ^ (-(4 / 3 : ℝ))) (Set.Icc (c + s) b) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl ?_
      have : 0 ≤ z - (c + s) := sub_nonneg.2 hz.1; positivity
    have hmono : ∫ z in (c + s)..b, f z ≤ ∫ z in (c + s)..b, (1 + (z - (c + s)) / s) ^ (-(4 / 3 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hsb (hf_cont.intervalIntegrable (c + s) b)
        (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hsb])) fun z hz => ?_
      have hd := torusArcDist1D_ge_right hL hs hsL hz.1 hz.2
      have hbase_le : 1 + (z - (c + s)) / s ≤ 1 + torusArcDist1D L z c s / s := by
        gcongr
      have hpos : 0 < 1 + (z - (c + s)) / s := by have : 0 ≤ z - (c + s) := sub_nonneg.2 hz.1; positivity
      exact Real.rpow_le_rpow_of_nonpos hpos hbase_le (by norm_num)
    have hsub : ∫ z in (c + s)..b, (1 + (z - (c + s)) / s) ^ (-(4 / 3 : ℝ))
        = ∫ u in (0 : ℝ)..((L - s) / 2), (1 + u / s) ^ (-(4 / 3 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ => (1 + u / s) ^ (-(4 / 3 : ℝ))) (c + s) (a := c + s) (b := b)
      simpa only [sub_self, show b - (c + s) = (L - s) / 2 by simp only [b]; ring] using h
    exact hmono.trans (hsub ▸ integral_one_add_div_rpow_le hs (by linarith))
  linarith

private lemma setIntegral_openOriginCube_prod_real {L : ℝ} (hL : 0 ≤ L) (g : Fin 3 → ℝ → ℝ) :
    ∫ x in openOriginCube L, ∏ i : Fin 3, g i (x i)
      = ∏ i : Fin 3, ∫ t in (0 : ℝ)..L, g i t := by
  have heq : ∫ x in openOriginCube L, ∏ i : Fin 3, g i (x i)
      = ∫ y in Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L), ∏ i : Fin 3, g i (y i) := by
    have hpre : openOriginCube L = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L) := openBox_eq_preimage_pi _ _
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding
      (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i))
      = fun y : Fin 3 → ℝ => ∏ i : Fin 3, (Set.Ioo (0 : ℝ) L).indicator (g i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hL,
    integral_Ioc_eq_integral_Ioo]

lemma continuous_torusWeight {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (c : Fin 3 → ℝ) :
    Continuous (fun z : Vec3 => torusWeight L (fun i => z i) c s) := by
  unfold torusWeight cubeDistTorus
  have hdist : Continuous (fun z : Vec3 => √(∑ i : Fin 3, torusArcDist1D L (z i) (c i) s ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((torusArcDist1D_lipschitz hL hs.le (c i)).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow 2)
  refine ((continuous_const.add (hdist.div_const s)).pow 4).inv₀ fun z => ?_
  have hnn : 0 ≤ √(∑ i : Fin 3, torusArcDist1D L (z i) (c i) s ^ 2) / s := by positivity
  change (1 + √(∑ i : Fin 3, torusArcDist1D L (z i) (c i) s ^ 2) / s) ^ 4 ≠ 0
  exact pow_ne_zero 4 (by linarith)

/-- **Uniform `L¹` torus cube-weight bound (Proposition 6.9(ii))**:
for any `0 < s ≤ L` and any cube corner `c : Fin 3 → ℝ`,
`∫_{(0,L)³} w_Q(z) dz ≤ 343 * s³` (independent of `L` and `c`). -/
theorem integral_torusWeight_le {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (c : Fin 3 → ℝ) :
    ∫ z in openOriginCube L, torusWeight L (fun i => z i) c s ≤ 343 * s ^ 3 := by
  let g : Fin 3 → ℝ → ℝ := fun i t => (1 + torusArcDist1D L t (c i) s / s) ^ (-(4 / 3 : ℝ))
  have hpt : ∀ z : Vec3, torusWeight L (fun i => z i) c s ≤ ∏ i : Fin 3, g i (z i) := by
    intro z
    unfold torusWeight cubeDistTorus
    set r : ℝ := √(∑ i : Fin 3, torusArcDist1D L (z i) (c i) s ^ 2) / s
    have hr_nn : 0 ≤ r := by positivity
    have hcoord : ∀ i : Fin 3, torusArcDist1D L (z i) (c i) s / s ≤ r := by
      intro i
      refine div_le_div_of_nonneg_right ?_ hs.le
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum
        (f := fun j : Fin 3 => torusArcDist1D L (z j) (c j) s ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hpow : ∏ i : Fin 3, (1 + torusArcDist1D L (z i) (c i) s / s) ^ (4 / 3 : ℝ)
        ≤ (1 + r) ^ 4 := by
      have hterm : ∀ i : Fin 3,
          0 ≤ (1 + torusArcDist1D L (z i) (c i) s / s) ^ (4 / 3 : ℝ) ∧
          (1 + torusArcDist1D L (z i) (c i) s / s) ^ (4 / 3 : ℝ) ≤ (1 + r) ^ (4 / 3 : ℝ) := by
        intro i
        have hd : 0 ≤ torusArcDist1D L (z i) (c i) s := torusArcDist1D_nonneg hs.le
        exact ⟨by positivity,
          Real.rpow_le_rpow (by positivity) (by linarith [hcoord i]) (by norm_num)⟩
      have hle : ∏ i : Fin 3, (1 + torusArcDist1D L (z i) (c i) s / s) ^ (4 / 3 : ℝ)
          ≤ ∏ _i : Fin 3, (1 + r) ^ (4 / 3 : ℝ) := by
        simp only [Fin.prod_univ_three]
        exact mul_le_mul (mul_le_mul (hterm 0).2 (hterm 1).2 (hterm 1).1 (by positivity))
          (hterm 2).2 (hterm 2).1 (by positivity)
      have hprod_eq : ∏ _i : Fin 3, (1 + r) ^ (4 / 3 : ℝ) = (1 + r) ^ 4 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast ((1 + r) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hinv_eq : ∏ i : Fin 3, g i (z i)
        = (∏ i : Fin 3, (1 + torusArcDist1D L (z i) (c i) s / s) ^ (4 / 3 : ℝ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hnn : 0 ≤ 1 + torusArcDist1D L (z i) (c i) s / s := by
        have := torusArcDist1D_nonneg (L := L) (z := z i) (c := c i) hs.le; positivity
      simp only [g, Real.rpow_neg hnn]
    rw [hinv_eq]
    exact inv_anti₀ (Finset.prod_pos fun i _ => by
      have := torusArcDist1D_nonneg (L := L) (z := z i) (c := c i) hs.le; positivity) hpow
  have hint_lhs : IntegrableOn (fun z : Vec3 => torusWeight L (fun i => z i) c s)
      (openOriginCube L) volume :=
    ((continuous_torusWeight hL hs c).continuousOn.integrableOn_compact
      (isCompact_closedBox (fun _ => (0 : ℝ)) (fun _ => L))).mono_set (openBox_subset_closedBox _ _)
  have hint_rhs : IntegrableOn (fun z : Vec3 => ∏ i : Fin 3, g i (z i)) (openOriginCube L) volume := by
    have hcont : Continuous (fun z : Vec3 => ∏ i : Fin 3, g i (z i)) :=
      continuous_finsetProd _ fun i _ =>
        (Continuous.rpow_const (continuous_const.add
          (((torusArcDist1D_lipschitz hL hs.le (c i)).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).div_const s))
          fun z => Or.inl (by
            have := torusArcDist1D_nonneg (L := L) (z := z i) (c := c i) hs.le; positivity))
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBox (fun _ => (0 : ℝ)) (fun _ => L))).mono_set (openBox_subset_closedBox _ _)
  have h1d : ∀ i : Fin 3, 0 ≤ ∫ t in (0 : ℝ)..L, g i t ∧ ∫ t in (0 : ℝ)..L, g i t ≤ 7 * s := by
    intro i
    refine ⟨intervalIntegral.integral_nonneg hL.le fun t _ => ?_,
      integral_torusArcWeight1D_le hL hs hsL (c i)⟩
    have := torusArcDist1D_nonneg (L := L) (z := t) (c := c i) hs.le
    positivity
  calc ∫ z in openOriginCube L, torusWeight L (fun i => z i) c s
      ≤ ∫ z in openOriginCube L, ∏ i : Fin 3, g i (z i) :=
        setIntegral_mono_on hint_lhs hint_rhs (measurableSet_openBox _ _) fun z _ => hpt z
    _ = ∏ i : Fin 3, ∫ t in (0 : ℝ)..L, g i t := setIntegral_openOriginCube_prod_real hL.le g
    _ ≤ ∏ _i : Fin 3, (7 * s) := by
        simp only [Fin.prod_univ_three]
        exact mul_le_mul (mul_le_mul (h1d 0).2 (h1d 1).2 (h1d 1).1 (by positivity))
          (h1d 2).2 (h1d 2).1 (by positivity)
    _ = 343 * s ^ 3 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **Proposition 6.9(ii) (`𝒟_θ ≤ 30 n_b³`, $L$- and $s$-independent)**:
For odd `L ≥ 5`, positive `s` and `m` with `n_b := m * s ≤ L`, corner `a`, and the Section 6.1
weight `θ(z) := (1 / 2) * (∑_{k ∈ (Fin m)³} w_{Q_k}(z)) / C_w`, the vacuum mismatch `𝒟_θ`
satisfies `0 ≤ 𝒟_θ ≤ 30 * (n_b : ℝ) ^ 3`. -/
theorem paperI_prop_6_9_ii_Dtheta_bound {L m s : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (hs : 0 < s) (hm : 0 < m) (hnbL : m * s ≤ L) (τ : Vec3) (a : Fin 3 → ℝ) :
    let θ : Vec3 → ℝ := fun z =>
      (1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
        torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ)) / Cw
    let ω := freqSinc L τ
    let ω2 := freqSqSinc L τ
    let Θ := weightMatSinc L τ θ
    Θ.PosSemidef ∧
    Θ ≤ (1 / 2 : ℝ) • ω2 ∧
    (ω2 - Θ).PosDef ∧
    0 ≤ (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace ∧
    (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace ≤ 30 * ((m * s : ℕ) : ℝ) ^ 3 := by
  intro θ ω ω2 Θ
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hmsL : (m : ℝ) * (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnbL
  have hsL : (s : ℝ) ≤ (L : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hCw : (0 : ℝ) < Cw := by norm_num [Cw]
  have hθ_cont : Continuous θ := by
    refine ((continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_torusWeight hLr hsr _)).div_const Cw)
  have hθ_int : IntegrableOn θ (openOriginCube (L : ℝ)) volume :=
    (hθ_cont.continuousOn.integrableOn_compact
      (isCompact_closedBox (fun _ => (0 : ℝ)) (fun _ => (L : ℝ)))).mono_set
      (openBox_subset_closedBox _ _)
  have hθ_nn : ∀ x ∈ openOriginCube (L : ℝ), 0 ≤ θ x := fun x _ => by
    apply div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => ?_)) hCw.le
    unfold torusWeight; positivity
  have hθ_le : ∀ x ∈ openOriginCube (L : ℝ), θ x ≤ 1 / 2 := fun x _ =>
    torus_theta_le (fun _ => m) hLr hsr (by norm_num) (fun _ => hmsL) a (fun i => x i)
  obtain ⟨hΘ_psd, hΘ_le, hpd, hnn, _, hL4_ub⟩ :=
    paperI_lemma_6_8_weight hL τ (show (1 / 2 : ℝ) < 1 by norm_num) hθ_int hθ_nn hθ_le
  refine ⟨hΘ_psd, hΘ_le, hpd, hnn, ?_⟩
  have hD_le := hL4_ub hL4
  -- Bound `∫ θ ≤ (1 / 2) * (m³ * 343 * s³) / 43`.
  have hint_w : ∀ k : Fin 3 → Fin m,
      IntegrableOn (fun z : Vec3 =>
        torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ))
        (openOriginCube (L : ℝ)) volume := fun k =>
    ((continuous_torusWeight hLr hsr _).continuousOn.integrableOn_compact
      (isCompact_closedBox (fun _ => (0 : ℝ)) (fun _ => (L : ℝ)))).mono_set
      (openBox_subset_closedBox _ _)
  have hint_θ : ∫ z in openOriginCube (L : ℝ), θ z ≤ (343 / 86 : ℝ) * ((m * s : ℕ) : ℝ) ^ 3 := by
    have hrew : ∫ z in openOriginCube (L : ℝ), θ z
        = (1 / 2 : ℝ) / Cw * ∑ k : Fin 3 → Fin m,
            ∫ z in openOriginCube (L : ℝ),
              torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ) := by
      have hfn : θ = fun z => ((1 / 2 : ℝ) / Cw) * ∑ k : Fin 3 → Fin m,
          torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ) := by
        funext z; simp only [θ]; ring
      rw [hfn, integral_const_mul, integral_finsetSum _ fun k _ => hint_w k]
    rw [hrew]
    have hsum_le : ∑ k : Fin 3 → Fin m,
          ∫ z in openOriginCube (L : ℝ),
            torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ)
        ≤ ((m : ℝ) ^ 3) * (343 * (s : ℝ) ^ 3) := by
      calc ∑ k : Fin 3 → Fin m,
              ∫ z in openOriginCube (L : ℝ),
                torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ)
          ≤ ∑ _k : Fin 3 → Fin m, (343 * (s : ℝ) ^ 3) :=
            Finset.sum_le_sum fun k _ => integral_torusWeight_le hLr hsr hsL _
        _ = ((m : ℝ) ^ 3) * (343 * (s : ℝ) ^ 3) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    calc (1 / 2 : ℝ) / Cw * ∑ k : Fin 3 → Fin m,
            ∫ z in openOriginCube (L : ℝ),
              torusWeight (L : ℝ) (fun i => z i) (fun i => a i + (k i : ℝ) * (s : ℝ)) (s : ℝ)
        ≤ (1 / 2 : ℝ) / Cw * (((m : ℝ) ^ 3) * (343 * (s : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (343 / 86 : ℝ) * ((m * s : ℕ) : ℝ) ^ 3 := by
          simp only [Cw]; push_cast; ring
  -- Numerical bound: `(π² / (2 √(1/2))) * (343 / 86) = (π² √2 / 2) * (343 / 86) < 28 < 30`.
  have hpi_lt : π < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hsqrt_ge : (7 / 10 : ℝ) ≤ Real.sqrt (1 - 1 / 2 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hcoeff : π ^ 2 / (2 * Real.sqrt (1 - 1 / 2 : ℝ)) * (343 / 86 : ℝ) ≤ 30 := by
    have hpi2 : π ^ 2 < (3.15 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_lt pi_pos.le (by norm_num)
    have hden : (14 / 10 : ℝ) ≤ 2 * Real.sqrt (1 - 1 / 2 : ℝ) := by linarith
    have hdiv : π ^ 2 / (2 * Real.sqrt (1 - 1 / 2 : ℝ)) ≤ (3.15 : ℝ) ^ 2 / (14 / 10 : ℝ) :=
      div_le_div₀ (by positivity) hpi2.le (by positivity) hden
    nlinarith
  calc (1 / 2 : ℝ) * (ω - CFC.sqrt (ω2 - Θ)).trace
      ≤ (π ^ 2 / (2 * Real.sqrt (1 - 1 / 2 : ℝ))) * ∫ x in openOriginCube (L : ℝ), θ x := hD_le
    _ ≤ (π ^ 2 / (2 * Real.sqrt (1 - 1 / 2 : ℝ))) * ((343 / 86 : ℝ) * ((m * s : ℕ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hint_θ (by positivity)
    _ = (π ^ 2 / (2 * Real.sqrt (1 - 1 / 2 : ℝ)) * (343 / 86 : ℝ)) * ((m * s : ℕ) : ℝ) ^ 3 := by
        ring
    _ ≤ 30 * ((m * s : ℕ) : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

end TorusWeightIntegral

/-! ### Part 6: Remark 3.2 (`rem:Qrep`) Born–Oppenheimer Form-Infimum Bridge -/

section Remark3_2Bridge

/-- **Remark 3.2 (`rem:Qrep`) Schrödinger-representation Born–Oppenheimer lower bound**:
On the finite-mode field space `L²(ℝ^d; 𝔎)` (`d = 3 L³`, where `𝔎` is the electron Hilbert space),
any fiberwise lower bound `scalarMulForm W ≤ q_el` yields the Born–Oppenheimer spectral infimum
comparison `formInf (q_field + scalarMulForm W) ≤ formInf (q_field + q_el)`. -/
theorem finiteMode_bornOppenheimer_formInf_le {d : ℕ} {𝔎 : Type*}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    [Nontrivial (Lp 𝔎 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))]
    (q_field q_el : SemiboundedForm (Lp 𝔎 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hW_meas : AEMeasurable W volume)
    (hW_bdd : ∃ m : ℝ, ∀ᵐ q ∂volume, m ≤ W q)
    (hle : scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd ≤ q_el)
    (hD : Dense ((q_field + q_el).domain : Set (Lp 𝔎 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))) :
    (q_field + scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd).formInf ≤ (q_field + q_el).formInf :=
  bornOppenheimer_formInf_le q_field q_el W hW_meas hW_bdd hle hD

end Remark3_2Bridge

end PauliFierzUV.PaperI
