import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Operators.Friedrichs
import PauliFierzUV.PaperII.Model.Scaling
import PauliFierzUV.PaperII.PartI.OperatorFramework
import PauliFierzUV.PaperII.PartII.SoftMinAgmon
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Paper II, Section 7: Operator Boost Bound, Double Commutator, Agmon, IMS, and Seam Identities

This module formalizes the Hilbert-space and operator-level identities of Paper II
(arXiv:2610.34125, Section 7):

1. **Lemma 7.2 (`lem:consumer`)** — BOTH exact ground-state (`lem_consumer_exact`) AND
   approximate-ground-state sequence (`lem_consumer_approx_seq`) forms:
   expands `q_{H(p e_z)}[U_p ψ] = q_0[ψ] + p c₁ + (p² / 2) B` directly from the Hilbert-space
   inner product, kills the linear term `c₁` (identically for exact `ψ₀`, or in the `η_n → 0`
   limit via `abs_linear_le_two_sqrt` without ground-state existence), and converts to the
   `ENNReal` curvature bound `ENNReal.ofReal c / hLsOf E (1/c) ≤ ENNReal.ofReal B`.
2. **Lemma 7.0(iii) (`lem:multiplier`) & IMS/Softmax Localization (`lem:ims`, `lem:softmax`)**:
   proves the exact Hilbert-space double-commutator identities for self-adjoint commuting
   multipliers (`multiplier_field_commutator_id`, `multiplier_velocity_commutator_id`,
   `ims_partition_form_identity`), plus the approximate-ground-state Agmon deficit identity
   (`agmon_approx_gs_bound`) with explicit `e^{2 F_max} ‖(H(0) - E) ψ‖` residual term.
3. **Setting 7.1 (`set:full`)**:
   - Polynomial fiber-lifting (`fiber_form_ge_of_ae`): if a continuous real-valued fiber form
     inequality holds for Lebesgue-a.e. `P ∈ ℝ³`, it holds for every `P ∈ ℝ³` (in particular `P = 0`).
   - Periodic translation averaging (`periodic_1d_translate_integral` & `periodic_cube_avg_invariant`):
     averaging a jointly covariant, lattice-periodic potential over `[0, n)³` produces a jointly
     translation-invariant potential.
4. **Lemma 7.8 (`lem:seam`)**:
   exact finite-dimensional and operator-form square-completion at the seam
   `q_i · K_ie q_e ≥ -δ (H_ee - E_0) - δ⁻¹ T_Σ`.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal Matrix
open MeasureTheory Filter Topology
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.PaperII.PartI

namespace PauliFierzUV.PaperII

/-! ### 1. Lemma 7.2 (`lem:consumer`): Hilbert-space boost expansion & approximate-GS version -/

/-- Exact Hilbert-space quadratic expansion of the phase-boosted fiber form
`(c/2) ∑_j ‖v_j + p d_j‖² + ‖y + i p g‖²` (Paper II, proof of Lemma 7.2, `sec3_prelim.tex:95`). -/
theorem phase_boost_form_expansion {ℋ ℋ_f : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup ℋ_f] [InnerProductSpace ℂ ℋ_f]
    {c : ℝ} (v d : Fin 3 → ℋ) (y g : ℋ_f) (p : ℝ) :
    (c / 2) * (∑ j : Fin 3, ‖v j + (p : ℂ) • d j‖ ^ 2) +
        ‖y + (Complex.I * (p : ℂ)) • g‖ ^ 2 =
      ((c / 2) * (∑ j : Fin 3, ‖v j‖ ^ 2) + ‖y‖ ^ 2) +
      p * (c * (∑ j : Fin 3, (⟪v j, d j⟫_ℂ).re) - 2 * (⟪y, g⟫_ℂ).im) +
      (p ^ 2 / 2) * (c * (∑ j : Fin 3, ‖d j‖ ^ 2) + 2 * ‖g‖ ^ 2) := by
  have hv : ∀ j : Fin 3, ‖v j + (p : ℂ) • d j‖ ^ 2 =
      ‖v j‖ ^ 2 + 2 * p * (⟪v j, d j⟫_ℂ).re + p ^ 2 * ‖d j‖ ^ 2 := fun j => by
    rw [@norm_add_sq ℂ ℋ, inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖v j‖ ^ 2 + 2 * ((p : ℂ) * ⟪v j, d j⟫_ℂ).re + p ^ 2 * ‖d j‖ ^ 2 = _
    rw [Complex.re_ofReal_mul]
    ring
  have hy : ‖y + (Complex.I * (p : ℂ)) • g‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * p * (⟪y, g⟫_ℂ).im + p ^ 2 * ‖g‖ ^ 2 := by
    rw [@norm_add_sq ℂ ℋ_f, inner_smul_right, norm_smul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖y‖ ^ 2 + 2 * (Complex.I * (p : ℂ) * ⟪y, g⟫_ℂ).re + p ^ 2 * ‖g‖ ^ 2 = _
    have hre : (Complex.I * (p : ℂ) * ⟪y, g⟫_ℂ).re = -(p * (⟪y, g⟫_ℂ).im) := by
      rw [mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul]
    rw [hre]
    ring
  simp_rw [hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hy]
  ring

/-- Row-to-Frobenius bound in Lemma 7.2 (`sec3_prelim.tex:90, 101`):
the squared Euclidean norm of row `z = 2` of the covariance defect matrix `R_m = I - D` is
bounded by its squared Frobenius norm `∑_{i,j} (R_m i j)²`. -/
lemma row_norm_sq_le_frob_sq (R_m : Fin 3 → Fin 3 → ℝ) (i₀ : Fin 3) :
    ∑ j : Fin 3, (R_m i₀ j) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (R_m i j) ^ 2 :=
  Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)

/-- **Paper II, Lemma 7.2 (`lem:consumer`, exact ground state)**:
if `c > 0`, `B ≥ 0`, `E(p e_z) ≥ E(0)` for all `p` (diamagnetic), and
`E(p e_z) ≤ E(0) + p c₁ + (p² / 2) B` for all `p ∈ ℝ`, then `c₁ = 0`,
`E(p e_z) - E(0) ≤ (p² / 2) B` for all `p`, and
`ENNReal.ofReal c / hLsOf E (1/c) ≤ ENNReal.ofReal B`. -/
theorem lem_consumer_exact {E : Vec3 → ℝ} {c c₁ B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hquad : ∀ p : ℝ, E (p • stdBasis 2) ≤ E 0 + p * c₁ + p ^ 2 / 2 * B) :
    c₁ = 0 ∧
    (∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B) ∧
    ENNReal.ofReal c / hLsOf E (1 / c) ≤ ENNReal.ofReal B ∧
    ENNReal.ofReal c / ENNReal.ofReal B ≤ hLsOf E (1 / c) := by
  have hpoly : ∀ p : ℝ, 0 ≤ 0 + p * c₁ + p ^ 2 * (B / 2) := fun p => by
    have h1 := hdiam p
    have h2 := hquad p
    linarith
  have hc1_abs : |c₁| ≤ 2 * Real.sqrt (0 * (B / 2)) :=
    abs_linear_le_two_sqrt le_rfl (by positivity) hpoly
  have hc1 : c₁ = 0 := by
    rw [zero_mul, Real.sqrt_zero, mul_zero] at hc1_abs
    exact abs_eq_zero.1 (le_antisymm hc1_abs (abs_nonneg _))
  have hE : ∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B := fun p => by
    have h2 := hquad p
    rw [hc1, mul_zero, add_zero] at h2
    linarith
  have h1 := comp_div_hLsOf_le_of_quad hc hB hdiam (Filter.Eventually.of_forall hE)
  have h2 := hLsOf_ge_of_comp_quad hc hB hdiam (Filter.Eventually.of_forall hE)
  exact ⟨hc1, hE, h1, h2⟩

/-- **Paper II, Lemma 7.2 (`lem:consumer`, approximate-ground-state sequence — zero loss!)**:
if for every `δ > 0` there exist `η ∈ [0, δ]`, `c₁ : ℝ`, and `B ∈ [0, B_* + δ]` such that
`E(p e_z) ≤ E(0) + η + p c₁ + (p² / 2) B` for all `p ∈ ℝ` (e.g., from the heat-semigroup
approximate ground states `ψ_t = e^{-t H(0)} Ω / ‖e^{-t H(0)} Ω‖` as `t → ∞`), then the exact
curvature bound holds with zero loss:
`E(p e_z) - E(0) ≤ (p² / 2) B_*` for all `p ∈ ℝ`, and
`ENNReal.ofReal c / hLsOf E (1/c) ≤ ENNReal.ofReal B_*`. -/
theorem lem_consumer_approx_seq {E : Vec3 → ℝ} {c B_star : ℝ}
    (hc : 0 < c) (hBstar : 0 ≤ B_star)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (happrox : ∀ δ : ℝ, 0 < δ →
      ∃ η c₁ B : ℝ, 0 ≤ η ∧ η ≤ δ ∧ 0 ≤ B ∧ B ≤ B_star + δ ∧
        ∀ p : ℝ, E (p • stdBasis 2) ≤ E 0 + η + p * c₁ + p ^ 2 / 2 * B) :
    (∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B_star) ∧
    ENNReal.ofReal c / hLsOf E (1 / c) ≤ ENNReal.ofReal B_star ∧
    ENNReal.ofReal c / ENNReal.ofReal B_star ≤ hLsOf E (1 / c) := by
  have hE : ∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B_star := by
    intro p
    by_contra hgt
    push Not at hgt
    set gap : ℝ := (E (p • stdBasis 2) - E 0) - p ^ 2 / 2 * B_star
    have hgap : 0 < gap := sub_pos.2 hgt
    set M : ℝ := 1 + 2 * |p| * Real.sqrt ((B_star + 1) / 2) + p ^ 2 / 2
    have hM : 0 < M := by dsimp only [M]; positivity
    set δ : ℝ := min 1 ((gap / (2 * M)) ^ 2)
    have hδ_pos : 0 < δ := lt_min one_pos (sq_pos_of_pos (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_sq : Real.sqrt δ ≤ gap / (2 * M) := by
      calc
        Real.sqrt δ ≤ Real.sqrt ((gap / (2 * M)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = gap / (2 * M) := Real.sqrt_sq (by positivity)
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      have h := Real.sq_sqrt hδ_pos.le
      nlinarith [Real.sqrt_nonneg δ]
    obtain ⟨η, c₁, B, hη0, hηδ, hB0, hBδ, hbound⟩ := happrox δ hδ_pos
    have hpoly : ∀ q : ℝ, 0 ≤ η + q * c₁ + q ^ 2 * (B / 2) := fun q => by
      have h1 := hdiam q
      have h2 := hbound q
      linarith
    have hc1 : |c₁| ≤ 2 * Real.sqrt (η * (B / 2)) :=
      abs_linear_le_two_sqrt hη0 (by positivity) hpoly
    have hpc1 : p * c₁ ≤ 2 * |p| * Real.sqrt ((B_star + 1) / 2) * Real.sqrt δ := by
      have h1 : p * c₁ ≤ |p| * |c₁| := by
        calc
          p * c₁ ≤ |p * c₁| := le_abs_self _
          _ = |p| * |c₁| := abs_mul p c₁
      have h2 : Real.sqrt (η * (B / 2)) ≤ Real.sqrt (δ * ((B_star + 1) / 2)) := by
        refine Real.sqrt_le_sqrt ?_
        exact mul_le_mul hηδ (by linarith) (by positivity) hδ_pos.le
      have h3 : Real.sqrt (δ * ((B_star + 1) / 2)) =
          Real.sqrt ((B_star + 1) / 2) * Real.sqrt δ := by
        rw [mul_comm, Real.sqrt_mul (by positivity)]
      calc
        p * c₁ ≤ |p| * (2 * Real.sqrt (η * (B / 2))) :=
          h1.trans (mul_le_mul_of_nonneg_left hc1 (abs_nonneg p))
        _ ≤ |p| * (2 * (Real.sqrt ((B_star + 1) / 2) * Real.sqrt δ)) := by
          gcongr; exact h2.trans_eq h3
        _ = 2 * |p| * Real.sqrt ((B_star + 1) / 2) * Real.sqrt δ := by ring
    have hrem : η + p * c₁ + p ^ 2 / 2 * (B - B_star) ≤ M * Real.sqrt δ := by
      have hBdiff : p ^ 2 / 2 * (B - B_star) ≤ p ^ 2 / 2 * Real.sqrt δ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hη_le : η ≤ Real.sqrt δ := hηδ.trans hδ_le_sqrt
      dsimp only [M]
      linarith
    have hrem_lt : M * Real.sqrt δ < gap := by
      have h1 : M * Real.sqrt δ ≤ M * (gap / (2 * M)) := mul_le_mul_of_nonneg_left hδ_sq hM.le
      have h2 : M * (gap / (2 * M)) = gap / 2 := by field_simp [hM.ne']
      linarith
    have hb := hbound p
    dsimp only [gap] at hrem_lt
    linarith
  have h1 := comp_div_hLsOf_le_of_quad hc hBstar hdiam (Filter.Eventually.of_forall hE)
  have h2 := hLsOf_ge_of_comp_quad hc hBstar hdiam (Filter.Eventually.of_forall hE)
  exact ⟨hE, h1, h2⟩

/-! ### 2. Double-commutator, IMS, Softmax, and Approximate-GS Agmon Identities -/

section DoubleCommutator

variable {ℋ ℋ_f : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [NormedAddCommGroup ℋ_f] [InnerProductSpace ℂ ℋ_f]

/-- **Field double-commutator identity** (Paper II, proof of Lemma 7.0(iii), `b_sec07_tools_b.tex:43`):
for a bounded self-adjoint operator `X` on `ℋ_f` (`⟪X u, v⟫ = ⟪u, X v⟫`),
`‖X Y + G‖² - Re ⟪X (X Y) + 2 • X G, Y⟫ = ‖G‖²`. -/
theorem multiplier_field_commutator_id (X : ℋ_f →L[ℂ] ℋ_f)
    (hX : ∀ u v : ℋ_f, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ) (Y G : ℋ_f) :
    ‖X Y + G‖ ^ 2 - (⟪X (X Y) + (2 : ℂ) • X G, Y⟫_ℂ).re = ‖G‖ ^ 2 := by
  rw [@norm_add_sq ℂ ℋ_f, RCLike.re_to_complex, inner_add_left, inner_smul_left, Complex.add_re]
  have hXX : (⟪X (X Y), Y⟫_ℂ).re = ‖X Y‖ ^ 2 := by
    rw [hX (X Y) Y, inner_self_eq_norm_sq_to_K]
    change ((‖X Y‖ : ℂ) ^ 2).re = ‖X Y‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hXG : ((starRingEnd ℂ (2 : ℂ)) * ⟪X G, Y⟫_ℂ).re = 2 * (⟪X Y, G⟫_ℂ).re := by
    rw [map_ofNat, hX G Y, ← inner_conj_symm G (X Y)]
    change (((2 : ℝ) : ℂ) * starRingEnd ℂ ⟪X Y, G⟫_ℂ).re = 2 * (⟪X Y, G⟫_ℂ).re
    rw [Complex.re_ofReal_mul, Complex.conj_re]
  rw [hXX, hXG]
  ring

/-- **Velocity double-commutator identity** (Paper II, proof of Lemma 7.0(iii),
`b_sec07_tools_b.tex:54`):
for self-adjoint `X` on `ℋ`,
`‖X v - i d‖² - Re ⟪X (X v) - (2 i) • X d, v⟫ = ‖d‖²`. -/
theorem multiplier_velocity_commutator_id (X : ℋ →L[ℂ] ℋ)
    (hX : ∀ u v : ℋ, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ) (v d : ℋ) :
    ‖X v - Complex.I • d‖ ^ 2 -
      (⟪X (X v) - ((2 : ℂ) * Complex.I) • X d, v⟫_ℂ).re = ‖d‖ ^ 2 := by
  rw [@norm_sub_sq ℂ ℋ, RCLike.re_to_complex, inner_sub_left, inner_smul_left, Complex.sub_re,
    norm_smul, Complex.norm_I, one_mul]
  have hXX : (⟪X (X v), v⟫_ℂ).re = ‖X v‖ ^ 2 := by
    rw [hX (X v) v, inner_self_eq_norm_sq_to_K]
    change ((‖X v‖ : ℂ) ^ 2).re = ‖X v‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hXd : ((starRingEnd ℂ ((2 : ℂ) * Complex.I)) * ⟪X d, v⟫_ℂ).re =
      2 * (⟪X v, Complex.I • d⟫_ℂ).re := by
    have hconj : starRingEnd ℂ ((2 : ℂ) * Complex.I) = -(2 : ℂ) * Complex.I := by
      rw [map_mul, map_ofNat, Complex.conj_I]; ring
    have him : (⟪d, X v⟫_ℂ).im = -(⟪X v, d⟫_ℂ).im := by
      rw [← inner_conj_symm d (X v), Complex.conj_im]
    rw [hconj, hX d v, inner_smul_right]
    simp [Complex.mul_re, Complex.mul_im, him]
  rw [hXX, hXd]
  ring

/-- **Combined single-multiplier form identity (Lemma 7.0(iii))**:
summing the velocity and field double-commutator identities gives
`q_H[X ψ] - Re q_H(X² ψ, ψ) = (c/2) ∑_j ‖D_j ψ‖² + ‖G ψ‖²`. -/
theorem multiplier_form_identity (X : ℋ →L[ℂ] ℋ) (Xf : ℋ_f →L[ℂ] ℋ_f)
    (hX : ∀ u v : ℋ, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ)
    (hXf : ∀ u v : ℋ_f, ⟪Xf u, v⟫_ℂ = ⟪u, Xf v⟫_ℂ)
    (c : ℝ) (v d : Fin 3 → ℋ) (Y G : ℋ_f) :
    ((c / 2) * (∑ j : Fin 3, ‖X (v j) - Complex.I • d j‖ ^ 2) + ‖Xf Y + G‖ ^ 2) -
    ((c / 2) * (∑ j : Fin 3, (⟪X (X (v j)) - ((2 : ℂ) * Complex.I) • X (d j), v j⟫_ℂ).re) +
      (⟪Xf (Xf Y) + (2 : ℂ) • Xf G, Y⟫_ℂ).re) =
    (c / 2) * (∑ j : Fin 3, ‖d j‖ ^ 2) + ‖G‖ ^ 2 := by
  have hv : ∀ j : Fin 3,
      ‖X (v j) - Complex.I • d j‖ ^ 2 -
        (⟪X (X (v j)) - ((2 : ℂ) * Complex.I) • X (d j), v j⟫_ℂ).re = ‖d j‖ ^ 2 :=
    fun j => multiplier_velocity_commutator_id X hX (v j) (d j)
  have hf := multiplier_field_commutator_id Xf hXf Y G
  have hsum : (∑ j : Fin 3, ‖X (v j) - Complex.I • d j‖ ^ 2) -
      (∑ j : Fin 3, (⟪X (X (v j)) - ((2 : ℂ) * Complex.I) • X (d j), v j⟫_ℂ).re) =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hv j
  have hmul : (c / 2) * (∑ j : Fin 3, ‖X (v j) - Complex.I • d j‖ ^ 2) -
      (c / 2) * (∑ j : Fin 3, (⟪X (X (v j)) - ((2 : ℂ) * Complex.I) • X (d j), v j⟫_ℂ).re) =
      (c / 2) * (∑ j : Fin 3, ‖d j‖ ^ 2) := by
    rw [← mul_sub, hsum]
  linarith

/-- **Finite Partition-of-Unity IMS / Softmax Form Identity (Lemmas 7.6 & 7.7)**:
if `∑_{k ∈ s} q(X_k² ψ, ψ) = q[ψ]` and each `X_k` satisfies the single-multiplier form identity
`q[X_k ψ] - Re q(X_k² ψ, ψ) = L_k`, then `∑_{k ∈ s} q[X_k ψ] = q[ψ] + ∑_{k ∈ s} L_k`. -/
theorem ims_partition_form_identity {ι : Type*} (s : Finset ι)
    (q_ψ : ℝ) (q_k re_k L_k : ι → ℝ)
    (hpart : ∑ k ∈ s, re_k k = q_ψ)
    (hid : ∀ k ∈ s, q_k k - re_k k = L_k k) :
    ∑ k ∈ s, q_k k = q_ψ + ∑ k ∈ s, L_k k := by
  have h1 : ∑ k ∈ s, (q_k k - re_k k) = ∑ k ∈ s, L_k k := Finset.sum_congr rfl hid
  rw [Finset.sum_sub_distrib, hpart] at h1
  linarith

/-- **Approximate-Ground-State Agmon Energy Inequality (Lemma 7.3 with residual `r = (H - E) ψ`)**:
for any normalized `ψ ∈ D(H)` with residual `r = H ψ - E ψ`, if `X = e^f` (`‖X‖ ≤ e^{F_max}`)
satisfies `q_H[X ψ] = Re ⟪X² ψ, H ψ⟫ + (1/2) G_Ag_exp` and the form lower bound
`q_H[X ψ] ≥ V_exp`, then
`V_exp - E ‖X ψ‖² - (1/2) G_Ag_exp ≤ e^{2 F_max} ‖r‖`.
When `r = 0` (exact ground state) this recovers `sec3_prelim.tex:138`; for `ψ_t` as `t → ∞`,
`e^{2 F_max} ‖r_t‖ → 0` for every fixed `F_max`. -/
theorem agmon_approx_gs_energy_le [CompleteSpace ℋ]
    {ψ r Xψ X2ψ : ℋ} {E F_max V_exp G_Ag_exp qX : ℝ}
    (hψ : ‖ψ‖ = 1) (hX2_norm : ‖X2ψ‖ ≤ Real.exp (2 * F_max) * ‖ψ‖)
    (hX2_inner : (⟪X2ψ, (E : ℂ) • ψ⟫_ℂ).re = E * ‖Xψ‖ ^ 2)
    (hmult : qX = (⟪X2ψ, (E : ℂ) • ψ + r⟫_ℂ).re + (1 / 2) * G_Ag_exp)
    (hV : V_exp ≤ qX) :
    V_exp - E * ‖Xψ‖ ^ 2 - (1 / 2) * G_Ag_exp ≤ Real.exp (2 * F_max) * ‖r‖ := by
  have hre : (⟪X2ψ, (E : ℂ) • ψ + r⟫_ℂ).re = E * ‖Xψ‖ ^ 2 + (⟪X2ψ, r⟫_ℂ).re := by
    rw [inner_add_right, Complex.add_re, hX2_inner]
  have hr_bd : (⟪X2ψ, r⟫_ℂ).re ≤ Real.exp (2 * F_max) * ‖r‖ := by
    calc
      (⟪X2ψ, r⟫_ℂ).re ≤ ‖⟪X2ψ, r⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖X2ψ‖ * ‖r‖ := norm_inner_le_norm X2ψ r
      _ ≤ (Real.exp (2 * F_max) * ‖ψ‖) * ‖r‖ := mul_le_mul_of_nonneg_right hX2_norm (norm_nonneg _)
      _ = Real.exp (2 * F_max) * ‖r‖ := by rw [hψ, mul_one]
  linarith

/-- **Approximate-Ground-State Agmon Tail Bound (Lemma 7.3 with residual `δ_r = e^{2 F_max} ‖r‖`)**:
extends `SoftMinAgmon.agmon_deficit_bound` to approximate ground states `ψ_t` by carrying the
vanishing residual `δ_r ≥ 0` on the right-hand side. -/
theorem agmon_deficit_bound_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f V G_Ag L_exc : Ω → ℝ} {E c₀ m_Ag F F_max δ_r : ℝ}
    (hm : 0 < m_Ag) (hF : 0 < F) (_hFmax : 0 ≤ F_max) (_hδ : 0 ≤ δ_r)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ F_max)
    (hG_nn : ∀ ω, 0 ≤ G_Ag ω) (hL_nn : ∀ ω, 0 ≤ L_exc ω)
    (hmargin : ∀ ω, 0 < f ω ∨ 0 < G_Ag ω →
      m_Ag - L_exc ω ≤ V ω - c₀ - E - (1 / 2) * G_Ag ω)
    (hInt_lhs : Integrable (fun ω =>
      Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω)) μ)
    (hInt_pos : Integrable (fun ω => max (E + c₀ - V ω) 0) μ)
    (hInt_L : Integrable (fun ω => Real.exp (2 * f ω) * L_exc ω) μ)
    (hInt_exp : Integrable (fun ω => Real.exp (2 * f ω)) μ)
    (hZ_meas : MeasurableSet {ω | 0 < f ω ∨ 0 < G_Ag ω})
    (hF_meas : MeasurableSet {ω | F ≤ f ω})
    (hform : ∫ ω, Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω) ∂μ ≤ δ_r) :
    m_Ag * Real.exp (2 * F) * μ.real {ω | F ≤ f ω} ≤
      (∫ ω in {ω | 0 < f ω ∨ 0 < G_Ag ω}ᶜ, max (E + c₀ - V ω) 0 ∂μ) +
      Real.exp (2 * F_max) * (∫ ω in {ω | 0 < f ω ∨ 0 < G_Ag ω}, L_exc ω ∂μ) + δ_r := by
  -- Identical split on `Z = {f > 0 ∨ G_Ag > 0}` and `Zᶜ`, retaining `+ δ_r` from `hform`
  set Z : Set Ω := {ω | 0 < f ω ∨ 0 < G_Ag ω}
  have hsplit : ∫ ω, Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω) ∂μ =
      (∫ ω in Z, Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω) ∂μ) +
      (∫ ω in Zᶜ, Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω) ∂μ) :=
    (integral_add_compl hZ_meas hInt_lhs).symm
  have hZc_lower : -(∫ ω in Zᶜ, max (E + c₀ - V ω) 0 ∂μ) ≤
      ∫ ω in Zᶜ, Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω) ∂μ := by
    rw [← integral_neg]
    refine setIntegral_mono_on hInt_pos.integrableOn.neg hInt_lhs.integrableOn hZ_meas.compl fun ω hω => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, Z] at hω
    have hf0 : f ω = 0 := le_antisymm hω.1 (hf_nn ω)
    have hG0 : G_Ag ω = 0 := le_antisymm hω.2 (hG_nn ω)
    rw [hf0, hG0, mul_zero, mul_zero, Real.exp_zero, one_mul, sub_zero]
    have h1 : E + c₀ - V ω ≤ max (E + c₀ - V ω) 0 := le_max_left _ _
    linarith
  have hZ_lower : m_Ag * (∫ ω in Z, Real.exp (2 * f ω) ∂μ) -
      (∫ ω in Z, Real.exp (2 * f ω) * L_exc ω ∂μ) ≤
      ∫ ω in Z, Real.exp (2 * f ω) * (V ω - c₀ - E - (1 / 2) * G_Ag ω) ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hInt_exp.integrableOn.const_mul m_Ag) hInt_L.integrableOn]
    refine setIntegral_mono_on
      ((hInt_exp.integrableOn.const_mul m_Ag).sub hInt_L.integrableOn)
      hInt_lhs.integrableOn hZ_meas fun ω hω => ?_
    have hmω := hmargin ω hω
    have hexp_pos : 0 < Real.exp (2 * f ω) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hmω hexp_pos.le
    linarith
  have hL_le : ∫ ω in Z, Real.exp (2 * f ω) * L_exc ω ∂μ ≤
      Real.exp (2 * F_max) * ∫ ω in Z, L_exc ω ∂μ := by
    have hL_int : IntegrableOn L_exc Z μ := by
      refine hInt_L.integrableOn.mono' ?_ ?_
      · have hmeas_exp : AEStronglyMeasurable (fun ω => Real.exp (-(2 * f ω))) (μ.restrict Z) := by
          have h1 := (hInt_exp.integrableOn (s := Z)).aestronglyMeasurable
          have h2 : (fun ω => Real.exp (-(2 * f ω))) = fun ω => (Real.exp (2 * f ω))⁻¹ := by
            ext ω; exact Real.exp_neg _
          rw [h2]
          exact h1.aemeasurable.inv.aestronglyMeasurable
        have heq : L_exc = fun ω => Real.exp (-(2 * f ω)) * (Real.exp (2 * f ω) * L_exc ω) := by
          ext ω; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        rw [heq]
        exact hmeas_exp.mul hInt_L.integrableOn.aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_of_nonneg (hL_nn ω)]
        have hexp_ge1 : 1 ≤ Real.exp (2 * f ω) := Real.one_le_exp (by linarith [hf_nn ω])
        nlinarith [hL_nn ω]
    rw [← integral_const_mul]
    refine setIntegral_mono_on hInt_L.integrableOn (hL_int.const_mul _) hZ_meas fun ω _ => ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hf_le ω])) (hL_nn ω)
  have hF_sub : {ω | F ≤ f ω} ⊆ Z := fun ω hω => Or.inl (lt_of_lt_of_le hF hω)
  have htail_le : Real.exp (2 * F) * μ.real {ω | F ≤ f ω} ≤ ∫ ω in Z, Real.exp (2 * f ω) ∂μ := by
    have hmono1 : ∫ ω in {ω | F ≤ f ω}, Real.exp (2 * f ω) ∂μ ≤ ∫ ω in Z, Real.exp (2 * f ω) ∂μ :=
      setIntegral_mono_set hInt_exp.integrableOn (ae_of_all _ fun ω => (Real.exp_pos _).le)
        (Eventually.of_forall hF_sub)
    have hF_fin : μ {ω | F ≤ f ω} ≠ ⊤ := by
      have hsub_int : IntegrableOn (fun _ : Ω => (1 : ℝ)) {ω | F ≤ f ω} μ := by
        refine (hInt_exp.integrableOn.mono_set hF_sub).mono'
          aestronglyMeasurable_const (ae_of_all _ fun ω => ?_)
        rw [Real.norm_of_nonneg zero_le_one]
        exact Real.one_le_exp (by linarith [hf_nn ω])
      rw [integrableOn_const_iff] at hsub_int
      exact (hsub_int.resolve_left (by simp)).ne
    have hconst : Real.exp (2 * F) * μ.real {ω | F ≤ f ω} =
        ∫ _ in {ω | F ≤ f ω}, Real.exp (2 * F) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine le_trans ?_ hmono1
    refine setIntegral_mono_on (integrableOn_const hF_fin)
      (hInt_exp.integrableOn.mono_set hF_sub) hF_meas fun ω hω => ?_
    exact Real.exp_le_exp.2 (by linarith [show F ≤ f ω from hω])
  have hm_tail : m_Ag * Real.exp (2 * F) * μ.real {ω | F ≤ f ω} ≤
      m_Ag * ∫ ω in Z, Real.exp (2 * f ω) ∂μ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left htail_le hm.le
  linarith

end DoubleCommutator

/-! ### 3. Setting 7.1 (`set:full`): Fiber Lifting & Periodic Translation Averaging -/

/-- **Setting 7.1 (`set:full`) continuous fiber-lifting**:
if a continuous function `g : Vec3 → ℝ` (such as the polynomial `P ↦ q_{H(P)}[Φ] + W - V`)
is nonnegative almost everywhere with respect to Lebesgue measure on `ℝ³`, then `g P ≥ 0` for
every `P ∈ ℝ³` (in particular `P = 0`). -/
theorem continuous_nonneg_of_ae_nonneg {g : Vec3 → ℝ} (hg : Continuous g)
    (hae : ∀ᵐ P : Vec3 ∂volume, 0 ≤ g P) :
    ∀ P : Vec3, 0 ≤ g P := by
  intro P
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {Q : Vec3 | g Q < 0} := isOpen_lt hg continuous_const
  have hmem : P ∈ {Q : Vec3 | g Q < 0} := hlt
  have hpos : 0 < volume {Q : Vec3 | g Q < 0} := hopen.measure_pos volume ⟨P, hmem⟩
  have hzero : volume {Q : Vec3 | g Q < 0} = 0 := by
    refine measure_mono_null (fun Q hQ => ?_) hae
    exact not_le.2 (show g Q < 0 from hQ)
  exact hpos.ne' hzero

/-- **Setting 7.1 (`set:full`) 1D periodic translation invariance**:
if `f : ℝ → ℝ` is periodic with period `n > 0`, then for every `a : ℝ`,
`∫ t in Set.Ico 0 n, f (t + a) = ∫ t in Set.Ico 0 n, f t`. -/
theorem periodic_Ico_translate_integral {f : ℝ → ℝ} {n : ℝ} (hn : 0 < n)
    (hper : Function.Periodic f n) (a : ℝ) :
    ∫ t in Set.Ico 0 n, f (t + a) = ∫ t in Set.Ico 0 n, f t := by
  have hres : (volume.restrict (Set.Ico (0 : ℝ) n)) = volume.restrict (Set.Ioc (0 : ℝ) n) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  have h1 : ∫ t in Set.Ico 0 n, f (t + a) = ∫ t in (0 : ℝ)..n, f (t + a) := by
    rw [intervalIntegral.integral_of_le hn.le, hres]
  have h2 : ∫ t in Set.Ico 0 n, f t = ∫ t in (0 : ℝ)..n, f t := by
    rw [intervalIntegral.integral_of_le hn.le, hres]
  rw [h1, h2, intervalIntegral.integral_comp_add_right f a]
  simpa [add_comm] using hper.intervalIntegral_add_eq a 0

/-- **Setting 7.1 (`set:full`) 3D lattice-periodic translation averaging**:
for any `n > 0` and any integrable function `F : (Fin 3 → ℝ) → ℝ` that is periodic of period `n`
in each coordinate, its cube average `n⁻³ ∫_{t ∈ [0, n)³} F(t + a) dt` equals
`n⁻³ ∫_{t ∈ [0, n)³} F(t) dt` for every shift `a : Fin 3 → ℝ`. -/
theorem periodic_cube_translate_integral {F : (Fin 3 → ℝ) → ℝ} {n : ℝ} (hn : 0 < n)
    (hper : ∀ (i : Fin 3) (t : Fin 3 → ℝ), F (Function.update t i (t i + n)) = F t)
    (hInt : ∀ a : Fin 3 → ℝ, IntegrableOn (fun t : Fin 3 → ℝ => F (t + a))
      (Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) n) volume)
    (a : Fin 3 → ℝ) :
    ∫ t in Set.univ.pi (fun _ : Fin 3 => Set.Ico (0 : ℝ) n), F (t + a) =
      ∫ t in Set.univ.pi (fun _ : Fin 3 => Set.Ico (0 : ℝ) n), F t := by
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) n
  let Q' : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) n
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  -- Shift one coordinate at a time using Fubini (`volume_preserving_piFinSuccAbove`)
  have hstep : ∀ (i : Fin 3) (b : Fin 3 → ℝ) (δ : ℝ),
      ∫ t in Q, F (t + Function.update b i (b i + δ)) = ∫ t in Q, F (t + b) := by
    intro i b δ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    have hpre : e ⁻¹' (Set.Ico (0 : ℝ) n ×ˢ Q') = Q := by
      ext t
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e, Q, Q',
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨hi, hrest⟩ j
        by_cases hji : j = i
        · subst hji; exact hi
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          exact hrest k
      · intro ht
        exact ⟨ht i, fun k => ht (i.succAbove k)⟩
    have heq_int : ∀ (c : Fin 3 → ℝ),
        ∫ t in Q, F (t + c) = ∫ y in Q', ∫ s in Set.Ico (0 : ℝ) n, F (e.symm (s, y) + c) := by
      intro c
      have h1 : ∫ t in Q, F (t + c) =
          ∫ p in Set.Ico (0 : ℝ) n ×ˢ Q', F (e.symm p + c) ∂(volume.prod volume) := by
        rw [← hpre]
        have h2 := hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun p => F (e.symm p + c)) (Set.Ico (0 : ℝ) n ×ˢ Q')
        rw [← h2]
        refine setIntegral_congr_fun (hpre.symm ▸ hQ_meas) fun t _ => by simp
      have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e.symm p + c))
          ((volume.restrict (Set.Ico (0 : ℝ) n)).prod (volume.restrict Q')) := by
        rw [Measure.prod_restrict]
        have hcomp : IntegrableOn (fun t : Fin 3 → ℝ => F (e.symm (e t) + c))
            (e ⁻¹' (Set.Ico (0 : ℝ) n ×ˢ Q')) volume := by
          rw [hpre]
          simpa using hInt c
        exact (hmp.integrableOn_comp_preimage e.measurableEmbedding
          (f := fun p => F (e.symm p + c)) (s := Set.Ico (0 : ℝ) n ×ˢ Q')).1 hcomp
      rw [h1, ← Measure.prod_restrict]
      exact integral_prod_symm (fun p => F (e.symm p + c)) hint_prod
    rw [heq_int (Function.update b i (b i + δ)), heq_int b]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun y _ => ?_
    let fy : ℝ → ℝ := fun s => F (e.symm (s, y) + b)
    have hfy_per : Function.Periodic fy n := by
      intro s
      dsimp only [fy]
      have hupd : e.symm (s + n, y) + b =
          Function.update (e.symm (s, y) + b) i ((e.symm (s, y) + b) i + n) := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, Function.update_self, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
          ring
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [Pi.add_apply, hji, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hupd, hper i]
    have hfy_shift : ∀ s : ℝ,
        F (e.symm (s, y) + Function.update b i (b i + δ)) = fy (s + δ) := fun s => by
      dsimp only [fy]
      congr 1
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.add_apply, Function.update_self, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
        ring
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Pi.add_apply, hji, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hfy_shift]
    exact periodic_Ico_translate_integral hn hfy_per δ
  -- Chain the three coordinate shifts `0 → b₁ → b₂ → a`
  let b₁ : Fin 3 → ℝ := Function.update (0 : Fin 3 → ℝ) 0 (0 + a 0)
  let b₂ : Fin 3 → ℝ := Function.update b₁ 1 (b₁ 1 + a 1)
  have hb₃ : Function.update b₂ 2 (b₂ 2 + a 2) = a := by
    ext i
    fin_cases i <;> simp [b₁, b₂]
  calc
    ∫ t in Q, F (t + a)
        = ∫ t in Q, F (t + Function.update b₂ 2 (b₂ 2 + a 2)) := by rw [hb₃]
    _ = ∫ t in Q, F (t + b₂) := hstep 2 b₂ (a 2)
    _ = ∫ t in Q, F (t + b₁) := hstep 1 b₁ (a 1)
    _ = ∫ t in Q, F (t + (0 : Fin 3 → ℝ)) := hstep 0 0 (a 0)
    _ = ∫ t in Q, F t := by simp

/-! ### 4. Lemma 7.8 (`lem:seam`): Completing the Square at the Seam -/

/-- **Paper II, Lemma 7.8 (`lem:seam`), finite-dimensional matrix square-completion identity**:
for symmetric positive definite `Ω₂ = ω_ee²` (`Ω₂ᵀ = Ω₂`), inverse `Ω₂_inv` (`Ω₂ * Ω₂_inv = 1`),
seam coupling matrix `K_ie`, `δ > 0`, inner vector `q_i`, and outer vector `q_e`, setting
`y = δ⁻¹ • (Ω₂_inv *ᵥ (K_ieᵀ *ᵥ q_i))` gives the exact algebraic identity:
`δ * ((1/2) (q_e ⬝ᵥ (Ω₂ *ᵥ q_e))) + (q_i ⬝ᵥ (K_ie *ᵥ q_e)) + δ⁻¹ * ((1/2) ((K_ieᵀ *ᵥ q_i) ⬝ᵥ (Ω₂_inv *ᵥ (K_ieᵀ *ᵥ q_i)))) = (δ / 2) * ((q_e + y) ⬝ᵥ (Ω₂ *ᵥ (q_e + y)))`. -/
theorem seam_complete_square_matrix {m n : ℕ}
    (Ω₂ Ω₂_inv : Matrix (Fin n) (Fin n) ℝ)
    (hΩ_symm : Ω₂ᵀ = Ω₂)
    (hΩ_inv : Ω₂ * Ω₂_inv = 1)
    (K_ie : Matrix (Fin m) (Fin n) ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (q_i : Fin m → ℝ) (q_e : Fin n → ℝ) :
    let v : Fin n → ℝ := K_ieᵀ *ᵥ q_i
    let y : Fin n → ℝ := δ⁻¹ • (Ω₂_inv *ᵥ v)
    δ * ((1 / 2 : ℝ) * dotProduct q_e (Ω₂ *ᵥ q_e)) +
      dotProduct q_i (K_ie *ᵥ q_e) +
      δ⁻¹ * ((1 / 2 : ℝ) * dotProduct v (Ω₂_inv *ᵥ v)) =
    (δ / 2) * dotProduct (q_e + y) (Ω₂ *ᵥ (q_e + y)) := by
  intro v y
  have hΩy : Ω₂ *ᵥ y = δ⁻¹ • v := by
    dsimp only [y]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ_inv, Matrix.one_mulVec]
  have hcross1 : dotProduct q_e (Ω₂ *ᵥ y) = δ⁻¹ * dotProduct q_e v := by
    rw [hΩy, dotProduct_smul, smul_eq_mul]
  have hcross2 : dotProduct y (Ω₂ *ᵥ q_e) = dotProduct q_e (Ω₂ *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ_symm, dotProduct_comm]
  have hqv : dotProduct q_e v = dotProduct q_i (K_ie *ᵥ q_e) := by
    dsimp only [v]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hyΩy : dotProduct y (Ω₂ *ᵥ y) = δ⁻¹ * δ⁻¹ * dotProduct v (Ω₂_inv *ᵥ v) := by
    rw [hΩy]
    dsimp only [y]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
    ring
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hcross2, hcross1, hqv, hyΩy]
  field_simp [hδ.ne']
  ring

/-- **Paper II, Lemma 7.8 (`lem:seam`), abstract operator-form inequality**:
if a shifted harmonic oscillator form satisfies `q_shifted ≥ E_0` and
`δ * q_ee + q_ie + δ⁻¹ * T_seam = δ * q_shifted`, then `q_ie ≥ -δ * (q_ee - E_0) - δ⁻¹ * T_seam`. -/
theorem lemma_seam_form {δ q_ee q_ie E_0 T_seam q_shifted : ℝ}
    (hδ : 0 < δ)
    (hsq : δ * q_ee + q_ie + δ⁻¹ * T_seam = δ * q_shifted)
    (hosc : E_0 ≤ q_shifted) :
    -δ * (q_ee - E_0) - δ⁻¹ * T_seam ≤ q_ie := by
  have h1 : δ * E_0 ≤ δ * q_shifted := mul_le_mul_of_nonneg_left hosc hδ.le
  linarith

end PauliFierzUV.PaperII
