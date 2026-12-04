import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.TorusWeights
import PauliFierzUV.PaperI.AgmonLattice

/-!
# Paper I, Lemma 5.2 (`lem:errorkernel`): Error kernel bounds for periodization

Paper I is arXiv:2610.34122. This file proves Lemma 5.2 (`lem:errorkernel`) (a), (b), and the
vanishing of `ς = r + d_L + d_L² ((1 + ρ₀)² + r⁻¹)` as `L → ∞` (`r = L^(-1/2)`, `d_L = √3 π / L`).

We use the 3-component-sum convention (`∑ i j, ‖∂^γ_x check_f^i_x(k)_j‖²`) matching both parts
(a) and (b) of Theorem 5.1 (`thm:periodization`). The cell-variation estimate avoids matrix
Fréchet calculus by telescoping the four elementary factors `(-ik)^γ`, `e^{-ik·x}`, `(2|k|)^{-1/2}`,
and `P_⊥(k)`, while the 3D singular integrals `∫_{|k|<R} |k|^{-2}` and `∫_{r/2≤|k|<π} |k|^{-4}`
are bounded via dyadic spherical shells and `EuclideanSpace.volume_ball`.
-/

open Finset MeasureTheory Real
open scoped InnerProductSpace

namespace PauliFierzUV.PaperI

/-! ### Part 1: Lattice scale parameters, wavevectors, cells, inner and outer modes -/

/-- Half-diagonal `d_L := √3 π / L` of a frequency cell `B_κ` (Section 5.3). -/
noncomputable def dL (L : ℕ) : ℝ := √3 * π / (L : ℝ)

/-- Infrared threshold `r_L := (√L)⁻¹ = L^(-1/2)` (Section 5.3). -/
noncomputable def rL (L : ℕ) : ℝ := (√(L : ℝ))⁻¹

/-- Error scale `ς(L, ρ₀) := r_L + d_L + d_L² ((1 + ρ₀)² + r_L⁻¹)` (Lemma `lem:errorkernel`). -/
noncomputable def errVarsigma (L : ℕ) (ρ0 : ℝ) : ℝ :=
  rL L + dL L + dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹)

lemma dL_pos {L : ℕ} (hL : 1 ≤ L) : 0 < dL L := by
  unfold dL; have := pi_pos; positivity

lemma rL_pos {L : ℕ} (hL : 1 ≤ L) : 0 < rL L := by
  unfold rL; positivity

/-- For `L ≥ 119`, `r_L ≥ 2 d_L` (Section 5.3: `12 π² ≈ 118.435 < 119`). -/
theorem two_mul_dL_le_rL {L : ℕ} (hL : 119 ≤ L) : 2 * dL L ≤ rL L := by
  unfold dL rL
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL119 : (119 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpi : π < 3.1416 := pi_lt_d4
  have hpi_pos := pi_pos
  have hsq : (2 * √3 * π) ^ 2 ≤ (L : ℝ) := by
    have h1 : (2 * √3 * π) ^ 2 = 12 * π ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h1]
    have h2 : π ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ hpi hpi_pos.le (by norm_num)
    linarith [show 12 * (3.1416 : ℝ) ^ 2 < 119 by norm_num]
  have hrt : 2 * √3 * π ≤ √(L : ℝ) := Real.le_sqrt_of_sq_le hsq
  have hsqrt_pos : 0 < √(L : ℝ) := Real.sqrt_pos.2 hLpos
  rw [← one_div, show 2 * (√3 * π / (L : ℝ)) = 2 * √3 * π / (L : ℝ) by ring,
    div_le_div_iff₀ hLpos hsqrt_pos, one_mul]
  have hLsq : √(L : ℝ) * √(L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
  nlinarith

lemma dL_lt_pi_div_four {L : ℕ} (hL : 119 ≤ L) : dL L < π / 4 := by
  unfold dL
  have hL119 : (119 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpi := pi_pos
  have hsqrt3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

lemma rL_lt_pi_div_four {L : ℕ} (hL : 119 ≤ L) : rL L < π / 4 := by
  unfold rL
  have hL119 : (119 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpi : 3 < π := pi_gt_three
  have hrt : (10 : ℝ) ≤ √(L : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  rw [← one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Torus wavevector `κ(m) = (2π / L) m ∈ ℝ³`. -/
noncomputable def torusWavevec (L : ℕ) (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (2 * π / (L : ℝ)) * (m i : ℝ)

lemma norm_torusWavevec_sq (L : ℕ) (m : Fin 3 → ℤ) :
    ‖torusWavevec L m‖ ^ 2 = (2 * π / (L : ℝ)) ^ 2 * intSqNorm3 m := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [torusWavevec, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Finset.mul_sum, Fin.sum_univ_three, intSqNorm3]

lemma norm_torusWavevec {L : ℕ} (hL : 1 ≤ L) (m : Fin 3 → ℤ) :
    ‖torusWavevec L m‖ = (2 * π / (L : ℝ)) * √(intSqNorm3 m) := by
  have hpi := pi_pos
  have hsq : ((2 * π / (L : ℝ)) * √(intSqNorm3 m)) ^ 2 = ‖torusWavevec L m‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by unfold intSqNorm3; positivity), norm_torusWavevec_sq]
  have hnn : 0 ≤ (2 * π / (L : ℝ)) * √(intSqNorm3 m) := by positivity
  nlinarith [norm_nonneg (torusWavevec L m)]

lemma mem_ballLatticeAll_iff_norm_lt_pi {L : ℕ} (hL : 1 ≤ L) (m : Fin 3 → ℤ) :
    m ∈ ballLatticeAll L ↔ ‖torusWavevec L m‖ < π := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hpi := pi_pos
  have hiff : m ∈ ballLatticeAll L ↔ intSqNorm3 m < ((L : ℝ) / 2) ^ 2 := by
    simp only [ballLatticeAll, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Fin.sum_univ_three, intSqNorm3, and_iff_right_iff_imp]
    intro hlt i
    have hcoord : (m i : ℝ) ^ 2 < ((L : ℝ) / 2) ^ 2 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        rcases i with ⟨_ | _ | _ | _, h⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
      rcases hi with rfl | rfl | rfl <;>
        nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ), sq_nonneg (m 2 : ℝ)]
    have habs : |(m i : ℝ)| ≤ (L : ℝ) := by
      have h1 : |(m i : ℝ)| < (L : ℝ) / 2 := by
        rw [← sq_abs] at hcoord; nlinarith [abs_nonneg (m i : ℝ)]
      linarith
    have ⟨h1, h2⟩ := abs_le.1 habs
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hiff]
  constructor
  · intro hlt
    have hsq : ‖torusWavevec L m‖ ^ 2 < π ^ 2 := by
      rw [norm_torusWavevec_sq]
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2 * π / (L : ℝ)) ^ 2)
      have hEq : (2 * π / (L : ℝ)) ^ 2 * ((L : ℝ) / 2) ^ 2 = π ^ 2 := by field_simp
      rwa [hEq] at hmul
    nlinarith [norm_nonneg (torusWavevec L m)]
  · intro hlt
    have hsq : ‖torusWavevec L m‖ ^ 2 < π ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    rw [norm_torusWavevec_sq] at hsq
    have hEq : (2 * π / (L : ℝ)) ^ 2 * ((L : ℝ) / 2) ^ 2 = π ^ 2 := by field_simp
    rw [← hEq] at hsq
    exact lt_of_mul_lt_mul_left hsq (by positivity)

/-- Frequency cell `B_κ = κ + [-π/L, π/L)³` around `κ = torusWavevec L m`. -/
noncomputable def freqCell (L : ℕ) (m : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹'
    Set.univ.pi (fun i => Set.Ico (torusWavevec L m i - π / (L : ℝ))
      (torusWavevec L m i + π / (L : ℝ)))

lemma measurableSet_freqCell (L : ℕ) (m : Fin 3 → ℤ) : MeasurableSet (freqCell L m) := by
  unfold freqCell
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable

lemma pairwiseDisjoint_freqCell {L : ℕ} (hL : 1 ≤ L) :
    Pairwise fun m1 m2 : Fin 3 → ℤ => Disjoint (freqCell L m1) (freqCell L m2) := by
  intro m1 m2 hne
  rw [Set.disjoint_left]
  intro k hk1 hk2
  apply hne
  funext i
  have h1 := hk1 i (Set.mem_univ i)
  have h2 := hk2 i (Set.mem_univ i)
  simp only [Set.mem_Ico, torusWavevec, WithLp.equiv_symm_apply] at h1 h2
  have hpiL : 0 < π / (L : ℝ) := by have := pi_pos; positivity
  have hlt1 : (2 * π / (L : ℝ)) * (m1 i : ℝ) < (2 * π / (L : ℝ)) * ((m2 i : ℝ) + 1) := by
    have : (2 * π / (L : ℝ)) * ((m2 i : ℝ) + 1) = (2 * π / (L : ℝ)) * (m2 i : ℝ) + 2 * (π / (L : ℝ)) := by ring
    linarith
  have hlt2 : (2 * π / (L : ℝ)) * (m2 i : ℝ) < (2 * π / (L : ℝ)) * ((m1 i : ℝ) + 1) := by
    have : (2 * π / (L : ℝ)) * ((m1 i : ℝ) + 1) = (2 * π / (L : ℝ)) * (m1 i : ℝ) + 2 * (π / (L : ℝ)) := by ring
    linarith
  have hm1 : (m1 i : ℝ) < (m2 i : ℝ) + 1 := lt_of_mul_lt_mul_left hlt1 (by positivity)
  have hm2 : (m2 i : ℝ) < (m1 i : ℝ) + 1 := lt_of_mul_lt_mul_left hlt2 (by positivity)
  have hm1' : m1 i < m2 i + 1 := by exact_mod_cast hm1
  have hm2' : m2 i < m1 i + 1 := by exact_mod_cast hm2
  omega

lemma norm_sub_le_dL_of_mem_freqCell {L : ℕ} (hL : 1 ≤ L) {m : Fin 3 → ℤ}
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ∈ freqCell L m) :
    ‖k - torusWavevec L m‖ ≤ dL L := by
  have hpi := pi_pos
  have hsq : ‖k - torusWavevec L m‖ ^ 2 ≤ dL L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin 3, ‖(k - torusWavevec L m) i‖ ^ 2 ≤ (π / (L : ℝ)) ^ 2 := by
      intro i
      have hi := hk i (Set.mem_univ i)
      simp only [Set.mem_Ico] at hi
      change torusWavevec L m i - π / (L : ℝ) ≤ k i ∧ k i < torusWavevec L m i + π / (L : ℝ) at hi
      have hsub : (k - torusWavevec L m) i = k i - torusWavevec L m i := rfl
      rw [hsub, Real.norm_eq_abs, sq_abs]
      have habs : |k i - torusWavevec L m i| ≤ π / (L : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc (k i - torusWavevec L m i) ^ 2 = |k i - torusWavevec L m i| ^ 2 := (sq_abs _).symm
        _ ≤ (π / (L : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin 3, ‖(k - torusWavevec L m) i‖ ^ 2
        ≤ ∑ _i : Fin 3, (π / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * (π / (L : ℝ)) ^ 2 := by simp
      _ = dL L ^ 2 := by
          unfold dL
          rw [div_pow (√3 * π), mul_pow, Real.sq_sqrt (by norm_num), div_pow]
          ring
  nlinarith [norm_nonneg (k - torusWavevec L m), dL_pos hL]

/-- Inner modes `ℳ = {m ∈ ℤ³ \ {0} : r_L ≤ |κ(m)| ∧ |κ(m)| + d_L < π}` (Section 5.3). -/
noncomputable def innerModes (L : ℕ) : Finset (Fin 3 → ℤ) :=
  ((ballLatticeAll L).erase 0).filter
    (fun m => rL L ≤ ‖torusWavevec L m‖ ∧ ‖torusWavevec L m‖ + dL L < π)

/-- Outer modes `𝒪 = {m ∈ ℤ³ \ {0} : |κ(m)| < π} \ ℳ` (Section 5.3). -/
noncomputable def outerModes (L : ℕ) : Finset (Fin 3 → ℤ) :=
  ((ballLatticeAll L).erase 0).filter
    (fun m => ¬ (rL L ≤ ‖torusWavevec L m‖ ∧ ‖torusWavevec L m‖ + dL L < π))

/-- Union of all inner cells `⋃_{m ∈ ℳ} B_{κ(m)}`. -/
def innerRegion (L : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ m ∈ innerModes L, freqCell L m

lemma measurableSet_innerRegion (L : ℕ) : MeasurableSet (innerRegion L) :=
  Finset.measurableSet_biUnion _ fun m _ => measurableSet_freqCell L m

/-- Every inner cell lies inside `{r_L / 2 ≤ |k| < π}` for `L ≥ 119`. -/
lemma innerCell_norm_bounds {L : ℕ} (hL : 119 ≤ L) {m : Fin 3 → ℤ} (hm : m ∈ innerModes L)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ∈ freqCell L m) :
    rL L / 2 ≤ ‖k‖ ∧ ‖k‖ < π ∧ (2 / 3 : ℝ) * ‖k‖ ≤ ‖torusWavevec L m‖ ∧
    ‖torusWavevec L m‖ ≤ 2 * ‖k‖ := by
  have hm' := (Finset.mem_filter.1 hm).2
  have hdiff := norm_sub_le_dL_of_mem_freqCell (by omega) hk
  have h2d := two_mul_dL_le_rL hL
  have htri1 : ‖torusWavevec L m‖ - ‖k - torusWavevec L m‖ ≤ ‖k‖ := by
    have := norm_add_le k (torusWavevec L m - k)
    rw [add_sub_cancel, norm_sub_rev] at this
    linarith
  have htri2 : ‖k‖ ≤ ‖torusWavevec L m‖ + ‖k - torusWavevec L m‖ := by
    have := norm_add_le (k - torusWavevec L m) (torusWavevec L m)
    rw [sub_add_cancel] at this
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Non-inner region inside `B(0, π)` is contained in `{|k| < r_L + d_L} ∪ {π - 2 d_L ≤ |k| < π}`
(Lemma `lem:errorkernel`, proof step (1)). -/
lemma nonInner_subset {L : ℕ} (hL : 119 ≤ L) {k : EuclideanSpace ℝ (Fin 3)}
    (_hk : k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π) (hnot : k ∉ innerRegion L) :
    ‖k‖ < rL L + dL L ∨ π - 2 * dL L ≤ ‖k‖ := by
  by_contra h
  push Not at h
  have hpi := pi_pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  -- Find the unique lattice point `m` whose cell contains `k`.
  let m : Fin 3 → ℤ := fun i => ⌊k i / (2 * π / (L : ℝ)) + 1 / 2⌋
  have hcell : k ∈ freqCell L m := by
    intro i _
    simp only [Set.mem_Ico, torusWavevec, WithLp.equiv_symm_apply]
    change (2 * π / (L : ℝ)) * (m i : ℝ) - π / (L : ℝ) ≤ k i ∧
      k i < (2 * π / (L : ℝ)) * (m i : ℝ) + π / (L : ℝ)
    have hfl1 : (m i : ℝ) ≤ k i / (2 * π / (L : ℝ)) + 1 / 2 := Int.floor_le _
    have hfl2 : k i / (2 * π / (L : ℝ)) + 1 / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
    have hpos : 0 < 2 * π / (L : ℝ) := by positivity
    have hmul1 := mul_le_mul_of_nonneg_left hfl1 hpos.le
    have hmul2 := mul_lt_mul_of_pos_left hfl2 hpos
    have hEq : (2 * π / (L : ℝ)) * (k i / (2 * π / (L : ℝ)) + 1 / 2) = k i + π / (L : ℝ) := by
      field_simp
    have hEq2 : (2 * π / (L : ℝ)) * ((m i : ℝ) + 1)
        = (2 * π / (L : ℝ)) * (m i : ℝ) + 2 * (π / (L : ℝ)) := by ring
    rw [hEq] at hmul1 hmul2
    rw [hEq2] at hmul2
    constructor <;> linarith
  have hdiff := norm_sub_le_dL_of_mem_freqCell (by omega) hcell
  have hκ_ge : rL L ≤ ‖torusWavevec L m‖ := by
    have := norm_add_le (k - torusWavevec L m) (torusWavevec L m)
    rw [sub_add_cancel] at this
    linarith [h.1]
  have hκ_hi : ‖torusWavevec L m‖ + dL L < π := by
    have := norm_add_le (torusWavevec L m - k) k
    rw [sub_add_cancel, norm_sub_rev] at this
    linarith [h.2]
  have hm_ne : m ≠ 0 := by
    intro h0
    have hnorm0 : ‖torusWavevec L m‖ = 0 := by
      rw [h0, norm_torusWavevec (by omega)]; simp [intSqNorm3]
    linarith [rL_pos (by omega : 1 ≤ L)]
  have hm_ball : m ∈ ballLatticeAll L :=
    (mem_ballLatticeAll_iff_norm_lt_pi (by omega) m).2 (by linarith [dL_pos (by omega : 1 ≤ L)])
  have hm_in : m ∈ innerModes L :=
    Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hm_ne, hm_ball⟩, hκ_ge, hκ_hi⟩
  apply hnot
  exact Set.mem_iUnion₂.2 ⟨m, hm_in, hcell⟩

/-! ### Part 2: Form-factor derivative and algebraic 4-factor cell-variation bound -/

/-- Transverse projection matrix `P_⊥(k)_{j,i} = δ_{j,i} - k_j k_i / |k|²` (0 at `k = 0`). -/
noncomputable def Pperp (k : EuclideanSpace ℝ (Fin 3)) (j i : Fin 3) : ℝ :=
  if k = 0 then 0 else (if j = i then 1 else 0) - k j * k i / ‖k‖ ^ 2

lemma abs_Pperp_le_one (k : EuclideanSpace ℝ (Fin 3)) (j i : Fin 3) :
    |Pperp k j i| ≤ 1 := by
  unfold Pperp
  split_ifs with hk hji
  · norm_num
  · subst hji
    have hnorm_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
    have hle : k j ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have := Finset.single_le_sum (f := fun r : Fin 3 => ‖k r‖ ^ 2)
        (fun r _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hdiv_nn : 0 ≤ k j * k j / ‖k‖ ^ 2 := by rw [← sq]; positivity
    have hdiv_le : k j * k j / ‖k‖ ^ 2 ≤ 1 := by
      rw [← sq, div_le_one hnorm_pos]; exact hle
    rw [abs_le]; constructor <;> linarith
  · rw [zero_sub, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖k‖)]
    have hnorm_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
    have h1 : |k j| ≤ ‖k‖ := by
      have := PiLp.norm_apply_le k j; simpa [Real.norm_eq_abs] using this
    have h2 : |k i| ≤ ‖k‖ := by
      have := PiLp.norm_apply_le k i; simpa [Real.norm_eq_abs] using this
    rw [div_le_one hnorm_pos]
    nlinarith [abs_nonneg (k j), abs_nonneg (k i)]

/-- Algebraic Lipschitz bound on `P_⊥(k) - P_⊥(κ)` when `‖κ‖ ≤ 2 ‖k‖`. -/
lemma abs_Pperp_sub_le {k κ : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) (hκ : κ ≠ 0)
    (hκ_le : ‖κ‖ ≤ 2 * ‖k‖) (j i : Fin 3) :
    |Pperp k j i - Pperp κ j i| ≤ 6 * ‖k - κ‖ / ‖k‖ := by
  unfold Pperp
  simp only [hk, hκ, ↓reduceIte]
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hκn : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have hEq : ((if j = i then (1 : ℝ) else 0) - k j * k i / ‖k‖ ^ 2)
        - ((if j = i then 1 else 0) - κ j * κ i / ‖κ‖ ^ 2)
      = -((k j - κ j) * k i / ‖k‖ ^ 2) - (κ j * (k i - κ i) / ‖k‖ ^ 2)
        + κ j * κ i * (‖k‖ - ‖κ‖) * (‖k‖ + ‖κ‖) / (‖k‖ ^ 2 * ‖κ‖ ^ 2) := by
    field_simp; ring
  rw [hEq]
  have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
  have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
  have hκj : |κ j| ≤ ‖κ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le κ j
  have hκi : |κ i| ≤ ‖κ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le κ i
  have hdj : |k j - κ j| ≤ ‖k - κ‖ := by
    have := PiLp.norm_apply_le (k - κ) j
    simpa [Real.norm_eq_abs] using this
  have hdi : |k i - κ i| ≤ ‖k - κ‖ := by
    have := PiLp.norm_apply_le (k - κ) i
    simpa [Real.norm_eq_abs] using this
  have hdn : |‖k‖ - ‖κ‖| ≤ ‖k - κ‖ := abs_norm_sub_norm_le k κ
  have ht1 : |(k j - κ j) * k i / ‖k‖ ^ 2| ≤ ‖k - κ‖ / ‖k‖ := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖k‖), div_le_div_iff₀ (by positivity) hkn]
    have hmul := mul_le_mul hdj hki (abs_nonneg _) (norm_nonneg _)
    nlinarith
  have ht2 : |κ j * (k i - κ i) / ‖k‖ ^ 2| ≤ 2 * ‖k - κ‖ / ‖k‖ := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖k‖), div_le_div_iff₀ (by positivity) hkn]
    have hmul := mul_le_mul (le_trans hκj hκ_le) hdi (abs_nonneg _) (by positivity)
    nlinarith
  have ht3 : |κ j * κ i * (‖k‖ - ‖κ‖) * (‖k‖ + ‖κ‖) / (‖k‖ ^ 2 * ‖κ‖ ^ 2)| ≤ 3 * ‖k - κ‖ / ‖k‖ := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖k‖ + ‖κ‖),
      abs_of_nonneg (by positivity : 0 ≤ ‖k‖ ^ 2 * ‖κ‖ ^ 2),
      div_le_div_iff₀ (by positivity) hkn]
    have hκ2 : |κ j| * |κ i| ≤ ‖κ‖ ^ 2 := by nlinarith [abs_nonneg (κ j), abs_nonneg (κ i)]
    have hsum : ‖k‖ + ‖κ‖ ≤ 3 * ‖k‖ := by linarith
    have hprod1 : |κ j| * |κ i| * |‖k‖ - ‖κ‖| ≤ ‖κ‖ ^ 2 * ‖k - κ‖ :=
      mul_le_mul hκ2 hdn (abs_nonneg _) (sq_nonneg _)
    have hprod2 : |κ j| * |κ i| * |‖k‖ - ‖κ‖| * (‖k‖ + ‖κ‖)
        ≤ (‖κ‖ ^ 2 * ‖k - κ‖) * (3 * ‖k‖) :=
      mul_le_mul hprod1 hsum (by positivity) (by positivity)
    nlinarith
  calc |-((k j - κ j) * k i / ‖k‖ ^ 2) - κ j * (k i - κ i) / ‖k‖ ^ 2
        + κ j * κ i * (‖k‖ - ‖κ‖) * (‖k‖ + ‖κ‖) / (‖k‖ ^ 2 * ‖κ‖ ^ 2)|
      ≤ |-((k j - κ j) * k i / ‖k‖ ^ 2) - κ j * (k i - κ i) / ‖k‖ ^ 2|
        + |κ j * κ i * (‖k‖ - ‖κ‖) * (‖k‖ + ‖κ‖) / (‖k‖ ^ 2 * ‖κ‖ ^ 2)| := abs_add_le _ _
    _ ≤ |-((k j - κ j) * k i / ‖k‖ ^ 2)| + |κ j * (k i - κ i) / ‖k‖ ^ 2|
        + |κ j * κ i * (‖k‖ - ‖κ‖) * (‖k‖ + ‖κ‖) / (‖k‖ ^ 2 * ‖κ‖ ^ 2)| := by
          linarith [abs_sub (-((k j - κ j) * k i / ‖k‖ ^ 2)) (κ j * (k i - κ i) / ‖k‖ ^ 2)]
    _ = |(k j - κ j) * k i / ‖k‖ ^ 2| + |κ j * (k i - κ i) / ‖k‖ ^ 2|
        + |κ j * κ i * (‖k‖ - ‖κ‖) * (‖k‖ + ‖κ‖) / (‖k‖ ^ 2 * ‖κ‖ ^ 2)| := by rw [abs_neg]
    _ ≤ ‖k - κ‖ / ‖k‖ + 2 * ‖k - κ‖ / ‖k‖ + 3 * ‖k - κ‖ / ‖k‖ := by linarith
    _ = 6 * ‖k - κ‖ / ‖k‖ := by ring

/-- Multi-index degree `|γ| = γ₀ + γ₁ + γ₂`. -/
def multiDeg (γ : Fin 3 → ℕ) : ℕ := γ 0 + γ 1 + γ 2

/-- Monomial `(-i k)^γ = ∏_r (-i k_r)^(γ_r)`. -/
noncomputable def kPow (γ : Fin 3 → ℕ) (k : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∏ r : Fin 3, (-Complex.I * (k r : ℂ)) ^ (γ r)

lemma norm_kPow_le {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ ≤ π) :
    ‖kPow γ k‖ ≤ π ^ 2 := by
  unfold kPow
  rw [norm_prod]
  have hpi1 : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
  have hcoord : ∀ r : Fin 3, ‖(-Complex.I * (k r : ℂ)) ^ (γ r)‖ ≤ π ^ (γ r) := by
    intro r
    rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    have hkr : ‖k r‖ ≤ π := le_trans (PiLp.norm_apply_le k r) hk
    exact pow_le_pow_left₀ (norm_nonneg _) hkr (γ r)
  calc ∏ r : Fin 3, ‖(-Complex.I * (k r : ℂ)) ^ (γ r)‖
      ≤ ∏ r : Fin 3, π ^ (γ r) := by
        simp only [Fin.prod_univ_three]
        exact mul_le_mul (mul_le_mul (hcoord 0) (hcoord 1) (norm_nonneg _) (by positivity))
          (hcoord 2) (norm_nonneg _) (by positivity)
    _ = π ^ (multiDeg γ) := by
        simp only [Fin.prod_univ_three, multiDeg, ← pow_add, add_assoc]
    _ ≤ π ^ 2 := pow_le_pow_right₀ hpi1 hγ

lemma norm_kPow_sub_le {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    {k κ : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ ≤ π) (hκ : ‖κ‖ ≤ π) :
    ‖kPow γ k - kPow γ κ‖ ≤ 2 * π * ‖k - κ‖ := by
  -- Expand 3-factor product telescoping: `a0 a1 a2 - b0 b1 b2`
  let a : Fin 3 → ℂ := fun r => (-Complex.I * (k r : ℂ)) ^ (γ r)
  let b : Fin 3 → ℂ := fun r => (-Complex.I * (κ r : ℂ)) ^ (γ r)
  have hpi1 : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
  have hpow_bound : ∀ (n : ℕ) (r : Fin 3), n ≤ 2 →
      ‖(-Complex.I * (k r : ℂ)) ^ n - (-Complex.I * (κ r : ℂ)) ^ n‖
        ≤ (n : ℝ) * π ^ (n - 1) * ‖k - κ‖ := by
    intro n r hn
    have hd : ‖-Complex.I * (k r : ℂ) - (-Complex.I * (κ r : ℂ))‖ ≤ ‖k - κ‖ := by
      have h1 : -Complex.I * (k r : ℂ) - (-Complex.I * (κ r : ℂ))
          = -Complex.I * (((k - κ) r : ℝ) : ℂ) := by
        have : ((k - κ) r : ℝ) = k r - κ r := rfl
        rw [this]; push_cast; ring
      rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
      exact PiLp.norm_apply_le (k - κ) r
    have hak : ‖-Complex.I * (k r : ℂ)‖ ≤ π := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
      exact le_trans (PiLp.norm_apply_le k r) hk
    have haκ : ‖-Complex.I * (κ r : ℂ)‖ ≤ π := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
      exact le_trans (PiLp.norm_apply_le κ r) hκ
    match n with
    | 0 => simp
    | 1 => simpa using hd
    | 2 =>
      have hfac : (-Complex.I * (k r : ℂ)) ^ 2 - (-Complex.I * (κ r : ℂ)) ^ 2
          = (-Complex.I * (k r : ℂ) - (-Complex.I * (κ r : ℂ)))
            * (-Complex.I * (k r : ℂ) + (-Complex.I * (κ r : ℂ))) := by ring
      rw [hfac, norm_mul]
      have hsum : ‖-Complex.I * (k r : ℂ) + (-Complex.I * (κ r : ℂ))‖ ≤ 2 * π :=
        le_trans (norm_add_le _ _) (by linarith)
      have hmul := mul_le_mul hd hsum (norm_nonneg _) (norm_nonneg _)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have ha_le : ∀ r : Fin 3, ‖a r‖ ≤ π ^ (γ r) := fun r => by
    simp only [a, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (PiLp.norm_apply_le k r) hk) (γ r)
  have hb_le : ∀ r : Fin 3, ‖b r‖ ≤ π ^ (γ r) := fun r => by
    simp only [b, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (PiLp.norm_apply_le κ r) hκ) (γ r)
  have hd_le : ∀ r : Fin 3, ‖a r - b r‖ ≤ (γ r : ℝ) * π ^ (γ r - 1) * ‖k - κ‖ := fun r => by
    have hr : γ r ≤ 2 := by
      unfold multiDeg at hγ
      have hi : r = 0 ∨ r = 1 ∨ r = 2 := by
        rcases r with ⟨_ | _ | _ | _, h⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
      rcases hi with rfl | rfl | rfl <;> omega
    exact hpow_bound (γ r) r hr
  have htel : kPow γ k - kPow γ κ
      = (a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2) := by
    simp only [kPow, Fin.prod_univ_three, a, b]; ring
  rw [htel]
  have hterm0 : ‖(a 0 - b 0) * a 1 * a 2‖ ≤ (γ 0 : ℝ) * π * ‖k - κ‖ := by
    rw [norm_mul, norm_mul]
    have hprod : ‖a 0 - b 0‖ * ‖a 1‖ * ‖a 2‖
        ≤ ((γ 0 : ℝ) * π ^ (γ 0 - 1) * ‖k - κ‖) * π ^ (γ 1) * π ^ (γ 2) :=
      mul_le_mul (mul_le_mul (hd_le 0) (ha_le 1) (norm_nonneg _) (by positivity))
        (ha_le 2) (norm_nonneg _) (by positivity)
    have hpow_le : (γ 0 : ℝ) * π ^ (γ 0 - 1) * π ^ (γ 1) * π ^ (γ 2) ≤ (γ 0 : ℝ) * π := by
      by_cases h0 : γ 0 = 0
      · simp [h0]
      · have hexp : γ 0 - 1 + γ 1 + γ 2 ≤ 1 := by unfold multiDeg at hγ; omega
        have h1 : π ^ (γ 0 - 1) * π ^ (γ 1) * π ^ (γ 2) = π ^ (γ 0 - 1 + γ 1 + γ 2) := by
          rw [← pow_add, ← pow_add]
        have h2 : π ^ (γ 0 - 1 + γ 1 + γ 2) ≤ π ^ 1 := pow_le_pow_right₀ hpi1 hexp
        have h3 : (γ 0 : ℝ) * (π ^ (γ 0 - 1) * π ^ (γ 1) * π ^ (γ 2)) ≤ (γ 0 : ℝ) * π := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (by simpa using h2) (Nat.cast_nonneg _)
        linarith
    have hmul := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (k - κ))
    linarith [hprod, hmul]
  have hterm1 : ‖b 0 * (a 1 - b 1) * a 2‖ ≤ (γ 1 : ℝ) * π * ‖k - κ‖ := by
    rw [norm_mul, norm_mul]
    have hprod : ‖b 0‖ * ‖a 1 - b 1‖ * ‖a 2‖
        ≤ π ^ (γ 0) * ((γ 1 : ℝ) * π ^ (γ 1 - 1) * ‖k - κ‖) * π ^ (γ 2) :=
      mul_le_mul (mul_le_mul (hb_le 0) (hd_le 1) (norm_nonneg _) (by positivity))
        (ha_le 2) (norm_nonneg _) (by positivity)
    have hpow_le : (γ 1 : ℝ) * π ^ (γ 0) * π ^ (γ 1 - 1) * π ^ (γ 2) ≤ (γ 1 : ℝ) * π := by
      by_cases h1' : γ 1 = 0
      · simp [h1']
      · have hexp : γ 0 + (γ 1 - 1) + γ 2 ≤ 1 := by unfold multiDeg at hγ; omega
        have h1 : π ^ (γ 0) * π ^ (γ 1 - 1) * π ^ (γ 2) = π ^ (γ 0 + (γ 1 - 1) + γ 2) := by
          rw [← pow_add, ← pow_add]
        have h2 : π ^ (γ 0 + (γ 1 - 1) + γ 2) ≤ π ^ 1 := pow_le_pow_right₀ hpi1 hexp
        have h3 : (γ 1 : ℝ) * (π ^ (γ 0) * π ^ (γ 1 - 1) * π ^ (γ 2)) ≤ (γ 1 : ℝ) * π := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (by simpa using h2) (Nat.cast_nonneg _)
        linarith
    have hmul := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (k - κ))
    linarith [hprod, hmul]
  have hterm2 : ‖b 0 * b 1 * (a 2 - b 2)‖ ≤ (γ 2 : ℝ) * π * ‖k - κ‖ := by
    rw [norm_mul, norm_mul]
    have hprod : ‖b 0‖ * ‖b 1‖ * ‖a 2 - b 2‖
        ≤ π ^ (γ 0) * π ^ (γ 1) * ((γ 2 : ℝ) * π ^ (γ 2 - 1) * ‖k - κ‖) :=
      mul_le_mul (mul_le_mul (hb_le 0) (hb_le 1) (norm_nonneg _) (by positivity))
        (hd_le 2) (norm_nonneg _) (by positivity)
    have hpow_le : (γ 2 : ℝ) * π ^ (γ 0) * π ^ (γ 1) * π ^ (γ 2 - 1) ≤ (γ 2 : ℝ) * π := by
      by_cases h2' : γ 2 = 0
      · simp [h2']
      · have hexp : γ 0 + γ 1 + (γ 2 - 1) ≤ 1 := by unfold multiDeg at hγ; omega
        have h1 : π ^ (γ 0) * π ^ (γ 1) * π ^ (γ 2 - 1) = π ^ (γ 0 + γ 1 + (γ 2 - 1)) := by
          rw [← pow_add, ← pow_add]
        have h2 : π ^ (γ 0 + γ 1 + (γ 2 - 1)) ≤ π ^ 1 := pow_le_pow_right₀ hpi1 hexp
        have h3 : (γ 2 : ℝ) * (π ^ (γ 0) * π ^ (γ 1) * π ^ (γ 2 - 1)) ≤ (γ 2 : ℝ) * π := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (by simpa using h2) (Nat.cast_nonneg _)
        linarith
    have hmul := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (k - κ))
    linarith [hprod, hmul]
  have hdeg : (γ 0 : ℝ) + (γ 1 : ℝ) + (γ 2 : ℝ) ≤ 2 := by
    have : γ 0 + γ 1 + γ 2 ≤ 2 := hγ
    exact_mod_cast this
  have htri : ‖(a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2)‖
      ≤ ‖(a 0 - b 0) * a 1 * a 2‖ + ‖b 0 * (a 1 - b 1) * a 2‖ + ‖b 0 * b 1 * (a 2 - b 2)‖ :=
    le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  have hsum_le : ((γ 0 : ℝ) + (γ 1 : ℝ) + (γ 2 : ℝ)) * (π * ‖k - κ‖) ≤ 2 * (π * ‖k - κ‖) :=
    mul_le_mul_of_nonneg_right hdeg (by positivity)
  linarith

/-- Elementary chord bound `‖exp(t I) - 1‖ ≤ |t|` for real `t`. -/
private lemma norm_exp_ofReal_mul_I_sub_one_le' (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos t + Complex.sin t * Complex.I - 1).re = Real.cos t - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos t + Complex.sin t * Complex.I - 1).im = Real.sin t := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t
        = 4 * Real.sin (t / 2) ^ 2 := by
      have h1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        linarith
      have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2)
        have h3 : 2 * (t / 2) = t := by ring
        rwa [h3] at this
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [h1, h2]
      calc (1 - 2 * Real.sin (t / 2) ^ 2 - 1) * (1 - 2 * Real.sin (t / 2) ^ 2 - 1)
            + 2 * Real.sin (t / 2) * Real.cos (t / 2) * (2 * Real.sin (t / 2) * Real.cos (t / 2))
          = 4 * Real.sin (t / 2) ^ 2 * (Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2) := by ring
        _ = 4 * Real.sin (t / 2) ^ 2 := by rw [hsc, mul_one]
    rw [htrig, sq_abs]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

/-- Phase Lipschitz bound `‖exp(-i ⟪k, x⟫) - exp(-i ⟪κ, x⟫)‖ ≤ ‖k - κ‖ * ‖x‖`. -/
lemma norm_exp_neg_I_inner_sub_le (k κ x : EuclideanSpace ℝ (Fin 3)) :
    ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ))‖
      ≤ ‖k - κ‖ * ‖x‖ := by
  have hfac : Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ))
      = Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ))
        * (Complex.exp ((-(⟪k - κ, x⟫_ℝ) : ℝ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast; ring
  rw [hfac, norm_mul]
  have hunit : ‖Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (⟪κ, x⟫_ℝ : ℂ) = (-(⟪κ, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hunit, one_mul]
  have hsin : ‖Complex.exp ((-(⟪k - κ, x⟫_ℝ) : ℝ) * Complex.I) - 1‖ ≤ |-(⟪k - κ, x⟫_ℝ)| :=
    norm_exp_ofReal_mul_I_sub_one_le' _
  rw [abs_neg] at hsin
  exact le_trans hsin (abs_real_inner_le_norm (k - κ) x)

/-- Square-root inverse Lipschitz bound: for `0 < a, b` with `(2/3) a ≤ b`,
`|1/√(2 a) - 1/√(2 b)| ≤ |a - b| / (a * √a)`. -/
lemma abs_inv_sqrt_two_sub_le {a b : ℝ} (ha : 0 < a) (hb : (2 / 3 : ℝ) * a ≤ b) :
    |(√(2 * a))⁻¹ - (√(2 * b))⁻¹| ≤ |a - b| / (a * √a) := by
  have hb_pos : 0 < b := by linarith
  have h1 : (√(2 * a))⁻¹ - (√(2 * b))⁻¹
      = (2 * (b - a)) / (√(2 * a) * √(2 * b) * (√(2 * a) + √(2 * b))) := by
    have hsa : √(2 * a) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsb : √(2 * b) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsum : √(2 * a) + √(2 * b) ≠ 0 := by positivity
    have hsqa : √(2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
    have hsqb : √(2 * b) ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [hsqa, hsqb]
  rw [h1, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm,
    abs_of_pos (by positivity : 0 < √(2 * a) * √(2 * b) * (√(2 * a) + √(2 * b)))]
  have hden : 2 * (a * √a) ≤ √(2 * a) * √(2 * b) * (√(2 * a) + √(2 * b)) := by
    have hba : √(2 * ((2 / 3 : ℝ) * a)) ≤ √(2 * b) := Real.sqrt_le_sqrt (by linarith)
    have hprod : √(2 * a) * √(2 * b) ≥ √(2 * a) * √(2 * ((2 / 3 : ℝ) * a)) :=
      mul_le_mul_of_nonneg_left hba (Real.sqrt_nonneg _)
    have hsum : √(2 * a) + √(2 * b) ≥ √(2 * a) := by linarith [Real.sqrt_nonneg (2 * b)]
    have hlower : √(2 * a) * √(2 * ((2 / 3 : ℝ) * a)) * √(2 * a) ≥ 2 * (a * √a) := by
      have hsq : √(2 * a) * √(2 * a) = 2 * a := Real.mul_self_sqrt (by positivity)
      have hrt : √(2 * ((2 / 3 : ℝ) * a)) ≥ √a := Real.sqrt_le_sqrt (by linarith)
      calc √(2 * a) * √(2 * ((2 / 3 : ℝ) * a)) * √(2 * a)
          = (√(2 * a) * √(2 * a)) * √(2 * ((2 / 3 : ℝ) * a)) := by ring
        _ = 2 * a * √(2 * ((2 / 3 : ℝ) * a)) := by rw [hsq]
        _ ≥ 2 * a * √a := mul_le_mul_of_nonneg_left hrt (by positivity)
        _ = 2 * (a * √a) := by ring
    exact le_trans hlower (mul_le_mul hprod hsum (by positivity) (by positivity))
  have h2 : 2 * |a - b| / (√(2 * a) * √(2 * b) * (√(2 * a) + √(2 * b)))
      ≤ 2 * |a - b| / (2 * (a * √a)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hEq : 2 * |a - b| / (2 * (a * √a)) = |a - b| / (a * √a) := by field_simp
  exact hEq ▸ h2

/-- Derivative `∂_x^γ f_x^i(k)_j` of the continuum form factor on `|k| < π` (`sec5_periodization.tex:10`). -/
noncomputable def derivFormFactor (γ : Fin 3 → ℕ) (x k : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℂ :=
  if k = 0 ∨ π ≤ ‖k‖ then 0
  else (((√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ : ℝ) : ℂ)
    * kPow γ k * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (Pperp k j i : ℂ)

/-- Derivative `∂_x^γ h_x^i(k)_j` of the cell-averaged inner form factor (`sec5_periodization.tex:66`). -/
noncomputable def derivCellFactor (L : ℕ) (γ : Fin 3 → ℕ) (x k : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℂ :=
  letI := Classical.propDecidable
  ∑ m ∈ innerModes L,
    if k ∈ freqCell L m then derivFormFactor γ x (torusWavevec L m) i j else 0

/-- Derivative `∂_x^γ check_f_x^i(k)_j = ∂_x^γ f_x^i(k)_j - ∂_x^γ h_x^i(k)_j` of the remainder. -/
noncomputable def derivRemFactor (L : ℕ) (γ : Fin 3 → ℕ) (x k : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℂ :=
  derivFormFactor γ x k i j - derivCellFactor L γ x k i j

/-- Pointwise bound on `‖∂^γ f_x^i(k)_j‖²` for `0 < ‖k‖ < π`, `|γ| ≤ 2`. -/
lemma norm_derivFormFactor_sq_le {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    (x : EuclideanSpace ℝ (Fin 3)) {k : EuclideanSpace ℝ (Fin 3)}
    (hk0 : k ≠ 0) (hkπ : ‖k‖ < π) (i j : Fin 3) :
    ‖derivFormFactor γ x k i j‖ ^ 2 ≤ π / (16 * ‖k‖) := by
  unfold derivFormFactor
  have hcond : ¬ (k = 0 ∨ π ≤ ‖k‖) := by push Not; exact ⟨hk0, hkπ⟩
  simp only [hcond, ↓reduceIte, norm_mul, Complex.norm_real]
  have hunit : ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = (-(⟪k, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hunit, mul_one]
  have hpi := pi_pos
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hpre1 : ‖(√(2 * π) ^ 3)⁻¹‖ = (√(2 * π) ^ 3)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpre2 : ‖(√(2 * ‖k‖))⁻¹‖ = (√(2 * ‖k‖))⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hpre1, hpre2]
  have hkpow := norm_kPow_le hγ hkπ.le
  have hpp : ‖Pperp k j i‖ ≤ 1 := by simpa [Real.norm_eq_abs] using abs_Pperp_le_one k j i
  have hprod : (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ * ‖kPow γ k‖ * ‖Pperp k j i‖
      ≤ (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ * π ^ 2 * 1 := by
    have h1 := mul_le_mul_of_nonneg_left hkpow (by positivity : 0 ≤ (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹)
    exact mul_le_mul h1 hpp (norm_nonneg _) (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity) hprod 2
  have hEq : ((√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ * π ^ 2 * 1) ^ 2 = π / (16 * ‖k‖) := by
    rw [mul_one, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul,
      show (3 * 2 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  exact hEq ▸ hsq

/-- Pointwise inner-cell difference bound (`lem:errorkernel` step (2)):
for `m ∈ ℳ` and `k ∈ B_{κ(m)}`,
`‖∂^γ f_x^i(k)_j - ∂^γ f_x^i(κ)_j‖ ≤ d_L * (2 (1 + ρ₀) |k|^{-1/2} + 5 |k|^{-3/2})`. -/
lemma norm_derivFormFactor_sub_le {L : ℕ} (hL : 119 ≤ L) {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    {ρ0 : ℝ} (hρ : 1 ≤ ρ0) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ ρ0)
    {m : Fin 3 → ℤ} (hm : m ∈ innerModes L) {k : EuclideanSpace ℝ (Fin 3)} (hk : k ∈ freqCell L m)
    (i j : Fin 3) :
    ‖derivFormFactor γ x k i j - derivFormFactor γ x (torusWavevec L m) i j‖
      ≤ dL L * (2 * (1 + ρ0) * (√‖k‖)⁻¹ + 5 * (‖k‖ * √‖k‖)⁻¹) := by
  set κ := torusWavevec L m
  obtain ⟨hkr2, hkπ, hκ_ge, hκ_le⟩ := innerCell_norm_bounds hL hm hk
  have hdiff : ‖k - κ‖ ≤ dL L := norm_sub_le_dL_of_mem_freqCell (by omega) hk
  have hrpos := rL_pos (by omega : 1 ≤ L)
  have hkn : 0 < ‖k‖ := by linarith
  have hk0 : k ≠ 0 := norm_pos_iff.1 hkn
  have hκn : 0 < ‖κ‖ := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hκn
  have hκπ : ‖κ‖ < π := by
    have := (Finset.mem_filter.1 hm).2.2
    linarith [dL_pos (by omega : 1 ≤ L)]
  unfold derivFormFactor
  have hc1 : ¬ (k = 0 ∨ π ≤ ‖k‖) := by push Not; exact ⟨hk0, hkπ⟩
  have hc2 : ¬ (κ = 0 ∨ π ≤ ‖κ‖) := by push Not; exact ⟨hκ0, hκπ⟩
  simp only [hc1, hc2, ↓reduceIte]
  -- Factor out the constant `c0 = (√(2 π) ^ 3)⁻¹`.
  set c0 : ℝ := (√(2 * π) ^ 3)⁻¹
  have hc0_pos : 0 < c0 := by have := pi_pos; simp only [c0]; positivity
  -- Telescope 4 factors: `C1 A1 B1 D1 - C2 A2 B2 D2`.
  let C1 : ℂ := ((√(2 * ‖k‖))⁻¹ : ℝ)
  let C2 : ℂ := ((√(2 * ‖κ‖))⁻¹ : ℝ)
  let A1 : ℂ := kPow γ k
  let A2 : ℂ := kPow γ κ
  let B1 : ℂ := Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))
  let B2 : ℂ := Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ))
  let D1 : ℂ := (Pperp k j i : ℂ)
  let D2 : ℂ := (Pperp κ j i : ℂ)
  have htel : (((c0 * (√(2 * ‖k‖))⁻¹ : ℝ) : ℂ) * A1 * B1 * D1)
        - (((c0 * (√(2 * ‖κ‖))⁻¹ : ℝ) : ℂ) * A2 * B2 * D2)
      = (c0 : ℂ) * ((C1 - C2) * A1 * B1 * D1 + C2 * (A1 - A2) * B1 * D1
          + C2 * A2 * (B1 - B2) * D1 + C2 * A2 * B2 * (D1 - D2)) := by
    simp only [C1, C2]; push_cast; ring
  rw [htel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0_pos]
  -- Bounds on individual factors and differences:
  have hB1 : ‖B1‖ = 1 := by
    simp only [B1, show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = (-(⟪k, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hB2 : ‖B2‖ = 1 := by
    simp only [B2, show -Complex.I * (⟪κ, x⟫_ℝ : ℂ) = (-(⟪κ, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hA1 : ‖A1‖ ≤ π ^ 2 := norm_kPow_le hγ hkπ.le
  have hA2 : ‖A2‖ ≤ π ^ 2 := norm_kPow_le hγ hκπ.le
  have hD1 : ‖D1‖ ≤ 1 := by simpa [D1, Complex.norm_real, Real.norm_eq_abs] using abs_Pperp_le_one k j i
  have hC2 : ‖C2‖ ≤ (√‖k‖)⁻¹ := by
    simp only [C2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (√(2 * ‖κ‖))⁻¹)]
    exact inv_anti₀ (Real.sqrt_pos.2 hkn) (Real.sqrt_le_sqrt (by linarith))
  have hdC : ‖C1 - C2‖ ≤ dL L * (‖k‖ * √‖k‖)⁻¹ := by
    simp only [C1, C2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_inv_sqrt_two_sub_le hkn hκ_ge
    have h2 : |‖k‖ - ‖κ‖| ≤ dL L := le_trans (abs_norm_sub_norm_le k κ) hdiff
    calc |(√(2 * ‖k‖))⁻¹ - (√(2 * ‖κ‖))⁻¹|
        ≤ |‖k‖ - ‖κ‖| / (‖k‖ * √‖k‖) := h1
      _ ≤ dL L / (‖k‖ * √‖k‖) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = dL L * (‖k‖ * √‖k‖)⁻¹ := div_eq_mul_inv _ _
  have hdA : ‖A1 - A2‖ ≤ 2 * π * dL L :=
    le_trans (norm_kPow_sub_le hγ hkπ.le hκπ.le) (mul_le_mul_of_nonneg_left hdiff (by have := pi_pos; positivity))
  have hdB : ‖B1 - B2‖ ≤ dL L * ρ0 :=
    le_trans (norm_exp_neg_I_inner_sub_le k κ x) (mul_le_mul hdiff hx (norm_nonneg x) (dL_pos (by omega)).le)
  have hdD : ‖D1 - D2‖ ≤ 6 * dL L / ‖k‖ := by
    simp only [D1, D2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (abs_Pperp_sub_le hk0 hκ0 hκ_le j i)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num)) hkn.le)
  -- Bound the 4 telescoped terms:
  have hd_nn0 : 0 ≤ dL L := (dL_pos (by omega : 1 ≤ L)).le
  have hρ0 : 0 ≤ ρ0 := by linarith
  have hT1 : ‖(C1 - C2) * A1 * B1 * D1‖ ≤ π ^ 2 * dL L * (‖k‖ * √‖k‖)⁻¹ := by
    simp only [norm_mul, hB1, mul_one]
    have h1 := mul_le_mul hdC hA1 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hD1 (norm_nonneg _) (by positivity)
    linarith
  have hT2 : ‖C2 * (A1 - A2) * B1 * D1‖ ≤ 2 * π * dL L * (√‖k‖)⁻¹ := by
    simp only [norm_mul, hB1, mul_one]
    have h1 := mul_le_mul hC2 hdA (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hD1 (norm_nonneg _) (by positivity)
    linarith
  have hT3 : ‖C2 * A2 * (B1 - B2) * D1‖ ≤ π ^ 2 * ρ0 * dL L * (√‖k‖)⁻¹ := by
    simp only [norm_mul]
    have h1 := mul_le_mul hC2 hA2 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hdB (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 hD1 (norm_nonneg _) (by positivity)
    linarith
  have hT4 : ‖C2 * A2 * B2 * (D1 - D2)‖ ≤ 6 * π ^ 2 * dL L * (‖k‖ * √‖k‖)⁻¹ := by
    simp only [norm_mul, hB2, mul_one]
    have h1 := mul_le_mul hC2 hA2 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hdD (norm_nonneg _) (by positivity)
    have hEq : (√‖k‖)⁻¹ * π ^ 2 * (6 * dL L / ‖k‖) = 6 * π ^ 2 * dL L * (‖k‖ * √‖k‖)⁻¹ := by
      field_simp
    linarith [hEq ▸ h2]
  have htri : ‖(C1 - C2) * A1 * B1 * D1 + C2 * (A1 - A2) * B1 * D1
      + C2 * A2 * (B1 - B2) * D1 + C2 * A2 * B2 * (D1 - D2)‖
      ≤ ‖(C1 - C2) * A1 * B1 * D1‖ + ‖C2 * (A1 - A2) * B1 * D1‖
        + ‖C2 * A2 * (B1 - B2) * D1‖ + ‖C2 * A2 * B2 * (D1 - D2)‖ :=
    le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  -- Compare `c0 = (2 π)^(-3/2)` against `π` and `π²`:
  -- `(c0 * π²)² = π / 8 < 3.15 / 8 < (5/7)²`, so `c0 * π² ≤ 5/7` and `c0 * 7 π² ≤ 5`.
  have hc0_pi2 : c0 * π ^ 2 ≤ 5 / 7 := by
    have hpi3 : (3 : ℝ) < π := pi_gt_three
    have hpi4 : π < 3.15 := pi_lt_d2
    have hsq : (c0 * π ^ 2) ^ 2 ≤ (5 / 7 : ℝ) ^ 2 := by
      simp only [c0]
      rw [mul_pow, inv_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by rfl, pow_mul,
        Real.sq_sqrt (by positivity)]
      have hEq : ((2 * π) ^ 3)⁻¹ * (π ^ 2) ^ 2 = π / 8 := by field_simp; ring
      rw [hEq]
      linarith [show (3.15 : ℝ) / 8 < (5 / 7 : ℝ) ^ 2 by norm_num]
    nlinarith [show 0 ≤ c0 * π ^ 2 by positivity]
  have hc0_2pi : c0 * (2 * π) ≤ 2 := by
    have hpi3 : (3 : ℝ) < π := pi_gt_three
    nlinarith [hc0_pi2]
  have hsum_in : ‖(C1 - C2) * A1 * B1 * D1 + C2 * (A1 - A2) * B1 * D1
      + C2 * A2 * (B1 - B2) * D1 + C2 * A2 * B2 * (D1 - D2)‖
      ≤ (2 * π + π ^ 2 * ρ0) * dL L * (√‖k‖)⁻¹ + 7 * π ^ 2 * dL L * (‖k‖ * √‖k‖)⁻¹ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_in hc0_pos.le
  have hbound1 : c0 * (2 * π + π ^ 2 * ρ0) ≤ 2 * (1 + ρ0) := by
    have h1 : c0 * π ^ 2 * ρ0 ≤ (5 / 7) * ρ0 := mul_le_mul_of_nonneg_right hc0_pi2 (by linarith)
    linarith
  have hbound2 : c0 * (7 * π ^ 2) ≤ 5 := by linarith
  have hd_nn : 0 ≤ dL L * (√‖k‖)⁻¹ := by have := dL_pos (by omega : 1 ≤ L); positivity
  have hd_nn2 : 0 ≤ dL L * (‖k‖ * √‖k‖)⁻¹ := by have := dL_pos (by omega : 1 ≤ L); positivity
  have hstep1 : c0 * ((2 * π + π ^ 2 * ρ0) * dL L * (√‖k‖)⁻¹)
      ≤ 2 * (1 + ρ0) * (dL L * (√‖k‖)⁻¹) := by
    rw [show c0 * ((2 * π + π ^ 2 * ρ0) * dL L * (√‖k‖)⁻¹)
      = (c0 * (2 * π + π ^ 2 * ρ0)) * (dL L * (√‖k‖)⁻¹) by ring]
    exact mul_le_mul_of_nonneg_right hbound1 hd_nn
  have hstep2 : c0 * (7 * π ^ 2 * dL L * (‖k‖ * √‖k‖)⁻¹)
      ≤ 5 * (dL L * (‖k‖ * √‖k‖)⁻¹) := by
    rw [show c0 * (7 * π ^ 2 * dL L * (‖k‖ * √‖k‖)⁻¹)
      = (c0 * (7 * π ^ 2)) * (dL L * (‖k‖ * √‖k‖)⁻¹) by ring]
    exact mul_le_mul_of_nonneg_right hbound2 hd_nn2
  linarith

/-! ### Part 3: 3D singular Lebesgue integrals via dyadic spherical shells -/

private lemma volume_ball_fin3' (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) = ENNReal.ofReal (4 * π / 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √π := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi := pi_pos
  have hsqrt : √π ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = 4 * π / 3 := by
    rw [hGamma]
    have hsq : √π ^ 2 = π := Real.sq_sqrt hpi.le
    have hsp : √π ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have h3 : √π ^ 3 = π * √π := by rw [pow_succ, hsq, mul_comm]
    rw [h3]
    field_simp
  rw [hsqrt, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1; ring

/-- Dyadic-shell bound `∫⁻_{B(0, R)} |k|⁻² dk ≤ (32 π / 3) R` in `ℝ³`. -/
theorem lintegral_inv_norm_sq_ball_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
      ≤ ENNReal.ofReal (32 * π / 3 * R) := by
  have hpi := pi_pos
  -- Exclude `{0}` which has measure zero.
  have hzero : volume ({(0 : EuclideanSpace ℝ (Fin 3))} : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    MeasureTheory.measure_singleton 0
  have hball_ae : (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R : Set _)
      =ᵐ[volume] Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} := by
    exact (MeasureTheory.sdiff_ae_eq_self.mpr (MeasureTheory.measure_mono_null Set.inter_subset_right hzero)).symm
  rw [MeasureTheory.setLIntegral_congr hball_ae]
  -- Cover `B(0, R) \ {0}` by dyadic shells `S_n = B(0, R/2^n) \ B(0, R/2^(n+1))`.
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun n => Metric.ball 0 (R / (2 : ℝ) ^ n) \ Metric.ball 0 (R / (2 : ℝ) ^ (n + 1))
  have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} ⊆ ⋃ n : ℕ, S n := by
    intro k ⟨hk, hk0⟩
    rw [Metric.mem_ball, dist_zero_right] at hk
    have hkn : 0 < ‖k‖ := norm_pos_iff.2 (Set.mem_singleton_iff.not.1 hk0)
    have hex : ∃ n : ℕ, R / (2 : ℝ) ^ (n + 1) ≤ ‖k‖ := by
      have harch := exists_nat_gt (R / ‖k‖)
      rcases harch with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      have h2N : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have h1 : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)
        exact_mod_cast h1
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hkn] at hN
      nlinarith
    classical
    let n := Nat.find hex
    have hn_le : R / (2 : ℝ) ^ (n + 1) ≤ ‖k‖ := Nat.find_spec hex
    have hn_lt : ‖k‖ < R / (2 : ℝ) ^ n := by
      cases hn : n with
      | zero => simpa using hk
      | succ m =>
        have hmin := Nat.find_min hex (show m < n by omega)
        push Not at hmin
        exact hmin
    exact Set.mem_iUnion.2 ⟨n, by simp only [S, Set.mem_sdiff, Metric.mem_ball, dist_zero_right]; exact ⟨hn_lt, not_lt.2 hn_le⟩⟩
  have hshell : ∀ n : ℕ,
      ∫⁻ k in S n, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
        ≤ ENNReal.ofReal (16 * π / 3 * R * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hpt : ∀ k ∈ S n, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
        ≤ ENNReal.ofReal (((R / (2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) := by
      intro k hk
      have hge : R / (2 : ℝ) ^ (n + 1) ≤ ‖k‖ := not_lt.1 (by simpa [Metric.mem_ball, dist_zero_right] using hk.2)
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)
    calc ∫⁻ k in S n, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
        ≤ ∫⁻ _k in S n, ENNReal.ofReal (((R / (2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) :=
          MeasureTheory.setLIntegral_mono' (MeasurableSet.diff Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet) hpt
      _ = ENNReal.ofReal (((R / (2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) * volume (S n) :=
          MeasureTheory.setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((R / (2 : ℝ) ^ (n + 1)) ^ 2)⁻¹)
            * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (R / (2 : ℝ) ^ n)) := by
          gcongr
          exact Set.sdiff_subset
      _ = ENNReal.ofReal (((R / (2 : ℝ) ^ (n + 1)) ^ 2)⁻¹)
            * ENNReal.ofReal (4 * π / 3 * (R / (2 : ℝ) ^ n) ^ 3) := by
          rw [volume_ball_fin3' _ (by positivity)]
      _ = ENNReal.ofReal ((((R / (2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) * (4 * π / 3 * (R / (2 : ℝ) ^ n) ^ 3)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (16 * π / 3 * R * (1 / 2 : ℝ) ^ n) := by
          congr 1
          rw [div_pow, div_pow, pow_succ (2 : ℝ) n, mul_pow, one_div_pow]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
          ring
  calc ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
      ≤ ∫⁻ k in ⋃ n : ℕ, S n, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) :=
        MeasureTheory.lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ k in S n, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) :=
        MeasureTheory.lintegral_iUnion_le S _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (16 * π / 3 * R * (1 / 2 : ℝ) ^ n) :=
        ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' n : ℕ, 16 * π / 3 * R * (1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
        exact (summable_geometric_two).mul_left _
    _ = ENNReal.ofReal (32 * π / 3 * R) := by
        rw [tsum_mul_left, tsum_geometric_two]
        congr 1; ring

/-- Dyadic-shell bound `∫⁻_{B(0, π) \ B(0, a)} |k|⁻⁴ dk ≤ (64 π / 3) / a` for `a > 0` in `ℝ³`. -/
theorem lintegral_inv_norm_pow4_annulus_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ k in (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 a),
        ENNReal.ofReal ((‖k‖ ^ 4)⁻¹)
      ≤ ENNReal.ofReal (64 * π / 3 / a) := by
  have hpi := pi_pos
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun n => Metric.ball 0 ((2 : ℝ) ^ (n + 1) * a) \ Metric.ball 0 ((2 : ℝ) ^ n * a)
  have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 a ⊆ ⋃ n : ℕ, S n := by
    intro k ⟨_, hka⟩
    have hge : a ≤ ‖k‖ := not_lt.1 (by simpa [Metric.mem_ball, dist_zero_right] using hka)
    have hex : ∃ n : ℕ, ‖k‖ < (2 : ℝ) ^ (n + 1) * a := by
      rcases exists_nat_gt (‖k‖ / a) with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      have h2N : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have h1 : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)
        exact_mod_cast h1
      rw [div_lt_iff₀ ha] at hN
      nlinarith
    classical
    let n := Nat.find hex
    have hn_lt : ‖k‖ < (2 : ℝ) ^ (n + 1) * a := Nat.find_spec hex
    have hn_ge : (2 : ℝ) ^ n * a ≤ ‖k‖ := by
      cases hn : n with
      | zero => simpa using hge
      | succ m =>
        have hmin := Nat.find_min hex (show m < n by omega)
        push Not at hmin
        exact hmin
    exact Set.mem_iUnion.2 ⟨n, by simp only [S, Set.mem_sdiff, Metric.mem_ball, dist_zero_right]; exact ⟨hn_lt, not_lt.2 hn_ge⟩⟩
  have hshell : ∀ n : ℕ,
      ∫⁻ k in S n, ENNReal.ofReal ((‖k‖ ^ 4)⁻¹)
        ≤ ENNReal.ofReal (32 * π / 3 / a * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hpt : ∀ k ∈ S n, ENNReal.ofReal ((‖k‖ ^ 4)⁻¹)
        ≤ ENNReal.ofReal ((((2 : ℝ) ^ n * a) ^ 4)⁻¹) := by
      intro k hk
      have hge : (2 : ℝ) ^ n * a ≤ ‖k‖ := not_lt.1 (by simpa [Metric.mem_ball, dist_zero_right] using hk.2)
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 4)
    calc ∫⁻ k in S n, ENNReal.ofReal ((‖k‖ ^ 4)⁻¹)
        ≤ ∫⁻ _k in S n, ENNReal.ofReal ((((2 : ℝ) ^ n * a) ^ 4)⁻¹) :=
          MeasureTheory.setLIntegral_mono' (MeasurableSet.diff Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet) hpt
      _ = ENNReal.ofReal ((((2 : ℝ) ^ n * a) ^ 4)⁻¹) * volume (S n) :=
          MeasureTheory.setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ n * a) ^ 4)⁻¹)
            * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ((2 : ℝ) ^ (n + 1) * a)) := by
          gcongr
          exact Set.sdiff_subset
      _ = ENNReal.ofReal ((((2 : ℝ) ^ n * a) ^ 4)⁻¹)
            * ENNReal.ofReal (4 * π / 3 * ((2 : ℝ) ^ (n + 1) * a) ^ 3) := by
          rw [volume_ball_fin3' _ (by positivity)]
      _ = ENNReal.ofReal (((((2 : ℝ) ^ n * a) ^ 4)⁻¹) * (4 * π / 3 * ((2 : ℝ) ^ (n + 1) * a) ^ 3)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (32 * π / 3 / a * (1 / 2 : ℝ) ^ n) := by
          congr 1
          rw [mul_pow, mul_pow, pow_succ (2 : ℝ) n, mul_pow, one_div_pow]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
          ring
  calc ∫⁻ k in (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 a),
          ENNReal.ofReal ((‖k‖ ^ 4)⁻¹)
      ≤ ∫⁻ k in ⋃ n : ℕ, S n, ENNReal.ofReal ((‖k‖ ^ 4)⁻¹) :=
        MeasureTheory.lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ k in S n, ENNReal.ofReal ((‖k‖ ^ 4)⁻¹) :=
        MeasureTheory.lintegral_iUnion_le S _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (32 * π / 3 / a * (1 / 2 : ℝ) ^ n) :=
        ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' n : ℕ, 32 * π / 3 / a * (1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
        exact (summable_geometric_two).mul_left _
    _ = ENNReal.ofReal (64 * π / 3 / a) := by
        rw [tsum_mul_left, tsum_geometric_two]
        congr 1; ring

/-- Boundary shell bound `∫⁻_{π - 2 d ≤ |k| < π} |k|⁻² dk ≤ 32 π d` for `0 < d ≤ π / 4`. -/
theorem lintegral_inv_norm_sq_shell_le {d : ℝ} (hd0 : 0 < d) (hdπ : d ≤ π / 4) :
    ∫⁻ k in (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * d)),
        ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
      ≤ ENNReal.ofReal (32 * π * d) := by
  have hpi := pi_pos
  have hpt : ∀ k ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * d)),
      ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) ≤ ENNReal.ofReal (4 / π ^ 2) := by
    intro k hk
    have hge : π - 2 * d ≤ ‖k‖ := not_lt.1 (by simpa [Metric.mem_ball, dist_zero_right] using hk.2)
    have hhalf : π / 2 ≤ ‖k‖ := by linarith
    apply ENNReal.ofReal_le_ofReal
    have h1 : (‖k‖ ^ 2)⁻¹ ≤ ((π / 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hhalf 2)
    have hEq : ((π / 2) ^ 2)⁻¹ = 4 / π ^ 2 := by field_simp; ring
    exact hEq ▸ h1
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (π - 2 * d)
      ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π := Metric.ball_subset_ball (by linarith)
  have hπd : 0 ≤ π - 2 * d := by linarith
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * d))
      = ENNReal.ofReal (4 * π / 3 * (π ^ 3 - (π - 2 * d) ^ 3)) := by
    rw [MeasureTheory.measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet
      (by rw [volume_ball_fin3' _ hπd]; exact ENNReal.ofReal_ne_top),
      volume_ball_fin3' _ hpi.le, volume_ball_fin3' _ hπd,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  have hcube : π ^ 3 - (π - 2 * d) ^ 3 ≤ 6 * π ^ 2 * d := by
    have h1 : π ^ 3 - (π - 2 * d) ^ 3 = 6 * π ^ 2 * d - 12 * π * d ^ 2 + 8 * d ^ 3 := by ring
    have h2 : 8 * d ^ 3 ≤ 12 * π * d ^ 2 := by nlinarith
    linarith
  calc ∫⁻ k in (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * d)),
          ENNReal.ofReal ((‖k‖ ^ 2)⁻¹)
      ≤ ∫⁻ _k in (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * d)),
          ENNReal.ofReal (4 / π ^ 2) :=
        MeasureTheory.setLIntegral_mono'
          (MeasurableSet.diff Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet) hpt
    _ = ENNReal.ofReal (4 / π ^ 2)
          * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * d)) :=
        MeasureTheory.setLIntegral_const _ _
    _ = ENNReal.ofReal (4 / π ^ 2 * (4 * π / 3 * (π ^ 3 - (π - 2 * d) ^ 3))) := by
        rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (32 * π * d) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : 4 / π ^ 2 * (4 * π / 3 * (π ^ 3 - (π - 2 * d) ^ 3))
            ≤ 4 / π ^ 2 * (4 * π / 3 * (6 * π ^ 2 * d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity)
        have hEq : 4 / π ^ 2 * (4 * π / 3 * (6 * π ^ 2 * d)) = 32 * π * d := by field_simp; ring
        exact hEq ▸ h1

/-! ### Part 4: Lemma 5.2 (`lem:errorkernel`) (a), (b), and `ς → 0` -/

/-- Explicit absolute constant `C_E := 70000` for Lemma 5.2 (`lem:errorkernel`). -/
def C_E : ℝ := 70000

lemma C_E_pos : 0 < C_E := by norm_num [C_E]

/-- **Lemma 5.2 (`lem:errorkernel`) (a)** (lintegral form, simultaneously proving integrability
and the Bochner integral bound):
`∫⁻_{|k| < π} |k|⁻¹ ∑_{i, j} ‖∂^γ_x check_f^i_x(k)_j‖² dk ≤ C_E ς`. -/
theorem lem_errorkernel_a_lintegral {L : ℕ} (hL : 119 ≤ L) {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    {ρ0 : ℝ} (hρ : 1 ≤ ρ0) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ ρ0) :
    ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π,
        ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2)
      ≤ ENNReal.ofReal (C_E * errVarsigma L ρ0) := by
  have hpi := pi_pos
  have hd_pos := dL_pos (by omega : 1 ≤ L)
  have hr_pos := rL_pos (by omega : 1 ≤ L)
  have hd_lt := dL_lt_pi_div_four hL
  have h2d := two_mul_dL_le_rL hL
  -- Split `B(0, π)` into `innerRegion L` and `B(0, π) \ innerRegion L`.
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π
  set IR := innerRegion L
  set g : EuclideanSpace ℝ (Fin 3) → ENNReal := fun k =>
    ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2)
  have hsplit : ∫⁻ k in B, g k ≤ (∫⁻ k in B ∩ IR, g k) + (∫⁻ k in B \ IR, g k) := by
    have hsub : B ⊆ (B ∩ IR) ∪ (B \ IR) := fun k hk => by
      by_cases h : k ∈ IR
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, h⟩
    exact le_trans (MeasureTheory.lintegral_mono_set hsub)
      (MeasureTheory.lintegral_union_le _ _ _)
  -- Part (1): Non-inner region `B \ IR`.
  have hnonInner : ∫⁻ k in B \ IR, g k ≤ ENNReal.ofReal (1000 * (rL L + dL L)) := by
    have hpt : ∀ k ∈ B \ IR, g k ≤ ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹) := by
      intro k ⟨hkB, hkNot⟩
      by_cases hk0 : k = 0
      · simp only [g, hk0, norm_zero, inv_zero, zero_mul, ENNReal.ofReal_zero]
        exact bot_le
      · have hkπ : ‖k‖ < π := by simpa [B, Metric.mem_ball, dist_zero_right] using hkB
        have hcell0 : ∀ i j : Fin 3, derivCellFactor L γ x k i j = 0 := by
          intro i j
          unfold derivCellFactor
          apply Finset.sum_eq_zero
          intro m hm
          have hnm : k ∉ freqCell L m := fun hkm => hkNot (Set.mem_iUnion₂.2 ⟨m, hm, hkm⟩)
          simp [hnm]
        apply ENNReal.ofReal_le_ofReal
        have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2
            ≤ 9 * (π / (16 * ‖k‖)) := by
          have h9 : (9 : ℝ) * (π / (16 * ‖k‖)) = ∑ _i : Fin 3, ∑ _j : Fin 3, (π / (16 * ‖k‖)) := by
            simp; ring
          rw [h9]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [derivRemFactor, hcell0 i j, sub_zero]
          exact norm_derivFormFactor_sq_le hγ x hk0 hkπ i j
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (‖k‖)⁻¹)
        have hEq : (‖k‖)⁻¹ * (9 * (π / (16 * ‖k‖))) = 9 * π / 16 * (‖k‖ ^ 2)⁻¹ := by
          have hne : ‖k‖ ≠ 0 := (norm_pos_iff.2 hk0).ne'
          field_simp
        exact hEq ▸ hmul
    have hsub_non : B \ IR ⊆ Metric.ball 0 (rL L + dL L)
        ∪ (Metric.ball 0 π \ Metric.ball 0 (π - 2 * dL L)) := by
      intro k ⟨hkB, hkNot⟩
      rcases nonInner_subset hL hkB hkNot with h1 | h2
      · exact Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using h1)
      · exact Or.inr ⟨hkB, by simpa [Metric.mem_ball, dist_zero_right] using not_lt.2 h2⟩
    have hm1 : MeasurableSet (B \ IR) := Metric.isOpen_ball.measurableSet.diff (measurableSet_innerRegion L)
    calc ∫⁻ k in B \ IR, g k
        ≤ ∫⁻ k in B \ IR, ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹) :=
          MeasureTheory.setLIntegral_mono' hm1 hpt
      _ ≤ ∫⁻ k in Metric.ball 0 (rL L + dL L) ∪ (Metric.ball 0 π \ Metric.ball 0 (π - 2 * dL L)),
            ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹) :=
          MeasureTheory.lintegral_mono_set hsub_non
      _ ≤ (∫⁻ k in Metric.ball 0 (rL L + dL L), ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹))
          + (∫⁻ k in Metric.ball 0 π \ Metric.ball 0 (π - 2 * dL L),
              ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹)) :=
          MeasureTheory.lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (9 * π / 16) * ENNReal.ofReal (32 * π / 3 * (rL L + dL L))
          + ENNReal.ofReal (9 * π / 16) * ENNReal.ofReal (32 * π * dL L) := by
          have hpull1 : ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (rL L + dL L),
                ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹)
              = ENNReal.ofReal (9 * π / 16)
                * ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (rL L + dL L),
                    ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := by
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; funext k; exact ENNReal.ofReal_mul (by positivity)
          have hpull2 : ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * dL L),
                ENNReal.ofReal (9 * π / 16 * (‖k‖ ^ 2)⁻¹)
              = ENNReal.ofReal (9 * π / 16)
                * ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π \ Metric.ball 0 (π - 2 * dL L),
                    ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := by
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; funext k; exact ENNReal.ofReal_mul (by positivity)
          rw [hpull1, hpull2]
          have h1 := lintegral_inv_norm_sq_ball_le (R := rL L + dL L) (by linarith)
          have h2 := lintegral_inv_norm_sq_shell_le hd_pos hd_lt.le
          gcongr
      _ ≤ ENNReal.ofReal (1000 * (rL L + dL L)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hpi4 : π < 3.15 := pi_lt_d2
          have hpi2 : π ^ 2 < 10 := by nlinarith
          nlinarith
  -- Part (2): Inner region `B ∩ IR`.
  have hInner : ∫⁻ k in B ∩ IR, g k
      ≤ ENNReal.ofReal (65000 * dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹)) := by
    have hpt : ∀ k ∈ B ∩ IR, g k
        ≤ ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹
          + 450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹) := by
      intro k ⟨_, hkIR⟩
      rcases Set.mem_iUnion₂.1 hkIR with ⟨m, hm, hkm⟩
      have hcell_eq : ∀ i j : Fin 3,
          derivCellFactor L γ x k i j = derivFormFactor γ x (torusWavevec L m) i j := by
        intro i j
        unfold derivCellFactor
        rw [Finset.sum_eq_single m]
        · simp [hkm]
        · intro m' _ hne
          have hnm : k ∉ freqCell L m' :=
            Set.disjoint_left.1 (pairwiseDisjoint_freqCell (by omega) hne.symm) hkm
          simp [hnm]
        · intro hnot; exact absurd hm hnot
      obtain ⟨hkr2, _, _, _⟩ := innerCell_norm_bounds hL hm hkm
      have hkn : 0 < ‖k‖ := by linarith
      apply ENNReal.ofReal_le_ofReal
      have hterm : ∀ i j : Fin 3,
          ‖derivRemFactor L γ x k i j‖ ^ 2
            ≤ 8 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖)⁻¹
              + 50 * dL L ^ 2 * (‖k‖ ^ 3)⁻¹ := by
        intro i j
        rw [derivRemFactor, hcell_eq i j]
        have hlin := norm_derivFormFactor_sub_le hL hγ hρ hx hm hkm i j
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
        have h2ab : (dL L * (2 * (1 + ρ0) * (√‖k‖)⁻¹ + 5 * (‖k‖ * √‖k‖)⁻¹)) ^ 2
            ≤ 2 * (dL L * (2 * (1 + ρ0) * (√‖k‖)⁻¹)) ^ 2
              + 2 * (dL L * (5 * (‖k‖ * √‖k‖)⁻¹)) ^ 2 := by
          nlinarith [sq_nonneg (dL L * (2 * (1 + ρ0) * (√‖k‖)⁻¹) - dL L * (5 * (‖k‖ * √‖k‖)⁻¹))]
        have hsq1 : 2 * (dL L * (2 * (1 + ρ0) * (√‖k‖)⁻¹)) ^ 2
            = 8 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖)⁻¹ := by
          rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hkn.le]; ring
        have hsq2 : 2 * (dL L * (5 * (‖k‖ * √‖k‖)⁻¹)) ^ 2
            = 50 * dL L ^ 2 * (‖k‖ ^ 3)⁻¹ := by
          rw [mul_pow, mul_pow, inv_pow, mul_pow, Real.sq_sqrt hkn.le]
          have hne : ‖k‖ ≠ 0 := hkn.ne'
          field_simp; ring
        linarith
      have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2
          ≤ 9 * (8 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖)⁻¹ + 50 * dL L ^ 2 * (‖k‖ ^ 3)⁻¹) := by
        have h9 : 9 * (8 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖)⁻¹ + 50 * dL L ^ 2 * (‖k‖ ^ 3)⁻¹)
            = ∑ _i : Fin 3, ∑ _j : Fin 3,
                (8 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖)⁻¹ + 50 * dL L ^ 2 * (‖k‖ ^ 3)⁻¹) := by
          simp; ring
        rw [h9]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (‖k‖)⁻¹)
      have hEq : (‖k‖)⁻¹ * (9 * (8 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖)⁻¹
            + 50 * dL L ^ 2 * (‖k‖ ^ 3)⁻¹))
          = 72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹ + 450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹ := by
        have hne : ‖k‖ ≠ 0 := hkn.ne'
        field_simp; ring
      exact hEq ▸ hmul
    have hsub_in : B ∩ IR ⊆ B \ Metric.ball 0 (rL L / 2) := by
      intro k ⟨hkB, hkIR⟩
      refine ⟨hkB, ?_⟩
      rcases Set.mem_iUnion₂.1 hkIR with ⟨m, hm, hkm⟩
      obtain ⟨hkr2, _, _, _⟩ := innerCell_norm_bounds hL hm hkm
      simpa [Metric.mem_ball, dist_zero_right] using not_lt.2 hkr2
    have hm2 : MeasurableSet (B ∩ IR) := Metric.isOpen_ball.measurableSet.inter (measurableSet_innerRegion L)
    calc ∫⁻ k in B ∩ IR, g k
        ≤ ∫⁻ k in B ∩ IR, ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹
            + 450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹) :=
          MeasureTheory.setLIntegral_mono' hm2 hpt
      _ = (∫⁻ k in B ∩ IR, ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹))
          + (∫⁻ k in B ∩ IR, ENNReal.ofReal (450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹)) := by
          have hadd : (fun k : EuclideanSpace ℝ (Fin 3) =>
              ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹
                + 450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹))
              = (fun k => ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹))
                + (fun k => ENNReal.ofReal (450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹)) := by
            funext k; exact ENNReal.ofReal_add (by positivity) (by positivity)
          rw [hadd]
          refine MeasureTheory.lintegral_add_left' ?_ _
          exact (((continuous_norm.pow 2).measurable.inv.const_mul _).ennreal_ofReal).aemeasurable
      _ ≤ (∫⁻ k in B, ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹))
          + (∫⁻ k in B \ Metric.ball 0 (rL L / 2),
              ENNReal.ofReal (450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹)) :=
          add_le_add (MeasureTheory.lintegral_mono_set Set.inter_subset_left)
            (MeasureTheory.lintegral_mono_set hsub_in)
      _ ≤ ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2) * ENNReal.ofReal (32 * π / 3 * π)
          + ENNReal.ofReal (450 * dL L ^ 2) * ENNReal.ofReal (64 * π / 3 / (rL L / 2)) := by
          have hp1 : ∫⁻ k in B, ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (‖k‖ ^ 2)⁻¹)
              = ENNReal.ofReal (72 * dL L ^ 2 * (1 + ρ0) ^ 2)
                * ∫⁻ k in B, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := by
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; funext k; exact ENNReal.ofReal_mul (by positivity)
          have hp2 : ∫⁻ k in B \ Metric.ball 0 (rL L / 2),
                ENNReal.ofReal (450 * dL L ^ 2 * (‖k‖ ^ 4)⁻¹)
              = ENNReal.ofReal (450 * dL L ^ 2)
                * ∫⁻ k in B \ Metric.ball 0 (rL L / 2), ENNReal.ofReal ((‖k‖ ^ 4)⁻¹) := by
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; funext k; exact ENNReal.ofReal_mul (by positivity)
          rw [hp1, hp2]
          have h1 := lintegral_inv_norm_sq_ball_le hpi
          have h2 := lintegral_inv_norm_pow4_annulus_le (a := rL L / 2) (by positivity)
          gcongr
      _ ≤ ENNReal.ofReal (65000 * dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hpi4 : π < 3.15 := pi_lt_d2
          have hpi2 : π ^ 2 < 10 := by nlinarith
          have hc1 : 72 * (32 * π / 3 * π) ≤ 65000 := by nlinarith
          have hc2 : 450 * (64 * π / 3 * 2) ≤ 65000 := by nlinarith
          have hrew : 450 * dL L ^ 2 * (64 * π / 3 / (rL L / 2))
              = (450 * (64 * π / 3 * 2)) * (dL L ^ 2 * (rL L)⁻¹) := by field_simp
          rw [hrew]
          have h1 : 72 * dL L ^ 2 * (1 + ρ0) ^ 2 * (32 * π / 3 * π)
              ≤ 65000 * (dL L ^ 2 * (1 + ρ0) ^ 2) := by
            have := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ dL L ^ 2 * (1 + ρ0) ^ 2)
            linarith
          have h2 : 450 * (64 * π / 3 * 2) * (dL L ^ 2 * (rL L)⁻¹)
              ≤ 65000 * (dL L ^ 2 * (rL L)⁻¹) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
          linarith
  -- Combine Part (1) and Part (2).
  calc ∫⁻ k in B, g k
      ≤ (∫⁻ k in B ∩ IR, g k) + (∫⁻ k in B \ IR, g k) := hsplit
    _ ≤ ENNReal.ofReal (65000 * dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹))
        + ENNReal.ofReal (1000 * (rL L + dL L)) := add_le_add hInner hnonInner
    _ = ENNReal.ofReal (65000 * dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹) + 1000 * (rL L + dL L)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (C_E * errVarsigma L ρ0) := by
        apply ENNReal.ofReal_le_ofReal
        unfold C_E errVarsigma
        nlinarith [show 0 ≤ rL L + dL L by positivity,
          show 0 ≤ dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹) by positivity]

/-- **Lemma 5.2 (`lem:errorkernel`) (a)**, unweighted norm bound (lintegral form):
since `‖k‖ < π` on `B(0, π)`, `1 ≤ π ‖k‖⁻¹` gives `≤ π C_E ς`. -/
theorem lem_errorkernel_a_unweighted_lintegral {L : ℕ} (hL : 119 ≤ L)
    {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    {ρ0 : ℝ} (hρ : 1 ≤ ρ0) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ ρ0) :
    ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π,
        ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2)
      ≤ ENNReal.ofReal (π * C_E * errVarsigma L ρ0) := by
  have hpi := pi_pos
  have hpt : ∀ k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π,
      ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2)
        ≤ ENNReal.ofReal π
          * ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [← ENNReal.ofReal_mul hpi.le]
    apply ENNReal.ofReal_le_ofReal
    by_cases hk0 : k = 0
    · -- At `k = 0`, both `derivFormFactor` and `derivCellFactor` vanish (since `0 ∉ B_κ` for `m ∈ ℳ`).
      have h0 : ∀ i j : Fin 3, derivRemFactor L γ x 0 i j = 0 := by
        intro i j
        unfold derivRemFactor derivFormFactor derivCellFactor
        simp only [true_or, ↓reduceIte, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero
        intro m hm
        have hnot : (0 : EuclideanSpace ℝ (Fin 3)) ∉ freqCell L m := by
          intro h0m
          obtain ⟨hkr2, _, _, _⟩ := innerCell_norm_bounds hL hm h0m
          simp only [norm_zero] at hkr2
          linarith [rL_pos (by omega : 1 ≤ L)]
        simp [hnot]
      simp [hk0, h0]
    · have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have h1 : (1 : ℝ) ≤ π * (‖k‖)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hkn]; exact hk.le
      have hsum_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right h1 hsum_nn
      linarith
  calc ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π,
          ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2)
      ≤ ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π,
          ENNReal.ofReal π
            * ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2) :=
        MeasureTheory.setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
    _ = ENNReal.ofReal π
        * ∫⁻ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) π,
            ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2) :=
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal π * ENNReal.ofReal (C_E * errVarsigma L ρ0) := by
        have h := lem_errorkernel_a_lintegral hL hγ hρ hx
        gcongr
    _ = ENNReal.ofReal (π * C_E * errVarsigma L ρ0) := by
        rw [← ENNReal.ofReal_mul hpi.le]; ring_nf

/-- Derivative `∂_x^γ c^i_{x, κ, j}` of the torus mode coefficient (`sec5_periodization.tex:37, 75`). -/
noncomputable def derivTorusCoeff (L : ℕ) (γ : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3))
    (m : Fin 3 → ℤ) (i j : Fin 3) : ℂ :=
  (((√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ : ℝ) : ℂ)
    * kPow γ (torusWavevec L m)
    * Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ))
    * (Pperp (torusWavevec L m) j i : ℂ)

private def errBox (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(k : ℤ)) (k : ℤ))

private lemma mem_errBox_iff (k : ℕ) (m : Fin 3 → ℤ) :
    m ∈ errBox k ↔ intInfNorm3 m ≤ k := by
  simp only [errBox, Fintype.mem_piFinset, Finset.mem_Icc, intInfNorm3, max_le_iff]
  constructor
  · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h0, h1, h2⟩ i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨_ | _ | _ | _, h⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · omega
    rcases hi with rfl | rfl | rfl <;> omega

private lemma card_errBox (k : ℕ) : (errBox k).card = (2 * k + 1) ^ 3 := by
  simp only [errBox, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
  have h : (((k : ℤ) + 1 - -(k : ℤ)).toNat) = 2 * k + 1 := by omega
  rw [h]; ring

/-- Shell sum `∑_{m ∈ errBox K \ {0}} |m|⁻² ≤ 26 K`. -/
private lemma sum_inv_intSqNorm3_errBox_le (K : ℕ) :
    ∑ m ∈ (errBox K).erase 0, (intSqNorm3 m)⁻¹ ≤ 26 * (K : ℝ) := by
  induction K with
  | zero =>
    have hem : (errBox 0).erase 0 = ∅ := by
      ext m; simp only [Finset.mem_erase, mem_errBox_iff, Finset.notMem_empty, iff_false, not_and]
      intro hne hle; apply hne; funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        rcases i with ⟨_ | _ | _ | _, h⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
      unfold intInfNorm3 at hle
      rcases hi with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
    simp [hem]
  | succ K ih =>
    have hsubK : (errBox K).erase 0 ⊆ (errBox (K + 1)).erase 0 := by
      intro m hm; rw [Finset.mem_erase, mem_errBox_iff] at hm ⊢; exact ⟨hm.1, by omega⟩
    rw [← Finset.sum_sdiff hsubK]
    have hsdiff : (errBox (K + 1)).erase 0 \ (errBox K).erase 0 = errBox (K + 1) \ errBox K := by
      ext m; simp only [Finset.mem_sdiff, Finset.mem_erase, mem_errBox_iff]
      constructor
      · rintro ⟨⟨hne, h1⟩, h2⟩; exact ⟨h1, fun hk => h2 ⟨hne, hk⟩⟩
      · rintro ⟨h1, h2⟩
        have hne : m ≠ 0 := by intro h0; subst h0; apply h2; simp [intInfNorm3]
        exact ⟨⟨hne, h1⟩, fun ⟨_, hk⟩ => h2 hk⟩
    rw [hsdiff]
    have hterm : ∀ m ∈ errBox (K + 1) \ errBox K,
        (intSqNorm3 m)⁻¹ ≤ (((K : ℝ) + 1) ^ 2)⁻¹ := by
      intro m hm
      rw [Finset.mem_sdiff, mem_errBox_iff, mem_errBox_iff] at hm
      have hinf : intInfNorm3 m = K + 1 := by omega
      have hsq : ((K : ℝ) + 1) ^ 2 ≤ intSqNorm3 m := by
        have := intInfNorm3_sq_le_intSqNorm3 m; rw [hinf] at this; push_cast at this; exact this
      exact inv_anti₀ (by positivity) hsq
    have hsub : errBox K ⊆ errBox (K + 1) := by
      intro m hm; rw [mem_errBox_iff] at hm ⊢; omega
    have hdiff_sum : ∑ m ∈ errBox (K + 1) \ errBox K, (intSqNorm3 m)⁻¹ ≤ 26 := by
      calc ∑ m ∈ errBox (K + 1) \ errBox K, (intSqNorm3 m)⁻¹
          ≤ ∑ _m ∈ errBox (K + 1) \ errBox K, (((K : ℝ) + 1) ^ 2)⁻¹ := Finset.sum_le_sum hterm
        _ = ((errBox (K + 1) \ errBox K).card : ℝ) * (((K : ℝ) + 1) ^ 2)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 26 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_errBox, card_errBox]
            have hcard : ((2 * (K + 1) + 1) ^ 3 - (2 * K + 1) ^ 3 : ℕ) ≤ 26 * (K + 1) ^ 2 := by
              have hle : (2 * K + 1) ^ 3 ≤ (2 * (K + 1) + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
              zify [hle]
              have hcube : (2 * ((K : ℤ) + 1) + 1) ^ 3 - (2 * (K : ℤ) + 1) ^ 3
                  = 24 * ((K : ℤ) + 1) ^ 2 + 2 := by ring
              rw [hcube]
              have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
              nlinarith
            have hcr : (((2 * (K + 1) + 1) ^ 3 - (2 * K + 1) ^ 3 : ℕ) : ℝ)
                ≤ 26 * ((K : ℝ) + 1) ^ 2 := by exact_mod_cast hcard
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            exact hcr
    push_cast
    linarith

/-- **Lemma 5.2 (`lem:errorkernel`) (b)** (outer torus modes sum):
`∑_{m ∈ 𝒪, i, j} |∂^γ_x c^i_{x, κ, j}|² / |κ| ≤ C_E (r_L + d_L)`. -/
theorem lem_errorkernel_b {L : ℕ} (hL : 119 ≤ L) {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ m ∈ outerModes L, ∑ i : Fin 3, ∑ j : Fin 3,
        ‖derivTorusCoeff L γ x m i j‖ ^ 2 / ‖torusWavevec L m‖
      ≤ C_E * (rL L + dL L) := by
  have hpi := pi_pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hd_pos := dL_pos (by omega : 1 ≤ L)
  have hr_pos := rL_pos (by omega : 1 ≤ L)
  -- Pointwise bound per mode `m ∈ outerModes L`:
  have hmode : ∀ m ∈ outerModes L,
      ∑ i : Fin 3, ∑ j : Fin 3, ‖derivTorusCoeff L γ x m i j‖ ^ 2 / ‖torusWavevec L m‖
        ≤ 9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2) := by
    intro m hm
    have hm' := Finset.mem_erase.1 (Finset.mem_filter.1 hm).1
    have hκπ : ‖torusWavevec L m‖ < π := (mem_ballLatticeAll_iff_norm_lt_pi (by omega) m).1 hm'.2
    have hκpos : 0 < ‖torusWavevec L m‖ := by
      rw [norm_torusWavevec (by omega)]
      exact mul_pos (by positivity) (Real.sqrt_pos.2 (intSqNorm3_pos hm'.1))
    have hterm : ∀ i j : Fin 3,
        ‖derivTorusCoeff L γ x m i j‖ ^ 2 / ‖torusWavevec L m‖
          ≤ π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2) := by
      intro i j
      unfold derivTorusCoeff
      simp only [norm_mul, Complex.norm_real]
      have hunit : ‖Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)
          = (-(⟪torusWavevec L m, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hunit, mul_one]
      have hpre1 : ‖(√((L : ℝ) ^ 3))⁻¹‖ = (√((L : ℝ) ^ 3))⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpre2 : ‖(√(2 * ‖torusWavevec L m‖))⁻¹‖ = (√(2 * ‖torusWavevec L m‖))⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hpre1, hpre2]
      have hkpow := norm_kPow_le hγ hκπ.le
      have hpp : ‖Pperp (torusWavevec L m) j i‖ ≤ 1 := by
        simpa [Real.norm_eq_abs] using abs_Pperp_le_one (torusWavevec L m) j i
      have hprod : (√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹
            * ‖kPow γ (torusWavevec L m)‖ * ‖Pperp (torusWavevec L m) j i‖
          ≤ (√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * π ^ 2 * 1 := by
        have h1 := mul_le_mul_of_nonneg_left hkpow (by positivity : 0 ≤ (√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹)
        exact mul_le_mul h1 hpp (norm_nonneg _) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      have hdiv := div_le_div_of_nonneg_right hsq hκpos.le
      have hEq : ((√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * π ^ 2 * 1) ^ 2
            / ‖torusWavevec L m‖
          = π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2) := by
        rw [mul_one, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp
      exact hEq ▸ hdiv
    have h9 : 9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)
        = ∑ _i : Fin 3, ∑ _j : Fin 3, (π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)) := by
      simp; ring
    rw [h9]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  -- Split `outerModes L` into infrared `𝒪_ir = {0 < |κ| < r_L}` and boundary `𝒪_bd = {π - d_L ≤ |κ| < π}`.
  let O_ir := (outerModes L).filter (fun m => ‖torusWavevec L m‖ < rL L)
  let O_bd := (outerModes L).filter (fun m => π - dL L ≤ ‖torusWavevec L m‖)
  have hO_sub : outerModes L ⊆ O_ir ∪ O_bd := by
    intro m hm
    have hnot := (Finset.mem_filter.1 hm).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : ‖torusWavevec L m‖ < rL L
    · exact Or.inl ⟨hm, h1⟩
    · refine Or.inr ⟨hm, ?_⟩
      push Not at h1
      by_contra h2; push Not at h2
      exact hnot ⟨h1, by linarith⟩
  -- 1. Infrared part: `∑_{m ∈ O_ir} 1 / (L³ |κ|²) ≤ r_L`
  have hIR_sum : ∑ m ∈ O_ir, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2))
      ≤ 9 * π ^ 4 / 2 * rL L := by
    let K : ℕ := Nat.floor ((L : ℝ) * rL L / (2 * π))
    have hsub_box : O_ir ⊆ (errBox K).erase 0 := by
      intro m hm
      have hmO := (Finset.mem_filter.1 hm).1
      have hlt := (Finset.mem_filter.1 hm).2
      have hne := (Finset.mem_erase.1 (Finset.mem_filter.1 hmO).1).1
      refine Finset.mem_erase.2 ⟨hne, (mem_errBox_iff K m).2 ?_⟩
      have hinf_le : (intInfNorm3 m : ℝ) ≤ (L : ℝ) * rL L / (2 * π) := by
        have h1 : (intInfNorm3 m : ℝ) ≤ √(intSqNorm3 m) :=
          Real.le_sqrt_of_sq_le (intInfNorm3_sq_le_intSqNorm3 m)
        rw [norm_torusWavevec (by omega)] at hlt
        have h2 : √(intSqNorm3 m) < (L : ℝ) * rL L / (2 * π) := by
          rw [lt_div_iff₀ (by positivity)]
          have := mul_lt_mul_of_pos_left hlt hLpos
          have hEq : (L : ℝ) * (2 * π / (L : ℝ) * √(intSqNorm3 m)) = √(intSqNorm3 m) * (2 * π) := by
            field_simp
          linarith
        linarith
      exact Nat.le_floor hinf_le
    have hrew : ∀ m ∈ O_ir,
        9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)
          = (9 * π ^ 2 / (8 * (L : ℝ))) * (intSqNorm3 m)⁻¹ := by
      intro m hm
      have hne := (Finset.mem_erase.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).1).1
      have hsqpos := intSqNorm3_pos hne
      rw [norm_torusWavevec_sq]
      field_simp; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hsum_le : ∑ m ∈ O_ir, (intSqNorm3 m)⁻¹ ≤ 26 * (K : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun m _ _ => by unfold intSqNorm3; positivity)
        (sum_inv_intSqNorm3_errBox_le K)
    have hK_le : (K : ℝ) ≤ (L : ℝ) * rL L / (2 * π) := Nat.floor_le (by positivity)
    have hprod : (9 * π ^ 2 / (8 * (L : ℝ))) * (26 * ((L : ℝ) * rL L / (2 * π)))
        ≤ 9 * π ^ 4 / 2 * rL L := by
      have hEq : (9 * π ^ 2 / (8 * (L : ℝ))) * (26 * ((L : ℝ) * rL L / (2 * π)))
          = (9 * 13 * π / 8) * rL L := by field_simp; ring
      rw [hEq]
      apply mul_le_mul_of_nonneg_right _ hr_pos.le
      have hpi3 : (3 : ℝ) < π := pi_gt_three
      have hpi3_cube : (27 : ℝ) < π ^ 3 := by nlinarith
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hsum_le (by linarith)) (by positivity)) hprod
  -- 2. Boundary shell part: bound `#O_bd` by shell volume using unit cubes `m + [-1/2, 1/2)³`.
  have hBD_sum : ∑ m ∈ O_bd, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2))
      ≤ 5000 * dL L := by
    have hd_lt := dL_lt_pi_div_four hL
    have hterm : ∀ m ∈ O_bd,
        9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2) ≤ 18 * π ^ 2 / (L : ℝ) ^ 3 := by
      intro m hm
      have hge : π - dL L ≤ ‖torusWavevec L m‖ := (Finset.mem_filter.1 hm).2
      have hhalf : π / 2 ≤ ‖torusWavevec L m‖ := by linarith
      have hsq : (π / 2) ^ 2 ≤ ‖torusWavevec L m‖ ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
      have h1 : 9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)
          ≤ 9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * (π / 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hsq (by positivity))
      have hEq : 9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * (π / 2) ^ 2) = 18 * π ^ 2 / (L : ℝ) ^ 3 := by
        field_simp; ring
      exact hEq ▸ h1
    -- Count `#O_bd ≤ 24 * L²` via `torus_mode_density_bounds` or unit-cube shell volume!
    have hcard_bd : (O_bd.card : ℝ) ≤ 24 * (L : ℝ) ^ 2 := by
      -- For `m ∈ O_bd`, `(L/2 - √3/2) ≤ ‖m‖ < L/2`, so unit cube `m + [-1/2, 1/2)³`
      -- lies in `B(0, L/2 + √3/2) \ B(0, L/2 - √3)`.
      let uCube : (Fin 3 → ℤ) → Set (EuclideanSpace ℝ (Fin 3)) := fun m =>
        (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹'
          Set.univ.pi (fun i => Set.Ico ((m i : ℝ) - 1 / 2) ((m i : ℝ) + 1 / 2))
      have hmeas : ∀ m, MeasurableSet (uCube m) := fun m =>
        (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable
      have hvol1 : ∀ m, volume (uCube m) = 1 := fun m => by
        unfold uCube
        have hmp : MeasurePreserving (WithLp.equiv 2 (Fin 3 → ℝ)) volume volume :=
          PiLp.volume_preserving_ofLp (Fin 3)
        rw [hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
        change (MeasureTheory.Measure.pi fun _ : Fin 3 => (volume : MeasureTheory.Measure ℝ))
          (Set.univ.pi fun i => Set.Ico ((m i : ℝ) - 1 / 2) ((m i : ℝ) + 1 / 2)) = 1
        rw [MeasureTheory.Measure.pi_pi]
        simp [Real.volume_Ico]; norm_num
      have hdisj : Pairwise fun m1 m2 : Fin 3 → ℤ => Disjoint (uCube m1) (uCube m2) := by
        intro m1 m2 hne
        rw [Set.disjoint_left]; intro y hy1 hy2; apply hne; funext i
        have h1 := hy1 i (Set.mem_univ i); have h2 := hy2 i (Set.mem_univ i)
        simp only [Set.mem_Ico] at h1 h2
        have hlt1 : m1 i < m2 i + 1 := by exact_mod_cast (by linarith : (m1 i : ℝ) < (m2 i : ℝ) + 1)
        have hlt2 : m2 i < m1 i + 1 := by exact_mod_cast (by linarith : (m2 i : ℝ) < (m1 i : ℝ) + 1)
        omega
      set R_out : ℝ := (L : ℝ) / 2 + √3 / 2
      set R_in : ℝ := (L : ℝ) / 2 - √3
      have hL119 : (119 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hsqrt3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hRin_nn : 0 ≤ R_in := by simp only [R_in]; linarith
      have hsub_shell : (⋃ m ∈ O_bd, uCube m)
          ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R_out \ Metric.ball 0 R_in := by
        intro y hy
        rcases Set.mem_iUnion₂.1 hy with ⟨m, hm, hym⟩
        have hmO := (Finset.mem_filter.1 hm).1
        have hκ_ge := (Finset.mem_filter.1 hm).2
        have hκ_lt := (mem_ballLatticeAll_iff_norm_lt_pi (by omega) m).1
          (Finset.mem_erase.1 (Finset.mem_filter.1 hmO).1).2
        let mVec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (m i : ℝ)
        have hmVec_norm : ‖mVec‖ = √(intSqNorm3 m) := by
          have hsq : ‖mVec‖ ^ 2 = intSqNorm3 m := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [mVec, Fin.sum_univ_three, intSqNorm3]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        have hm_lt : ‖mVec‖ < (L : ℝ) / 2 := by
          rw [norm_torusWavevec (by omega), ← hmVec_norm] at hκ_lt
          have h1 := mul_lt_mul_of_pos_left hκ_lt hLpos
          have hEq : (L : ℝ) * (2 * π / (L : ℝ) * ‖mVec‖) = 2 * π * ‖mVec‖ := by field_simp
          rw [hEq] at h1
          nlinarith
        have hm_ge : (L : ℝ) / 2 - √3 / 2 ≤ ‖mVec‖ := by
          rw [norm_torusWavevec (by omega), ← hmVec_norm, dL] at hκ_ge
          have hmul := mul_le_mul_of_nonneg_left hκ_ge hLpos.le
          have hEq1 : (L : ℝ) * (π - √3 * π / (L : ℝ)) = 2 * π * ((L : ℝ) / 2 - √3 / 2) := by
            field_simp
          have hEq2 : (L : ℝ) * (2 * π / (L : ℝ) * ‖mVec‖) = 2 * π * ‖mVec‖ := by field_simp
          rw [hEq1, hEq2] at hmul
          exact le_of_mul_le_mul_left hmul (by positivity)
        have hdiff_le : ‖y - mVec‖ ≤ √3 / 2 := by
          have hsq : ‖y - mVec‖ ^ 2 ≤ (√3 / 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hc : ∀ i : Fin 3, ‖(y - mVec) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i => by
              have hi := hym i (Set.mem_univ i)
              simp only [Set.mem_Ico] at hi
              change (m i : ℝ) - 1 / 2 ≤ y i ∧ y i < (m i : ℝ) + 1 / 2 at hi
              have hs : (y - mVec) i = y i - (m i : ℝ) := rfl
              rw [hs, Real.norm_eq_abs, sq_abs]
              have habs : |y i - (m i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
              calc (y i - (m i : ℝ)) ^ 2 = |y i - (m i : ℝ)| ^ 2 := (sq_abs _).symm
                _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            calc ∑ i : Fin 3, ‖(y - mVec) i‖ ^ 2
                ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hc i
              _ = 3 / 4 := by norm_num
              _ = (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [norm_nonneg (y - mVec), Real.sqrt_nonneg 3]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          have := norm_add_le (y - mVec) mVec
          rw [sub_add_cancel] at this
          simp only [R_out]; linarith
        · rw [Metric.mem_ball, dist_zero_right, not_lt]
          have := norm_add_le (mVec - y) y
          rw [sub_add_cancel, norm_sub_rev] at this
          simp only [R_in]; linarith
      have hvol_u : volume (⋃ m ∈ O_bd, uCube m) = (O_bd.card : ENNReal) := by
        rw [MeasureTheory.measure_biUnion_finset]
        · simp [hvol1]
        · intro m1 _ m2 _ hne; exact hdisj hne
        · intro m _; exact hmeas m
      have hvol_sh : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R_out \ Metric.ball 0 R_in)
          = ENNReal.ofReal (4 * π / 3 * (R_out ^ 3 - R_in ^ 3)) := by
        have hsubB : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R_in
            ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R_out :=
          Metric.ball_subset_ball (by simp only [R_in, R_out]; linarith [Real.sqrt_nonneg 3])
        rw [MeasureTheory.measure_sdiff hsubB Metric.isOpen_ball.nullMeasurableSet
          (by rw [volume_ball_fin3' _ hRin_nn]; exact ENNReal.ofReal_ne_top),
          volume_ball_fin3' _ (by simp only [R_out]; positivity),
          volume_ball_fin3' _ hRin_nn, ← ENNReal.ofReal_sub _ (by positivity)]
        congr 1; ring
      have hle_enn : (O_bd.card : ENNReal) ≤ ENNReal.ofReal (4 * π / 3 * (R_out ^ 3 - R_in ^ 3)) := by
        rw [← hvol_u, ← hvol_sh]; exact measure_mono hsub_shell
      have hle_real : (O_bd.card : ℝ) ≤ 4 * π / 3 * (R_out ^ 3 - R_in ^ 3) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        have hdiff_nn : 0 ≤ R_out ^ 3 - R_in ^ 3 := by
          have : R_in ≤ R_out := by simp only [R_in, R_out]; linarith [Real.sqrt_nonneg 3]
          have := pow_le_pow_left₀ hRin_nn this 3; linarith
        rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
      have hcube_le : R_out ^ 3 - R_in ^ 3 ≤ 5 * (L : ℝ) ^ 2 := by
        have h1 : R_out ^ 3 - R_in ^ 3
            = 9 * √3 / 8 * (L : ℝ) ^ 2 - 27 / 8 * (L : ℝ) + 27 * √3 / 8 := by
          simp only [R_out, R_in]
          have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hcube3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hsq3]
          ring_nf
          rw [hsq3, hcube3]
          ring
        rw [h1]
        nlinarith
      have hpi4 : π < 3.15 := pi_lt_d2
      nlinarith
    calc ∑ m ∈ O_bd, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2))
        ≤ ∑ _m ∈ O_bd, (18 * π ^ 2 / (L : ℝ) ^ 3) := Finset.sum_le_sum hterm
      _ = (O_bd.card : ℝ) * (18 * π ^ 2 / (L : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * (L : ℝ) ^ 2) * (18 * π ^ 2 / (L : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard_bd (by positivity)
      _ = (432 * π / √3) * dL L := by
          unfold dL
          have hne : √3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
          field_simp; ring
      _ ≤ 5000 * dL L := by
          apply mul_le_mul_of_nonneg_right _ hd_pos.le
          have hpi4 : π < 3.15 := pi_lt_d2
          have hrt3 : (1 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  -- Combine `O_ir` and `O_bd`.
  calc ∑ m ∈ outerModes L, ∑ i : Fin 3, ∑ j : Fin 3,
          ‖derivTorusCoeff L γ x m i j‖ ^ 2 / ‖torusWavevec L m‖
      ≤ ∑ m ∈ outerModes L, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)) :=
        Finset.sum_le_sum hmode
    _ ≤ ∑ m ∈ O_ir ∪ O_bd, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hO_sub fun m _ _ => by positivity
    _ ≤ (∑ m ∈ O_ir, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)))
        + (∑ m ∈ O_bd, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2))) := by
        have h := Finset.sum_union_inter (s₁ := O_ir) (s₂ := O_bd)
          (f := fun m => 9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2))
        have hnn : 0 ≤ ∑ m ∈ O_ir ∩ O_bd, (9 * π ^ 4 / (2 * (L : ℝ) ^ 3 * ‖torusWavevec L m‖ ^ 2)) :=
          Finset.sum_nonneg fun m _ => by positivity
        linarith
    _ ≤ 9 * π ^ 4 / 2 * rL L + 5000 * dL L := add_le_add hIR_sum hBD_sum
    _ ≤ C_E * (rL L + dL L) := by
        unfold C_E
        have hpi4 : π < 3.15 := pi_lt_d2
        have hpi4_pow : π ^ 4 < 100 := by
          have : π ^ 2 < 10 := by nlinarith
          nlinarith
        nlinarith

/-- Vanishing of `ς(L, ρ₀) → 0` as `L → ∞` (`lem:errorkernel`, last sentence). -/
theorem errVarsigma_tendsto_zero (ρ0 : ℝ) :
    Filter.Tendsto (fun L : ℕ => errVarsigma L ρ0) Filter.atTop (nhds 0) := by
  -- Every term of `errVarsigma L ρ0` is `O(L^(-1/2))`!
  have hsqrt_tend : Filter.Tendsto (fun L : ℕ => (√(L : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun L : ℕ => √(L : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h1
  have hr_tend : Filter.Tendsto rL Filter.atTop (nhds 0) := hsqrt_tend
  have hinv_tend : Filter.Tendsto (fun L : ℕ => ((L : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd_tend : Filter.Tendsto dL Filter.atTop (nhds 0) := by
    unfold dL
    have : (fun L : ℕ => √3 * π / (L : ℝ)) = fun L : ℕ => (√3 * π) * ((L : ℝ))⁻¹ := by
      funext L; rw [div_eq_mul_inv]
    rw [this]
    simpa using hinv_tend.const_mul (√3 * π)
  have hd2_r_tend : Filter.Tendsto (fun L : ℕ => dL L ^ 2 * (rL L)⁻¹) Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ L : ℕ in Filter.atTop,
        dL L ^ 2 * (rL L)⁻¹ = (3 * π ^ 2) * ((L : ℝ))⁻¹ * (√(L : ℝ))⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
      unfold dL rL
      rw [inv_inv, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have hsq : √(L : ℝ) * √(L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
      have hne : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
      field_simp
      nlinarith [hsq]
    refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    simpa using ((hinv_tend.const_mul (3 * π ^ 2)).mul hsqrt_tend)
  unfold errVarsigma
  have heq : (fun L : ℕ => rL L + dL L + dL L ^ 2 * ((1 + ρ0) ^ 2 + (rL L)⁻¹))
      = fun L : ℕ => (rL L + dL L) + (dL L ^ 2 * (1 + ρ0) ^ 2 + dL L ^ 2 * (rL L)⁻¹) := by
    funext L; ring
  rw [heq]
  have h1 : Filter.Tendsto (fun L : ℕ => rL L + dL L) Filter.atTop (nhds 0) := by
    simpa using hr_tend.add hd_tend
  have h2 : Filter.Tendsto (fun L : ℕ => dL L ^ 2 * (1 + ρ0) ^ 2) Filter.atTop (nhds 0) := by
    simpa using (hd_tend.pow 2).mul_const ((1 + ρ0) ^ 2)
  simpa using h1.add (h2.add hd2_r_tend)

end PauliFierzUV.PaperI
