import PauliFierzUV.Foundations.Analysis.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Periodic Torus Fourier Analysis, Sobolev Norms, and 3D Agmon Inequality

Built directly on Mathlib's `UnitAddTorus (Fin d)` (`UnitAddTorus.mFourierBasis`,
`hasSum_sq_mFourierCoeff`, `hasSum_mFourier_series_of_summable`), we provide:
1. Scaled wavevectors `torusWavevec L m = (2π / L) • m` and squared frequency `torusFreqSq L m`.
2. Rescaled Fourier coefficients and Parseval identity on the torus `𝕋_L = (ℝ / Lℤ)^d`.
3. Periodic Sobolev seminorms `H¹` and `H²` via Fourier multipliers `|k_m|²` and `|k_m|⁴`,
   with the sharp torus Poincaré inequality `(2π / L)² ∑_{m ≠ 0} |c_m|² ≤ ∑_m |k_m|² |c_m|²`.
4. Explicit 3D lattice shell sums (`|S_k| ≤ 26 k²`, `∑_{k=1}^N |S_k|/k² ≤ 26 N`,
   `∑_{k > N} |S_k|/k⁴ ≤ 26 / N`) yielding:
   - The `H²(𝕋_L) ↪ C(𝕋_L)` Sobolev embedding (`summable_coeff_of_h2_cube3`, `torus_h2_sup_bound`),
   - The scale-invariant **3D Torus Agmon Inequality** (`torus_agmon_coeff_bound`,
     `torus_agmon_sup_bound`): for mean-zero `f ∈ C(𝕋_L)` with finite `H¹` and `H²` norms,
     `‖f‖_∞ ≤ (√26 + √52) / (2π)^{3/2} * ‖∇f‖_{L²(𝕋_L)}^{1/2} * ‖Δf‖_{L²(𝕋_L)}^{1/2}`.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate

namespace PauliFierzUV.Foundations.Analysis.Fourier

/-- Local Haar probability measure on `UnitAddCircle = ℝ / ℤ` (matching `AddCircleMulti`). -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### 1. Wavevectors, Lattice Frequencies, and Torus Parseval / Poincaré -/

/-- Squared Euclidean integer lattice norm `|m|² = ∑_i (m i)²` as a real number. -/
def intNormSq {d : ℕ} (m : Fin d → ℤ) : ℝ := ∑ i : Fin d, ((m i : ℝ)) ^ 2

lemma intNormSq_nonneg {d : ℕ} (m : Fin d → ℤ) : 0 ≤ intNormSq m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma intNormSq_eq_zero_iff {d : ℕ} (m : Fin d → ℤ) : intNormSq m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hi : ((m i : ℝ)) ^ 2 = 0 := by
      have hle : ((m i : ℝ)) ^ 2 ≤ intNormSq m :=
        Finset.single_le_sum (f := fun j : Fin d => ((m j : ℝ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg (m i : ℝ)]
    have hm0 : (m i : ℝ) = 0 := sq_eq_zero_iff.mp hi
    exact_mod_cast hm0
  · rintro rfl; simp [intNormSq]

lemma one_le_intNormSq_of_ne_zero {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    1 ≤ intNormSq m := by
  have hex : ∃ i : Fin d, m i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ ((m i : ℝ)) ^ 2 := by
    have habs : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
    have habsR : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast habs
    rw [← sq_abs (m i : ℝ)]
    nlinarith
  exact h1.trans (Finset.single_le_sum (f := fun j : Fin d => ((m j : ℝ)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Physical wavevector `k_m = (2π / L) m ∈ Vec d` on the torus `𝕋_L = (ℝ / Lℤ)^d`. -/
def torusWavevec {d : ℕ} (L : ℝ) (m : Fin d → ℤ) : Vec d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (2 * Real.pi / L) * (m i : ℝ)

/-- Squared physical wavevector norm `|k_m|² = (2π / L)² |m|²`. -/
def torusFreqSq {d : ℕ} (L : ℝ) (m : Fin d → ℤ) : ℝ :=
  (2 * Real.pi / L) ^ 2 * intNormSq m

lemma norm_sq_torusWavevec {d : ℕ} (L : ℝ) (m : Fin d → ℤ) :
    ‖torusWavevec L m‖ ^ 2 = torusFreqSq L m := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [torusWavevec, torusFreqSq, intNormSq, WithLp.equiv_symm_apply,
    Real.norm_eq_abs, sq_abs, mul_pow, Finset.mul_sum]

lemma torusFreqSq_nonneg {d : ℕ} (L : ℝ) (m : Fin d → ℤ) : 0 ≤ torusFreqSq L m :=
  mul_nonneg (sq_nonneg _) (intNormSq_nonneg m)

lemma torusFreqSq_ge_of_ne_zero {d : ℕ} {L : ℝ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    (2 * Real.pi / L) ^ 2 ≤ torusFreqSq L m := by
  unfold torusFreqSq
  calc (2 * Real.pi / L) ^ 2 = (2 * Real.pi / L) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (2 * Real.pi / L) ^ 2 * intNormSq m :=
        mul_le_mul_of_nonneg_left (one_le_intNormSq_of_ne_zero hm) (sq_nonneg _)

/-- **Sharp Torus Poincaré Inequality** in Fourier variables:
for any sequence `c : (Fin d → ℤ) → ℂ` with `c 0 = 0` and finite `H¹` seminorm,
`(2π / L)² ∑_m |c_m|² ≤ ∑_m |k_m|² |c_m|²`. -/
theorem torus_poincare_coeff {d : ℕ} {L : ℝ} (hL : 0 < L)
    (c : (Fin d → ℤ) → ℂ) (hc0 : c 0 = 0)
    (hH1 : Summable fun m => torusFreqSq L m * ‖c m‖ ^ 2) :
    Summable (fun m => ‖c m‖ ^ 2) ∧
      (2 * Real.pi / L) ^ 2 * ∑' m, ‖c m‖ ^ 2 ≤ ∑' m, torusFreqSq L m * ‖c m‖ ^ 2 := by
  have hfac_pos : 0 < (2 * Real.pi / L) ^ 2 := by positivity
  have hle : ∀ m, (2 * Real.pi / L) ^ 2 * ‖c m‖ ^ 2 ≤ torusFreqSq L m * ‖c m‖ ^ 2 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [hc0]
    · exact mul_le_mul_of_nonneg_right (torusFreqSq_ge_of_ne_zero hm) (sq_nonneg _)
  have hsum_scaled : Summable (fun m => (2 * Real.pi / L) ^ 2 * ‖c m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hle hH1
  have hsum : Summable (fun m => ‖c m‖ ^ 2) := by
    have := hsum_scaled.mul_left ((2 * Real.pi / L) ^ 2)⁻¹
    refine this.congr fun m => ?_
    field_simp [hfac_pos.ne']
  refine ⟨hsum, ?_⟩
  rw [← tsum_mul_left]
  exact hsum_scaled.tsum_le_tsum hle hH1

/-! ### 2. 3D Integer Lattice Shell Decomposition and Quantitative Bounds -/

/-- `L^∞` integer norm on `ℤ³`: `max(|m 0|, |m 1|, |m 2|) : ℕ`. -/
def intLinfNorm3 (m : Fin 3 → ℤ) : ℕ :=
  max (m 0).natAbs (max (m 1).natAbs (m 2).natAbs)

lemma intLinfNorm3_eq_zero_iff (m : Fin 3 → ℤ) : intLinfNorm3 m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hle : (m i).natAbs ≤ intLinfNorm3 m := by
      unfold intLinfNorm3
      fin_cases i <;> dsimp <;> omega
    exact Int.natAbs_eq_zero.mp (by omega)
  · rintro rfl; simp [intLinfNorm3]

lemma intLinfNorm3_sq_le_intNormSq (m : Fin 3 → ℤ) :
    ((intLinfNorm3 m : ℝ)) ^ 2 ≤ intNormSq m := by
  have heq : ∀ i : Fin 3, ((m i).natAbs : ℝ) ^ 2 = ((m i : ℝ)) ^ 2 := fun i => by
    rcases Int.natAbs_eq (m i) with h | h
    · have h' : (m i : ℝ) = ((m i).natAbs : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [h']
    · have h' : (m i : ℝ) = -((m i).natAbs : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [h']; ring
  have hcoord : ∀ i : Fin 3, ((m i).natAbs : ℝ) ^ 2 ≤ intNormSq m := fun i => by
    rw [heq i]
    exact Finset.single_le_sum (f := fun j : Fin 3 => ((m j : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold intLinfNorm3
  rcases max_cases (m 0).natAbs (max (m 1).natAbs (m 2).natAbs) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; exact hcoord 0
  · rw [hmax]
    rcases max_cases (m 1).natAbs (m 2).natAbs with ⟨hmax2, _⟩ | ⟨hmax2, _⟩
    · rw [hmax2]; exact hcoord 1
    · rw [hmax2]; exact hcoord 2

/-- The closed `L^∞` integer box `[-k, k]³ ⊆ ℤ³` as a `Finset`. -/
def intBox3 (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(k : ℤ)) (k : ℤ)

lemma mem_intBox3_iff {k : ℕ} {m : Fin 3 → ℤ} :
    m ∈ intBox3 k ↔ intLinfNorm3 m ≤ k := by
  simp only [intBox3, Fintype.mem_piFinset, Finset.mem_Icc, intLinfNorm3, max_le_iff]
  have hcoord : ∀ z : ℤ, -(k : ℤ) ≤ z ∧ z ≤ (k : ℤ) ↔ z.natAbs ≤ k := fun z => by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  constructor
  · intro h
    exact ⟨(hcoord (m 0)).mp (h 0), (hcoord (m 1)).mp (h 1), (hcoord (m 2)).mp (h 2)⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact (hcoord (m 0)).mpr h0
    · exact (hcoord (m 1)).mpr h1
    · exact (hcoord (m 2)).mpr h2

lemma card_intBox3 (k : ℕ) : (intBox3 k).card = (2 * k + 1) ^ 3 := by
  unfold intBox3
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- The `k`-th `L^∞` lattice shell `S_k = {m ∈ ℤ³ | intLinfNorm3 m = k}`. -/
def intShell3 (k : ℕ) : Finset (Fin 3 → ℤ) :=
  (intBox3 k).filter fun m => intLinfNorm3 m = k

lemma mem_intShell3_iff {k : ℕ} {m : Fin 3 → ℤ} :
    m ∈ intShell3 k ↔ intLinfNorm3 m = k := by
  simp only [intShell3, Finset.mem_filter, mem_intBox3_iff, and_iff_right_iff_imp]
  intro h; exact h.le

lemma card_intShell3_le {k : ℕ} (hk : 1 ≤ k) :
    ((intShell3 k).card : ℝ) ≤ 26 * (k : ℝ) ^ 2 := by
  have hdisj : Disjoint (intBox3 (k - 1)) (intShell3 k) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_intBox3_iff] at hm1
    rw [mem_intShell3_iff] at hm2
    omega
  have hsub : intBox3 (k - 1) ∪ intShell3 k ⊆ intBox3 k := by
    intro m hm
    rw [Finset.mem_union, mem_intBox3_iff, mem_intShell3_iff] at hm
    rw [mem_intBox3_iff]
    omega
  have hcard : (intBox3 (k - 1)).card + (intShell3 k).card ≤ (intBox3 k).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [card_intBox3, card_intBox3] at hcard
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hnat : (intShell3 (r + 1)).card ≤ 24 * (r + 1) ^ 2 + 2 := by
    have h1 : (2 * (r + 1) + 1) ^ 3 = (2 * r + 1) ^ 3 + (24 * (r + 1) ^ 2 + 2) := by ring
    simp only [Nat.add_sub_cancel] at hcard
    omega
  have hreal : ((intShell3 (r + 1)).card : ℝ) ≤ 24 * ((r + 1 : ℕ) : ℝ) ^ 2 + 2 := by
    exact_mod_cast hnat
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  nlinarith

/-- Sum of `|m|^{-2}` over `0 < ‖m‖_∞ ≤ N` is at most `26 N`. -/
lemma sum_inv_intNormSq_box_le (N : ℕ) :
    ∑ m ∈ (intBox3 N).erase 0, (intNormSq m)⁻¹ ≤ 26 * (N : ℝ) := by
  have hpart : (intBox3 N).erase 0 =
      (Finset.Icc 1 N).biUnion intShell3 := by
    ext m
    simp only [Finset.mem_erase, mem_intBox3_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_intShell3_iff]
    constructor
    · rintro ⟨hm0, hle⟩
      refine ⟨intLinfNorm3 m, ⟨?_, hle⟩, rfl⟩
      have hne : intLinfNorm3 m ≠ 0 := mt (intLinfNorm3_eq_zero_iff m).mp hm0
      omega
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨mt (intLinfNorm3_eq_zero_iff m).mpr (by omega), hkN⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) intShell3 := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_intShell3_iff] at hm1 hm2
    exact hne (hm1.symm.trans hm2)
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ intShell3 k, (intNormSq m)⁻¹
      ≤ ∑ k ∈ Finset.Icc 1 N, (26 : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        calc ∑ m ∈ intShell3 k, (intNormSq m)⁻¹
            ≤ ∑ _m ∈ intShell3 k, ((k : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmk : intLinfNorm3 m = k := mem_intShell3_iff.mp hm
              have hle := intLinfNorm3_sq_le_intNormSq m
              rw [hmk] at hle
              exact inv_anti₀ hkpos hle
          _ = ((intShell3 k).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by simp [Finset.sum_const]
          _ ≤ (26 * (k : ℝ) ^ 2) * ((k : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (card_intShell3_le hk1) (inv_nonneg.mpr hkpos.le)
          _ = 26 := by field_simp [hkpos.ne']
    _ = 26 * (N : ℝ) := by
        simp [Finset.sum_const, Nat.card_Icc]
        ring

/-- Telescoping bound `∑_{k = N + 1}^{M} 1 / k² ≤ 1 / N` for `N ≥ 1`. -/
lemma sum_inv_sq_tail_le {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ := by
  have hterm : ∀ k ∈ Finset.Icc (N + 1) M,
      ((k : ℝ) ^ 2)⁻¹ ≤ ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      rw [Nat.cast_sub this]; simp
    rw [hk_eq]
    have h1 : ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ = ((k : ℝ) * ((k : ℝ) - 1))⁻¹ := by
      field_simp [hk_pos.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [h1]
    exact inv_anti₀ (mul_pos hk_pos (by linarith)) (by nlinarith)
  calc ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.Icc (N + 1) M, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ ≤ (N : ℝ)⁻¹ := by
        rcases lt_or_ge M (N + 1) with hlt | hge
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          positivity
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
          clear hge hterm
          induction d with
          | zero =>
            simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
            linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ))]
          | succ d ih =>
            have hsplit : Finset.Icc (N + 1) (N + 1 + (d + 1)) =
                insert (N + 1 + (d + 1)) (Finset.Icc (N + 1) (N + 1 + d)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : N + 1 + (d + 1) ∉ Finset.Icc (N + 1) (N + 1 + d) := by
              simp only [Finset.mem_Icc]; omega
            -- Prove the exact telescoping sum formula instead: `= N⁻¹ - M⁻¹`!
            have htele : ∀ r : ℕ,
                ∑ k ∈ Finset.Icc (N + 1) (N + 1 + r), (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) =
                  (N : ℝ)⁻¹ - ((N + 1 + r : ℕ) : ℝ)⁻¹ := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                have hs : Finset.Icc (N + 1) (N + 1 + (r + 1)) =
                    insert (N + 1 + (r + 1)) (Finset.Icc (N + 1) (N + 1 + r)) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hn : N + 1 + (r + 1) ∉ Finset.Icc (N + 1) (N + 1 + r) := by
                  simp only [Finset.mem_Icc]; omega
                rw [hs, Finset.sum_insert hn, ihr]
                have hsub : N + 1 + (r + 1) - 1 = N + 1 + r := by omega
                rw [hsub]
                ring
            rw [htele (d + 1)]
            linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (N + 1 + (d + 1) : ℕ))]

/-- Sum of `|m|^{-4}` over any finite subset `F ⊆ {m ∈ ℤ³ | ‖m‖_∞ > N}` (`N ≥ 1`) is at most `26 / N`. -/
lemma sum_inv_intNormSq_sq_tail_le {N : ℕ} (hN : 1 ≤ N) (F : Finset (Fin 3 → ℤ))
    (hF : ∀ m ∈ F, N < intLinfNorm3 m) :
    ∑ m ∈ F, (intNormSq m ^ 2)⁻¹ ≤ 26 * (N : ℝ)⁻¹ := by
  let M : ℕ := F.sup intLinfNorm3
  have hsub : F ⊆ (Finset.Icc (N + 1) M).biUnion intShell3 := by
    intro m hm
    rw [Finset.mem_biUnion]
    refine ⟨intLinfNorm3 m, ?_, mem_intShell3_iff.mpr rfl⟩
    rw [Finset.mem_Icc]
    exact ⟨hF m hm, Finset.le_sup (f := intLinfNorm3) hm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (N + 1) M : Set ℕ) intShell3 := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_intShell3_iff] at hm1 hm2
    exact hne (hm1.symm.trans hm2)
  calc ∑ m ∈ F, (intNormSq m ^ 2)⁻¹
      ≤ ∑ m ∈ (Finset.Icc (N + 1) M).biUnion intShell3, (intNormSq m ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (sq_nonneg _)
    _ = ∑ k ∈ Finset.Icc (N + 1) M, ∑ m ∈ intShell3 k, (intNormSq m ^ 2)⁻¹ :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.Icc (N + 1) M, 26 * ((k : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
        calc ∑ m ∈ intShell3 k, (intNormSq m ^ 2)⁻¹
            ≤ ∑ _m ∈ intShell3 k, ((k : ℝ) ^ 4)⁻¹ := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmk : intLinfNorm3 m = k := mem_intShell3_iff.mp hm
              have hle := intLinfNorm3_sq_le_intNormSq m
              rw [hmk] at hle
              have hle4 : (k : ℝ) ^ 4 ≤ intNormSq m ^ 2 := by
                have hsq := pow_le_pow_left₀ (by positivity) hle 2
                linarith [show ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 by ring]
              exact inv_anti₀ hk4 hle4
          _ = ((intShell3 k).card : ℝ) * ((k : ℝ) ^ 4)⁻¹ := by simp [Finset.sum_const]
          _ ≤ (26 * (k : ℝ) ^ 2) * ((k : ℝ) ^ 4)⁻¹ :=
              mul_le_mul_of_nonneg_right (card_intShell3_le hk1) (inv_nonneg.mpr hk4.le)
          _ = 26 * ((k : ℝ) ^ 2)⁻¹ := by
              have hkne : (k : ℝ) ≠ 0 := by positivity
              field_simp [hkne]
    _ = 26 * ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 26 * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hN M) (by norm_num)

/-! ### 3. 3D Torus Agmon Inequality (`H¹ ∩ H² ↪ ℓ¹(ℤ³) ↪ C(𝕋_L)`) -/

/-- **3D Torus Agmon Inequality** in Fourier coefficients (scale-independent, mean-zero):
For any sequence `c : (Fin 3 → ℤ) → ℂ` with `c 0 = 0`,
`A := ∑' m, |m|² |c m|² < ∞` and `B := ∑' m, |m|⁴ |c m|² < ∞`,
the Fourier series is absolutely summable (`Summable c`) and satisfies
`∑' m, ‖c m‖ ≤ (√26 + √52) * A^{1/4} * B^{1/4}`. -/
theorem torus_agmon_coeff_bound (c : (Fin 3 → ℤ) → ℂ) (hc0 : c 0 = 0)
    (hH1 : Summable fun m => intNormSq m * ‖c m‖ ^ 2)
    (hH2 : Summable fun m => intNormSq m ^ 2 * ‖c m‖ ^ 2) :
    Summable (fun m => ‖c m‖) ∧
      ∑' m, ‖c m‖ ≤ (Real.sqrt 26 + Real.sqrt 52) *
        (∑' m, intNormSq m * ‖c m‖ ^ 2) ^ (1 / 4 : ℝ) *
        (∑' m, intNormSq m ^ 2 * ‖c m‖ ^ 2) ^ (1 / 4 : ℝ) := by
  set A : ℝ := ∑' m, intNormSq m * ‖c m‖ ^ 2
  set B : ℝ := ∑' m, intNormSq m ^ 2 * ‖c m‖ ^ 2
  have hA_nn : 0 ≤ A := tsum_nonneg fun m => mul_nonneg (intNormSq_nonneg m) (sq_nonneg _)
  have hB_nn : 0 ≤ B := tsum_nonneg fun m => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Step 1: For ANY `N ≥ 1` and ANY finite `F ⊆ ℤ³`, `∑_{m ∈ F} ‖c m‖ ≤ √(26 N) √A + √(26 / N) √B`
  have hfin_split : ∀ (N : ℕ), 1 ≤ N → ∀ F : Finset (Fin 3 → ℤ),
      ∑ m ∈ F, ‖c m‖ ≤ Real.sqrt (26 * (N : ℝ)) * Real.sqrt A +
        Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B := by
    intro N hN F
    let F_lo := (F.erase 0).filter fun m => intLinfNorm3 m ≤ N
    let F_hi := (F.erase 0).filter fun m => N < intLinfNorm3 m
    have hsplit : ∑ m ∈ F, ‖c m‖ = (∑ m ∈ F_lo, ‖c m‖) + ∑ m ∈ F_hi, ‖c m‖ := by
      have h0 : ∑ m ∈ F, ‖c m‖ = ∑ m ∈ F.erase 0, ‖c m‖ := by
        by_cases hmem : (0 : Fin 3 → ℤ) ∈ F
        · rw [← Finset.add_sum_erase F _ hmem, hc0, norm_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem hmem]
      rw [h0]
      have hdisj : Disjoint F_lo F_hi := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [F_lo, F_hi, Finset.mem_filter] at hm1 hm2
        omega
      have hunion : F_lo ∪ F_hi = F.erase 0 := by
        ext m
        simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (intLinfNorm3 m) N with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← hunion, Finset.sum_union hdisj]
    -- Low-frequency Cauchy–Schwarz
    have hlo : ∑ m ∈ F_lo, ‖c m‖ ≤ Real.sqrt (26 * (N : ℝ)) * Real.sqrt A := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F_lo
        (fun m => Real.sqrt (intNormSq m)⁻¹)
        (fun m => Real.sqrt (intNormSq m) * ‖c m‖)
      have hprod : ∑ m ∈ F_lo, Real.sqrt (intNormSq m)⁻¹ * (Real.sqrt (intNormSq m) * ‖c m‖) =
          ∑ m ∈ F_lo, ‖c m‖ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1
        have hpos : 0 < intNormSq m := lt_of_lt_of_le zero_lt_one (one_le_intNormSq_of_ne_zero hm0)
        rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
          Real.sqrt_one, one_mul]
      rw [hprod] at hcs
      have h1 : ∑ m ∈ F_lo, (Real.sqrt (intNormSq m)⁻¹) ^ 2 ≤ 26 * (N : ℝ) := by
        have hsub : F_lo ⊆ (intBox3 N).erase 0 := by
          intro m hm
          simp only [F_lo, Finset.mem_filter, Finset.mem_erase] at hm
          exact Finset.mem_erase.mpr ⟨hm.1.1, mem_intBox3_iff.mpr hm.2⟩
        calc ∑ m ∈ F_lo, (Real.sqrt (intNormSq m)⁻¹) ^ 2
            = ∑ m ∈ F_lo, (intNormSq m)⁻¹ :=
              Finset.sum_congr rfl fun m _ => Real.sq_sqrt (inv_nonneg.mpr (intNormSq_nonneg m))
          _ ≤ ∑ m ∈ (intBox3 N).erase 0, (intNormSq m)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (intNormSq_nonneg _)
          _ ≤ 26 * (N : ℝ) := sum_inv_intNormSq_box_le N
      have h2 : ∑ m ∈ F_lo, (Real.sqrt (intNormSq m) * ‖c m‖) ^ 2 ≤ A := by
        have heq : ∑ m ∈ F_lo, (Real.sqrt (intNormSq m) * ‖c m‖) ^ 2 =
            ∑ m ∈ F_lo, intNormSq m * ‖c m‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ => by
            rw [mul_pow, Real.sq_sqrt (intNormSq_nonneg m)]
        rw [heq]
        exact hH1.sum_le_tsum F_lo fun m _ => mul_nonneg (intNormSq_nonneg m) (sq_nonneg _)
      have hsq : (∑ m ∈ F_lo, ‖c m‖) ^ 2 ≤ (Real.sqrt (26 * (N : ℝ)) * Real.sqrt A) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hA_nn]
        exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have h1_nn : 0 ≤ ∑ m ∈ F_lo, ‖c m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2_nn : 0 ≤ Real.sqrt (26 * (N : ℝ)) * Real.sqrt A := by positivity
      nlinarith
    -- High-frequency Cauchy–Schwarz
    have hhi : ∑ m ∈ F_hi, ‖c m‖ ≤ Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F_hi
        (fun m => (intNormSq m)⁻¹)
        (fun m => intNormSq m * ‖c m‖)
      have hprod : ∑ m ∈ F_hi, (intNormSq m)⁻¹ * (intNormSq m * ‖c m‖) = ∑ m ∈ F_hi, ‖c m‖ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1
        have hpos : 0 < intNormSq m := lt_of_lt_of_le zero_lt_one (one_le_intNormSq_of_ne_zero hm0)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      rw [hprod] at hcs
      have h1 : ∑ m ∈ F_hi, ((intNormSq m)⁻¹) ^ 2 ≤ 26 * (N : ℝ)⁻¹ := by
        have heq : ∑ m ∈ F_hi, ((intNormSq m)⁻¹) ^ 2 = ∑ m ∈ F_hi, (intNormSq m ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun _ _ => inv_pow _ 2
        rw [heq]
        exact sum_inv_intNormSq_sq_tail_le hN F_hi fun m hm => (Finset.mem_filter.mp hm).2
      have h2 : ∑ m ∈ F_hi, (intNormSq m * ‖c m‖) ^ 2 ≤ B := by
        have heq : ∑ m ∈ F_hi, (intNormSq m * ‖c m‖) ^ 2 = ∑ m ∈ F_hi, intNormSq m ^ 2 * ‖c m‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
        rw [heq]
        exact hH2.sum_le_tsum F_hi fun m _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq : (∑ m ∈ F_hi, ‖c m‖) ^ 2 ≤ (Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB_nn]
        exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have h1_nn : 0 ≤ ∑ m ∈ F_hi, ‖c m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2_nn : 0 ≤ Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B := by positivity
      nlinarith
    linarith
  -- Step 2: Summability from `N = 1`
  have hsumm : Summable fun m => ‖c m‖ :=
    summable_of_sum_le (fun _ => norm_nonneg _) fun F => hfin_split 1 le_rfl F
  refine ⟨hsumm, ?_⟩
  -- Step 3: Optimize `N`! If `A = 0`, then `c = 0` and both sides are `0`.
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hc_zero : ∀ m, c m = 0 := by
      intro m
      by_cases hm : m = 0
      · subst hm; exact hc0
      · have hle : intNormSq m * ‖c m‖ ^ 2 ≤ A :=
          hH1.le_tsum m fun k _ => mul_nonneg (intNormSq_nonneg k) (sq_nonneg _)
        have hpos : 0 < intNormSq m := lt_of_lt_of_le zero_lt_one (one_le_intNormSq_of_ne_zero hm)
        have hsq0 : ‖c m‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c m‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    simp [hc_zero]
    positivity
  · -- When `A > 0`, `A ≤ B` (since `|m|² ≥ 1` for `m ≠ 0`), so `r = √(B / A) ≥ 1`.
    have hAB : A ≤ B := by
      refine hH1.tsum_le_tsum (fun m => ?_) hH2
      by_cases hm : m = 0
      · subst hm; simp [hc0]
      · have h1 := one_le_intNormSq_of_ne_zero hm
        have hsq : intNormSq m ≤ intNormSq m ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hBpos : 0 < B := lt_of_lt_of_le hApos hAB
    set r : ℝ := Real.sqrt (B / A)
    have hr1 : 1 ≤ r := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt ((one_le_div hApos).mpr hAB)
    set N : ℕ := Nat.floor r
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
      rw [h0] at hlt
      norm_num at hlt
      linarith)
    have hN_le : (N : ℝ) ≤ r := Nat.floor_le (by positivity)
    have hr_le : r ≤ 2 * (N : ℝ) := by
      have hlt : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hbound : ∑' m, ‖c m‖ ≤ Real.sqrt (26 * (N : ℝ)) * Real.sqrt A +
        Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B :=
      hsumm.tsum_le_of_sum_le fun F => hfin_split N hN1 F
    have hpow_AB : Real.sqrt r * Real.sqrt A = A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
      have h1 : Real.sqrt r * Real.sqrt A = ((B / A) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) := by
        simp only [r, Real.sqrt_eq_rpow]
      rw [h1, ← Real.rpow_mul (by positivity), Real.div_rpow hBpos.le hApos.le]
      have hq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hq]
      have hA_split : A ^ (1 / 2 : ℝ) = A ^ (1 / 4 : ℝ) * A ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hApos]; norm_num
      rw [hA_split]
      have hA14_ne : A ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hApos _).ne'
      field_simp [hA14_ne]
    have hpow_BA : Real.sqrt r⁻¹ * Real.sqrt B = A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
      have h1 : Real.sqrt r⁻¹ * Real.sqrt B = ((B / A) ^ (1 / 2 : ℝ))⁻¹ ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
        simp only [r, Real.sqrt_eq_rpow]
      rw [h1, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
        Real.div_rpow hBpos.le hApos.le]
      have hq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hq, inv_div]
      have hB_split : B ^ (1 / 2 : ℝ) = B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hBpos]; norm_num
      rw [hB_split]
      have hB14_ne : B ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBpos _).ne'
      field_simp [hB14_ne]
    have hterm1 : Real.sqrt (26 * (N : ℝ)) * Real.sqrt A ≤
        Real.sqrt 26 * (A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), mul_assoc, ← hpow_AB]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hN_le) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    have hterm2 : Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B ≤
        Real.sqrt 52 * (A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by
      have hinv_le : (N : ℝ)⁻¹ ≤ 2 * r⁻¹ := by
        have hrpos : 0 < r := by linarith
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        rw [inv_le_iff_one_le_mul₀' hNpos]
        have : (N : ℝ) * (2 * r⁻¹) = (2 * (N : ℝ)) / r := by ring
        rw [this, one_le_div hrpos]
        exact hr_le
      have h52 : 26 * (N : ℝ)⁻¹ ≤ 52 * r⁻¹ := by linarith
      calc Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B
          ≤ Real.sqrt (52 * r⁻¹) * Real.sqrt B :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h52) (Real.sqrt_nonneg _)
        _ = Real.sqrt 52 * (Real.sqrt r⁻¹ * Real.sqrt B) := by
            rw [Real.sqrt_mul (by norm_num), mul_assoc]
        _ = Real.sqrt 52 * (A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by rw [hpow_BA]
    calc ∑' m, ‖c m‖
        ≤ Real.sqrt (26 * (N : ℝ)) * Real.sqrt A + Real.sqrt (26 * (N : ℝ)⁻¹) * Real.sqrt B := hbound
      _ ≤ Real.sqrt 26 * (A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) +
          Real.sqrt 52 * (A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := add_le_add hterm1 hterm2
      _ = (Real.sqrt 26 + Real.sqrt 52) * A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by ring

/-- Pointwise uniform Agmon bound for any continuous function `f : C(UnitAddTorus (Fin 3), ℂ)`
with zero mean `mFourierCoeff f 0 = 0` and finite `H¹`/`H²` Fourier seminorms. -/
theorem torus_agmon_sup_bound (f : C(UnitAddTorus (Fin 3), ℂ))
    (hmean : UnitAddTorus.mFourierCoeff f 0 = 0)
    (hH1 : Summable fun m => intNormSq m * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2)
    (hH2 : Summable fun m => intNormSq m ^ 2 * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2)
    (x : UnitAddTorus (Fin 3)) :
    ‖f x‖ ≤ (Real.sqrt 26 + Real.sqrt 52) *
      (∑' m, intNormSq m * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) ^ (1 / 4 : ℝ) *
      (∑' m, intNormSq m ^ 2 * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) ^ (1 / 4 : ℝ) := by
  obtain ⟨hsumm_norm, hagmon⟩ :=
    torus_agmon_coeff_bound (UnitAddTorus.mFourierCoeff f) hmean hH1 hH2
  have hsumm : Summable (UnitAddTorus.mFourierCoeff f) := hsumm_norm.of_norm
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumm x
  have hnorm_le : ‖f x‖ ≤ ∑' m, ‖UnitAddTorus.mFourierCoeff f m‖ := by
    rw [← hseries.tsum_eq]
    have hsmul_summ : Summable fun m => ‖UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourier m x‖ := by
      refine hsumm_norm.congr fun m => ?_
      have hm1 : ‖UnitAddTorus.mFourier m x‖ = 1 := by
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
          Circle.norm_coe, Finset.prod_const_one]
      rw [norm_smul, hm1, mul_one]
    calc ‖∑' m, UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourier m x‖
        ≤ ∑' m, ‖UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourier m x‖ :=
          norm_tsum_le_tsum_norm hsmul_summ
      _ = ∑' m, ‖UnitAddTorus.mFourierCoeff f m‖ := by
          congr 1; ext m
          have hm1 : ‖UnitAddTorus.mFourier m x‖ = 1 := by
            simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
              Circle.norm_coe, Finset.prod_const_one]
          rw [norm_smul, hm1, mul_one]
  exact hnorm_le.trans hagmon

end PauliFierzUV.Foundations.Analysis.Fourier
