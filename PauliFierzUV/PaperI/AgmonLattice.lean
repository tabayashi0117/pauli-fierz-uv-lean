import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Paper I, Corollary 6.7 (`cor:hardy`) (a) and Lemma 7.6 (`lem:agmon`): 3D lattice sums & Agmon core

Paper I is arXiv:2610.34122. This file proves two self-contained 3D lattice sum estimates and
the frequency-space Cauchy–Schwarz inequality of Agmon's inequality on the reflection torus:

1. **Corollary 6.7 (`cor:hardy`) (a)**: `S(N) := ∑_{n ∈ ℕ³, 0 < |n|₂ ≤ N} |n|₂⁻² ≤ 7 N` for all
   `N ≥ 1`, and the resulting explicit bound on the constant `C_D`.
2. **Lemma 7.6 (`lem:agmon`)**:
   - Uniform summability and finiteness of
     `c₃ := sup_{X ≥ 1} ∑_{n ∈ ℤ³ \ {0}} X / (|n|² (X² + |n|²)) ≤ 78`, with `0 < c₃`.
   - The frequency-space Agmon Cauchy–Schwarz inequality: for any `s > 0` and coefficients
     `a : (Fin 3 → ℤ) → ℝ` (`a ≥ 0`, `a 0 = 0`) with finite `G := 8 s³ ∑ (π/s |n|)² a(n)²`
     and `D := 8 s³ ∑ (π/s |n|)⁴ a(n)²`, `a` is summable and
     `(∑' n, a n)² ≤ (c₃ / (4 π³)) √G √D`.
-/

open Finset Real

namespace PauliFierzUV.PaperI

/-! ### Part 1: Lattice sum `S(N) ≤ 7 N` for Corollary 6.7 (`cor:hardy`) (a) -/

/-- Squared Euclidean norm on `ℕ³`. -/
def natSqNorm3 (n : Fin 3 → ℕ) : ℕ :=
  n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2

/-- `ℓ^∞` norm on `ℕ³`. -/
def natInfNorm3 (n : Fin 3 → ℕ) : ℕ :=
  max (n 0) (max (n 1) (n 2))

private def natBox (k : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.range (k + 1))

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, h⟩
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

private lemma mem_natBox_iff (k : ℕ) (n : Fin 3 → ℕ) :
    n ∈ natBox k ↔ natInfNorm3 n ≤ k := by
  simp only [natBox, Fintype.mem_piFinset, Finset.mem_range, natInfNorm3, max_le_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    omega
  · rintro ⟨h0, h1, h2⟩ i
    rcases fin3_cases i with rfl | rfl | rfl <;> omega

private lemma card_natBox (k : ℕ) : (natBox k).card = (k + 1) ^ 3 := by
  simp [natBox, Fintype.card_piFinset, pow_three]

/-- The finite set `{n ∈ ℕ³ : 0 < |n|₂ ≤ N}` of Corollary `cor:hardy` (a). -/
def natBallPos (N : ℕ) : Finset (Fin 3 → ℕ) :=
  (natBox N).filter (fun n => 0 < natSqNorm3 n ∧ natSqNorm3 n ≤ N ^ 2)

/-- `S(N) := ∑_{n ∈ ℕ³, 0 < |n|₂ ≤ N} |n|₂⁻²` (Corollary `cor:hardy` (a)). -/
noncomputable def latticeSumSN (N : ℕ) : ℝ :=
  ∑ n ∈ natBallPos N, (1 : ℝ) / (natSqNorm3 n : ℝ)

private lemma natInfNorm3_sq_le_natSqNorm3 (n : Fin 3 → ℕ) :
    natInfNorm3 n ^ 2 ≤ natSqNorm3 n := by
  unfold natInfNorm3 natSqNorm3
  rcases le_total (n 1) (n 2) with h12 | h21
  · rw [max_eq_right h12]
    rcases le_total (n 0) (n 2) with h02 | h20
    · rw [max_eq_right h02]; omega
    · rw [max_eq_left h20]; omega
  · rw [max_eq_left h21]
    rcases le_total (n 0) (n 1) with h01 | h10
    · rw [max_eq_right h01]; omega
    · rw [max_eq_left h10]; omega

/-- **Corollary 6.7 (`cor:hardy`) (a)**: `S(N) ≤ 7 N` for all `N : ℕ` (`C_lat = 7`). -/
theorem latticeSumSN_le (N : ℕ) : latticeSumSN N ≤ 7 * (N : ℝ) := by
  have hsub : natBallPos N ⊆ (natBox N).erase 0 := by
    intro n hn
    rw [natBallPos, Finset.mem_filter] at hn
    refine Finset.mem_erase.mpr ⟨?_, hn.1⟩
    intro h0; subst h0
    simp [natSqNorm3] at hn
  have hterm : ∀ n ∈ (natBox N).erase 0,
      (1 : ℝ) / (natSqNorm3 n : ℝ) ≤ (1 : ℝ) / ((natInfNorm3 n : ℝ) ^ 2) := by
    intro n hn
    have hne : n ≠ 0 := (Finset.mem_erase.1 hn).1
    have hinf_pos : 0 < natInfNorm3 n := by
      by_contra h0
      have h0' : natInfNorm3 n = 0 := by omega
      apply hne; funext i
      have : natInfNorm3 n ≤ 0 := by omega
      unfold natInfNorm3 at this
      rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
    have hsq : ((natInfNorm3 n : ℝ) ^ 2) ≤ (natSqNorm3 n : ℝ) := by
      exact_mod_cast natInfNorm3_sq_le_natSqNorm3 n
    exact one_div_le_one_div_of_le (by positivity) hsq
  -- Inductive bound on `∑ n ∈ (natBox K).erase 0, 1 / (natInfNorm3 n)^2 ≤ 7 * K`
  have hbox : ∀ K : ℕ,
      ∑ n ∈ (natBox K).erase 0, (1 : ℝ) / ((natInfNorm3 n : ℝ) ^ 2) ≤ 7 * (K : ℝ) := by
    intro K
    induction K with
    | zero =>
      have hempty : (natBox 0).erase 0 = ∅ := by
        ext n
        simp only [Finset.mem_erase, mem_natBox_iff, Finset.notMem_empty, iff_false, not_and]
        intro hne hle
        apply hne; funext i; unfold natInfNorm3 at hle
        rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
      simp [hempty]
    | succ K ih =>
      have hsubK : (natBox K).erase 0 ⊆ (natBox (K + 1)).erase 0 := by
        intro n hn
        rw [Finset.mem_erase, mem_natBox_iff] at hn ⊢
        exact ⟨hn.1, by omega⟩
      rw [← Finset.sum_sdiff hsubK]
      have hsdiff_eq : (natBox (K + 1)).erase 0 \ (natBox K).erase 0 = natBox (K + 1) \ natBox K := by
        ext n
        simp only [Finset.mem_sdiff, Finset.mem_erase, mem_natBox_iff]
        constructor
        · rintro ⟨⟨hne, h1⟩, h2⟩
          exact ⟨h1, fun hk => h2 ⟨hne, hk⟩⟩
        · rintro ⟨h1, h2⟩
          have hne : n ≠ 0 := by intro h0; subst h0; apply h2; simp [natInfNorm3]
          exact ⟨⟨hne, h1⟩, fun ⟨_, hk⟩ => h2 hk⟩
      rw [hsdiff_eq]
      have hval : ∀ n ∈ natBox (K + 1) \ natBox K,
          (1 : ℝ) / ((natInfNorm3 n : ℝ) ^ 2) = 1 / (((K : ℝ) + 1) ^ 2) := by
        intro n hn
        rw [Finset.mem_sdiff, mem_natBox_iff, mem_natBox_iff] at hn
        have : natInfNorm3 n = K + 1 := by omega
        rw [this]; push_cast; rfl
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hsub_nat : natBox K ⊆ natBox (K + 1) := by
        intro n hn; rw [mem_natBox_iff] at hn ⊢; omega
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_nat, card_natBox, card_natBox]
      have hcard_le : ((K + 1 + 1) ^ 3 - (K + 1) ^ 3 : ℕ) ≤ 7 * (K + 1) ^ 2 := by
        have hle : (K + 1) ^ 3 ≤ (K + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        zify [hle]
        have hcube : ((K : ℤ) + 1 + 1) ^ 3 - ((K : ℤ) + 1) ^ 3
            = 3 * ((K : ℤ) + 1) ^ 2 + 3 * ((K : ℤ) + 1) + 1 := by ring
        nlinarith
      have hcard_r : (((K + 1 + 1) ^ 3 - (K + 1) ^ 3 : ℕ) : ℝ) ≤ 7 * ((K : ℝ) + 1) ^ 2 := by
        exact_mod_cast hcard_le
      have hshell : (((K + 1 + 1) ^ 3 - (K + 1) ^ 3 : ℕ) : ℝ) * (1 / ((K : ℝ) + 1) ^ 2) ≤ 7 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        exact hcard_r
      push_cast
      linarith
  calc latticeSumSN N
      ≤ ∑ n ∈ (natBox N).erase 0, (1 : ℝ) / (natSqNorm3 n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    _ ≤ ∑ n ∈ (natBox N).erase 0, (1 : ℝ) / ((natInfNorm3 n : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ ≤ 7 * (N : ℝ) := hbox N

/-- Explicit constant bound `4π + 12*(56/π² + 1/(6π)) ≤ 6 * 14` for Corollary `cor:hardy` (a)
with `C_lat = 7` (hence `C_D = 14` suffices for `s ≥ 2`, and `C_D = 14` also covers `s ≤ 2`
since `2 ρ_m = 2π/3 < 6 * 14`). -/
theorem cor_hardy_CD_bound :
    4 * π + 12 * (8 * 7 / π ^ 2 + 1 / (6 * π)) ≤ 6 * 14 := by
  have hpi := pi_pos
  have hpl : (3.14 : ℝ) < π := by linarith [pi_gt_d2]
  have hpu : π < (3.15 : ℝ) := by linarith [pi_lt_d2]
  have h1 : 8 * (7 : ℝ) / π ^ 2 ≤ 8 * 7 / (3.14 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hpl.le 2)
  have h2 : (1 : ℝ) / (6 * π) ≤ 1 / (6 * 3.14) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith [show 4 * (3.15 : ℝ) + 12 * (56 / (3.14 : ℝ) ^ 2 + 1 / (6 * 3.14)) ≤ 6 * 14 by norm_num]

/-! ### Part 2: 3D lattice sum `c₃ < ∞` and frequency-space Agmon bound (Lemma 7.6, `lem:agmon`) -/

/-- Squared Euclidean norm on `ℤ³`. -/
def intSqNorm3 (n : Fin 3 → ℤ) : ℝ :=
  (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2

/-- `ℓ^∞` norm on `ℤ³`. -/
def intInfNorm3 (n : Fin 3 → ℤ) : ℕ :=
  max (Int.natAbs (n 0)) (max (Int.natAbs (n 1)) (Int.natAbs (n 2)))

private def intBox (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(k : ℤ)) (k : ℤ))

private lemma mem_intBox_iff (k : ℕ) (n : Fin 3 → ℤ) :
    n ∈ intBox k ↔ intInfNorm3 n ≤ k := by
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc, intInfNorm3, max_le_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h0, h1, h2⟩ i
    rcases fin3_cases i with rfl | rfl | rfl <;> omega

private lemma card_intBox (k : ℕ) : (intBox k).card = (2 * k + 1) ^ 3 := by
  simp only [intBox, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
  have h : (((k : ℤ) + 1 - -(k : ℤ)).toNat) = 2 * k + 1 := by omega
  rw [h]; ring

lemma intInfNorm3_sq_le_intSqNorm3 (n : Fin 3 → ℤ) :
    ((intInfNorm3 n : ℝ) ^ 2) ≤ intSqNorm3 n := by
  have hcoord : ∀ i : Fin 3, ((Int.natAbs (n i) : ℝ) ^ 2) ≤ intSqNorm3 n := by
    intro i
    have hsq : ((Int.natAbs (n i) : ℝ) ^ 2) = (n i : ℝ) ^ 2 := by
      simp
    rw [hsq]; unfold intSqNorm3
    rcases fin3_cases i with rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ), sq_nonneg (n 2 : ℝ)]
  unfold intInfNorm3
  rcases le_total (Int.natAbs (n 1)) (Int.natAbs (n 2)) with h12 | h21
  · rw [max_eq_right h12]
    rcases le_total (Int.natAbs (n 0)) (Int.natAbs (n 2)) with h02 | h20
    · rw [max_eq_right h02]; exact hcoord 2
    · rw [max_eq_left h20]; exact hcoord 0
  · rw [max_eq_left h21]
    rcases le_total (Int.natAbs (n 0)) (Int.natAbs (n 1)) with h01 | h10
    · rw [max_eq_right h01]; exact hcoord 1
    · rw [max_eq_left h10]; exact hcoord 0

lemma intSqNorm3_pos {n : Fin 3 → ℤ} (hn : n ≠ 0) : 0 < intSqNorm3 n := by
  have hinf : 1 ≤ intInfNorm3 n := by
    by_contra h0
    apply hn; funext i; unfold intInfNorm3 at h0
    rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
  have h1 : (1 : ℝ) ≤ (intInfNorm3 n : ℝ) := by exact_mod_cast hinf
  have h2 := intInfNorm3_sq_le_intSqNorm3 n
  nlinarith

/-- Summand of `c₃` (`lem:agmon`): `X / (|n|² (X² + |n|²))` for `n ≠ 0`, `0` for `n = 0`. -/
noncomputable def agmonTerm (X : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  if n = 0 then 0 else X / (intSqNorm3 n * (X ^ 2 + intSqNorm3 n))

lemma agmonTerm_nonneg {X : ℝ} (hX : 0 ≤ X) (n : Fin 3 → ℤ) : 0 ≤ agmonTerm X n := by
  unfold agmonTerm
  split_ifs with h
  · exact le_rfl
  · have := intSqNorm3_pos h; positivity

private lemma agmon_box_sum_le {X : ℝ} (hX : 1 ≤ X) (K : ℕ) :
    ∑ n ∈ intBox K, agmonTerm X n ≤ 78 := by
  -- First bound by the `ℓ^∞` shell sum `∑_{k=1}^K 26 X / (X² + k²)`.
  have hshell : ∀ M : ℕ,
      ∑ n ∈ intBox M, agmonTerm X n ≤ ∑ k ∈ Icc 1 M, (26 * X / (X ^ 2 + (k : ℝ) ^ 2)) := by
    intro M
    induction M with
    | zero =>
      have h0 : intBox 0 = {0} := by
        ext n
        simp only [mem_intBox_iff, Finset.mem_singleton]
        constructor
        · intro h; funext i; unfold intInfNorm3 at h
          rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
        · rintro rfl; simp [intInfNorm3]
      simp [h0, agmonTerm]
    | succ M ih =>
      have hsub : intBox M ⊆ intBox (M + 1) := by
        intro n hn; rw [mem_intBox_iff] at hn ⊢; omega
      rw [← Finset.sum_sdiff hsub]
      have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hterm : ∀ n ∈ intBox (M + 1) \ intBox M,
          agmonTerm X n ≤ X / (((M : ℝ) + 1) ^ 2 * (X ^ 2 + ((M : ℝ) + 1) ^ 2)) := by
        intro n hn
        rw [Finset.mem_sdiff, mem_intBox_iff, mem_intBox_iff] at hn
        have hinf : intInfNorm3 n = M + 1 := by omega
        have hne : n ≠ 0 := by intro h0; subst h0; simp [intInfNorm3] at hinf
        unfold agmonTerm
        simp only [hne, ↓reduceIte]
        have hsq : ((M : ℝ) + 1) ^ 2 ≤ intSqNorm3 n := by
          have := intInfNorm3_sq_le_intSqNorm3 n
          rw [hinf] at this; push_cast at this; exact this
        have hden : ((M : ℝ) + 1) ^ 2 * (X ^ 2 + ((M : ℝ) + 1) ^ 2)
            ≤ intSqNorm3 n * (X ^ 2 + intSqNorm3 n) :=
          mul_le_mul hsq (by linarith) (by positivity) (by linarith [intSqNorm3_pos hne])
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
      have hdiff_sum : ∑ n ∈ intBox (M + 1) \ intBox M, agmonTerm X n
          ≤ 26 * X / (X ^ 2 + ((M : ℝ) + 1) ^ 2) := by
        calc ∑ n ∈ intBox (M + 1) \ intBox M, agmonTerm X n
            ≤ ∑ _n ∈ intBox (M + 1) \ intBox M,
                (X / (((M : ℝ) + 1) ^ 2 * (X ^ 2 + ((M : ℝ) + 1) ^ 2))) :=
              Finset.sum_le_sum hterm
          _ = ((intBox (M + 1) \ intBox M).card : ℝ)
                * (X / (((M : ℝ) + 1) ^ 2 * (X ^ 2 + ((M : ℝ) + 1) ^ 2))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 26 * X / (X ^ 2 + ((M : ℝ) + 1) ^ 2) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_intBox, card_intBox]
              have hcard_le : ((2 * (M + 1) + 1) ^ 3 - (2 * M + 1) ^ 3 : ℕ)
                  ≤ 26 * (M + 1) ^ 2 := by
                have hle : (2 * M + 1) ^ 3 ≤ (2 * (M + 1) + 1) ^ 3 :=
                  Nat.pow_le_pow_left (by omega) 3
                zify [hle]
                have hcube : (2 * ((M : ℤ) + 1) + 1) ^ 3 - (2 * (M : ℤ) + 1) ^ 3
                    = 24 * ((M : ℤ) + 1) ^ 2 + 2 := by ring
                rw [hcube]
                have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
                nlinarith
              have hcard_r : (((2 * (M + 1) + 1) ^ 3 - (2 * M + 1) ^ 3 : ℕ) : ℝ)
                  ≤ 26 * ((M : ℝ) + 1) ^ 2 := by exact_mod_cast hcard_le
              have hEq : 26 * ((M : ℝ) + 1) ^ 2
                  * (X / (((M : ℝ) + 1) ^ 2 * (X ^ 2 + ((M : ℝ) + 1) ^ 2)))
                  = 26 * X / (X ^ 2 + ((M : ℝ) + 1) ^ 2) := by
                have hne : ((M : ℝ) + 1) ^ 2 ≠ 0 := by positivity
                field_simp
              rw [← hEq]
              exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
      push_cast
      linarith
  -- Bound `∑_{k ∈ Icc 1 K} 26 X / (X² + k²) ≤ 26 + 52 = 78` by splitting at `m := Nat.floor X ≥ 1`.
  set m : ℕ := Nat.floor X with hmdef
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hX)
  have hm_le : (m : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX_lt : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
  have hpart1 : ∑ k ∈ Icc 1 (min K m), (26 * X / (X ^ 2 + (k : ℝ) ^ 2)) ≤ 26 := by
    have hterm : ∀ k ∈ Icc 1 (min K m), 26 * X / (X ^ 2 + (k : ℝ) ^ 2) ≤ 26 / X := by
      intro k _
      have hden : X ^ 2 ≤ X ^ 2 + (k : ℝ) ^ 2 := by nlinarith
      calc 26 * X / (X ^ 2 + (k : ℝ) ^ 2)
          ≤ 26 * X / X ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 26 / X := by field_simp
    calc ∑ k ∈ Icc 1 (min K m), (26 * X / (X ^ 2 + (k : ℝ) ^ 2))
        ≤ ∑ _k ∈ Icc 1 (min K m), (26 / X) := Finset.sum_le_sum hterm
      _ = ((min K m : ℕ) : ℝ) * (26 / X) := by simp [Nat.card_Icc]
      _ ≤ X * (26 / X) := by
          have : ((min K m : ℕ) : ℝ) ≤ X :=
            le_trans (by exact_mod_cast Nat.min_le_right K m) hm_le
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 26 := by field_simp
  have hpart2 : ∑ k ∈ Icc (m + 1) K, (26 * X / (X ^ 2 + (k : ℝ) ^ 2)) ≤ 52 := by
    have hterm : ∀ k ∈ Icc (m + 1) K,
        26 * X / (X ^ 2 + (k : ℝ) ^ 2) ≤ 26 * X * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk1ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have hk0ne : (k : ℝ) ≠ 0 := by linarith
      have hdiff : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp; ring
      rw [hdiff, mul_one_div]
      have hden : ((k : ℝ) - 1) * (k : ℝ) ≤ X ^ 2 + (k : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden
    have htele : ∑ k ∈ Icc (m + 1) K, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / (m : ℝ) := by
      by_cases hKm : K < m + 1
      · rw [Finset.Icc_eq_empty (by omega)]; simp
      · push Not at hKm
        have hsum : ∀ d : ℕ,
            ∑ k ∈ Icc (m + 1) (m + 1 + d), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))
              = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1 + (d : ℝ)) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hIcc : Icc (m + 1) (m + 1 + (d + 1))
                = insert (m + 1 + (d + 1)) (Icc (m + 1) (m + 1 + d)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            push_cast; ring
        have hEq := hsum (K - (m + 1))
        rw [show m + 1 + (K - (m + 1)) = K by omega] at hEq
        rw [hEq]
        have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1 + ((K - (m + 1) : ℕ) : ℝ)) := by positivity
        linarith
    have hXm : X / (m : ℝ) ≤ 2 := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [div_le_iff₀ hmpos]; linarith
    calc ∑ k ∈ Icc (m + 1) K, (26 * X / (X ^ 2 + (k : ℝ) ^ 2))
        ≤ ∑ k ∈ Icc (m + 1) K, (26 * X * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = 26 * X * ∑ k ∈ Icc (m + 1) K, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 26 * X * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 26 * (X / (m : ℝ)) := by ring
      _ ≤ 52 := by linarith
  have hsplit : ∑ k ∈ Icc 1 K, (26 * X / (X ^ 2 + (k : ℝ) ^ 2))
      = ∑ k ∈ Icc 1 (min K m), (26 * X / (X ^ 2 + (k : ℝ) ^ 2))
        + ∑ k ∈ Icc (m + 1) K, (26 * X / (X ^ 2 + (k : ℝ) ^ 2)) := by
    by_cases hKm : K ≤ m
    · have hem : Icc (m + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [Nat.min_eq_left hKm, hem, Finset.sum_empty, add_zero]
    · push Not at hKm
      rw [Nat.min_eq_right hKm.le]
      have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) K) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      have hunion : Icc 1 K = Icc 1 m ∪ Icc (m + 1) K := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
  linarith [hshell K]

/-- Summability of the Agmon 3D lattice series for every `X ≥ 1`. -/
theorem summable_agmonTerm {X : ℝ} (hX : 1 ≤ X) : Summable (agmonTerm X) := by
  refine summable_of_sum_le (c := 78) (fun n => agmonTerm_nonneg (by linarith) n) ?_
  intro F
  let K : ℕ := F.sup intInfNorm3
  have hsub : F ⊆ intBox K := fun n hn =>
    (mem_intBox_iff K n).2 (Finset.le_sup (f := intInfNorm3) hn)
  calc ∑ n ∈ F, agmonTerm X n
      ≤ ∑ n ∈ intBox K, agmonTerm X n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => agmonTerm_nonneg (by linarith) n
    _ ≤ 78 := agmon_box_sum_le hX K

theorem tsum_agmonTerm_le {X : ℝ} (hX : 1 ≤ X) : ∑' n : Fin 3 → ℤ, agmonTerm X n ≤ 78 := by
  refine (summable_agmonTerm hX).tsum_le_of_sum_le ?_
  intro F
  let K : ℕ := F.sup intInfNorm3
  have hsub : F ⊆ intBox K := fun n hn =>
    (mem_intBox_iff K n).2 (Finset.le_sup (f := intInfNorm3) hn)
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => agmonTerm_nonneg (by linarith) n)
    (agmon_box_sum_le hX K)

/-- The Agmon lattice constant `c₃ := sup_{X ≥ 1} ∑_{n ≠ 0} X / (|n|² (X² + |n|²))`
(`lem:agmon`). -/
noncomputable def agmonC3 : ℝ :=
  sSup (Set.image (fun X : ℝ => ∑' n : Fin 3 → ℤ, agmonTerm X n) (Set.Ici 1))

/-- The Agmon constant `C_A := c₃ / (4 π³)` (`lem:agmon`). -/
noncomputable def agmonCA : ℝ :=
  agmonC3 / (4 * π ^ 3)

theorem agmonC3_bddAbove :
    BddAbove (Set.image (fun X : ℝ => ∑' n : Fin 3 → ℤ, agmonTerm X n) (Set.Ici 1)) :=
  ⟨78, by rintro _ ⟨X, hX, rfl⟩; exact tsum_agmonTerm_le hX⟩

theorem tsum_agmonTerm_le_agmonC3 {X : ℝ} (hX : 1 ≤ X) :
    ∑' n : Fin 3 → ℤ, agmonTerm X n ≤ agmonC3 :=
  le_csSup agmonC3_bddAbove ⟨X, hX, rfl⟩

theorem agmonC3_pos : 0 < agmonC3 := by
  let e0 : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
  have he0 : e0 ≠ 0 := by intro h; have := congr_fun h 0; simp [e0] at this
  have hterm : 0 < agmonTerm 1 e0 := by
    unfold agmonTerm
    simp only [he0, ↓reduceIte]
    have hsq : intSqNorm3 e0 = 1 := by simp [intSqNorm3, e0]
    rw [hsq]; norm_num
  have hle1 : agmonTerm 1 e0 ≤ ∑' n : Fin 3 → ℤ, agmonTerm 1 n :=
    (summable_agmonTerm le_rfl).le_tsum e0 fun n _ => agmonTerm_nonneg (by norm_num) n
  exact lt_of_lt_of_le hterm (le_trans hle1 (tsum_agmonTerm_le_agmonC3 le_rfl))

theorem agmonC3_le : agmonC3 ≤ 78 := by
  apply csSup_le
  · exact ⟨_, 1, (le_rfl : (1 : ℝ) ≤ 1), rfl⟩
  · rintro _ ⟨X, hX, rfl⟩; exact tsum_agmonTerm_le hX

theorem agmonCA_pos : 0 < agmonCA := by
  unfold agmonCA; have := pi_pos; have := agmonC3_pos; positivity

/-- **Lemma 7.6 (`lem:agmon`), frequency-space Cauchy–Schwarz core**:
For any `s > 0` and nonnegative Fourier-coefficient norms `a : (Fin 3 → ℤ) → ℝ` with `a 0 = 0`,
finite gradient energy `G := 8 s³ ∑' n, ((π/s)² |n|²) a(n)²`, and finite Laplacian energy
`D := 8 s³ ∑' n, ((π/s)⁴ |n|⁴) a(n)²`, the sequence `a` is summable and
`(∑' n, a n)² ≤ C_A √G √D`. -/
theorem agmon_fourier_core {s : ℝ} (hs : 0 < s) (a : (Fin 3 → ℤ) → ℝ)
    (ha_nn : ∀ n, 0 ≤ a n) (ha0 : a 0 = 0)
    (hsum1 : Summable fun n => ((π / s) ^ 2 * intSqNorm3 n) * a n ^ 2)
    (hsum2 : Summable fun n => ((π / s) ^ 4 * intSqNorm3 n ^ 2) * a n ^ 2) :
    Summable a ∧
      (∑' n, a n) ^ 2
        ≤ agmonCA
          * √(8 * s ^ 3 * ∑' n, ((π / s) ^ 2 * intSqNorm3 n) * a n ^ 2)
          * √(8 * s ^ 3 * ∑' n, ((π / s) ^ 4 * intSqNorm3 n ^ 2) * a n ^ 2) := by
  have hpi := pi_pos
  set G : ℝ := 8 * s ^ 3 * ∑' n, ((π / s) ^ 2 * intSqNorm3 n) * a n ^ 2 with hGdef
  set D : ℝ := 8 * s ^ 3 * ∑' n, ((π / s) ^ 4 * intSqNorm3 n ^ 2) * a n ^ 2 with hDdef
  have hG_nn : 0 ≤ G := by
    rw [hGdef]; apply mul_nonneg (by positivity)
    exact tsum_nonneg fun n => mul_nonneg (by unfold intSqNorm3; positivity) (sq_nonneg _)
  have hD_nn : 0 ≤ D := by
    rw [hDdef]; apply mul_nonneg (by positivity)
    exact tsum_nonneg fun n => mul_nonneg (by positivity) (sq_nonneg _)
  -- Degenerate case `G = 0`: then `a n = 0` for all `n`.
  by_cases hG0 : G = 0
  · have ha_all : ∀ n, a n = 0 := by
      intro n
      by_cases hn : n = 0
      · rw [hn, ha0]
      · have htsum0 : ∑' m, ((π / s) ^ 2 * intSqNorm3 m) * a m ^ 2 = 0 := by
          have : 8 * s ^ 3 ≠ 0 := by positivity
          rw [hGdef] at hG0
          exact (mul_eq_zero.1 hG0).resolve_left this
        have hle := hsum1.le_tsum n fun m _ =>
          mul_nonneg (by unfold intSqNorm3; positivity) (sq_nonneg _)
        rw [htsum0] at hle
        have hpos : 0 < (π / s) ^ 2 * intSqNorm3 n := mul_pos (by positivity) (intSqNorm3_pos hn)
        have hsq0 : a n ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
        nlinarith [sq_nonneg (a n)]
    have ha_eq : a = 0 := funext ha_all
    rw [ha_eq]
    exact ⟨summable_zero, by simp [hG0]⟩
  · have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
    -- Show `(π/s)² G ≤ D`, hence `X := (√D / √G) * s / π ≥ 1`.
    have hDG : (π / s) ^ 2 * G ≤ D := by
      rw [hGdef, hDdef]
      have hmul : (π / s) ^ 2 * (8 * s ^ 3 * ∑' n, ((π / s) ^ 2 * intSqNorm3 n) * a n ^ 2)
          = 8 * s ^ 3 * ∑' n, ((π / s) ^ 4 * intSqNorm3 n) * a n ^ 2 := by
        rw [mul_left_comm, ← tsum_mul_left]
        congr 1; exact tsum_congr fun n => by ring
      rw [hmul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (hsum1.mul_left ((π / s) ^ 2) |>.congr fun n => by ring).tsum_le_tsum ?_ hsum2
      intro n
      by_cases hn : n = 0
      · simp [hn, ha0]
      · have h1 : (1 : ℝ) ≤ intSqNorm3 n := by
          have hinf : 1 ≤ intInfNorm3 n := by
            by_contra h0; apply hn; funext i; unfold intInfNorm3 at h0
            rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
          have h1' : (1 : ℝ) ≤ (intInfNorm3 n : ℝ) := by exact_mod_cast hinf
          nlinarith [intInfNorm3_sq_le_intSqNorm3 n]
        have hsq : intSqNorm3 n ≤ intSqNorm3 n ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)
    have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos (by positivity) hG_pos) hDG
    set μ : ℝ := D / G with hμdef
    have hμ_pos : 0 < μ := div_pos hD_pos hG_pos
    set X : ℝ := √μ * s / π with hXdef
    have hX1 : 1 ≤ X := by
      rw [hXdef, one_le_div hpi]
      have hsq : (π / s) ^ 2 ≤ μ := by rw [hμdef, le_div_iff₀ hG_pos]; exact hDG
      have hrt : π / s ≤ √μ := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have := mul_le_mul_of_nonneg_right hrt hs.le
      rwa [div_mul_cancel₀ _ hs.ne'] at this
    -- Key finite Cauchy–Schwarz bound for every `F : Finset (Fin 3 → ℤ)`:
    have hfin : ∀ F : Finset (Fin 3 → ℤ),
        (∑ n ∈ F, a n) ^ 2 ≤ agmonCA * √G * √D := by
      intro F
      -- Weighted CS: `(∑ a_n)² = (∑ (√w_n a_n) * (1/√w_n))² ≤ (∑ w_n a_n²) * (∑ 1/w_n)`
      let w : (Fin 3 → ℤ) → ℝ := fun n =>
        μ * ((π / s) ^ 2 * intSqNorm3 n) + (π / s) ^ 4 * intSqNorm3 n ^ 2
      have hCS : (∑ n ∈ F, a n) ^ 2
          ≤ (∑ n ∈ F, w n * a n ^ 2) * (∑ n ∈ F, if n = 0 then 0 else (w n)⁻¹) := by
        have hsplit : ∑ n ∈ F, a n
            = ∑ n ∈ F, (√(w n) * a n) * (if n = 0 then 0 else (√(w n))⁻¹) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hn : n = 0
          · simp [hn, ha0]
          · simp only [hn, ↓reduceIte]
            have hw : 0 < w n := by
              have := intSqNorm3_pos hn; simp only [w]; positivity
            have hsw : √(w n) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
            field_simp
        rw [hsplit]
        have hsq_le := Finset.sum_mul_sq_le_sq_mul_sq F
          (fun n => √(w n) * a n) (fun n => if n = 0 then 0 else (√(w n))⁻¹)
        refine le_trans hsq_le (le_of_eq ?_)
        congr 1
        · refine Finset.sum_congr rfl fun n _ => ?_
          have hwnn : 0 ≤ w n := by
            simp only [w]; unfold intSqNorm3; positivity
          rw [mul_pow, Real.sq_sqrt hwnn]
        · refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, inv_pow]
            rw [Real.sq_sqrt (by have := intSqNorm3_pos hn; simp only [w]; positivity)]
      -- Bound first factor `∑_{n ∈ F} w n * a n² ≤ (μ G + D) / (8 s³) = 2 D / (8 s³)`.
      have hF1 : ∑ n ∈ F, w n * a n ^ 2 ≤ (μ * G + D) / (8 * s ^ 3) := by
        have h1 : ∑ n ∈ F, w n * a n ^ 2
            = μ * ∑ n ∈ F, ((π / s) ^ 2 * intSqNorm3 n) * a n ^ 2
              + ∑ n ∈ F, ((π / s) ^ 4 * intSqNorm3 n ^ 2) * a n ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by simp only [w]; ring
        rw [h1]
        have hs1 : ∑ n ∈ F, ((π / s) ^ 2 * intSqNorm3 n) * a n ^ 2 ≤ G / (8 * s ^ 3) := by
          rw [hGdef, mul_div_cancel_left₀ _ (by positivity)]
          exact hsum1.sum_le_tsum F fun n _ =>
            mul_nonneg (by unfold intSqNorm3; positivity) (sq_nonneg _)
        have hs2 : ∑ n ∈ F, ((π / s) ^ 4 * intSqNorm3 n ^ 2) * a n ^ 2 ≤ D / (8 * s ^ 3) := by
          rw [hDdef, mul_div_cancel_left₀ _ (by positivity)]
          exact hsum2.sum_le_tsum F fun n _ => mul_nonneg (by positivity) (sq_nonneg _)
        have hμhs1 := mul_le_mul_of_nonneg_left hs1 hμ_pos.le
        rw [add_div, mul_div_assoc]; linarith
      -- Relate second factor to `agmonTerm X`:
      -- For `n ≠ 0`, `w n = (π/s)⁴ |n|² (X² + |n|²)`, so `(w n)⁻¹ = (s⁴ / (π⁴ X)) * agmonTerm X n`.
      have hF2 : (∑ n ∈ F, if n = 0 then (0 : ℝ) else (w n)⁻¹)
          ≤ (s ^ 4 / (π ^ 4 * X)) * agmonC3 := by
        have heq : ∀ n ∈ F, (if n = 0 then (0 : ℝ) else (w n)⁻¹)
            = (s ^ 4 / (π ^ 4 * X)) * agmonTerm X n := by
          intro n _
          by_cases hn : n = 0
          · simp [hn, agmonTerm]
          · simp only [hn, ↓reduceIte, agmonTerm]
            have hX2 : X ^ 2 = μ * s ^ 2 / π ^ 2 := by
              rw [hXdef, div_pow, mul_pow, Real.sq_sqrt hμ_pos.le]
            have hw_eq : w n = (π / s) ^ 4 * (intSqNorm3 n * (X ^ 2 + intSqNorm3 n)) := by
              simp only [w, hX2]; field_simp
            rw [hw_eq]
            have hsqpos := intSqNorm3_pos hn
            have hXpos : 0 < X := lt_of_lt_of_le one_pos hX1
            field_simp
        rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
        have hsum_le : ∑ n ∈ F, agmonTerm X n ≤ agmonC3 :=
          le_trans ((summable_agmonTerm hX1).sum_le_tsum F fun n _ => agmonTerm_nonneg (by linarith) n)
            (tsum_agmonTerm_le_agmonC3 hX1)
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      -- Combine: `((μ G + D) / (8 s³)) * (s⁴ / (π⁴ X) * c₃) = (c₃ / (4 π³)) √G √D`!
      have hprod_eq : ((μ * G + D) / (8 * s ^ 3)) * ((s ^ 4 / (π ^ 4 * X)) * agmonC3)
          = agmonCA * √G * √D := by
        have hμG : μ * G = D := by rw [hμdef, div_mul_cancel₀ _ hG_pos.ne']
        have hsqrtμ : √μ = √D / √G := by rw [hμdef, Real.sqrt_div hD_pos.le]
        have hXeq : X = √D / √G * s / π := by rw [hXdef, hsqrtμ]
        have hGsq : √G ^ 2 = G := Real.sq_sqrt hG_pos.le
        have hDsq : √D ^ 2 = D := Real.sq_sqrt hD_pos.le
        have hsG : 0 < √G := Real.sqrt_pos.2 hG_pos
        have hsD : 0 < √D := Real.sqrt_pos.2 hD_pos
        rw [hμG, hXeq, agmonCA]
        field_simp
        rw [hDsq]
        ring
      have hsum1_nn : 0 ≤ ∑ n ∈ F, w n * a n ^ 2 :=
        Finset.sum_nonneg fun n _ => mul_nonneg (by simp only [w]; unfold intSqNorm3; positivity) (sq_nonneg _)
      have hsum2_nn : 0 ≤ ∑ n ∈ F, if n = 0 then (0 : ℝ) else (w n)⁻¹ :=
        Finset.sum_nonneg fun n _ => by split_ifs; exact le_rfl; simp only [w]; unfold intSqNorm3; positivity
      calc (∑ n ∈ F, a n) ^ 2
          ≤ (∑ n ∈ F, w n * a n ^ 2) * (∑ n ∈ F, if n = 0 then 0 else (w n)⁻¹) := hCS
        _ ≤ ((μ * G + D) / (8 * s ^ 3)) * ((s ^ 4 / (π ^ 4 * X)) * agmonC3) :=
            mul_le_mul hF1 hF2 hsum2_nn (by positivity)
        _ = agmonCA * √G * √D := hprod_eq
    have hB_nn : 0 ≤ agmonCA * √G * √D := by
      have := agmonCA_pos; positivity
    have hfin_lin : ∀ F : Finset (Fin 3 → ℤ), ∑ n ∈ F, a n ≤ √(agmonCA * √G * √D) := by
      intro F
      have hnn : 0 ≤ ∑ n ∈ F, a n := Finset.sum_nonneg fun n _ => ha_nn n
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (hfin F)
    have hsum_a : Summable a := summable_of_sum_le ha_nn hfin_lin
    refine ⟨hsum_a, ?_⟩
    have htsum_le : ∑' n, a n ≤ √(agmonCA * √G * √D) := hsum_a.tsum_le_of_sum_le hfin_lin
    have htsum_nn : 0 ≤ ∑' n, a n := tsum_nonneg ha_nn
    calc (∑' n, a n) ^ 2
        ≤ (√(agmonCA * √G * √D)) ^ 2 := pow_le_pow_left₀ htsum_nn htsum_le 2
      _ = agmonCA * √G * √D := Real.sq_sqrt hB_nn

end PauliFierzUV.PaperI
