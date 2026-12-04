import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Order.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper I, Sections 4.1 and 6.1: Torus mode density (`eq:rhom-torus`) and cube weight bound (`C_w = 43`)

Paper I is arXiv:2610.34122. This file proves two self-contained geometric estimates on the
3-dimensional torus `𝕋_L = (ℝ / Lℤ)³`:

1. **Section 6.1 (`C_w := 43`)**: For any box partitioned into cubes `Q` of side `s > 0`
   (fitting inside `𝕋_L`, i.e. `m_i * s ≤ L` in each coordinate) and any point `z ∈ ℝ³`, the
   torus-distance weights `w_Q(z) := (1 + dist_{𝕋_L}(z, Q) / s)^(-4)` satisfy
   `∑_Q w_Q(z) ≤ 43` (uniformly in `L`, `s`, `z`, and the box size), hence
   `θ(z) := θ₀ ∑_Q w_Q(z) / 43 ≤ θ₀`.
2. **Section 4.1 (`eq:rhom-torus`)**: For every integer `L ≥ 4`, with
   `N_L := #{m ∈ ℤ³ \ {0} : ‖m‖₂ < L / 2}` and `ρ_m^{𝕋_L} := 2 N_L / L³`,
   `(π / 3) (1 - √3 / L)³ - 2 / L³ ≤ ρ_m^{𝕋_L} ≤ (π / 3) (1 + √3 / L)³ < π`.
-/

open Finset Real MeasureTheory

namespace PauliFierzUV.PaperI

/-! ### Part 1: 1D torus distance and the cube-weight sum bound `C_w = 43` -/

/-- The canonical representative of `x` modulo `L` in `[-L/2, L/2)`. -/
noncomputable def wrapMod (L x : ℝ) : ℝ :=
  x - (⌊x / L + 1 / 2⌋ : ℤ) * L

lemma wrapMod_mem {L : ℝ} (hL : 0 < L) (x : ℝ) :
    -(L / 2) ≤ wrapMod L x ∧ wrapMod L x < L / 2 := by
  unfold wrapMod
  have h1 : (⌊x / L + 1 / 2⌋ : ℝ) ≤ x / L + 1 / 2 := Int.floor_le _
  have h2 : x / L + 1 / 2 < (⌊x / L + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (⌊x / L + 1 / 2⌋ : ℝ) * L ≤ (x / L + 1 / 2) * L :=
    mul_le_mul_of_nonneg_right h1 hL.le
  have h2' : (x / L + 1 / 2) * L < ((⌊x / L + 1 / 2⌋ : ℝ) + 1) * L :=
    mul_lt_mul_of_pos_right h2 hL
  have hx : (x / L + 1 / 2) * L = x + L / 2 := by field_simp
  rw [hx] at h1' h2'
  constructor <;> linarith

/-- 1D distance on `ℝ / Lℤ`: `|wrapMod L (a - b)| = min_{m ∈ ℤ} |a - b - m L|`. -/
noncomputable def torusDist1D (L a b : ℝ) : ℝ :=
  |wrapMod L (a - b)|

lemma torusDist1D_nonneg (L a b : ℝ) : 0 ≤ torusDist1D L a b := abs_nonneg _

lemma torusDist1D_le_abs_sub_mul {L : ℝ} (hL : 0 < L) (a b : ℝ) (m : ℤ) :
    torusDist1D L a b ≤ |a - b - (m : ℝ) * L| := by
  unfold torusDist1D
  obtain ⟨hl, hu⟩ := wrapMod_mem hL (a - b)
  set n : ℤ := ⌊(a - b) / L + 1 / 2⌋ with hn
  set w : ℝ := wrapMod L (a - b) with hw
  have hab : a - b - (m : ℝ) * L = w + ((n - m : ℤ) : ℝ) * L := by
    simp only [hw, wrapMod, hn, Int.cast_sub]; ring
  rw [hab]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h1 : (1 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast Int.sub_pos.mpr hlt
    have hL1 : L ≤ ((n - m : ℤ) : ℝ) * L := by nlinarith
    have hw_abs : |w| ≤ L / 2 := abs_le.mpr ⟨hl, hu.le⟩
    have hpos : L / 2 ≤ w + ((n - m : ℤ) : ℝ) * L := by linarith
    exact le_trans hw_abs (le_trans hpos (le_abs_self _))
  · simp
  · have h1 : ((n - m : ℤ) : ℝ) ≤ -1 := by
      have : n - m ≤ -1 := by omega
      exact_mod_cast this
    have hL1 : ((n - m : ℤ) : ℝ) * L ≤ -L := by nlinarith
    have hw_abs : |w| ≤ L / 2 := abs_le.mpr ⟨hl, hu.le⟩
    have hneg : w + ((n - m : ℤ) : ℝ) * L ≤ -(L / 2) := by linarith
    have : L / 2 ≤ |w + ((n - m : ℤ) : ℝ) * L| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact le_trans hw_abs this

lemma torusDist1D_le_abs_sub {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    torusDist1D L a b ≤ |a - b| := by
  simpa using torusDist1D_le_abs_sub_mul hL a b 0

lemma torusDist1D_symm {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    torusDist1D L a b = torusDist1D L b a := by
  have hle : ∀ x y : ℝ, torusDist1D L x y ≤ torusDist1D L y x := by
    intro x y
    set n : ℤ := ⌊(y - x) / L + 1 / 2⌋
    have h1 := torusDist1D_le_abs_sub_mul hL x y (-n)
    have h2 : |x - y - ((-n : ℤ) : ℝ) * L| = |wrapMod L (y - x)| := by
      rw [← abs_neg]; congr 1; simp only [wrapMod, Int.cast_neg, n]; ring
    rw [h2] at h1
    exact h1
  exact le_antisymm (hle a b) (hle b a)

lemma torusDist1D_triangle {L : ℝ} (hL : 0 < L) (a b c : ℝ) :
    torusDist1D L a c ≤ torusDist1D L a b + torusDist1D L b c := by
  set n1 : ℤ := ⌊(a - b) / L + 1 / 2⌋
  set n2 : ℤ := ⌊(b - c) / L + 1 / 2⌋
  have h1 := torusDist1D_le_abs_sub_mul hL a c (n1 + n2)
  have heq : a - c - ((n1 + n2 : ℤ) : ℝ) * L = wrapMod L (a - b) + wrapMod L (b - c) := by
    simp only [wrapMod, Int.cast_add]; ring
  rw [heq] at h1
  exact le_trans h1 (abs_add_le _ _)

/-- 1D distance from `z` to the arc `[c, c + s]` in `ℝ / Lℤ`. -/
noncomputable def torusArcDist1D (L z c s : ℝ) : ℝ :=
  sInf (Set.image (fun y => torusDist1D L z y) (Set.Icc c (c + s)))

lemma torusArcDist1D_nonneg {L z c s : ℝ} (_hs : 0 ≤ s) : 0 ≤ torusArcDist1D L z c s := by
  unfold torusArcDist1D
  apply Real.sInf_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact torusDist1D_nonneg L z y

lemma le_torusArcDist1D {L z c s d : ℝ} (hs : 0 ≤ s)
    (h : ∀ y ∈ Set.Icc c (c + s), d ≤ torusDist1D L z y) :
    d ≤ torusArcDist1D L z c s := by
  unfold torusArcDist1D
  apply le_csInf
  · exact ⟨torusDist1D L z c, c, ⟨le_rfl, by linarith⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; exact h y hy

/-- Key 1D arc injection lemma: for `m` disjoint arcs `[a + r*s, a + (r+1)*s]` of length `s > 0`
fitting in `ℝ / Lℤ` (`m * s ≤ L`), there is an injection `σ : Fin m → ℤ` such that
`(|σ r| - 1)_+ * s ≤ torusArcDist1D L z (a + r*s) s`. -/
lemma exists_arc_injection {m : ℕ} {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hmL : (m : ℝ) * s ≤ L)
    (a z : ℝ) :
    ∃ σ : Fin m → ℤ, Function.Injective σ ∧
      ∀ r : Fin m, (((Int.natAbs (σ r) - 1 : ℕ) : ℝ) * s)
        ≤ torusArcDist1D L z (a + (r : ℝ) * s) s := by
  let p : Fin m → ℝ := fun r => a + ((r : ℝ) + 1 / 2) * s
  let w : Fin m → ℝ := fun r => wrapMod L (p r - z)
  let σ : Fin m → ℤ := fun r => ⌊w r / s + 1 / 2⌋
  refine ⟨σ, ?_, ?_⟩
  · -- Injectivity of `σ`
    intro r1 r2 heq
    by_contra hne
    have hfl1 : (σ r1 : ℝ) ≤ w r1 / s + 1 / 2 := Int.floor_le _
    have hfl1' : w r1 / s + 1 / 2 < (σ r1 : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl2 : (σ r2 : ℝ) ≤ w r2 / s + 1 / 2 := Int.floor_le _
    have hfl2' : w r2 / s + 1 / 2 < (σ r2 : ℝ) + 1 := Int.lt_floor_add_one _
    rw [heq] at hfl1 hfl1'
    have hlt_div : |w r1 / s - w r2 / s| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt : |w r1 - w r2| < s := by
      have : |w r1 / s - w r2 / s| = |w r1 - w r2| / s := by
        rw [← sub_div, abs_div, abs_of_pos hs]
      rw [this, div_lt_one hs] at hlt_div
      exact hlt_div
    -- Lower bound `|w r1 - w r2| ≥ s`
    set k : ℤ := ⌊(p r1 - z) / L + 1 / 2⌋ - ⌊(p r2 - z) / L + 1 / 2⌋
    have hdiff : w r1 - w r2 = ((r1 : ℝ) - (r2 : ℝ)) * s - (k : ℝ) * L := by
      simp only [w, p, wrapMod, k, Int.cast_sub]; ring
    have hr_ne : (r1 : ℤ) ≠ (r2 : ℤ) := by
      intro h; apply hne; exact Fin.ext (Int.ofNat.inj h)
    have hr_abs_ge : (1 : ℝ) ≤ |(r1 : ℝ) - (r2 : ℝ)| := by
      have : (1 : ℤ) ≤ |(r1 : ℤ) - (r2 : ℤ)| := by rw [le_abs]; omega
      exact_mod_cast this
    have hr_abs_le : |(r1 : ℝ) - (r2 : ℝ)| ≤ (m : ℝ) - 1 := by
      have h1 : (r1 : ℤ) ≤ (m : ℤ) - 1 := by omega
      have h2 : (r2 : ℤ) ≤ (m : ℤ) - 1 := by omega
      have : |(r1 : ℤ) - (r2 : ℤ)| ≤ (m : ℤ) - 1 := by rw [abs_le]; omega
      exact_mod_cast this
    have hd_ge : s ≤ |((r1 : ℝ) - (r2 : ℝ)) * s| := by
      rw [abs_mul, abs_of_pos hs]; nlinarith
    have hd_le : |((r1 : ℝ) - (r2 : ℝ)) * s| ≤ L - s := by
      rw [abs_mul, abs_of_pos hs]; nlinarith
    have hge : s ≤ |w r1 - w r2| := by
      rw [hdiff]
      by_cases hk : k = 0
      · rw [hk, Int.cast_zero, zero_mul, sub_zero]; exact hd_ge
      · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := by rw [le_abs]; omega
          exact_mod_cast this
        have hkL : L ≤ |(k : ℝ) * L| := by rw [abs_mul, abs_of_pos hL]; nlinarith
        have hrev : |(k : ℝ) * L| - |((r1 : ℝ) - (r2 : ℝ)) * s|
            ≤ |((r1 : ℝ) - (r2 : ℝ)) * s - (k : ℝ) * L| := by
          have := abs_sub_abs_le_abs_sub ((k : ℝ) * L) (((r1 : ℝ) - (r2 : ℝ)) * s)
          rw [abs_sub_comm] at this
          exact this
        linarith
    linarith
  · -- Distance lower bound
    intro r
    apply le_torusArcDist1D hs.le
    intro y hy
    have hyp : |y - p r| ≤ s / 2 := by
      simp only [p]
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have htri := torusDist1D_triangle hL z y (p r)
    have hsym : torusDist1D L z (p r) = |w r| := by
      rw [torusDist1D_symm hL]; rfl
    have hyp_t : torusDist1D L y (p r) ≤ s / 2 :=
      le_trans (torusDist1D_le_abs_sub hL y (p r)) hyp
    have hdist : |w r| - s / 2 ≤ torusDist1D L z y := by linarith
    have hfl : (σ r : ℝ) ≤ w r / s + 1 / 2 := Int.floor_le _
    have hfl' : w r / s + 1 / 2 < (σ r : ℝ) + 1 := Int.lt_floor_add_one _
    have hw_lo : ((σ r : ℝ) - 1 / 2) * s ≤ w r := by
      have := mul_le_mul_of_nonneg_right hfl hs.le
      have : (w r / s + 1 / 2) * s = w r + s / 2 := by field_simp
      linarith
    have hw_hi : w r < ((σ r : ℝ) + 1 / 2) * s := by
      have := mul_lt_mul_of_pos_right hfl' hs
      have : (w r / s + 1 / 2) * s = w r + s / 2 := by field_simp
      linarith
    rcases lt_trichotomy (σ r) 0 with hneg | hzero | hpos
    · have hnat : ((Int.natAbs (σ r) - 1 : ℕ) : ℝ) = -(σ r : ℝ) - 1 := by
        have h1 : 1 ≤ Int.natAbs (σ r) := by omega
        have h2 : (Int.natAbs (σ r) : ℤ) = -σ r := Int.ofNat_natAbs_of_nonpos hneg.le
        rw [Nat.cast_sub h1, Nat.cast_one]
        have : (Int.natAbs (σ r) : ℝ) = -(σ r : ℝ) := by
          rw [← Int.cast_natCast, h2, Int.cast_neg]
        linarith
      have hneg_w : w r < 0 := by
        have : (σ r : ℝ) ≤ -1 := by exact_mod_cast (show σ r ≤ -1 by omega)
        nlinarith
      have habs : |w r| = -w r := abs_of_neg hneg_w
      rw [hnat]
      nlinarith
    · simp only [hzero, Int.natAbs_zero, Nat.zero_sub, Nat.cast_zero, zero_mul]
      exact torusDist1D_nonneg L z y
    · have hnat : ((Int.natAbs (σ r) - 1 : ℕ) : ℝ) = (σ r : ℝ) - 1 := by
        have h1 : 1 ≤ Int.natAbs (σ r) := by omega
        have h2 : (Int.natAbs (σ r) : ℤ) = σ r := Int.natAbs_of_nonneg hpos.le
        rw [Nat.cast_sub h1, Nat.cast_one]
        have : (Int.natAbs (σ r) : ℝ) = (σ r : ℝ) := by
          rw [← Int.cast_natCast, h2]
        linarith
      have hpos_w : 0 ≤ w r := by
        have : (1 : ℝ) ≤ (σ r : ℝ) := by exact_mod_cast (show 1 ≤ σ r by omega)
        nlinarith
      have habs : |w r| = w r := abs_of_nonneg hpos_w
      rw [hnat]
      nlinarith

/-- 3D torus distance from `z` to the cube `∏ᵢ [cᵢ, cᵢ + s]` in `𝕋_L`. -/
noncomputable def cubeDistTorus (L : ℝ) (z c : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  √(∑ i : Fin 3, torusArcDist1D L (z i) (c i) s ^ 2)

/-- The cube weight `w_Q(z) := (1 + dist_{𝕋_L}(z, Q) / s)^(-4)` (Section 6.1). -/
noncomputable def torusWeight (L : ℝ) (z c : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ((1 + cubeDistTorus L z c s / s) ^ 4)⁻¹

/-- The absolute constant `C_w := 43` of Section 6.1. -/
def Cw : ℝ := 43

/-- The 3D `ℓ^∞` box `[-k-1, k+1]³ ⊂ ℤ³`. -/
private def shellBox (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1))

/-- The shifted `ℓ^∞` radius `max_i (|j_i| - 1)_+`. -/
private def shiftedInfNorm (j : Fin 3 → ℤ) : ℕ :=
  max (Int.natAbs (j 0) - 1) (max (Int.natAbs (j 1) - 1) (Int.natAbs (j 2) - 1))

private lemma mem_shellBox_iff (k : ℕ) (j : Fin 3 → ℤ) :
    j ∈ shellBox k ↔ shiftedInfNorm j ≤ k := by
  simp only [shellBox, Fintype.mem_piFinset, Finset.mem_Icc, shiftedInfNorm, max_le_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h0, h1, h2⟩ i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨_ | _ | _ | _, h⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · omega
    rcases hi with rfl | rfl | rfl <;> omega

private lemma card_shellBox (k : ℕ) : (shellBox k).card = (2 * k + 3) ^ 3 := by
  simp only [shellBox, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
  have h : (((k : ℤ) + 1 + 1 - -((k : ℤ) + 1)).toNat) = 2 * k + 3 := by omega
  rw [h]; ring

private lemma shellBox_mono {k1 k2 : ℕ} (h : k1 ≤ k2) : shellBox k1 ⊆ shellBox k2 := by
  intro j hj
  rw [mem_shellBox_iff] at hj ⊢
  omega

private lemma sum_shellBox_eq (K : ℕ) :
    ∑ j ∈ shellBox K, (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ)
      = 27 + ∑ k ∈ range K, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4) := by
  induction K with
  | zero =>
    have h0 : ∀ j ∈ shellBox 0, (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ) = 1 := by
      intro j hj
      have : shiftedInfNorm j = 0 := Nat.eq_zero_of_le_zero ((mem_shellBox_iff 0 j).1 hj)
      simp [this]
    rw [Finset.sum_congr rfl h0, Finset.sum_const, card_shellBox]
    norm_num
  | succ K ih =>
    have hsub : shellBox K ⊆ shellBox (K + 1) := shellBox_mono (Nat.le_succ K)
    rw [← Finset.sum_sdiff hsub, ih, Finset.sum_range_succ]
    have hval : ∀ j ∈ shellBox (K + 1) \ shellBox K,
        (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ) = (((K : ℝ) + 2) ^ 4)⁻¹ := by
      intro j hj
      rw [Finset.mem_sdiff, mem_shellBox_iff, mem_shellBox_iff] at hj
      have heq : shiftedInfNorm j = K + 1 := by omega
      rw [heq]; push_cast; ring_nf
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_sdiff,
      Finset.inter_eq_left.2 hsub, card_shellBox, card_shellBox, nsmul_eq_mul]
    have hdiff : ((2 * (K + 1) + 3) ^ 3 - (2 * K + 3) ^ 3 : ℕ)
        = 24 * (K + 2) ^ 2 + 2 := by
      have hle : (2 * K + 3) ^ 3 ≤ (2 * (K + 1) + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      zify [hle]
      ring
    rw [hdiff]
    push_cast
    ring

private lemma shell_tail_bound (N : ℕ) :
    ∑ k ∈ Ico 5 N, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4) ≤ 2405 / 600 := by
  -- For `k ≥ 5` (`m = k + 2 ≥ 7`), `(24 m² + 2)/m⁴ ≤ (2405/100) * (1/(m-1) - 1/m)`.
  have hterm : ∀ k : ℕ, 5 ≤ k →
      (24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4
        ≤ (2405 / 100 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k hk
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm : (7 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    have hm1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hm2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    have hdiff : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)
        = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
    rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) + 2)]
  -- Induction for `∑_{k ∈ Ico 5 N} (1/(k+1) - 1/(k+2)) ≤ 1/6`.
  have htele : ∀ n : ℕ, ∑ k ∈ Ico 5 n, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
      ≤ 1 / 6 := by
    intro n
    by_cases hn : n ≤ 5
    · rw [Finset.Ico_eq_empty (by omega)]; norm_num
    · push Not at hn
      have hsum : ∀ d : ℕ,
          ∑ k ∈ Ico 5 (5 + d), ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
            = 1 / 6 - 1 / (6 + (d : ℝ)) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have : 5 + (d + 1) = (5 + d) + 1 := by omega
          rw [this, Finset.sum_Ico_succ_top (by omega), ih]
          push_cast
          ring
      have hEq := hsum (n - 5)
      rw [show 5 + (n - 5) = n by omega] at hEq
      rw [hEq]
      have : (0 : ℝ) ≤ 1 / (6 + ((n - 5 : ℕ) : ℝ)) := by positivity
      linarith
  calc ∑ k ∈ Ico 5 N, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4)
      ≤ ∑ k ∈ Ico 5 N, ((2405 / 100 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) :=
        Finset.sum_le_sum fun k hk => hterm k (Finset.mem_Ico.1 hk).1
    _ = (2405 / 100 : ℝ) * ∑ k ∈ Ico 5 N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2405 / 100 : ℝ) * (1 / 6) := mul_le_mul_of_nonneg_left (htele N) (by norm_num)
    _ = 2405 / 600 := by norm_num

private lemma sum_shellBox_le_Cw (K : ℕ) :
    ∑ j ∈ shellBox K, (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ) ≤ Cw := by
  rw [sum_shellBox_eq]
  have h5 : ∑ k ∈ range (min K 5), ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4)
      ≤ ∑ k ∈ range 5, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (Nat.min_le_right K 5)
    · intro k _ _; positivity
  have hsplit : ∑ k ∈ range K, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4)
      = ∑ k ∈ range (min K 5), ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4)
        + ∑ k ∈ Ico 5 K, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4) := by
    by_cases hK : K ≤ 5
    · rw [Nat.min_eq_left hK, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    · push Not at hK
      rw [Nat.min_eq_right hK.le]
      have := Finset.sum_range_add_sum_Ico
        (f := fun k : ℕ => (24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4) hK.le
      exact this.symm
  have hnum : (27 : ℝ) + ∑ k ∈ range 5, ((24 * ((k : ℝ) + 2) ^ 2 + 2) / ((k : ℝ) + 2) ^ 4)
      + 2405 / 600 ≤ Cw := by
    simp only [Cw, sum_range_succ, sum_range_zero]
    norm_num
  have htail := shell_tail_bound K
  linarith

/-- **Section 6.1 (`C_w := 43`)**: Pointwise uniform bound on the sum of torus cube weights
`∑_{Q ∈ P} w_Q(z) ≤ 43`, independent of `L`, `s`, `z`, and the block box dimensions. -/
theorem torus_weight_sum_le_Cw (m : Fin 3 → ℕ) {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hmL : ∀ i : Fin 3, (m i : ℝ) * s ≤ L) (a z : Fin 3 → ℝ) :
    ∑ k : (∀ i : Fin 3, Fin (m i)),
        torusWeight L z (fun i => a i + (k i : ℝ) * s) s ≤ Cw := by
  have hinj : ∀ i : Fin 3, ∃ σ : Fin (m i) → ℤ, Function.Injective σ ∧
      ∀ r : Fin (m i), (((Int.natAbs (σ r) - 1 : ℕ) : ℝ) * s)
        ≤ torusArcDist1D L (z i) (a i + (r : ℝ) * s) s :=
    fun i => exists_arc_injection hL hs (hmL i) (a i) (z i)
  choose σ hσ_inj hσ_dist using hinj
  let emb : (∀ i : Fin 3, Fin (m i)) → (Fin 3 → ℤ) := fun k i => σ i (k i)
  have hemb_inj : Function.Injective emb := by
    intro k1 k2 h
    funext i
    exact hσ_inj i (congr_fun h i)
  let K : ℕ := Finset.univ.sup (fun k => shiftedInfNorm (emb k))
  have hmem : ∀ k : (∀ i : Fin 3, Fin (m i)), emb k ∈ shellBox K := fun k =>
    (mem_shellBox_iff K (emb k)).2 (Finset.le_sup (f := fun k => shiftedInfNorm (emb k)) (Finset.mem_univ k))
  have hterm : ∀ k : (∀ i : Fin 3, Fin (m i)),
      torusWeight L z (fun i => a i + (k i : ℝ) * s) s
        ≤ (((1 + (shiftedInfNorm (emb k) : ℝ)) ^ 4)⁻¹ : ℝ) := by
    intro k
    unfold torusWeight cubeDistTorus
    have hdist_ge : (shiftedInfNorm (emb k) : ℝ)
        ≤ √(∑ i : Fin 3, torusArcDist1D L (z i) (a i + (k i : ℝ) * s) s ^ 2) / s := by
      rw [le_div_iff₀ hs]
      have hcoord : ∀ i : Fin 3,
          (((Int.natAbs (emb k i) - 1 : ℕ) : ℝ) * s) ^ 2
            ≤ ∑ j : Fin 3, torusArcDist1D L (z j) (a j + (k j : ℝ) * s) s ^ 2 := by
        intro i
        have h1 : (((Int.natAbs (emb k i) - 1 : ℕ) : ℝ) * s) ^ 2
            ≤ torusArcDist1D L (z i) (a i + (k i : ℝ) * s) s ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hσ_dist i (k i)) 2
        exact le_trans h1 (Finset.single_le_sum
          (f := fun j : Fin 3 => torusArcDist1D L (z j) (a j + (k j : ℝ) * s) s ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      have hmax_sq : ((shiftedInfNorm (emb k) : ℝ) * s) ^ 2
          ≤ ∑ j : Fin 3, torusArcDist1D L (z j) (a j + (k j : ℝ) * s) s ^ 2 := by
        unfold shiftedInfNorm
        rcases le_total (Int.natAbs (emb k 1) - 1) (Int.natAbs (emb k 2) - 1) with h12 | h21
        · rw [max_eq_right h12]
          rcases le_total (Int.natAbs (emb k 0) - 1) (Int.natAbs (emb k 2) - 1) with h02 | h20
          · rw [max_eq_right h02]; exact hcoord 2
          · rw [max_eq_left h20]; exact hcoord 0
        · rw [max_eq_left h21]
          rcases le_total (Int.natAbs (emb k 0) - 1) (Int.natAbs (emb k 1) - 1) with h01 | h10
          · rw [max_eq_right h01]; exact hcoord 1
          · rw [max_eq_left h10]; exact hcoord 0
      exact Real.le_sqrt_of_sq_le hmax_sq
    have hbase : 1 + (shiftedInfNorm (emb k) : ℝ)
        ≤ 1 + √(∑ i : Fin 3, torusArcDist1D L (z i) (a i + (k i : ℝ) * s) s ^ 2) / s := by
      linarith
    have hpow : (1 + (shiftedInfNorm (emb k) : ℝ)) ^ 4
        ≤ (1 + √(∑ i : Fin 3, torusArcDist1D L (z i) (a i + (k i : ℝ) * s) s ^ 2) / s) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hbase 4
    exact inv_anti₀ (by positivity) hpow
  calc ∑ k : (∀ i : Fin 3, Fin (m i)),
          torusWeight L z (fun i => a i + (k i : ℝ) * s) s
      ≤ ∑ k : (∀ i : Fin 3, Fin (m i)), (((1 + (shiftedInfNorm (emb k) : ℝ)) ^ 4)⁻¹ : ℝ) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ j ∈ Finset.univ.image emb, (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ) :=
        (Finset.sum_image (f := fun j => (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ))
          (fun x _ y _ h => hemb_inj h)).symm
    _ ≤ ∑ j ∈ shellBox K, (((1 + (shiftedInfNorm j : ℝ)) ^ 4)⁻¹ : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rcases Finset.mem_image.1 hj with ⟨k, _, rfl⟩
          exact hmem k
        · intro j _ _; positivity
    _ ≤ Cw := sum_shellBox_le_Cw K

/-- Consequence for the weight function `θ(z) := θ₀ ∑_Q w_Q(z) / C_w ≤ θ₀` (Section 6.1). -/
theorem torus_theta_le (m : Fin 3 → ℕ) {L s θ₀ : ℝ} (hL : 0 < L) (hs : 0 < s) (hθ : 0 ≤ θ₀)
    (hmL : ∀ i : Fin 3, (m i : ℝ) * s ≤ L) (a z : Fin 3 → ℝ) :
    θ₀ * (∑ k : (∀ i : Fin 3, Fin (m i)),
        torusWeight L z (fun i => a i + (k i : ℝ) * s) s) / Cw ≤ θ₀ := by
  have hCw : (0 : ℝ) < Cw := by norm_num [Cw]
  rw [div_le_iff₀ hCw]
  exact mul_le_mul_of_nonneg_left (torus_weight_sum_le_Cw m hL hs hmL a z) hθ

/-! ### Part 2: Torus mode density bounds (`eq:rhom-torus`, Section 4.1) -/

/-- The finite set of integer lattice points `m ∈ ℤ³` with `‖m‖₂ < L / 2`. -/
noncomputable def ballLatticeAll (L : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(L : ℤ)) (L : ℤ))).filter
    (fun m => ∑ i : Fin 3, (m i : ℝ) ^ 2 < ((L : ℝ) / 2) ^ 2)

/-- `N_L = #{m ∈ ℤ³ \ {0} : ‖m‖₂ < L / 2}` (Section 4.1). -/
noncomputable def torusModeCount (L : ℕ) : ℕ :=
  ((ballLatticeAll L).erase 0).card

/-- `ρ_m^{𝕋_L} = 2 N_L / L³` (Section 4.1). -/
noncomputable def torusRhoM (L : ℕ) : ℝ :=
  2 * (torusModeCount L : ℝ) / (L : ℝ) ^ 3

private lemma mem_ballLatticeAll_iff {L : ℕ} (m : Fin 3 → ℤ) :
    m ∈ ballLatticeAll L ↔ ∑ i : Fin 3, (m i : ℝ) ^ 2 < ((L : ℝ) / 2) ^ 2 := by
  simp only [ballLatticeAll, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hlt i
  have hi : (m i : ℝ) ^ 2 < ((L : ℝ) / 2) ^ 2 :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)) hlt
  have habs : |(m i : ℝ)| < (L : ℝ) / 2 := by
    have hsq : |(m i : ℝ)| ^ 2 < ((L : ℝ) / 2) ^ 2 := by simpa [sq_abs] using hi
    have hnn : 0 ≤ (L : ℝ) / 2 := by positivity
    nlinarith [abs_nonneg (m i : ℝ)]
  have hle : |(m i : ℝ)| ≤ (L : ℝ) := by linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
  have ⟨h1, h2⟩ := abs_le.1 hle
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma card_ballLatticeAll_eq {L : ℕ} (hL : 0 < L) :
    (ballLatticeAll L).card = torusModeCount L + 1 := by
  have h0 : (0 : Fin 3 → ℤ) ∈ ballLatticeAll L := by
    rw [mem_ballLatticeAll_iff]
    simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    positivity
  unfold torusModeCount
  have := Finset.card_erase_add_one h0
  omega

/-- Unit cube `∏ᵢ [mᵢ - 1/2, mᵢ + 1/2)` in `EuclideanSpace ℝ (Fin 3)`. -/
private def intUnitCube (m : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹'
    Set.univ.pi (fun i => Set.Ico ((m i : ℝ) - 1 / 2) ((m i : ℝ) + 1 / 2))

private lemma measurableSet_intUnitCube (m : Fin 3 → ℤ) :
    MeasurableSet (intUnitCube m) := by
  unfold intUnitCube
  apply MeasurableSet.preimage
  · exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  · exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable

private lemma volume_intUnitCube (m : Fin 3 → ℤ) :
    volume (intUnitCube m) = 1 := by
  unfold intUnitCube
  have hmp : MeasurePreserving (WithLp.equiv 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  rw [hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  change (MeasureTheory.Measure.pi fun _ : Fin 3 => (volume : MeasureTheory.Measure ℝ))
    (Set.univ.pi fun i => Set.Ico ((m i : ℝ) - 1 / 2) ((m i : ℝ) + 1 / 2)) = 1
  rw [MeasureTheory.Measure.pi_pi]
  simp [Real.volume_Ico]
  norm_num

private lemma pairwiseDisjoint_intUnitCube :
    Pairwise fun m1 m2 : Fin 3 → ℤ => Disjoint (intUnitCube m1) (intUnitCube m2) := by
  intro m1 m2 hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  funext i
  have h1 := hx1 i (Set.mem_univ i)
  have h2 := hx2 i (Set.mem_univ i)
  simp only [Set.mem_Ico] at h1 h2
  have hlt1 : (m1 i : ℝ) < (m2 i : ℝ) + 1 := by linarith
  have hlt2 : (m2 i : ℝ) < (m1 i : ℝ) + 1 := by linarith
  have h1' : m1 i < m2 i + 1 := by exact_mod_cast hlt1
  have h2' : m2 i < m1 i + 1 := by exact_mod_cast hlt2
  omega

private lemma volume_ball_fin3 (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) = ENNReal.ofReal (4 * π / 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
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
  simp only [Nat.cast_ofNat]
  rw [hsqrt, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1; ring

/-- **Section 4.1 (`eq:rhom-torus`)**: lattice-ball mode density bounds on `𝕋_L` for `L ≥ 4`. -/
theorem torus_mode_density_bounds {L : ℕ} (hL : 4 ≤ L) :
    π / 3 * (1 - √3 / (L : ℝ)) ^ 3 - 2 / (L : ℝ) ^ 3 ≤ torusRhoM L ∧
    torusRhoM L ≤ π / 3 * (1 + √3 / (L : ℝ)) ^ 3 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsqrt3 : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi := pi_pos
  set r_in : ℝ := ((L : ℝ) - √3) / 2
  set r_out : ℝ := ((L : ℝ) + √3) / 2
  have hrin_nn : 0 ≤ r_in := by simp only [r_in]; linarith
  have hrout_nn : 0 ≤ r_out := by simp only [r_out]; positivity
  -- Volume of disjoint union of unit cubes over `ballLatticeAll L` equals `N_L + 1`.
  have hvol_union :
      volume (⋃ m ∈ ballLatticeAll L, intUnitCube m) = ((ballLatticeAll L).card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset]
    · simp [volume_intUnitCube]
    · intro m1 _ m2 _ hne
      exact pairwiseDisjoint_intUnitCube hne
    · intro m _
      exact measurableSet_intUnitCube m
  -- Inclusion 1: `⋃ m ∈ ballLatticeAll L, intUnitCube m ⊆ Metric.ball 0 r_out`
  have hsub_out : (⋃ m ∈ ballLatticeAll L, intUnitCube m)
      ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_out := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨m, hm, hxm⟩
    rw [mem_ballLatticeAll_iff] at hm
    rw [Metric.mem_ball, dist_zero_right]
    let mVec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (m i : ℝ))
    have hm_norm : ‖mVec‖ < (L : ℝ) / 2 := by
      have hsq : ‖mVec‖ ^ 2 = ∑ i : Fin 3, (m i : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [mVec]
      have hlt : ‖mVec‖ ^ 2 < ((L : ℝ) / 2) ^ 2 := by rw [hsq]; exact hm
      nlinarith [norm_nonneg mVec]
    have hdiff_norm : ‖x - mVec‖ ≤ √3 / 2 := by
      have hsq : ‖x - mVec‖ ^ 2 ≤ (√3 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ i : Fin 3, ‖(x - mVec) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          intro i
          have hi := hxm i (Set.mem_univ i)
          simp only [Set.mem_Ico] at hi
          change (m i : ℝ) - 1 / 2 ≤ x i ∧ x i < (m i : ℝ) + 1 / 2 at hi
          have hsub : (x - mVec) i = x i - (m i : ℝ) := rfl
          rw [hsub, Real.norm_eq_abs, sq_abs]
          have habs : |x i - (m i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (x i - (m i : ℝ)), sq_abs (x i - (m i : ℝ))]
        calc ∑ i : Fin 3, ‖(x - mVec) i‖ ^ 2
            ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
          _ = 3 / 4 := by norm_num
          _ = (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [norm_nonneg (x - mVec), Real.sqrt_nonneg 3]
    calc ‖x‖ = ‖(x - mVec) + mVec‖ := by abel_nf
      _ ≤ ‖x - mVec‖ + ‖mVec‖ := norm_add_le _ _
      _ < √3 / 2 + (L : ℝ) / 2 := by linarith
      _ = r_out := by simp only [r_out]; ring
  -- Inclusion 2: `Metric.ball 0 r_in ⊆ ⋃ m ∈ ballLatticeAll L, intUnitCube m`
  have hsub_in : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_in
      ⊆ (⋃ m ∈ ballLatticeAll L, intUnitCube m) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    let m : Fin 3 → ℤ := fun i => ⌊x i + 1 / 2⌋
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨m, ?_, ?_⟩
    · rw [mem_ballLatticeAll_iff]
      let mVec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (m i : ℝ))
      have hdiff_norm : ‖mVec - x‖ ≤ √3 / 2 := by
        have hsq : ‖mVec - x‖ ^ 2 ≤ (√3 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hcoord : ∀ i : Fin 3, ‖(mVec - x) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            intro i
            have h1 : (m i : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
            have h2 : x i + 1 / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
            have hsub : (mVec - x) i = (m i : ℝ) - x i := rfl
            rw [hsub, Real.norm_eq_abs, sq_abs]
            have habs : |(m i : ℝ) - x i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [abs_nonneg ((m i : ℝ) - x i), sq_abs ((m i : ℝ) - x i)]
          calc ∑ i : Fin 3, ‖(mVec - x) i‖ ^ 2
              ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
            _ = 3 / 4 := by norm_num
            _ = (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [norm_nonneg (mVec - x), Real.sqrt_nonneg 3]
      have hm_lt : ‖mVec‖ < (L : ℝ) / 2 := by
        calc ‖mVec‖ = ‖(mVec - x) + x‖ := by abel_nf
          _ ≤ ‖mVec - x‖ + ‖x‖ := norm_add_le _ _
          _ < √3 / 2 + r_in := by linarith
          _ = (L : ℝ) / 2 := by simp only [r_in]; ring
      have hsq : ∑ i : Fin 3, (m i : ℝ) ^ 2 = ‖mVec‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [mVec]
      rw [hsq]
      exact pow_lt_pow_left₀ hm_lt (norm_nonneg mVec) (by norm_num)
    · intro i _
      simp only [Set.mem_Ico]
      change (m i : ℝ) - 1 / 2 ≤ x i ∧ x i < (m i : ℝ) + 1 / 2
      have h1 : (m i : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
      have h2 : x i + 1 / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨by linarith, by linarith⟩
  have hcard_eq : ((ballLatticeAll L).card : ℝ) = (torusModeCount L : ℝ) + 1 := by
    exact_mod_cast card_ballLatticeAll_eq (by omega)
  -- Extract real inequalities from ENNReal measure monotonicity
  have hupper_enn : ((ballLatticeAll L).card : ENNReal) ≤ ENNReal.ofReal (4 * π / 3 * r_out ^ 3) := by
    rw [← hvol_union, ← volume_ball_fin3 r_out hrout_nn]
    exact measure_mono hsub_out
  have hlower_enn : ENNReal.ofReal (4 * π / 3 * r_in ^ 3) ≤ ((ballLatticeAll L).card : ENNReal) := by
    rw [← hvol_union, ← volume_ball_fin3 r_in hrin_nn]
    exact measure_mono hsub_in
  have hupper_real : ((ballLatticeAll L).card : ℝ) ≤ 4 * π / 3 * r_out ^ 3 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_enn
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
  have hlower_real : 4 * π / 3 * r_in ^ 3 ≤ ((ballLatticeAll L).card : ℝ) := by
    have h1 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hlower_enn
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
  rw [hcard_eq] at hupper_real hlower_real
  unfold torusRhoM
  constructor
  · have h1 : 4 * π / 3 * r_in ^ 3 = π / 6 * ((L : ℝ) - √3) ^ 3 := by simp only [r_in]; ring
    rw [h1] at hlower_real
    have h2 : 2 * (π / 6 * ((L : ℝ) - √3) ^ 3 - 1) / (L : ℝ) ^ 3
        = π / 3 * (1 - √3 / (L : ℝ)) ^ 3 - 2 / (L : ℝ) ^ 3 := by
      field_simp; ring
    rw [← h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h1 : 4 * π / 3 * r_out ^ 3 = π / 6 * ((L : ℝ) + √3) ^ 3 := by simp only [r_out]; ring
    rw [h1] at hupper_real
    have h2 : 2 * (π / 6 * ((L : ℝ) + √3) ^ 3) / (L : ℝ) ^ 3
        = π / 3 * (1 + √3 / (L : ℝ)) ^ 3 := by
      field_simp; ring
    rw [← h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Section 6.6 (`prop:configBO` (ii))**: For `L ≥ 4`, `ρ_m^{𝕋_L} < π`. -/
theorem torusRhoM_lt_pi {L : ℕ} (hL : 4 ≤ L) : torusRhoM L < π := by
  have hpi := pi_pos
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hup := (torus_mode_density_bounds hL).2
  have hdiv : √3 / (L : ℝ) ≤ √3 / 4 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by norm_num) hL4
  have hcube : (1 + √3 / (L : ℝ)) ^ 3 ≤ (1 + √3 / 4) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hnum : (1 + √3 / 4) ^ 3 < 3 := by
    have h1 : √3 < 174 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : (1 + √3 / 4) ^ 3 < (1 + (174 / 100 : ℝ) / 4) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h3 : (1 + (174 / 100 : ℝ) / 4) ^ 3 < 3 := by norm_num
    linarith
  nlinarith

/-- **Section 6.3 (`lem:weight`)**: For `L ≥ 4`, `π * ρ_m^{𝕋_L} ≤ 2 * π ^ 2`. -/
theorem pi_mul_torusRhoM_le {L : ℕ} (hL : 4 ≤ L) : π * torusRhoM L ≤ 2 * π ^ 2 := by
  have hlt := torusRhoM_lt_pi hL
  nlinarith [pi_pos]

end PauliFierzUV.PaperI
