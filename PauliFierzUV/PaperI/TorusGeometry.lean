import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic

/-!
# Paper I, Section 4.1 & Section 6.1: Torus Lattice Mode Density and Odd-`L` Cubic Sinc Basis

Paper I is arXiv:2610.34122. This module establishes the geometric and discrete Fourier
properties on the torus `𝕋_L = (ℝ / L ℤ)³`:
1. **Torus mode density bounds (`eq:rhom-torus`, Section 4.1)**: for every integer `L ≥ 4`,
   `(π / 3) (1 - √3 / L)³ - 2 / L³ ≤ ρ_m^{𝕋_L} ≤ (π / 3) (1 + √3 / L)³`,
   where `ρ_m^{𝕋_L} = 2 N_L / L³` and `N_L = #{m ∈ ℤ³ \ {0} : |m| < L / 2}`.
   Consequently, `ρ_m^{𝕋_L} → π / 3` as `L → ∞`, `ρ_m^{𝕋_L} < π` for all `L ≥ 4`, and the
   weighted density `ρ'_m^L = (2 / L³) ∑_{0 < |κ| < π} |κ|` satisfies
   `ρ'_m^L ≤ π ρ_m^{𝕋_L} ≤ 2 π²` (Lemma 6.8).
2. **Odd-`L` cubic Fourier and sinc basis (Sections 4.1, 6.1, Prop. 6.9(iv))**:
   for odd `L = 2M + 1`, the cubic mode set `[-M, M]³` is symmetric under `k ↦ -k`, contains the
   open ball `|m| < L / 2`, and yields real-valued, shift-covariant, `L²((0, L)³)`-orthonormal
   sinc functions `torusSinc L (a + τ)` linked to the plane-wave basis by an explicit unitary
   discrete Fourier matrix.
3. **Zero-point trace bound (Proposition 6.9(ii))**: for a block-box projection `P_in` of trace
   `3 n_b³` and a frequency matrix `0 ≤ ω ≤ √3 π · I`,
   `(1 / 2) Tr(P_in ω P_in) ≤ (3 √3 π / 2) n_b³`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Matrix MatrixOrder ComplexOrder

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis

section IntegerLatticeAndVolume

/-- Embed an integer lattice point `m : Fin 3 → ℤ` into `Vec3 = ℝ³`. -/
def intVec (m : Fin 3 → ℤ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (m i : ℝ)

@[simp]
lemma intVec_apply (m : Fin 3 → ℤ) (i : Fin 3) : intVec m i = (m i : ℝ) := rfl

lemma intVec_zero : intVec 0 = 0 := by ext i; simp

lemma intVec_neg (m : Fin 3 → ℤ) : intVec (-m) = -intVec m := by ext i; simp

lemma intVec_add (m n : Fin 3 → ℤ) : intVec (m + n) = intVec m + intVec n := by ext i; simp

lemma intVec_sub (m n : Fin 3 → ℤ) : intVec (m - n) = intVec m - intVec n := by ext i; simp

lemma intVec_injective : Function.Injective intVec := by
  intro m n h
  funext i
  have hi : (m i : ℝ) = (n i : ℝ) := congrArg (fun v : Vec3 => v i) h
  exact_mod_cast hi

lemma intVec_norm_sq (m : Fin 3 → ℤ) :
    ‖intVec m‖ ^ 2 = ((∑ i : Fin 3, (m i) ^ 2 : ℤ) : ℝ) := by
  rw [norm_sq_vec]
  simp only [intVec_apply, Int.cast_sum, Int.cast_pow]

/-- Exact Lebesgue volume of a ball of radius `r ≥ 0` in `Vec3 = ℝ³`: `(4π / 3) r³`. -/
theorem volume_ball_vec3 {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Vec3) (Metric.ball (0 : Vec3) r) = ENNReal.ofReal (4 * π / 3 * r ^ 3) := by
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
    rw [h3]; field_simp
  rw [hsqrt, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3), mul_comm]

/-- Lattice points `m ∈ ℤ³` (including `0`) with `‖m‖ < L / 2`, stored as a finite set via
the exact integer inequality `4 ∑ m_i² < L²`. -/
def torusBallModesZero (L : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    fun m => 4 * ∑ i : Fin 3, (m i) ^ 2 < (L : ℤ) ^ 2

/-- Nonzero lattice points `m ∈ ℤ³ \ {0}` with `‖m‖ < L / 2`. -/
def torusBallModes (L : ℕ) : Finset (Fin 3 → ℤ) :=
  (torusBallModesZero L).erase 0

/-- Mode count `N_L = #{m ∈ ℤ³ \ {0} : |m| < L / 2}`. -/
def torusBallModeCount (L : ℕ) : ℕ :=
  (torusBallModes L).card

/-- Torus mode density `ρ_m^{𝕋_L} = 2 N_L / L³` (Section 4.1). -/
def rhoMTorus (L : ℕ) : ℝ :=
  2 * (torusBallModeCount L : ℝ) / (L : ℝ) ^ 3

/-- Weighted torus mode density `ρ'_m^L = (2 / L³) ∑_{0 < |κ| < π} |κ|` (Lemma 6.8). -/
def rhoMPrimeTorus (L : ℕ) : ℝ :=
  2 / (L : ℝ) ^ 3 * ∑ m ∈ torusBallModes L, (2 * π / (L : ℝ)) * ‖intVec m‖

lemma mem_torusBallModesZero {L : ℕ} {m : Fin 3 → ℤ} :
    m ∈ torusBallModesZero L ↔ ‖intVec m‖ < (L : ℝ) / 2 := by
  unfold torusBallModesZero
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  have hiff : 4 * ∑ i : Fin 3, (m i) ^ 2 < (L : ℤ) ^ 2 ↔ ‖intVec m‖ < (L : ℝ) / 2 := by
    have hL : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
    have hsq : ‖intVec m‖ < (L : ℝ) / 2 ↔ ‖intVec m‖ ^ 2 < ((L : ℝ) / 2) ^ 2 := by
      constructor
      · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
      · intro h
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ hL hge 2
        linarith
    rw [hsq, intVec_norm_sq]
    have hcast : ((4 * ∑ i : Fin 3, (m i) ^ 2 : ℤ) : ℝ) < (((L : ℤ) ^ 2 : ℤ) : ℝ) ↔
        4 * ∑ i : Fin 3, (m i) ^ 2 < (L : ℤ) ^ 2 := Int.cast_lt
    rw [← hcast]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨fun i => ?_, hlt⟩
    have hi : |(m i : ℝ)| ≤ ‖intVec m‖ := by
      simpa [intVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec m) i
    have hbound : |(m i : ℝ)| < (L : ℝ) := by linarith
    have hlo : (-(L : ℤ) : ℝ) ≤ (m i : ℝ) := by
      have := (abs_lt.1 hbound).1; push_cast; linarith
    have hhi : (m i : ℝ) ≤ ((L : ℤ) : ℝ) := by
      have := (abs_lt.1 hbound).2; push_cast; linarith
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

lemma mem_torusBallModes {L : ℕ} {m : Fin 3 → ℤ} :
    m ∈ torusBallModes L ↔ m ≠ 0 ∧ ‖intVec m‖ < (L : ℝ) / 2 := by
  simp only [torusBallModes, Finset.mem_erase, mem_torusBallModesZero]

lemma zero_mem_torusBallModesZero {L : ℕ} (hL : 0 < L) : (0 : Fin 3 → ℤ) ∈ torusBallModesZero L := by
  rw [mem_torusBallModesZero, intVec_zero, norm_zero]
  positivity

lemma card_torusBallModesZero {L : ℕ} (hL : 0 < L) :
    (torusBallModesZero L).card = torusBallModeCount L + 1 := by
  unfold torusBallModeCount torusBallModes
  have h := Finset.card_erase_add_one (zero_mem_torusBallModesZero hL)
  omega

/-- Closed unit cube centered at `m ∈ ℤ³`. -/
def unitCellClosed (m : Fin 3 → ℤ) : Set Vec3 :=
  closedBox (fun i => (m i : ℝ) - 1 / 2) (fun i => (m i : ℝ) + 1 / 2)

lemma volume_unitCellOpen (m : Fin 3 → ℤ) :
    (volume : Measure Vec3) (openCube (intVec m) 1) = 1 := by
  rw [volume_openCube (intVec m) zero_le_one]
  norm_num

lemma volume_unitCellClosed (m : Fin 3 → ℤ) :
    (volume : Measure Vec3) (unitCellClosed m) = 1 := by
  rw [unitCellClosed, volume_closedBox]
  have hsub : ∀ i : Fin 3, ((m i : ℝ) + 1 / 2) - ((m i : ℝ) - 1 / 2) = 1 := fun i => by ring
  simp_rw [hsub]
  norm_num

lemma dist_le_half_sqrt3_of_mem_unitCellClosed {m : Fin 3 → ℤ} {x : Vec3}
    (hx : x ∈ unitCellClosed m) : ‖x - intVec m‖ ≤ √3 / 2 := by
  have hsq : ‖x - intVec m‖ ^ 2 ≤ (√3 / 2) ^ 2 := by
    rw [norm_sq_vec]
    have hcoord : ∀ i : Fin 3, ((x - intVec m) i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i
      have hmi := hx i
      simp only [Set.mem_Icc] at hmi
      have habs : |x i - (m i : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have hsq' : (x i - (m i : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [intVec_apply] using hsq'
    calc ∑ i : Fin 3, ((x - intVec m) i) ^ 2
        ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 / 4 := by norm_num
      _ = (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnn : 0 ≤ √3 / 2 := by positivity
  by_contra hgt
  push Not at hgt
  have := pow_lt_pow_left₀ hgt hnn (by norm_num : 2 ≠ 0)
  linarith

lemma pairwiseDisjoint_unitCellOpen :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3 → ℤ)) fun m => openCube (intVec m) 1 := by
  intro m _ n _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  apply hne
  funext i
  have hm := hxm i
  have hn := hxn i
  simp only [intVec_apply, Set.mem_Ioo] at hm hn
  have hlt1 : (m i : ℝ) < (n i : ℝ) + 1 := by linarith
  have hlt2 : (n i : ℝ) < (m i : ℝ) + 1 := by linarith
  have h1 : m i < n i + 1 := by exact_mod_cast hlt1
  have h2 : n i < m i + 1 := by exact_mod_cast hlt2
  omega

/-- **Equation `eq:rhom-torus` (Section 4.1)**: for every integer `L ≥ 4`,
`(π / 3) (1 - √3 / L)³ - 2 / L³ ≤ ρ_m^{𝕋_L} ≤ (π / 3) (1 + √3 / L)³`. -/
theorem eq_rhom_torus {L : ℕ} (hL : 4 ≤ L) :
    π / 3 * (1 - √3 / (L : ℝ)) ^ 3 - 2 / (L : ℝ) ^ 3 ≤ rhoMTorus L ∧
    rhoMTorus L ≤ π / 3 * (1 + √3 / (L : ℝ)) ^ 3 := by
  have hLpos : 0 < L := by omega
  have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hsqrt3_lt2 : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcard : (torusBallModesZero L).card = torusBallModeCount L + 1 := card_torusBallModesZero hLpos
  have hpi := pi_pos
  constructor
  · -- Lower bound: `B(0, L/2 - √3/2) ⊆ ⋃_{m ∈ torusBallModesZero L} unitCellClosed m`.
    have hrad_nn : 0 ≤ (L : ℝ) / 2 - √3 / 2 := by linarith
    have hsub : Metric.ball (0 : Vec3) ((L : ℝ) / 2 - √3 / 2)
        ⊆ ⋃ m ∈ torusBallModesZero L, unitCellClosed m := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      let m : Fin 3 → ℤ := fun i => round (x i)
      have hxm : x ∈ unitCellClosed m := by
        intro i
        have habs : |x i - (m i : ℝ)| ≤ 1 / 2 := abs_sub_round (x i)
        have hlr := abs_le.1 habs
        exact ⟨by linarith, by linarith⟩
      have hm_mem : m ∈ torusBallModesZero L := by
        rw [mem_torusBallModesZero]
        have hdist : ‖intVec m - x‖ ≤ √3 / 2 := by
          rw [norm_sub_rev]
          exact dist_le_half_sqrt3_of_mem_unitCellClosed hxm
        calc ‖intVec m‖ = ‖x + (intVec m - x)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖intVec m - x‖ := norm_add_le _ _
          _ < ((L : ℝ) / 2 - √3 / 2) + √3 / 2 := add_lt_add_of_lt_of_le hx hdist
          _ = (L : ℝ) / 2 := by ring
      exact Set.mem_biUnion hm_mem hxm
    have hvol_le : (volume : Measure Vec3) (Metric.ball (0 : Vec3) ((L : ℝ) / 2 - √3 / 2))
        ≤ ∑ m ∈ torusBallModesZero L, (volume : Measure Vec3) (unitCellClosed m) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    rw [volume_ball_vec3 hrad_nn] at hvol_le
    simp only [volume_unitCellClosed, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hvol_le
    have hreal : 4 * π / 3 * ((L : ℝ) / 2 - √3 / 2) ^ 3 ≤ ((torusBallModeCount L + 1 : ℕ) : ℝ) := by
      have h1 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hvol_le
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h1
      exact h1
    push_cast at hreal
    have hfac : 4 * π / 3 * ((L : ℝ) / 2 - √3 / 2) ^ 3
        = (L : ℝ) ^ 3 / 2 * (π / 3 * (1 - √3 / (L : ℝ)) ^ 3) := by
      field_simp [hLr_pos.ne']; ring
    rw [hfac] at hreal
    unfold rhoMTorus
    have hdiv := div_le_div_of_nonneg_right (show (L : ℝ) ^ 3 * (π / 3 * (1 - √3 / (L : ℝ)) ^ 3) - 2
        ≤ 2 * (torusBallModeCount L : ℝ) by linarith) (pow_nonneg hLr_pos.le 3)
    have hlhs : ((L : ℝ) ^ 3 * (π / 3 * (1 - √3 / (L : ℝ)) ^ 3) - 2) / (L : ℝ) ^ 3
        = π / 3 * (1 - √3 / (L : ℝ)) ^ 3 - 2 / (L : ℝ) ^ 3 := by
      field_simp [hLr_pos.ne']
    linarith
  · -- Upper bound: `⋃_{m ∈ torusBallModesZero L} openCube (intVec m) 1 ⊆ B(0, L/2 + √3/2)`.
    have hrad_nn : 0 ≤ (L : ℝ) / 2 + √3 / 2 := by positivity
    have hsub : (⋃ m ∈ torusBallModesZero L, openCube (intVec m) 1)
        ⊆ Metric.ball (0 : Vec3) ((L : ℝ) / 2 + √3 / 2) := by
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      rcases hx with ⟨m, hm, hxm⟩
      rw [mem_torusBallModesZero] at hm
      rw [Metric.mem_ball, dist_zero_right]
      have hxm' : x ∈ unitCellClosed m := openBox_subset_closedBox _ _ hxm
      have hdist := dist_le_half_sqrt3_of_mem_unitCellClosed hxm'
      calc ‖x‖ = ‖intVec m + (x - intVec m)‖ := by abel_nf
        _ ≤ ‖intVec m‖ + ‖x - intVec m‖ := norm_add_le _ _
        _ < (L : ℝ) / 2 + √3 / 2 := add_lt_add_of_lt_of_le hm hdist
    have hdisj : Set.PairwiseDisjoint (↑(torusBallModesZero L) : Set (Fin 3 → ℤ))
        fun m => openCube (intVec m) 1 :=
      pairwiseDisjoint_unitCellOpen.subset (Set.subset_univ _)
    have hvol_eq : (volume : Measure Vec3) (⋃ m ∈ torusBallModesZero L, openCube (intVec m) 1)
        = ∑ m ∈ torusBallModesZero L, (volume : Measure Vec3) (openCube (intVec m) 1) :=
      measure_biUnion_finset hdisj fun m _ => measurableSet_openCube (intVec m) 1
    have hvol_le : ∑ m ∈ torusBallModesZero L, (volume : Measure Vec3) (openCube (intVec m) 1)
        ≤ (volume : Measure Vec3) (Metric.ball (0 : Vec3) ((L : ℝ) / 2 + √3 / 2)) := by
      rw [← hvol_eq]; exact measure_mono hsub
    rw [volume_ball_vec3 hrad_nn] at hvol_le
    simp only [volume_unitCellOpen, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hvol_le
    have hreal : ((torusBallModeCount L + 1 : ℕ) : ℝ) ≤ 4 * π / 3 * ((L : ℝ) / 2 + √3 / 2) ^ 3 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h1
      exact h1
    push_cast at hreal
    have hfac : 4 * π / 3 * ((L : ℝ) / 2 + √3 / 2) ^ 3
        = (L : ℝ) ^ 3 / 2 * (π / 3 * (1 + √3 / (L : ℝ)) ^ 3) := by
      field_simp [hLr_pos.ne']; ring
    rw [hfac] at hreal
    unfold rhoMTorus
    rw [div_le_iff₀ (pow_pos hLr_pos 3)]
    linarith

lemma rhoMTorus_nonneg (L : ℕ) : 0 ≤ rhoMTorus L := by
  unfold rhoMTorus; positivity

/-- Strict upper bound `ρ_m^{𝕋_L} < π` for all `L ≥ 4` (used in Proposition 6.9(ii)). -/
theorem rhoMTorus_lt_pi {L : ℕ} (hL : 4 ≤ L) : rhoMTorus L < π := by
  have hup := (eq_rhom_torus hL).2
  have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsqrt3 : √3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiv : √3 / (L : ℝ) < 7 / 16 := by
    calc √3 / (L : ℝ) ≤ √3 / 4 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hLr
      _ < (7 / 4) / 4 := div_lt_div_of_pos_right hsqrt3 (by norm_num)
      _ = 7 / 16 := by norm_num
  have hcub : (1 + √3 / (L : ℝ)) ^ 3 < 3 := by
    have h1 : (1 + √3 / (L : ℝ)) ^ 3 < (1 + 7 / 16 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h2 : (1 + 7 / 16 : ℝ) ^ 3 < 3 := by norm_num
    linarith
  have hpi := pi_pos
  have hlt : π / 3 * (1 + √3 / (L : ℝ)) ^ 3 < π := by nlinarith
  linarith

/-- Convergence of the torus mode density `ρ_m^{𝕋_L} → π / 3` as `L → ∞`. -/
theorem rhoMTorus_tendsto : Tendsto rhoMTorus atTop (nhds (π / 3)) := by
  have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun L : ℕ => π / 3 * (1 - √3 / (L : ℝ)) ^ 3 - 2 / (L : ℝ) ^ 3)
      atTop (nhds (π / 3)) := by
    have h1 : Tendsto (fun L : ℕ => √3 / (L : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul √3
    have h2 : Tendsto (fun L : ℕ => (1 - √3 / (L : ℝ)) ^ 3) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 3
    have h3 : Tendsto (fun L : ℕ => 2 / (L : ℝ) ^ 3) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, inv_pow] using (hinv.pow 3).const_mul 2
    simpa using (h2.const_mul (π / 3)).sub h3
  have hhi : Tendsto (fun L : ℕ => π / 3 * (1 + √3 / (L : ℝ)) ^ 3) atTop (nhds (π / 3)) := by
    have h1 : Tendsto (fun L : ℕ => √3 / (L : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul √3
    have h2 : Tendsto (fun L : ℕ => (1 + √3 / (L : ℝ)) ^ 3) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).pow 3
    simpa using h2.const_mul (π / 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with L hL
    exact (eq_rhom_torus hL).1
  · filter_upwards [eventually_ge_atTop 4] with L hL
    exact (eq_rhom_torus hL).2

/-- **Lemma 6.8 (`lem:weight`), torus frequency density bound**:
`ρ'_m^L ≤ π ρ_m^{𝕋_L} ≤ 2 π²` for all `L ≥ 4`. -/
theorem rhoMPrimeTorus_le {L : ℕ} (hL : 4 ≤ L) :
    rhoMPrimeTorus L ≤ π * rhoMTorus L ∧ π * rhoMTorus L ≤ 2 * π ^ 2 := by
  have hpi := pi_pos
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  constructor
  · unfold rhoMPrimeTorus rhoMTorus torusBallModeCount
    have hsum : ∑ m ∈ torusBallModes L, (2 * π / (L : ℝ)) * ‖intVec m‖
        ≤ ∑ _m ∈ torusBallModes L, π := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hlt := (mem_torusBallModes.1 hm).2
      have hle : (2 * π / (L : ℝ)) * ‖intVec m‖ ≤ (2 * π / (L : ℝ)) * ((L : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have heq : (2 * π / (L : ℝ)) * ((L : ℝ) / 2) = π := by field_simp [hLr_pos.ne']
      linarith
    calc 2 / (L : ℝ) ^ 3 * ∑ m ∈ torusBallModes L, (2 * π / (L : ℝ)) * ‖intVec m‖
        ≤ 2 / (L : ℝ) ^ 3 * ∑ _m ∈ torusBallModes L, π :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = π * (2 * ((torusBallModes L).card : ℝ) / (L : ℝ) ^ 3) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · have hlt := rhoMTorus_lt_pi hL
    nlinarith

end IntegerLatticeAndVolume

section OddLCubicSincBasis

/-- Symmetric integer cubic mode set `[-⌊L/2⌋, ⌊L/2⌋]³`. For odd `L = 2M + 1`, this has
cardinality `L³` and is invariant under `k ↦ -k`. -/
def cubicModes (L : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)

/-- Wavevector `κ = (2π / L) k` on `𝕋_L`. -/
def torusLatticeWaveVec (L : ℕ) (k : Fin 3 → ℤ) : Vec3 :=
  (2 * π / (L : ℝ)) • intVec k

/-- Normalized plane wave `e_k(x) = L^{-3/2} exp(i κ · x)` on `(0, L)³`. -/
def torusPlaneWave (L : ℕ) (k : Fin 3 → ℤ) (x : Vec3) : ℂ :=
  (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k, x⟫_ℝ : ℂ))

/-- Cubic-band sinc function centered at `a ∈ ℝ³`:
`sinc_a(x) = L^{-3} ∑_{k ∈ cubicModes L} exp(i (2π / L) k · (x - a))`. -/
def torusSinc (L : ℕ) (a x : Vec3) : ℂ :=
  ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
    ∑ k ∈ cubicModes L, Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k, x - a⟫_ℝ : ℂ))

/-- Integer site coordinates `siteVec m ∈ {0, ..., L - 1}³ ⊂ Vec3`. -/
def siteVec {L : ℕ} (m : Fin 3 → Fin L) : Vec3 :=
  intVec fun i => (m i : ℤ)

lemma card_cubicModes_of_odd {L : ℕ} (hL : Odd L) : (cubicModes L).card = L ^ 3 := by
  rcases hL with ⟨M, rfl⟩
  unfold cubicModes
  rw [Fintype.card_piFinset]
  have hdiv : (2 * M + 1) / 2 = M := by omega
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv, Int.card_Icc]
  have hcard : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [hcard]

lemma neg_mem_cubicModes {L : ℕ} {k : Fin 3 → ℤ} (hk : k ∈ cubicModes L) :
    -k ∈ cubicModes L := by
  unfold cubicModes at hk ⊢
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hk ⊢
  intro i
  rcases hk i with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

lemma torusBallModes_subset_cubicModes {L : ℕ} (hL : Odd L) :
    torusBallModes L ⊆ cubicModes L := by
  intro m hm
  have hlt := (mem_torusBallModes.1 hm).2
  unfold cubicModes
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]
  rcases hL with ⟨M, rfl⟩
  have hdiv : (2 * M + 1) / 2 = M := by omega
  rw [hdiv]
  intro i
  have hi : |(m i : ℝ)| ≤ ‖intVec m‖ := by
    simpa [intVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec m) i
  have habs : |(m i : ℝ)| < ((2 * M + 1 : ℕ) : ℝ) / 2 := lt_of_le_of_lt hi hlt
  have hlr := abs_lt.1 habs
  have hlo : (-(M : ℤ) : ℝ) - 1 < (m i : ℝ) := by push_cast at hlr ⊢; linarith
  have hhi : (m i : ℝ) < (M : ℝ) + 1 := by push_cast at hlr ⊢; linarith
  have hloZ : -(M : ℤ) - 1 < m i := by exact_mod_cast hlo
  have hhiZ : m i < (M : ℤ) + 1 := by exact_mod_cast hhi
  omega

lemma norm_torusLatticeWaveVec_lt_pi_of_ball {L : ℕ} (hL : 0 < L) {m : Fin 3 → ℤ}
    (hm : m ∈ torusBallModes L) : ‖torusLatticeWaveVec L m‖ < π := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlt := (mem_torusBallModes.1 hm).2
  unfold torusLatticeWaveVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 2 * π / (L : ℝ) * ‖intVec m‖ < 2 * π / (L : ℝ) * ((L : ℝ) / 2) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
    _ = π := by field_simp [hLr.ne']

lemma norm_torusLatticeWaveVec_le_sqrt3_pi {L : ℕ} (hL : Odd L) {k : Fin 3 → ℤ}
    (hk : k ∈ cubicModes L) : ‖torusLatticeWaveVec L k‖ ≤ √3 * π := by
  have hpi := pi_pos
  rcases hL with ⟨M, rfl⟩
  have hLr : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (2 * M + 1) / 2 = M := by omega
  unfold cubicModes at hk
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, hdiv] at hk
  have hsq : ‖torusLatticeWaveVec (2 * M + 1) k‖ ^ 2 ≤ (√3 * π) ^ 2 := by
    rw [norm_sq_vec]
    have hcoord : ∀ i : Fin 3, (torusLatticeWaveVec (2 * M + 1) k i) ^ 2 ≤ π ^ 2 := by
      intro i
      rcases hk i with ⟨h1, h2⟩
      have habs : |(k i : ℝ)| ≤ (M : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hle : |torusLatticeWaveVec (2 * M + 1) k i| ≤ π := by
        simp only [torusLatticeWaveVec, PiLp.smul_apply, smul_eq_mul, intVec_apply, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * π / ((2 * M + 1 : ℕ) : ℝ))]
        have h2M : 2 * (M : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc 2 * π / ((2 * M + 1 : ℕ) : ℝ) * |(k i : ℝ)|
            ≤ 2 * π / ((2 * M + 1 : ℕ) : ℝ) * (M : ℝ) :=
              mul_le_mul_of_nonneg_left habs (by positivity)
          _ = π * (2 * (M : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) := by ring
          _ ≤ π * 1 := mul_le_mul_of_nonneg_left ((div_le_one hLr).2 h2M) hpi.le
          _ = π := mul_one _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc ∑ i : Fin 3, (torusLatticeWaveVec (2 * M + 1) k i) ^ 2
        ≤ ∑ _i : Fin 3, π ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * π ^ 2 := by norm_num
      _ = (√3 * π) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  by_contra hgt
  push Not at hgt
  have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
  linarith

/-- For odd `L`, `torusSinc L a x` is strictly real-valued (Section 4.1 & 6.1). -/
theorem torusSinc_im_eq_zero {L : ℕ} (a x : Vec3) :
    (torusSinc L a x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold torusSinc
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_bij (fun k _ => -k) (fun k hk => neg_mem_cubicModes hk)
    (fun k₁ _ k₂ _ h => neg_inj.1 h)
    (fun k hk => ⟨-k, neg_mem_cubicModes hk, neg_neg k⟩) fun k _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, torusLatticeWaveVec, intVec_neg, smul_neg,
    inner_neg_left, Complex.ofReal_neg]
  ring

/-- Translation covariance of `torusSinc`: shifting both `a` and `x` by `τ` preserves `sinc`. -/
theorem torusSinc_shift_invariant (L : ℕ) (a x τ : Vec3) :
    torusSinc L (a + τ) (x + τ) = torusSinc L a x := by
  unfold torusSinc
  have hsub : (x + τ) - (a + τ) = x - a := by abel
  rw [hsub]

/-- 1D Fourier orthogonality on `[0, L]`:
`∫ t in 0..L, exp(2π i n t / L) = if n = 0 then L else 0`. -/
private lemma intervalIntegral_exp_torus1D {L : ℕ} (hL : 0 < L) (n : ℤ) :
    ∫ t in (0 : ℝ)..(L : ℝ), Complex.exp (Complex.I * ((2 * π / (L : ℝ) * (n : ℝ) * t : ℝ) : ℂ))
      = if n = 0 then (L : ℂ) else 0 := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, mul_one, Complex.real_smul, Complex.ofReal_natCast]
  · simp only [hn, ↓reduceIte]
    set c : ℂ := Complex.I * ((2 * π * (n : ℝ) / (L : ℝ) : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
      have hpi := pi_pos
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi.ne') hn') hLr.ne'
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((2 * π / (L : ℝ) * (n : ℝ) * t : ℝ) : ℂ)))
        = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      funext t; congr 1; simp only [c, Complex.ofReal_mul, Complex.ofReal_div]; ring
    rw [hfun]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (L : ℝ),
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t :=
        (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
      have h3 := h2.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 (L : ℝ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have htop : c * ((L : ℝ) : ℂ) = (n : ℂ) * (2 * ↑π * Complex.I) := by
      simp only [c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_intCast, Complex.ofReal_natCast]
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
      field_simp [hLc]
    rw [htop, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- 3D integral of a product of coordinate functions on `openOriginCube L = (0, L)³`. -/
private lemma setIntegral_openOriginCube_prod {L : ℝ} (hL : 0 ≤ L) (g : Fin 3 → ℝ → ℂ) :
    ∫ x in openOriginCube L, ∏ i : Fin 3, g i (x i)
      = ∏ i : Fin 3, ∫ t in (0 : ℝ)..L, g i t := by
  have heq : ∫ x in openOriginCube L, ∏ i : Fin 3, g i (x i)
      = ∫ y in Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L), ∏ i : Fin 3, g i (y i) := by
    have hpre : openOriginCube L = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L) := openBox_eq_preimage_pi _ _
    rw [hpre]
    have hmp := measurePreserving_vecMeasurableEquivPi 3
    have h := hmp.setIntegral_preimage_emb (vecMeasurableEquivPi 3).measurableEmbedding
      (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) (Set.univ.pi fun _ : Fin 3 => Set.Ioo (0 : ℝ) L)
    exact h
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i))
      = fun y : Fin 3 → ℝ => ∏ i : Fin 3, (Set.Ioo (0 : ℝ) L).indicator (g i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L)
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hL,
    integral_Ioc_eq_integral_Ioo]

/-- Exact `L²((0, L)³)` orthonormality of the torus plane waves `torusPlaneWave L k`. -/
theorem torusPlaneWave_orthonormal_box {L : ℕ} (hL : 0 < L) (k k' : Fin 3 → ℤ) :
    ∫ x in openOriginCube (L : ℝ),
        starRingEnd ℂ (torusPlaneWave L k x) * torusPlaneWave L k' x
      = if k = k' then 1 else 0 := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpt : ∀ x : Vec3,
      starRingEnd ℂ (torusPlaneWave L k x) * torusPlaneWave L k' x
        = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
            ∏ i : Fin 3, Complex.exp (Complex.I * ((2 * π / (L : ℝ) * ((k' i - k i : ℤ) : ℝ) * x i : ℝ) : ℂ)) := by
    intro x
    unfold torusPlaneWave
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hpre : (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
        = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add hLr, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg hLr.le]
      norm_cast
    rw [mul_mul_mul_comm, hpre, ← Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, torusLatticeWaveVec,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, PiLp.smul_apply,
      smul_eq_mul, intVec_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpt]
  rw [integral_const_mul,
    setIntegral_openOriginCube_prod hLr.le (g := fun i t =>
      Complex.exp (Complex.I * ((2 * π / (L : ℝ) * ((k' i - k i : ℤ) : ℝ) * t : ℝ) : ℂ)))]
  simp_rw [intervalIntegral_exp_torus1D hL]
  by_cases hkk : k = k'
  · subst hkk
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hLc : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 hL.ne')
    push_cast
    field_simp [hLc]
  · simp only [hkk, ↓reduceIte]
    have hex : ∃ i : Fin 3, k' i - k i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hkk
      funext i
      exact (sub_eq_zero.1 (hall i)).symm
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin 3, if k' i - k i = 0 then (L : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0, mul_zero]

/-- 1D finite geometric sum over the symmetric odd-`L` mode range `[-M, M]`. -/
private lemma sum_exp_odd_1D {L : ℕ} (hL : Odd L) (d : ℤ) :
    ∑ r ∈ Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ),
        Complex.exp (Complex.I * ((2 * π / (L : ℝ) * (r : ℝ) * (d : ℝ) : ℝ) : ℂ))
      = if (L : ℤ) ∣ d then (L : ℂ) else 0 := by
  rcases hL with ⟨M, rfl⟩
  have hdiv : (2 * M + 1) / 2 = M := by omega
  rw [hdiv]
  set L' : ℕ := 2 * M + 1
  have hLpos : 0 < L' := by positivity
  have hLr : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hLpos
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * π * (d : ℝ) / (L' : ℝ) : ℝ) : ℂ))
  have hterm : ∀ r : ℤ,
      Complex.exp (Complex.I * ((2 * π / (L' : ℝ) * (r : ℝ) * (d : ℝ) : ℝ) : ℂ))
        = ζ ^ r := by
    intro r
    rw [← Complex.exp_int_mul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring
  simp_rw [hterm]
  by_cases hdvd : (L' : ℤ) ∣ d
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, hq⟩
    have hζ1 : ζ = 1 := by
      have harg : Complex.I * ((2 * π * (d : ℝ) / (L' : ℝ) : ℝ) : ℂ)
          = (q : ℂ) * (2 * ↑π * Complex.I) := by
        have hLc : (L' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hLpos.ne'
        have hqC : (d : ℂ) = (L' : ℂ) * (q : ℂ) := by exact_mod_cast hq
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_intCast, Complex.ofReal_natCast, hqC]
        field_simp [hLc]
      rw [show ζ = Complex.exp _ from rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hζ1, one_zpow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : ((M : ℤ) + 1 - -(M : ℤ)).toNat = L' := by omega
    rw [hcard]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have him : (2 * π * (d : ℝ) / (L' : ℝ)) = (q : ℝ) * (2 * π) := by
        have := congrArg Complex.im hq
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul,
          add_zero, mul_zero, zero_add, Complex.mul_re] at this
        norm_num at this
        linarith
      have hpi := pi_pos
      have hdq : (d : ℝ) = ((L' : ℤ) * q : ℤ) := by
        push_cast
        field_simp [hLr.ne', hpi.ne'] at him
        linarith
      exact hdvd ⟨q, by exact_mod_cast hdq⟩
    have hζ_pow : ζ ^ (L' : ℤ) = 1 := by
      rw [← Complex.exp_int_mul]
      have harg : (L' : ℤ) * (Complex.I * ((2 * π * (d : ℝ) / (L' : ℝ) : ℝ) : ℂ))
          = (d : ℂ) * (2 * ↑π * Complex.I) := by
        have hLc : (L' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hLpos.ne'
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_intCast, Complex.ofReal_natCast, Int.cast_natCast]
        field_simp [hLc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hshift : (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ζ ^ r)
        = ζ ^ (-(M : ℤ)) * ∑ j ∈ Finset.range L', ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => (r + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        simp only [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_Icc] at hr₁ hr₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - (M : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        rw [← zpow_natCast ζ, ← zpow_add₀ (Complex.exp_ne_zero _)]
        congr 1
        omega
    rw [hshift]
    have hgeom : (ζ - 1) * ∑ j ∈ Finset.range L', ζ ^ j = 0 := by
      rw [mul_comm, geom_sum_mul]
      have hnat : ζ ^ L' = 1 := by simpa [zpow_natCast] using hζ_pow
      rw [hnat, sub_self]
    have hsum0 : ∑ j ∈ Finset.range L', ζ ^ j = 0 :=
      (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hζ_ne)
    rw [hsum0, mul_zero]

/-- Discrete Fourier matrix `U_{k, m} = L^{-3/2} exp(-i κ · (m + τ))` mapping sinc sites
`m ∈ (Fin L)³` to cubic Fourier modes `k ∈ cubicModes L`. -/
def torusDFTMatrix (L : ℕ) (τ : Vec3) :
    Matrix (cubicModes L) (Fin 3 → Fin L) ℂ :=
  fun k m =>
    (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ))

/-- Expansion of `torusSinc` in the plane-wave basis via `torusDFTMatrix`. -/
lemma torusSinc_eq_sum_planeWave {L : ℕ} (hL : 0 < L) (τ : Vec3) (m : Fin 3 → Fin L) (x : Vec3) :
    torusSinc L (siteVec m + τ) x
      = ∑ k : cubicModes L, torusDFTMatrix L τ k m * torusPlaneWave L k.1 x := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold torusSinc torusDFTMatrix torusPlaneWave
  rw [Finset.mul_sum, ← Finset.sum_attach (cubicModes L)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpre : (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
      = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_add hLr, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -(3 : ℝ) by norm_num,
      Real.rpow_neg hLr.le]
    norm_cast
  rw [mul_mul_mul_comm, hpre, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, Complex.ofReal_sub]
  ring

/-- The DFT matrix `torusDFTMatrix L τ` has orthonormal columns (`Uᴴ * U = 1`) for odd `L` and
every translation `τ ∈ ℝ³`. -/
theorem torusDFTMatrix_conjTranspose_mul_self {L : ℕ} (hL : Odd L) (τ : Vec3) :
    (torusDFTMatrix L τ)ᴴ * torusDFTMatrix L τ = 1 := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  ext m n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply,
    torusDFTMatrix]
  have hterm : ∀ k : cubicModes L,
      starRingEnd ℂ ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ))) *
      ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec n + τ⟫_ℝ : ℂ)))
      = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
          ∏ i : Fin 3, Complex.exp (Complex.I *
            ((2 * π / (L : ℝ) * (k.1 i : ℝ) * (((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) := by
    intro k
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hpre : (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
        = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add hLr, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg hLr.le]
      norm_cast
    rw [mul_mul_mul_comm, hpre, ← Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have hdiff : ⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ - ⟪torusLatticeWaveVec L k.1, siteVec n + τ⟫_ℝ
        = ⟪torusLatticeWaveVec L k.1, siteVec m - siteVec n⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have hlin : Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ) +
        -Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec n + τ⟫_ℝ : ℂ)
        = Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m - siteVec n⟫_ℝ : ℂ) := by
      rw [← hdiff, Complex.ofReal_sub]; ring
    rw [hlin]
    simp only [torusLatticeWaveVec, siteVec, ← intVec_sub, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul, intVec_apply, Pi.sub_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (cubicModes L)
    (fun k => ∏ i : Fin 3, Complex.exp (Complex.I *
      ((2 * π / (L : ℝ) * (k i : ℝ) * (((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)))]
  have hprod : ∑ k ∈ cubicModes L,
        ∏ i : Fin 3, Complex.exp (Complex.I *
          ((2 * π / (L : ℝ) * (k i : ℝ) * (((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ) : ℝ) : ℂ))
      = ∏ i : Fin 3, ∑ r ∈ Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ),
          Complex.exp (Complex.I *
            ((2 * π / (L : ℝ) * (r : ℝ) * (((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) := by
    unfold cubicModes
    exact (Finset.prod_univ_sum (t := fun _ : Fin 3 => Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ))
      (f := fun i r => Complex.exp (Complex.I *
        ((2 * π / (L : ℝ) * (r : ℝ) * (((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)))).symm
  rw [hprod]
  simp_rw [sum_exp_odd_1D hL]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, dvd_zero, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hLc : ((L : ℝ) : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hLpos.ne')
    push_cast
    field_simp [hLc]
  · simp only [hmn, ↓reduceIte]
    have hex : ∃ i : Fin 3, ¬ (L : ℤ) ∣ ((m i : ℤ) - (n i : ℤ)) := by
      by_contra hall
      push Not at hall
      apply hmn
      funext i
      rcases hall i with ⟨q, hq⟩
      have hmi : (m i : ℤ) < L := by exact_mod_cast (m i).2
      have hni : (n i : ℤ) < L := by exact_mod_cast (n i).2
      have hm0 : 0 ≤ (m i : ℤ) := Nat.cast_nonneg _
      have hn0 : 0 ≤ (n i : ℤ) := Nat.cast_nonneg _
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      have heq : (m i : ℤ) = (n i : ℤ) := by omega
      exact Fin.ext (by exact_mod_cast heq)
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin 3, if (L : ℤ) ∣ ((m i : ℤ) - (n i : ℤ)) then (L : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0, mul_zero]

/-- Exact `L²((0, L)³)` orthonormality of the translated cubic sinc basis
`{torusSinc L (siteVec m + τ) : m ∈ (Fin L)³}` for every odd `L` and every `τ ∈ ℝ³`
(Sections 4.1, 6.1, and Proposition 6.9(iv)). -/
theorem torusSinc_orthonormal_box {L : ℕ} (hL : Odd L) (τ : Vec3) (m n : Fin 3 → Fin L) :
    ∫ x in openOriginCube (L : ℝ),
        starRingEnd ℂ (torusSinc L (siteVec m + τ) x) * torusSinc L (siteVec n + τ) x
      = if m = n then 1 else 0 := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hpt : ∀ x : Vec3,
      starRingEnd ℂ (torusSinc L (siteVec m + τ) x) * torusSinc L (siteVec n + τ) x
        = ∑ k : cubicModes L, ∑ k' : cubicModes L,
            (starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k' n) *
              (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x) := by
    intro x
    rw [torusSinc_eq_sum_planeWave hLpos τ m x, torusSinc_eq_sum_planeWave hLpos τ n x,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [map_mul]; ring
  have hint : ∀ k k' : cubicModes L,
      Integrable (fun x : Vec3 =>
        (starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k' n) *
          (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x))
        (volume.restrict (openOriginCube (L : ℝ))) := by
    intro k k'
    have hcont : Continuous (fun x : Vec3 =>
        (starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k' n) *
          (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x)) := by
      unfold torusPlaneWave
      fun_prop
    have hsub : openOriginCube (L : ℝ) ⊆ closedBox (fun _ => 0) (fun _ => (L : ℝ)) :=
      openBox_subset_closedBox _ _
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set hsub
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k']
  have hinner : ∀ k : cubicModes L,
      ∫ x in openOriginCube (L : ℝ),
          ∑ k' : cubicModes L,
            (starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k' n) *
              (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x)
        = starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k n := by
    intro k
    rw [integral_finsetSum _ fun k' _ => hint k k']
    have hsimp : ∀ k' : cubicModes L,
        ∫ x in openOriginCube (L : ℝ),
            (starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k' n) *
              (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x)
          = if k' = k then starRingEnd ℂ (torusDFTMatrix L τ k m) * torusDFTMatrix L τ k n else 0 := by
      intro k'
      rw [integral_const_mul, torusPlaneWave_orthonormal_box hLpos]
      by_cases hkk : k' = k
      · subst hkk; simp
      · have hne : k.1 ≠ k'.1 := fun h => hkk (Subtype.ext h.symm)
        simp [hkk, hne]
    simp only [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  have hunit := congrFun (congrFun (torusDFTMatrix_conjTranspose_mul_self hL τ) m) n
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hunit

/-- **Proposition 6.9(ii), zero-point trace upper bound**:
For an orthogonal projection `P_in` of trace `3 n_b³` and a Hermitian frequency matrix
`0 ≤ ω ≤ √3 π · I`, `(1 / 2) Re Tr(P_in ω P_in) ≤ (3 √3 π / 2) n_b³`. -/
theorem zero_point_trace_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P_in ω : Matrix n n ℂ} {n_b : ℕ}
    (hP_herm : P_in.IsHermitian) (hP_idem : P_in * P_in = P_in)
    (hP_tr : (Matrix.trace P_in).re = 3 * (n_b : ℝ) ^ 3)
    (hω_le : ω ≤ (√3 * π : ℂ) • (1 : Matrix n n ℂ)) :
    (1 / 2 : ℝ) * (Matrix.trace (P_in * ω * P_in)).re ≤ 3 * √3 * π / 2 * (n_b : ℝ) ^ 3 := by
  have hP_pos : P_in.PosSemidef := by
    have : P_in = P_inᴴ * P_in := by rw [hP_herm.eq, hP_idem]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self P_in
  have hdiff : ((√3 * π : ℂ) • (1 : Matrix n n ℂ) - ω).PosSemidef :=
    Matrix.le_iff.1 hω_le
  have hconj : (P_inᴴ * ((√3 * π : ℂ) • (1 : Matrix n n ℂ) - ω) * P_in).PosSemidef :=
    hdiff.conjTranspose_mul_mul_same P_in
  have htr_nn : 0 ≤ (Matrix.trace (P_inᴴ * ((√3 * π : ℂ) • (1 : Matrix n n ℂ) - ω) * P_in)).re := by
    have := hconj.trace_nonneg
    exact RCLike.nonneg_iff.1 this |>.1
  have hrew : P_inᴴ * ((√3 * π : ℂ) • (1 : Matrix n n ℂ) - ω) * P_in
      = (√3 * π : ℂ) • P_in - P_in * ω * P_in := by
    rw [hP_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hP_idem]
  rw [hrew, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re] at htr_nn
  have hsmul : ((√3 * π : ℂ) • Matrix.trace P_in).re = (√3 * π) * (Matrix.trace P_in).re := by
    have hc : (√3 * π : ℂ) = ((√3 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [smul_eq_mul, hc, Complex.re_ofReal_mul]
  rw [hsmul, hP_tr] at htr_nn
  linarith

end OddLCubicSincBasis

end PauliFierzUV.PaperI
