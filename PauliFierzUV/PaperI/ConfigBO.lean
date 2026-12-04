import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.Foundations.Analysis.Neumann.MagneticNeumann
import PauliFierzUV.PaperI.AbstractBO
import PauliFierzUV.PaperI.AbstractBOAlg
import PauliFierzUV.PaperI.FiniteModeModel
import PauliFierzUV.PaperI.FunctionalScalingExt
import PauliFierzUV.PaperI.GramTrace
import PauliFierzUV.PaperI.HardyGap
import PauliFierzUV.PaperI.Localization
import PauliFierzUV.PaperI.PhaseMultiplication
import PauliFierzUV.PaperI.TorusGeometry
import PauliFierzUV.PaperI.TorusWeights

/-!
# Paper I, Section 6.5: Configuration-Wise Block Born–Oppenheimer Bound (`prop:configBO` & `thm:blockBO`)

Paper I is arXiv:2610.34122. This module proves **Proposition 6.9 (`prop:configBO` (i)–(v))** and
**Corollary 6.10 (`thm:blockBO`)** in the finite-mode torus model on `𝕋_L` (`L` odd, `L ≥ 4`),
parameterized by the Neumann lower-bound condition `(F)` (Eq. `(F)` / Theorem 7.1):

1. **Block-box partition, modular sinc-site alignment, and orthogonal lattice shifts**:
   - `blkCorner`, `blkCube`, `blockBox`: partition of a block box `𝒞_b` of side `n_b = m s` into
     `m³` pairwise disjoint open cubes `Q_k` of side `s`, with null interface
     `volume (𝒞_b \ ⋃_k Q_k) = 0` and block `L¹` Cauchy–Schwarz `∫_{𝒞_b} |ψ| ≤ ∑_k √(m_{Q_k}(ψ) s³)`.
   - `blkSite`: modular embedding `(k, j) ↦ (n₀ + k s + j) mod L` into `(Fin 3 → Fin L)`, injective
     when `m * s ≤ L`, aligning `siteVec (blkSite ...) + (τ + halfVec)` with `blockSincPt` modulo
     `L ℤ³`, with total site count `(m * s)³ = n_b³`.
   - `sincShiftOrth L τ₀ τ`: real orthogonal matrix on `SincIdx L` relating the `τ`-translated sinc
     basis to the base sinc basis; commutes with `freqSinc` and `freqSqSinc`, preserves `torusPhysField`
     and `torusPhysFieldGrad`, and conjugates `weightMatSinc L τ₀ θ_τ` to `weightMatSinc L τ₀ θ_0`.
2. **Electron trial space `ElectronState U`, ground-state energy `W_U(q)`, and measurability**:
   - Normalized `H¹_0(U)` states extended by zero to `ℝ³`, nonemptiness for any nonempty open `U`,
     continuity of `q ↦ electronEnergy U lam e L τ q ψ` (quadratic in `q`), upper semicontinuity
     and Borel measurability of `W_U(q)`, and application of Lemma 6.4(b) (`paperI_lemma_6_4_phase_b`)
     on `blockBox`.
3. **Proposition 6.9 (`prop:configBO`) (i)–(iv)**:
   - Verification of `AbstractBOHyp` (H1)–(H4) with `θ₀ = 1/2`, `C_w = 43`, `c_θ = 1 / (4 C_w)`,
     `γ = (1 - η) λ e² / 2`, `Υ = 2 C_w (1 - η) λ e² / s³`, proving:
     - **(i)** `paperI_proposition_6_9_i`: form lower bound `H_f + W_U ≥ 𝒥` on `C¹_c(ℝ^{3 L³}, ℂ)`
       with measurable `𝒥(q) ≥ inf_ψ J_q(ψ)`;
     - **(ii)** `paperI_proposition_6_9_ii`: `0 ≤ 𝒱_0 ≤ (3 π / 2) n_b³ ≤ (3 √3 π / 2) n_b³`,
       `0 ≤ 𝒟_θ ≤ 30 n_b³`, and `max 0 (1 - 801 log(2 + s) / s) (π / 3) s³ ≤ h_Q ≤ π s³`;
     - **(iii)** `paperI_proposition_6_9_iii`: pointwise AM–GM completion of the square, block sum
       `∑_Q h_Q √(γ ρ̄_Q / 2) ≥ √(1 - η) max 0 (1 - 801 log(2 + s) / s) β ‖ψ‖₁`, and full `J_q(ψ)`
       lower bound with error restricted to `{Q : (Q ∩ U).Nonempty}`;
     - **(iv)** `paperI_proposition_6_9_iv`: joint translation invariance of `u'_Q`, `ℰ_Q`, `h_Q`,
       `𝒱_0`, and `𝒟_θ` under arbitrary `τ ∈ ℝ³`.
4. **Proposition 6.9(v) (`paperI_proposition_6_9_v`)**:
   - Translation averaging over any Borel probability measure `μ` on `ℝ³` with `∀ᵐ τ ∂μ, U ⊆ 𝒞_b + τ`,
     yielding `H_f + W_U ≥ 𝒥_μ` with measurable `𝒥_μ(q) ≥ inf_ψ ∫ J^τ_q(ψ) dμ(τ)` and `τ`-independent
     `h_Q`, `𝒱_0`, `𝒟_θ`.
5. **Corollary 6.10 (`thm:blockBO`, `paperI_corollary_6_10_blockBO`)**:
   - Block Born–Oppenheimer lower bound on `𝒞_e = blockBox n₀ 0 m s` (`n_e = m * s`), connecting
     directly to `FunctionalScalingExt.pfFinfH1` (`F_λ[β]`) with explicit constants `C_h = 801`,
     `C_Dθ = 30`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Matrix MatrixOrder ComplexOrder

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Analysis.Neumann

/-! ### Section 1: Block Partition Geometry, Modular Sinc Alignment, and Orthogonal Lattice Shifts -/

section BlockGeometry

private lemma openCubeD_originCubeCenter (s : ℝ) :
    openCubeD (originCubeCenter s) s = openOriginCube s :=
  openCube_originCubeCenter s

private lemma wrapMod_add_int_mul_local {L : ℝ} (hL : 0 < L) (x : ℝ) (k : ℤ) :
    wrapMod L (x + (k : ℝ) * L) = wrapMod L x := by
  unfold wrapMod
  have hdiv : (x + (k : ℝ) * L) / L + 1 / 2 = (x / L + 1 / 2) + (k : ℝ) := by
    field_simp [hL.ne']; ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast; ring

private lemma torusDist1D_add_left_local {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    torusDist1D L (a + L) b = torusDist1D L a b := by
  unfold torusDist1D
  have h : (a + L) - b = (a - b) + ((1 : ℤ) : ℝ) * L := by push_cast; ring
  rw [h, wrapMod_add_int_mul_local hL]

private lemma torusArcDist1D_add_L {L : ℝ} (hL : 0 < L) (z c s : ℝ) :
    torusArcDist1D L (z + L) c s = torusArcDist1D L z c s := by
  simp only [torusArcDist1D, torusDist1D_add_left_local hL]

private lemma torusArcDist1D_lipschitz_local {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    LipschitzWith 1 (fun z => torusArcDist1D L z c s) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hstep : ∀ u v : ℝ, torusArcDist1D L u c s - torusArcDist1D L v c s ≤ |u - v| := by
    intro u v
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

/-- Half-integer lattice shift `(1/2, 1/2, 1/2) ∈ ℝ³`. -/
def halfVec : Vec3 :=
  WithLp.toLp 2 fun _ : Fin 3 => (1 / 2 : ℝ)

@[simp]
lemma halfVec_apply (i : Fin 3) : halfVec i = 1 / 2 := rfl

/-- Corner of block `k : Fin 3 → Fin m` inside the `τ`-shifted block box with integer base corner `n₀`. -/
def blkCorner {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 => (n₀ i : ℝ) + ((k i : ℕ) : ℝ) * (s : ℝ) + τ i

@[simp]
lemma blkCorner_apply {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) (i : Fin 3) :
    blkCorner n₀ τ s k i = (n₀ i : ℝ) + ((k i : ℕ) : ℝ) * (s : ℝ) + τ i := rfl

lemma blkCorner_add_shift {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) :
    blkCorner n₀ τ s k = blkCorner n₀ 0 s k + τ := by
  ext i; simp [blkCorner]

/-- Open cube `Q_k = blkCorner + (0, s)³` of side `s` in the block partition. -/
def blkCube {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) : Set Vec3 :=
  blockCube (blkCorner n₀ τ s k) s

/-- Open block box `𝒞_b + τ = (n₀ + τ) + (0, m s)³` of side `n_b = m s`. -/
def blockBox (n₀ : Fin 3 → ℤ) (τ : Vec3) (m s : ℕ) : Set Vec3 :=
  openBox (fun i : Fin 3 => (n₀ i : ℝ) + τ i)
    (fun i : Fin 3 => (n₀ i : ℝ) + τ i + ((m * s : ℕ) : ℝ))

lemma isOpen_blkCube {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) :
    IsOpen (blkCube n₀ τ s k) :=
  isOpen_openCube _ _

lemma isOpen_blockBox (n₀ : Fin 3 → ℤ) (τ : Vec3) (m s : ℕ) :
    IsOpen (blockBox n₀ τ m s) :=
  isOpen_openBox _ _

lemma blkCube_eq_openBox {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) :
    blkCube n₀ τ s k =
      openBox (fun i : Fin 3 => blkCorner n₀ τ s k i)
        (fun i : Fin 3 => blkCorner n₀ τ s k i + (s : ℝ)) := by
  ext x
  simp only [blkCube, blockCube, openCube, openCubeD, openBox, blockCenter, mem_ofPred_eq,
    WithLp.ofLp_toLp, Set.mem_Ioo]
  refine forall_congr' fun i => ?_
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma blkCube_subset_blockBox {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) (k : Fin 3 → Fin m) :
    blkCube n₀ τ s k ⊆ blockBox n₀ τ m s := by
  rw [blkCube_eq_openBox]
  intro x hx i
  have hi := hx i
  simp only [blkCorner_apply, Set.mem_Ioo] at hi ⊢
  have hk_lt : (k i : ℕ) + 1 ≤ m := (k i).isLt
  have hk_r : (((k i : ℕ) : ℝ) + 1) * (s : ℝ) ≤ ((m * s : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt) (Nat.cast_nonneg s)
  have hks_nn : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) * (s : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

lemma blkCube_pairwiseDisjoint {m : ℕ} (n₀ : Fin 3 → ℤ) (τ : Vec3) (s : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3 → Fin m)) : Set (Fin 3 → Fin m)) (blkCube n₀ τ s) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (blkCube n₀ τ s k₁) (blkCube n₀ τ s k₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [blkCube_eq_openBox] at hx₁ hx₂
  have hex : ∃ i : Fin 3, k₁ i ≠ k₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 := hx₁ i
  have h2 := hx₂ i
  simp only [blkCorner_apply, Set.mem_Ioo] at h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hstep : ((k₁ i : ℕ) : ℝ) + 1 ≤ ((k₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
    have hmul : (((k₁ i : ℕ) : ℝ) + 1) * (s : ℝ) ≤ ((k₂ i : ℕ) : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg s)
    linarith
  · have hstep : ((k₂ i : ℕ) : ℝ) + 1 ≤ ((k₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
    have hmul : (((k₂ i : ℕ) : ℝ) + 1) * (s : ℝ) ≤ ((k₁ i : ℕ) : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg s)
    linarith

/-- A single coordinate hyperplane `{x : Vec3 | x i = t}` has 3D Lebesgue measure zero. -/
private lemma volume_coord_hyperplane_eq_zero (i : Fin 3) (t : ℝ) :
    (volume : Measure Vec3) {x : Vec3 | x i = t} = 0 := by
  have hpre : {x : Vec3 | x i = t} =
      (vecMeasurableEquivPi 3) ⁻¹' ((fun y : Fin 3 → ℝ => y i) ⁻¹' {t}) := rfl
  rw [hpre, (measurePreserving_vecMeasurableEquivPi 3).measure_preimage
    ((measurable_pi_apply i) (measurableSet_singleton t)).nullMeasurableSet]
  have hsub : ((fun y : Fin 3 → ℝ => y i) ⁻¹' {t}) ⊆
      Set.univ.pi (fun j : Fin 3 => if j = i then {t} else Set.univ) := by
    intro y hy j _
    dsimp only
    split_ifs with hji
    · subst hji; exact hy
    · trivial
  refine measure_mono_null hsub ?_
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun j : Fin 3 => if j = i then {t} else Set.univ) = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The internal faces `blockBox \ ⋃_k blkCube k` have 3D Lebesgue measure zero. -/
lemma volume_blockBox_sdiff_biUnion_blkCube_eq_zero {m s : ℕ} (hs : 0 < s)
    (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    (volume : Measure Vec3)
      (blockBox n₀ τ m s \ ⋃ k : Fin 3 → Fin m, blkCube n₀ τ s k) = 0 := by
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let faces : Set Vec3 :=
    ⋃ i : Fin 3, ⋃ r : Fin (m + 1), {x : Vec3 | x i = (n₀ i : ℝ) + τ i + ((r : ℕ) : ℝ) * (s : ℝ)}
  have hfaces0 : (volume : Measure Vec3) faces = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun r => ?_
    exact volume_coord_hyperplane_eq_zero i _
  refine measure_mono_null ?_ hfaces0
  intro x hx
  rcases hx with ⟨hbox, hnot⟩
  by_contra hnot_face
  apply hnot
  have hex_k : ∀ i : Fin 3, ∃ ki : Fin m,
      (n₀ i : ℝ) + ((ki : ℕ) : ℝ) * (s : ℝ) + τ i < x i ∧
      x i < (n₀ i : ℝ) + ((ki : ℕ) : ℝ) * (s : ℝ) + τ i + (s : ℝ) := fun i => by
    have hi := hbox i
    simp only [Set.mem_Ioo] at hi
    set u : ℝ := (x i - ((n₀ i : ℝ) + τ i)) / (s : ℝ)
    have hu0 : 0 < u := div_pos (by linarith [hi.1]) hsr
    have hum : u < (m : ℝ) := by
      rw [div_lt_iff₀ hsr]
      have hcast : ((m * s : ℕ) : ℝ) = (m : ℝ) * (s : ℝ) := by push_cast; rfl
      linarith [hi.2]
    let k_nat : ℕ := Nat.floor u
    have hk_le : (k_nat : ℝ) ≤ u := Nat.floor_le hu0.le
    have hk_lt_u : u < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one u
    have hk_lt_m : k_nat < m := by
      have : (k_nat : ℝ) < (m : ℝ) := lt_of_le_of_lt hk_le hum
      exact_mod_cast this
    have hne_eq : (k_nat : ℝ) ≠ u := by
      intro heq
      apply hnot_face
      refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨⟨k_nat, by omega⟩, ?_⟩⟩
      change x i = (n₀ i : ℝ) + τ i + (k_nat : ℝ) * (s : ℝ)
      have h1 : x i - ((n₀ i : ℝ) + τ i) = (k_nat : ℝ) * (s : ℝ) := by
        have := (div_eq_iff hsr.ne').1 heq.symm
        exact this
      linarith
    have hk_lt : (k_nat : ℝ) < u := lt_of_le_of_ne hk_le hne_eq
    have hmul1 : (k_nat : ℝ) * (s : ℝ) < x i - ((n₀ i : ℝ) + τ i) := (lt_div_iff₀ hsr).1 hk_lt
    have hmul2 : x i - ((n₀ i : ℝ) + τ i) < ((k_nat : ℝ) + 1) * (s : ℝ) := (div_lt_iff₀ hsr).1 hk_lt_u
    exact ⟨⟨k_nat, hk_lt_m⟩, by linarith, by linarith⟩
  choose k hk using hex_k
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  rw [blkCube_eq_openBox]
  intro i
  simp only [blkCorner_apply, Set.mem_Ioo]
  exact hk i

lemma blockBox_ae_eq_biUnion_blkCube {m s : ℕ} (hs : 0 < s) (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    (⋃ k : Fin 3 → Fin m, blkCube n₀ τ s k : Set Vec3) =ᵐ[volume] blockBox n₀ τ m s := by
  have hsub : (⋃ k : Fin 3 → Fin m, blkCube n₀ τ s k) ⊆ blockBox n₀ τ m s :=
    Set.iUnion_subset fun k => blkCube_subset_blockBox n₀ τ s k
  rw [ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_eq_empty.2 hsub).subset measure_empty,
    volume_blockBox_sdiff_biUnion_blkCube_eq_zero hs n₀ τ⟩

/-- Block Cauchy–Schwarz `L¹` bound: for any `ψ ∈ L²(𝒞_b)`,
`∫_{𝒞_b} ‖ψ‖ ≤ ∑_k √(m_{Q_k}(ψ) * s³)`. -/
lemma integral_norm_blockBox_le_sum_sqrt_electronMass {m s : ℕ} (hs : 0 < s)
    (n₀ : Fin 3 → ℤ) (τ : Vec3) {ψ : Vec3 → ℂ}
    (hψ : MemLp ψ 2 (volume.restrict (blockBox n₀ τ m s))) :
    ∫ x in blockBox n₀ τ m s, ‖ψ x‖ ≤
      ∑ k : Fin 3 → Fin m, Real.sqrt (electronMass (blkCube n₀ τ s k) ψ * (s : ℝ) ^ 3) := by
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hfin_box : volume (blockBox n₀ τ m s) < ⊤ := volume_openBox_lt_top _ _
  have : IsFiniteMeasure (volume.restrict (blockBox n₀ τ m s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin_box⟩
  have hψ1 : IntegrableOn (fun x : Vec3 => ‖ψ x‖) (blockBox n₀ τ m s) volume :=
    (memLp_one_iff_integrable.1 (hψ.mono_exponent one_le_two)).norm
  have hbi_eq : ∫ x in blockBox n₀ τ m s, ‖ψ x‖ =
      ∑ k : Fin 3 → Fin m, ∫ x in blkCube n₀ τ s k, ‖ψ x‖ := by
    have hbi_set : (⋃ k : Fin 3 → Fin m, blkCube n₀ τ s k) =
        ⋃ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)), blkCube n₀ τ s k := by
      ext x; simp
    rw [← setIntegral_congr_set (blockBox_ae_eq_biUnion_blkCube hs n₀ τ), hbi_set]
    exact integral_biUnion_finset Finset.univ (fun k _ => (isOpen_blkCube n₀ τ s k).measurableSet)
      (blkCube_pairwiseDisjoint n₀ τ s)
      (fun k _ => hψ1.mono_set (blkCube_subset_blockBox n₀ τ s k))
  rw [hbi_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  have hvolQ : volume (blkCube n₀ τ s k) = ENNReal.ofReal ((s : ℝ) ^ 3) := by
    rw [blkCube, blockCube, volume_openCube _ hsr.le]
  have hvolR : volume.real (blkCube n₀ τ s k) = (s : ℝ) ^ 3 := by
    rw [Measure.real, hvolQ, ENNReal.toReal_ofReal (by positivity)]
  have hψk : MemLp ψ 2 (volume.restrict (blkCube n₀ τ s k)) :=
    hψ.mono_measure (Measure.restrict_mono (blkCube_subset_blockBox n₀ τ s k) le_rfl)
  have h1 : IntegrableOn (fun x : Vec3 => ‖ψ x‖) (blkCube n₀ τ s k) volume :=
    hψ1.mono_set (blkCube_subset_blockBox n₀ τ s k)
  have h2 : IntegrableOn (fun x : Vec3 => ‖ψ x‖ ^ 2) (blkCube n₀ τ s k) volume :=
    hψk.norm.integrable_sq
  have hVpos : (0 : ℝ) < (s : ℝ) ^ 3 := by positivity
  set I1 := ∫ x in blkCube n₀ τ s k, ‖ψ x‖
  set I2 := electronMass (blkCube n₀ τ s k) ψ
  have hq : 0 ≤ ∫ x in blkCube n₀ τ s k, ((s : ℝ) ^ 3 * ‖ψ x‖ - I1) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hexpand : ∫ x in blkCube n₀ τ s k, ((s : ℝ) ^ 3 * ‖ψ x‖ - I1) ^ 2 =
      ((s : ℝ) ^ 3) ^ 2 * I2 - (s : ℝ) ^ 3 * I1 ^ 2 := by
    have heq : (fun x : Vec3 => ((s : ℝ) ^ 3 * ‖ψ x‖ - I1) ^ 2) =
        fun x => (((s : ℝ) ^ 3) ^ 2 * ‖ψ x‖ ^ 2 - 2 * (s : ℝ) ^ 3 * I1 * ‖ψ x‖) + I1 ^ 2 := by
      funext x; ring
    have hsub_int : IntegrableOn (fun x : Vec3 => ((s : ℝ) ^ 3) ^ 2 * ‖ψ x‖ ^ 2 - 2 * (s : ℝ) ^ 3 * I1 * ‖ψ x‖)
        (blkCube n₀ τ s k) volume :=
      (h2.const_mul (((s : ℝ) ^ 3) ^ 2)).sub (h1.const_mul (2 * (s : ℝ) ^ 3 * I1))
    rw [heq, integral_add hsub_int (integrableOn_const (hs := by rw [hvolQ]; exact ENNReal.ofReal_ne_top)),
      integral_sub (h2.const_mul (((s : ℝ) ^ 3) ^ 2)) (h1.const_mul (2 * (s : ℝ) ^ 3 * I1)),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, hvolR]
    dsimp only [I1, I2, electronMass]; ring
  rw [hexpand] at hq
  have hsq : I1 ^ 2 ≤ I2 * (s : ℝ) ^ 3 := by nlinarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (integral_nonneg fun _ => norm_nonneg _)] at hrt

/-- Modular site index `(n₀ + k s + j) mod L` in `(Fin 3 → Fin L)`. -/
def blkSite {L m s : ℕ} (hLpos : 0 < L) (n₀ : Fin 3 → ℤ)
    (k : Fin 3 → Fin m) (j : Fin 3 → Fin s) : Fin 3 → Fin L :=
  fun i =>
    ⟨(((n₀ i + ((k i : ℕ) : ℤ) * (s : ℤ) + ((j i : ℕ) : ℤ)) % (L : ℤ))).toNat, by
      have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
      have hnn : 0 ≤ (n₀ i + ((k i : ℕ) : ℤ) * (s : ℤ) + ((j i : ℕ) : ℤ)) % (L : ℤ) :=
        Int.emod_nonneg _ hL0.ne'
      have hlt : (n₀ i + ((k i : ℕ) : ℤ) * (s : ℤ) + ((j i : ℕ) : ℤ)) % (L : ℤ) < (L : ℤ) :=
        Int.emod_lt_of_pos _ hL0
      omega⟩

/-- Joint injectivity of `(k, j) ↦ blkSite hLpos n₀ k j` whenever `m * s ≤ L`. -/
lemma blkSite_injective {L m s : ℕ} (hLpos : 0 < L) (hnbL : m * s ≤ L) (n₀ : Fin 3 → ℤ) :
    Function.Injective (fun p : (Fin 3 → Fin m) × (Fin 3 → Fin s) => blkSite hLpos n₀ p.1 p.2) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hcoord : ∀ i : Fin 3, k₁ i = k₂ i ∧ j₁ i = j₂ i := fun i => by
    have hi := congrArg (fun f : Fin 3 → Fin L => (f i : ℕ)) h
    dsimp only [blkSite] at hi
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
    have hmod :
        (n₀ i + ((k₁ i : ℕ) : ℤ) * (s : ℤ) + ((j₁ i : ℕ) : ℤ)) % (L : ℤ) =
        (n₀ i + ((k₂ i : ℕ) : ℤ) * (s : ℤ) + ((j₂ i : ℕ) : ℤ)) % (L : ℤ) := by
      have h1 := Int.emod_nonneg (n₀ i + ((k₁ i : ℕ) : ℤ) * (s : ℤ) + ((j₁ i : ℕ) : ℤ)) hL0.ne'
      have h2 := Int.emod_nonneg (n₀ i + ((k₂ i : ℕ) : ℤ) * (s : ℤ) + ((j₂ i : ℕ) : ℤ)) hL0.ne'
      omega
    set a₁ : ℕ := (k₁ i : ℕ) * s + (j₁ i : ℕ)
    set a₂ : ℕ := (k₂ i : ℕ) * s + (j₂ i : ℕ)
    have ha₁ : a₁ < L := by
      have hk1 : (k₁ i : ℕ) + 1 ≤ m := (k₁ i).isLt
      have hj1 : (j₁ i : ℕ) < s := (j₁ i).isLt
      have hm1 : ((k₁ i : ℕ) + 1) * s ≤ m * s := Nat.mul_le_mul_right s hk1
      calc a₁ < (k₁ i : ℕ) * s + s := Nat.add_lt_add_left hj1 _
        _ = ((k₁ i : ℕ) + 1) * s := by ring
        _ ≤ m * s := hm1
        _ ≤ L := hnbL
    have ha₂ : a₂ < L := by
      have hk2 : (k₂ i : ℕ) + 1 ≤ m := (k₂ i).isLt
      have hj2 : (j₂ i : ℕ) < s := (j₂ i).isLt
      have hm2 : ((k₂ i : ℕ) + 1) * s ≤ m * s := Nat.mul_le_mul_right s hk2
      calc a₂ < (k₂ i : ℕ) * s + s := Nat.add_lt_add_left hj2 _
        _ = ((k₂ i : ℕ) + 1) * s := by ring
        _ ≤ m * s := hm2
        _ ≤ L := hnbL
    have hdvd : (L : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) := by
      have h1 := Int.mul_ediv_add_emod (n₀ i + ((k₁ i : ℕ) : ℤ) * (s : ℤ) + ((j₁ i : ℕ) : ℤ)) (L : ℤ)
      have h2 := Int.mul_ediv_add_emod (n₀ i + ((k₂ i : ℕ) : ℤ) * (s : ℤ) + ((j₂ i : ℕ) : ℤ)) (L : ℤ)
      refine ⟨(n₀ i + ((k₁ i : ℕ) : ℤ) * (s : ℤ) + ((j₁ i : ℕ) : ℤ)) / (L : ℤ) -
        (n₀ i + ((k₂ i : ℕ) : ℤ) * (s : ℤ) + ((j₂ i : ℕ) : ℤ)) / (L : ℤ), ?_⟩
      have heq : (n₀ i + ((k₁ i : ℕ) : ℤ) * (s : ℤ) + ((j₁ i : ℕ) : ℤ)) -
          (n₀ i + ((k₂ i : ℕ) : ℤ) * (s : ℤ) + ((j₂ i : ℕ) : ℤ)) = (a₁ : ℤ) - (a₂ : ℤ) := by
        simp only [a₁, a₂]; push_cast; ring
      linarith
    have ha_eq : a₁ = a₂ := by
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    have hs0 : 0 < s := by
      have := (j₁ i).isLt; omega
    have hk_eq : (k₁ i : ℕ) = (k₂ i : ℕ) := by
      have hdiv1 : a₁ / s = (k₁ i : ℕ) := by
        dsimp only [a₁]; rw [mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt (j₁ i).isLt, add_zero]
      have hdiv2 : a₂ / s = (k₂ i : ℕ) := by
        dsimp only [a₂]; rw [mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt (j₂ i).isLt, add_zero]
      rw [← hdiv1, ← hdiv2, ha_eq]
    have hj_eq : (j₁ i : ℕ) = (j₂ i : ℕ) := by
      dsimp only [a₁, a₂] at ha_eq; rw [hk_eq] at ha_eq; omega
    exact ⟨Fin.ext hk_eq, Fin.ext hj_eq⟩
  exact Prod.ext (funext fun i => (hcoord i).1) (funext fun i => (hcoord i).2)

/-- Exact alignment of `siteVec (blkSite hLpos n₀ k j) + (τ + halfVec)` with
`blockSincPt (blkCorner n₀ τ s k) j` modulo `L ℤ³`. -/
lemma blkSite_align {L m s : ℕ} (hLpos : 0 < L) (n₀ : Fin 3 → ℤ) (τ : Vec3)
    (k : Fin 3 → Fin m) (j : Fin 3 → Fin s) :
    ∃ q : Fin 3 → ℤ,
      siteVec (blkSite hLpos n₀ k j) + (τ + halfVec) =
        blockSincPt (blkCorner n₀ τ s k) j + (L : ℝ) • intVec q := by
  refine ⟨fun i => -((n₀ i + ((k i : ℕ) : ℤ) * (s : ℤ) + ((j i : ℕ) : ℤ)) / (L : ℤ)), ?_⟩
  ext i
  have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
  set z : ℤ := n₀ i + ((k i : ℕ) : ℤ) * (s : ℤ) + ((j i : ℕ) : ℤ)
  have hnn : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z hL0.ne'
  have hmod_nat : ((z % (L : ℤ)).toNat : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hnn
  have hdiv : (L : ℤ) * (z / (L : ℤ)) + z % (L : ℤ) = z := Int.mul_ediv_add_emod z (L : ℤ)
  have hmod_r : (((z % (L : ℤ)).toNat : ℕ) : ℝ) = (z : ℝ) - (L : ℝ) * ((z / (L : ℤ) : ℤ) : ℝ) := by
    have hz : ((z % (L : ℤ)).toNat : ℤ) = z - (L : ℤ) * (z / (L : ℤ)) := by linarith
    exact_mod_cast hz
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, siteVec, blkSite, intVec_apply,
    halfVec_apply, blockSincPt, blkCorner_apply, Int.cast_neg]
  change (((z % (L : ℤ)).toNat : ℕ) : ℝ) + (τ i + 1 / 2) = _
  rw [hmod_r]
  simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

/-- Finset of all torus sites covered by the block box `𝒞_b`. -/
def blkSiteSet {L m s : ℕ} (hLpos : 0 < L) (n₀ : Fin 3 → ℤ) : Finset (Fin 3 → Fin L) :=
  Finset.univ.image fun p : (Fin 3 → Fin m) × (Fin 3 → Fin s) => blkSite hLpos n₀ p.1 p.2

lemma card_blkSiteSet {L m s : ℕ} (hLpos : 0 < L) (hnbL : m * s ≤ L) (n₀ : Fin 3 → ℤ) :
    (blkSiteSet (m := m) (s := s) hLpos n₀).card = (m * s) ^ 3 := by
  unfold blkSiteSet
  rw [Finset.card_image_of_injective _ (blkSite_injective hLpos hnbL n₀), Finset.card_univ,
    Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  ring

/-- Real orthogonal lattice-shift matrix `O_τ` on `SincIdx L`:
`ofRealMatrix (sincShiftOrth L τ₀ τ) = (torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L τ₀`. -/
def sincShiftOrth (L : ℕ) (τ₀ τ : Vec3) : Matrix (SincIdx L) (SincIdx L) ℝ :=
  toSincRealMat L τ₀ (torusShiftDiag L (-τ))

lemma torusShiftDiag_conj_neg (L : ℕ) (τ : Vec3) (k₁ k₂ : CubicModeIdx L) :
    starRingEnd ℂ (torusShiftDiag L τ k₁ k₂) =
      torusShiftDiag L τ (negCubicMode k₁.1, k₁.2) (negCubicMode k₂.1, k₂.2) := by
  unfold torusShiftDiag
  simp only [Matrix.diagonal_apply]
  by_cases h : k₁ = k₂
  · subst h
    simp only [↓reduceIte, ← Complex.exp_conj]
    congr 1
    simp only [negCubicMode, torusLatticeWaveVec_neg, inner_neg_left, Complex.ofReal_neg,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  · have hne : (negCubicMode k₁.1, k₁.2) ≠ (negCubicMode k₂.1, k₂.2) := fun heq => by
      have hp := Prod.mk.inj heq
      exact h (Prod.ext (negCubicMode_involutive.injective hp.1) hp.2)
    simp [h, hne]

lemma torusFieldDFT_add_shift (L : ℕ) (τ₀ τ : Vec3) :
    torusFieldDFT L (τ₀ + τ) = torusShiftDiag L τ * torusFieldDFT L τ₀ := by
  ext ⟨k, a⟩ ⟨m, b⟩
  simp only [torusShiftDiag, Matrix.diagonal_mul, torusFieldDFT, torusDFTMatrix]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [← mul_assoc, mul_comm (Complex.exp _) (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ), mul_assoc,
      ← Complex.exp_add]
    congr 2
    rw [← add_assoc, inner_add_right, Complex.ofReal_add]; ring
  · simp [hab]

lemma torusShiftDiag_neg_eq_conjTranspose (L : ℕ) (τ : Vec3) :
    torusShiftDiag L (-τ) = (torusShiftDiag L τ)ᴴ := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  simp only [torusShiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, Pi.star_apply,
    RCLike.star_def]
  split_ifs with h
  · rw [← Complex.exp_conj]
    congr 1
    simp only [inner_neg_right, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    ring
  · rfl

lemma ofRealMatrix_sincShiftOrth (L : ℕ) (τ₀ τ : Vec3) :
    ofRealMatrix (sincShiftOrth L τ₀ τ) = (torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L τ₀ := by
  unfold sincShiftOrth
  rw [ofRealMatrix_toSincRealMat τ₀ (torusShiftDiag_conj_neg L (-τ)),
    torusShiftDiag_neg_eq_conjTranspose, torusFieldDFT_add_shift L τ₀ τ, Matrix.conjTranspose_mul]

lemma sincShiftOrth_transpose_mul_self {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3) :
    (sincShiftOrth L τ₀ τ)ᵀ * sincShiftOrth L τ₀ τ = 1 := by
  have hC : ofRealMatrix ((sincShiftOrth L τ₀ τ)ᵀ * sincShiftOrth L τ₀ τ) =
      ofRealMatrix (1 : Matrix (SincIdx L) (SincIdx L) ℝ) := by
    rw [ofRealMatrix_mul, ofRealMatrix_one]
    have hT : ofRealMatrix (sincShiftOrth L τ₀ τ)ᵀ = (ofRealMatrix (sincShiftOrth L τ₀ τ))ᴴ := by
      ext i j; simp [ofRealMatrix]
    rw [hT, ofRealMatrix_sincShiftOrth, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (torusFieldDFT L τ₀)ᴴ * torusFieldDFT L (τ₀ + τ) *
            ((torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L τ₀)
        = (torusFieldDFT L τ₀)ᴴ * (torusFieldDFT L (τ₀ + τ) * (torusFieldDFT L (τ₀ + τ))ᴴ) *
            torusFieldDFT L τ₀ := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L τ₀)ᴴ * torusFieldDFT L τ₀ := by
            rw [torusFieldDFT_mul_conjTranspose hL (τ₀ + τ), Matrix.mul_one]
      _ = 1 := torusFieldDFT_conjTranspose_mul_self hL τ₀
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun hC i) j)

lemma sincShiftOrth_mul_transpose {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3) :
    sincShiftOrth L τ₀ τ * (sincShiftOrth L τ₀ τ)ᵀ = 1 := by
  have hC : ofRealMatrix (sincShiftOrth L τ₀ τ * (sincShiftOrth L τ₀ τ)ᵀ) =
      ofRealMatrix (1 : Matrix (SincIdx L) (SincIdx L) ℝ) := by
    rw [ofRealMatrix_mul, ofRealMatrix_one]
    have hT : ofRealMatrix (sincShiftOrth L τ₀ τ)ᵀ = (ofRealMatrix (sincShiftOrth L τ₀ τ))ᴴ := by
      ext i j; simp [ofRealMatrix]
    rw [hT, ofRealMatrix_sincShiftOrth, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L τ₀ *
            ((torusFieldDFT L τ₀)ᴴ * torusFieldDFT L (τ₀ + τ))
        = (torusFieldDFT L (τ₀ + τ))ᴴ * (torusFieldDFT L τ₀ * (torusFieldDFT L τ₀)ᴴ) *
            torusFieldDFT L (τ₀ + τ) := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L (τ₀ + τ) := by
            rw [torusFieldDFT_mul_conjTranspose hL τ₀, Matrix.mul_one]
      _ = 1 := torusFieldDFT_conjTranspose_mul_self hL (τ₀ + τ)
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun hC i) j)

/-- `sincShiftOrth` preserves the physical field modes:
`sincToModeVec L (τ₀ + τ) (O_τ *ᵥ q) = sincToModeVec L τ₀ q`. -/
lemma sincToModeVec_sincShiftOrth {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3) (q : SincIdx L → ℝ) :
    sincToModeVec L (τ₀ + τ) (sincShiftOrth L τ₀ τ *ᵥ q) = sincToModeVec L τ₀ q := by
  unfold sincToModeVec
  have hvec : (fun m => ((sincShiftOrth L τ₀ τ *ᵥ q) m : ℂ)) =
      ofRealMatrix (sincShiftOrth L τ₀ τ) *ᵥ fun m => (q m : ℂ) := by
    ext m; simp [Matrix.mulVec, dotProduct, ofRealMatrix]
  rw [hvec, ofRealMatrix_sincShiftOrth, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    torusFieldDFT_mul_conjTranspose hL (τ₀ + τ), Matrix.one_mul]

lemma torusPhysField_sincShiftOrth {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) :
    (∀ i, torusPhysField L (τ₀ + τ) (sincShiftOrth L τ₀ τ *ᵥ q) x i = torusPhysField L τ₀ q x i) ∧
    (∀ α i, torusPhysFieldGrad L (τ₀ + τ) (sincShiftOrth L τ₀ τ *ᵥ q) x α i =
      torusPhysFieldGrad L τ₀ q x α i) := by
  constructor <;> intros <;>
    simp only [torusPhysField, torusPhysFieldGrad, sincToModeVec_sincShiftOrth hL]

/-- `sincShiftOrth` commutes with `freqSinc` and `freqSqSinc`. -/
lemma sincShiftOrth_conj_freqSinc {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3) :
    sincShiftOrth L τ₀ τ * freqSinc L τ₀ * (sincShiftOrth L τ₀ τ)ᵀ = freqSinc L τ₀ ∧
    sincShiftOrth L τ₀ τ * freqSqSinc L τ₀ * (sincShiftOrth L τ₀ τ)ᵀ = freqSqSinc L τ₀ := by
  have hT : ofRealMatrix (sincShiftOrth L τ₀ τ)ᵀ = (ofRealMatrix (sincShiftOrth L τ₀ τ))ᴴ := by
    ext i j; simp [ofRealMatrix]
  have h1 : ofRealMatrix (sincShiftOrth L τ₀ τ * freqSinc L τ₀ * (sincShiftOrth L τ₀ τ)ᵀ) =
      ofRealMatrix (freqSinc L τ₀) := by
    rw [ofRealMatrix_mul, ofRealMatrix_mul, hT, ofRealMatrix_sincShiftOrth, ofRealMatrix_freqSinc,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L τ₀ *
            ((torusFieldDFT L τ₀)ᴴ * freqMode L * torusFieldDFT L τ₀) *
            ((torusFieldDFT L τ₀)ᴴ * torusFieldDFT L (τ₀ + τ))
        = (torusFieldDFT L (τ₀ + τ))ᴴ * (torusFieldDFT L τ₀ * (torusFieldDFT L τ₀)ᴴ) *
            freqMode L * (torusFieldDFT L τ₀ * (torusFieldDFT L τ₀)ᴴ) *
            torusFieldDFT L (τ₀ + τ) := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L (τ₀ + τ))ᴴ * freqMode L * torusFieldDFT L (τ₀ + τ) := by
            rw [torusFieldDFT_mul_conjTranspose hL τ₀, Matrix.mul_one, Matrix.mul_one]
      _ = ofRealMatrix (freqSinc L (τ₀ + τ)) := (ofRealMatrix_freqSinc L (τ₀ + τ)).symm
      _ = ofRealMatrix (freqSinc L τ₀) := by
            rw [(freqSinc_shift_invariant L (τ₀ + τ)).1, (freqSinc_shift_invariant L τ₀).1]
      _ = (torusFieldDFT L τ₀)ᴴ * freqMode L * torusFieldDFT L τ₀ := ofRealMatrix_freqSinc L τ₀
  have h2 : ofRealMatrix (sincShiftOrth L τ₀ τ * freqSqSinc L τ₀ * (sincShiftOrth L τ₀ τ)ᵀ) =
      ofRealMatrix (freqSqSinc L τ₀) := by
    rw [ofRealMatrix_mul, ofRealMatrix_mul, hT, ofRealMatrix_sincShiftOrth, ofRealMatrix_freqSqSinc,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (torusFieldDFT L (τ₀ + τ))ᴴ * torusFieldDFT L τ₀ *
            ((torusFieldDFT L τ₀)ᴴ * freqModeSq L * torusFieldDFT L τ₀) *
            ((torusFieldDFT L τ₀)ᴴ * torusFieldDFT L (τ₀ + τ))
        = (torusFieldDFT L (τ₀ + τ))ᴴ * (torusFieldDFT L τ₀ * (torusFieldDFT L τ₀)ᴴ) *
            freqModeSq L * (torusFieldDFT L τ₀ * (torusFieldDFT L τ₀)ᴴ) *
            torusFieldDFT L (τ₀ + τ) := by simp only [Matrix.mul_assoc]
      _ = (torusFieldDFT L (τ₀ + τ))ᴴ * freqModeSq L * torusFieldDFT L (τ₀ + τ) := by
            rw [torusFieldDFT_mul_conjTranspose hL τ₀, Matrix.mul_one, Matrix.mul_one]
      _ = ofRealMatrix (freqSqSinc L (τ₀ + τ)) := (ofRealMatrix_freqSqSinc L (τ₀ + τ)).symm
      _ = ofRealMatrix (freqSqSinc L τ₀) := by
            rw [(freqSinc_shift_invariant L (τ₀ + τ)).2, (freqSinc_shift_invariant L τ₀).2]
      _ = (torusFieldDFT L τ₀)ᴴ * freqModeSq L * torusFieldDFT L τ₀ := ofRealMatrix_freqSqSinc L τ₀
  exact ⟨by ext i j; exact Complex.ofReal_injective (congrFun (congrFun h1 i) j),
    by ext i j; exact Complex.ofReal_injective (congrFun (congrFun h2 i) j)⟩

/-- Periodic translation invariance of 3D cube integrals on `(0, L)³`. -/
private lemma setIntegral_openOriginCube_periodic_add {L : ℝ} (hL : 0 < L)
    (f : Vec3 → ℝ) (hf_cont : Continuous f)
    (hper : ∀ (x : Vec3) (i : Fin 3), f (x + L • stdBasis i) = f x) (τ : Vec3) :
    ∫ x in openOriginCube L, f (x + τ) = ∫ x in openOriginCube L, f x := by
  -- Express as 3-fold iterated 1D integral and apply `Function.Periodic.intervalIntegral_add_eq` on each axis.
  have hiter : ∀ (g : Vec3 → ℝ), Continuous g →
      ∫ x in openOriginCube L, g x =
        ∫ x0 in (0 : ℝ)..L, ∫ x1 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L,
          g (WithLp.toLp 2 ![x0, x1, x2]) := fun g hg => by
    have hvol : openOriginCube L = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L) := openBox_eq_preimage_pi _ _
    have hcomp_g : (fun x : Vec3 => g x) = fun x => (g ∘ (vecMeasurableEquivPi 3).symm) (vecMeasurableEquivPi 3 x) := by
      funext x; simp
    rw [hvol, hcomp_g, (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding]
    let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      { toFun := fun y => (y 0, (y 1, y 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun y => by funext i; fin_cases i <;> rfl
        right_inv := fun p => rfl
        measurable_toFun := (measurable_pi_apply 0).prodMk
          ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
        measurable_invFun := Measurable.of_eval fun i => by
          fin_cases i
          · exact measurable_fst
          · exact measurable_fst.comp measurable_snd
          · exact measurable_snd.comp measurable_snd }
    have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) := by
      have hsymm : MeasurePreserving e.symm (volume.prod (volume.prod volume)) volume := by
        refine ⟨e.symm.measurable, ?_⟩
        symm
        refine Measure.pi_eq fun s hs => ?_
        rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
        have hpre_s : e.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
          ext ⟨a, b, c⟩
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
          constructor
          · intro h; exact ⟨h 0, h 1, h 2⟩
          · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
        rw [hpre_s, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
      exact hsymm.symm
    have hpre_box : Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L) =
        e ⁻¹' (Set.Ioo (0 : ℝ) L ×ˢ (Set.Ioo (0 : ℝ) L ×ˢ Set.Ioo (0 : ℝ) L)) := by
      ext y
      simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_prod, e]
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    rw [hpre_box]
    have hconv := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2]))
      (Set.Ioo (0 : ℝ) L ×ˢ (Set.Ioo (0 : ℝ) L ×ˢ Set.Ioo (0 : ℝ) L))
    have heq_f : ∀ y : Fin 3 → ℝ,
        (g ∘ (vecMeasurableEquivPi 3).symm) y = g (WithLp.toLp 2 ![(e y).1, (e y).2.1, (e y).2.2]) := fun y => by
      simp only [Function.comp_apply, e]
      congr 1; ext i; fin_cases i <;> rfl
    simp_rw [heq_f]
    rw [hconv]
    have hint_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2]))
        (Set.Ioo (0 : ℝ) L ×ˢ (Set.Ioo (0 : ℝ) L ×ˢ Set.Ioo (0 : ℝ) L))
        (volume.prod (volume.prod volume)) := by
      have hc : Continuous (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])) := by
        refine hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    unfold IntegrableOn at hint_prod
    rw [← Measure.prod_restrict, ← Measure.prod_restrict] at hint_prod ⊢
    rw [integral_prod _ hint_prod]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x0 _ => ?_
    have hint2 : Integrable (fun q : ℝ × ℝ => g (WithLp.toLp 2 ![x0, q.1, q.2]))
        ((volume.restrict (Set.Ioo (0 : ℝ) L)).prod (volume.restrict (Set.Ioo (0 : ℝ) L))) := by
      have hc2 : Continuous (fun q : ℝ × ℝ => g (WithLp.toLp 2 ![x0, q.1, q.2])) := by
        refine hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
        fin_cases i
        · exact continuous_const
        · exact continuous_fst
        · exact continuous_snd
      rw [Measure.prod_restrict]
      exact (hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [integral_prod _ hint2, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x1 _ => ?_
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  rw [hiter (fun x => f (x + τ)) (hf_cont.comp (continuous_id.add continuous_const)), hiter f hf_cont]
  -- Shift each of the three 1D coordinates by `τ 0, τ 1, τ 2` using `Function.Periodic.intervalIntegral_add_eq`.
  have hsh2 : ∀ a b : ℝ,
      (∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![a, b, x2] + τ)) =
      ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![a + τ 0, b + τ 1, x2]) := fun a b => by
    have hfn : (fun x2 : ℝ => f (WithLp.toLp 2 ![a, b, x2] + τ)) =
        fun x2 => (fun t => f (WithLp.toLp 2 ![a + τ 0, b + τ 1, t])) (x2 + τ 2) := by
      funext x2; congr 1; ext i; fin_cases i <;> simp
    rw [hfn, intervalIntegral.integral_comp_add_right (fun t => f (WithLp.toLp 2 ![a + τ 0, b + τ 1, t])) (τ 2)]
    have hper2 : Function.Periodic (fun t : ℝ => f (WithLp.toLp 2 ![a + τ 0, b + τ 1, t])) L := fun t => by
      dsimp only
      have heq : WithLp.toLp 2 ![a + τ 0, b + τ 1, t + L] =
          WithLp.toLp 2 ![a + τ 0, b + τ 1, t] + L • stdBasis 2 := by
        ext i; fin_cases i <;> simp [stdBasis]
      rw [heq]; exact hper _ 2
    simpa only [zero_add, add_comm L (τ 2)] using hper2.intervalIntegral_add_eq (τ 2) 0
  simp_rw [hsh2]
  have hsh1 : ∀ a : ℝ,
      (∫ x1 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![a + τ 0, x1 + τ 1, x2])) =
      ∫ x1 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![a + τ 0, x1, x2]) := fun a => by
    have hper1 : Function.Periodic
        (fun t : ℝ => ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![a + τ 0, t, x2])) L := fun t => by
      dsimp only
      refine intervalIntegral.integral_congr fun x2 _ => ?_
      have heq : WithLp.toLp 2 ![a + τ 0, t + L, x2] =
          WithLp.toLp 2 ![a + τ 0, t, x2] + L • stdBasis 1 := by
        ext i; fin_cases i <;> simp [stdBasis]
      rw [heq]; exact hper _ 1
    rw [intervalIntegral.integral_comp_add_right
      (fun t => ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![a + τ 0, t, x2])) (τ 1)]
    simpa only [zero_add, add_comm L (τ 1)] using hper1.intervalIntegral_add_eq (τ 1) 0
  simp_rw [hsh1]
  have hper0 : Function.Periodic
      (fun t : ℝ => ∫ x1 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![t, x1, x2])) L := fun t => by
    dsimp only
    refine intervalIntegral.integral_congr fun x1 _ => intervalIntegral.integral_congr fun x2 _ => ?_
    have heq : WithLp.toLp 2 ![t + L, x1, x2] =
        WithLp.toLp 2 ![t, x1, x2] + L • stdBasis 0 := by
      ext i; fin_cases i <;> simp [stdBasis]
    rw [heq]; exact hper _ 0
  have hcomp0 := intervalIntegral.integral_comp_add_right
    (fun t => ∫ x1 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, f (WithLp.toLp 2 ![t, x1, x2])) (τ 0) (a := 0) (b := L)
  rw [hcomp0]
  simpa only [zero_add, add_comm L (τ 0)] using hper0.intervalIntegral_add_eq (τ 0) 0

/-- `L`-periodicity of `torusPhysField` and `torusPhysFieldGrad` along each coordinate axis. -/
lemma torusPhysField_periodic_axis {L : ℕ} (hL : 0 < L) (τ : Vec3) (q : SincIdx L → ℝ)
    (x : Vec3) (j : Fin 3) :
    (∀ i, torusPhysField L τ q (x + (L : ℝ) • stdBasis j) i = torusPhysField L τ q x i) ∧
    (∀ α i, torusPhysFieldGrad L τ q (x + (L : ℝ) • stdBasis j) α i = torusPhysFieldGrad L τ q x α i) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpw : ∀ k : Fin 3 → ℤ, torusPlaneWave L k (x + (L : ℝ) • stdBasis j) = torusPlaneWave L k x := fun k => by
    unfold torusPlaneWave
    congr 1
    rw [inner_add_right, inner_smul_right, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hstd : ⟪torusLatticeWaveVec L k, stdBasis j⟫_ℝ = 2 * π / (L : ℝ) * (k j : ℝ) := by
      rw [real_inner_comm]
      simp [stdBasis, PiLp.inner_apply, torusLatticeWaveVec]
    have h1 : Complex.exp (Complex.I * (((L : ℝ) * ⟪torusLatticeWaveVec L k, stdBasis j⟫_ℝ : ℝ) : ℂ)) = 1 := by
      rw [hstd, show (L : ℝ) * (2 * π / (L : ℝ) * (k j : ℝ)) = (k j : ℝ) * (2 * π) by field_simp [hLr.ne'],
        show Complex.I * (((k j : ℝ) * (2 * π) : ℝ) : ℂ) = (k j : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  constructor
  · intro i; unfold torusPhysField; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [hpw]
  · intro α i; unfold torusPhysFieldGrad; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [hpw]

/-- `L`-periodicity of `torusWeight` along each coordinate axis. -/
lemma torusWeight_periodic_axis {L s : ℝ} (hL : 0 < L) (c : Fin 3 → ℝ) (x : Vec3) (j : Fin 3) :
    torusWeight L (fun i => (x + L • stdBasis j) i) c s = torusWeight L (fun i => x i) c s := by
  have hd : cubeDistTorus L (fun i => (x + L • stdBasis j) i) c s =
      cubeDistTorus L (fun i => x i) c s := by
    unfold cubeDistTorus
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      exact torusArcDist1D_add_L hL _ _ _
    · simp [hij]
  unfold torusWeight
  rw [hd]

/-- Translation invariance of `torusWeight`: shifting both `x` and `c` by `τ` leaves `w_Q` unchanged. -/
lemma torusWeight_shift_invariant {L s : ℝ} (c : Fin 3 → ℝ) (x τ : Vec3) :
    torusWeight L (fun i => (x + τ) i) (fun i => c i + τ i) s = torusWeight L (fun i => x i) c s := by
  have hd : cubeDistTorus L (fun i => (x + τ) i) (fun i => c i + τ i) s =
      cubeDistTorus L (fun i => x i) c s := by
    unfold cubeDistTorus
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [PiLp.add_apply]
    unfold torusArcDist1D
    have hset : (fun y : ℝ => torusDist1D L (x i + τ i) y) '' Set.Icc (c i + τ i) (c i + τ i + s) =
        (fun y : ℝ => torusDist1D L (x i) y) '' Set.Icc (c i) (c i + s) := by
      ext v
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨y - τ i, ⟨by linarith, by linarith⟩, ?_⟩
        unfold torusDist1D; congr 2; ring
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨y + τ i, ⟨by linarith, by linarith⟩, ?_⟩
        unfold torusDist1D; congr 2; ring
    rw [hset]
  unfold torusWeight
  rw [hd]

/-- Symmetric matrix equality from agreement of all real quadratic forms. -/
private lemma eq_of_isHermitian_quadForm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hq : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  have hbil : ∀ u v : n → ℝ, u ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ (B *ᵥ v) := fun u v => by
    have hsym : ∀ M : Matrix n n ℝ, M.IsHermitian → v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := fun M hM => by
      have hMt : Mᵀ = M := by
        ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hMt]
    have h1 := hq (u + v)
    have h2 := hq u
    have h3 := hq v
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
    rw [hsym A hA, hsym B hB] at h1
    linarith
  ext i j
  have h := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single, dotProduct_single] using h

/-- Exact orthogonal conjugation of translated weight matrices:
`O_τ * Θ(θ_τ) * O_τᵀ = Θ(θ_0)` whenever `θ_τ(x + τ) = θ_0(x)` is continuous and `L`-periodic. -/
theorem sincShiftOrth_conj_weightMatSinc {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3)
    {θ₀ θτ : Vec3 → ℝ} (hθ₀_cont : Continuous θ₀) (hθτ_cont : Continuous θτ)
    (hθτ_per : ∀ (x : Vec3) (j : Fin 3), θτ (x + (L : ℝ) • stdBasis j) = θτ x)
    (hshift : ∀ x : Vec3, θτ (x + τ) = θ₀ x) :
    sincShiftOrth L τ₀ τ * weightMatSinc L τ₀ θτ * (sincShiftOrth L τ₀ τ)ᵀ =
      weightMatSinc L τ₀ θ₀ := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hθ₀_int : IntegrableOn θ₀ (openOriginCube (L : ℝ)) volume :=
    (hθ₀_cont.continuousOn.integrableOn_compact
      (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  have hθτ_int : IntegrableOn θτ (openOriginCube (L : ℝ)) volume :=
    (hθτ_cont.continuousOn.integrableOn_compact
      (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  have hHτ : (weightMatSinc L τ₀ θτ).IsHermitian := by
    have hC : (ofRealMatrix (weightMatSinc L τ₀ θτ)).IsHermitian := by
      rw [ofRealMatrix_weightMatSinc]
      have hM : (weightMatMode L θτ).IsHermitian := by
        ext ⟨k₁, a⟩ ⟨k₂, b⟩
        simp only [weightMatMode, Matrix.conjTranspose_apply, RCLike.star_def]
        by_cases h : k₂.1 ∈ torusBallModes L ∧ k₁.1 ∈ torusBallModes L
        · simp only [h.1, h.2, and_self, ↓reduceIte, map_mul, Complex.conj_ofReal]
          rw [real_inner_comm]
          have hP : (transverseProjMat (torusLatticeWaveVec L k₂.1) *
              transverseProjMat (torusLatticeWaveVec L k₁.1)) b a =
              (transverseProjMat (torusLatticeWaveVec L k₁.1) *
              transverseProjMat (torusLatticeWaveVec L k₂.1)) a b := by
            simp only [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun r _ => by
              rw [transverseProjMat_symm _ b r, transverseProjMat_symm _ r a, mul_comm]
          rw [hP]
          have hint_conj : starRingEnd ℂ (∫ x in openOriginCube (L : ℝ),
              ((θτ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₂.1 x) * torusPlaneWave L k₁.1 x) =
              ∫ x in openOriginCube (L : ℝ),
              ((θτ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x := by
            rw [← integral_conj]
            refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
            simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
          rw [hint_conj]
        · have h' : ¬(k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L) := fun h1 => h ⟨h1.2, h1.1⟩
          simp [h, h']
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
    ext i j
    have hij := congrFun (congrFun hC i) j
    simpa [Matrix.conjTranspose_apply, ofRealMatrix] using hij
  have hH0 : (weightMatSinc L τ₀ θ₀).IsHermitian := by
    have hC : (ofRealMatrix (weightMatSinc L τ₀ θ₀)).IsHermitian := by
      rw [ofRealMatrix_weightMatSinc]
      have hM : (weightMatMode L θ₀).IsHermitian := by
        ext ⟨k₁, a⟩ ⟨k₂, b⟩
        simp only [weightMatMode, Matrix.conjTranspose_apply, RCLike.star_def]
        by_cases h : k₂.1 ∈ torusBallModes L ∧ k₁.1 ∈ torusBallModes L
        · simp only [h.1, h.2, and_self, ↓reduceIte, map_mul, Complex.conj_ofReal]
          rw [real_inner_comm]
          have hP : (transverseProjMat (torusLatticeWaveVec L k₂.1) *
              transverseProjMat (torusLatticeWaveVec L k₁.1)) b a =
              (transverseProjMat (torusLatticeWaveVec L k₁.1) *
              transverseProjMat (torusLatticeWaveVec L k₂.1)) a b := by
            simp only [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun r _ => by
              rw [transverseProjMat_symm _ b r, transverseProjMat_symm _ r a, mul_comm]
          rw [hP]
          have hint_conj : starRingEnd ℂ (∫ x in openOriginCube (L : ℝ),
              ((θ₀ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₂.1 x) * torusPlaneWave L k₁.1 x) =
              ∫ x in openOriginCube (L : ℝ),
              ((θ₀ x : ℝ) : ℂ) * starRingEnd ℂ (torusPlaneWave L k₁.1 x) * torusPlaneWave L k₂.1 x := by
            rw [← integral_conj]
            refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
            simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
          rw [hint_conj]
        · have h' : ¬(k₁.1 ∈ torusBallModes L ∧ k₂.1 ∈ torusBallModes L) := fun h1 => h ⟨h1.2, h1.1⟩
          simp [h, h']
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
    ext i j
    have hij := congrFun (congrFun hC i) j
    simpa [Matrix.conjTranspose_apply, ofRealMatrix] using hij
  have hHL : (sincShiftOrth L τ₀ τ * weightMatSinc L τ₀ θτ * (sincShiftOrth L τ₀ τ)ᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      show (weightMatSinc L τ₀ θτ)ᵀ = weightMatSinc L τ₀ θτ by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hHτ.eq,
      Matrix.mul_assoc]
  refine eq_of_isHermitian_quadForm_eq hHL hH0 fun q => ?_
  set O := sincShiftOrth L τ₀ τ
  have hqL : q ⬝ᵥ ((O * weightMatSinc L τ₀ θτ * Oᵀ) *ᵥ q) =
      (Oᵀ *ᵥ q) ⬝ᵥ (weightMatSinc L τ₀ θτ *ᵥ (Oᵀ *ᵥ q)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hqL, weightMatSinc_quadratic_form τ₀ hθτ_int, weightMatSinc_quadratic_form τ₀ hθ₀_int]
  have hgrad_id : ∀ x : Vec3, ∀ α i : Fin 3,
      torusPhysFieldGrad L τ₀ (Oᵀ *ᵥ q) x α i = torusPhysFieldGrad L (τ₀ + τ) q x α i := fun x α i => by
    have h1 := (torusPhysField_sincShiftOrth hL τ₀ τ (Oᵀ *ᵥ q) x).2 α i
    have hOO : O *ᵥ (Oᵀ *ᵥ q) = q := by
      rw [Matrix.mulVec_mulVec, sincShiftOrth_mul_transpose hL, Matrix.one_mulVec]
    rw [← h1, hOO]
  let F_per : Vec3 → ℝ := fun x =>
    θτ x * ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L (τ₀ + τ) q x α i‖ ^ 2
  have hcont_f : Continuous F_per := by
    refine hθτ_cont.mul (continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ => ?_)
    refine (continuous_finsetSum _ fun k _ => ?_).norm.pow 2
    split_ifs
    · unfold torusPlaneWave; fun_prop
    · exact continuous_const
  have hper_f : ∀ (x : Vec3) (j : Fin 3), F_per (x + (L : ℝ) • stdBasis j) = F_per x := fun x j => by
    dsimp only [F_per]
    rw [hθτ_per x j]
    refine congrArg (θτ x * ·) (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_)
    rw [(torusPhysField_periodic_axis hLpos (τ₀ + τ) q x j).2 α i]
  have heq1 : ∫ x in openOriginCube (L : ℝ),
        θτ x * ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ₀ (Oᵀ *ᵥ q) x α i‖ ^ 2 =
      ∫ x in openOriginCube (L : ℝ), F_per x := by
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
    dsimp only [F_per]
    refine congrArg (θτ x * ·) (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_)
    rw [hgrad_id]
  rw [heq1, ← setIntegral_openOriginCube_periodic_add hLr F_per hcont_f hper_f τ]
  refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
  dsimp only [F_per]
  rw [hshift x]
  refine congrArg (θ₀ x * ·) (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_)
  have hsh := (torusPhysField_shift_invariant L (τ₀ + τ) q (x - τ₀)).2 α i
  have hsh0 := (torusPhysField_shift_invariant L τ₀ q (x - τ₀)).2 α i
  have ha1 : x - τ₀ + (τ₀ + τ) = x + τ := by abel
  have ha2 : x - τ₀ + τ₀ = x := by abel
  rw [ha1] at hsh; rw [ha2] at hsh0
  rw [hsh, ← hsh0]

/-- Canonical bijection `SincIdx L ≃ Fin (3 * L ^ 3)`. -/
def sincIdxEquiv (L : ℕ) : SincIdx L ≃ Fin (3 * L ^ 3) :=
  Fintype.equivOfCardEq (by simp [SincIdx, mul_comm])

/-- Isometric equivalence `EuclideanSpace ℝ (SincIdx L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * L ^ 3))`. -/
def sincVecEquiv (L : ℕ) :
    EuclideanSpace ℝ (SincIdx L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (sincIdxEquiv L)

lemma sincVecEquiv_apply (L : ℕ) (q : EuclideanSpace ℝ (SincIdx L)) (i : Fin (3 * L ^ 3)) :
    (sincVecEquiv L q).ofLp i = q.ofLp ((sincIdxEquiv L).symm i) := rfl

lemma sincVecEquiv_symm_apply (L : ℕ) (q : EuclideanSpace ℝ (Fin (3 * L ^ 3))) (p : SincIdx L) :
    ((sincVecEquiv L).symm q).ofLp p = q.ofLp (sincIdxEquiv L p) := by
  simp [sincVecEquiv]

/-- Reindex a real matrix on `SincIdx L` to `Fin (3 * L ^ 3)`. -/
def reindexSincMat (L : ℕ) (M : Matrix (SincIdx L) (SincIdx L) ℝ) :
    Matrix (Fin (3 * L ^ 3)) (Fin (3 * L ^ 3)) ℝ :=
  Matrix.reindex (sincIdxEquiv L) (sincIdxEquiv L) M

lemma quadForm_reindexSincMat (L : ℕ) (M : Matrix (SincIdx L) (SincIdx L) ℝ)
    (q : EuclideanSpace ℝ (Fin (3 * L ^ 3))) :
    quadForm (reindexSincMat L M) q =
      ((sincVecEquiv L).symm q).ofLp ⬝ᵥ (M *ᵥ ((sincVecEquiv L).symm q).ofLp) := by
  unfold quadForm reindexSincMat
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← (sincIdxEquiv L).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (sincIdxEquiv L).sum_comp]
  simp only [Equiv.symm_apply_apply, sincVecEquiv_symm_apply]

lemma reindexSincMat_posDef {L : ℕ} {M : Matrix (SincIdx L) (SincIdx L) ℝ} (hM : M.PosDef) :
    (reindexSincMat L M).PosDef :=
  hM.submatrix (sincIdxEquiv L).symm.injective

lemma reindexSincMat_posSemidef {L : ℕ} {M : Matrix (SincIdx L) (SincIdx L) ℝ} (hM : M.PosSemidef) :
    (reindexSincMat L M).PosSemidef :=
  hM.submatrix (sincIdxEquiv L).symm

lemma reindexSincMat_le {L : ℕ} {A B : Matrix (SincIdx L) (SincIdx L) ℝ} (hAB : A ≤ B) :
    reindexSincMat L A ≤ reindexSincMat L B := by
  change (reindexSincMat L B - reindexSincMat L A).PosSemidef
  have hsub : reindexSincMat L B - reindexSincMat L A = reindexSincMat L (B - A) := by
    ext i j; simp [reindexSincMat]
  rw [hsub]
  exact reindexSincMat_posSemidef hAB

lemma reindexSincMat_mul (L : ℕ) (A B : Matrix (SincIdx L) (SincIdx L) ℝ) :
    reindexSincMat L (A * B) = reindexSincMat L A * reindexSincMat L B := by
  ext i j
  simp only [reindexSincMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact ((sincIdxEquiv L).symm.sum_comp
    (fun k : SincIdx L => A ((sincIdxEquiv L).symm i) k * B k ((sincIdxEquiv L).symm j))).symm

lemma reindexSincMat_sub (L : ℕ) (A B : Matrix (SincIdx L) (SincIdx L) ℝ) :
    reindexSincMat L (A - B) = reindexSincMat L A - reindexSincMat L B := by
  ext i j; simp [reindexSincMat]

lemma reindexSincMat_smul (L : ℕ) (c : ℝ) (A : Matrix (SincIdx L) (SincIdx L) ℝ) :
    reindexSincMat L (c • A) = c • reindexSincMat L A := by
  ext i j; simp [reindexSincMat]

lemma reindexSincMat_trace (L : ℕ) (A : Matrix (SincIdx L) (SincIdx L) ℝ) :
    (reindexSincMat L A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindexSincMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (sincIdxEquiv L).symm.sum_comp fun p => A p p

lemma cfc_sqrt_reindexSincMat {L : ℕ} {A : Matrix (SincIdx L) (SincIdx L) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt (reindexSincMat L A) = reindexSincMat L (CFC.sqrt A) := by
  apply CFC.sqrt_unique
  · rw [← reindexSincMat_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  · have hpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
    exact (reindexSincMat_posSemidef hpsd).nonneg

end BlockGeometry

/-! ### Section 2: Real Physical Field, Electron States `ElectronState U`, and Measurability of `W_U` -/

section ElectronStates

/-- Real physical torus field `B_q(x) ∈ ℝ³` extracted from `torusPhysField L τ q x`. -/
def torusPhysFieldVecReal (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) : Vec3 :=
  reVecC (torusPhysFieldVec L τ q x)

lemma vecToComplex_torusPhysFieldVecReal (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) :
    vecToComplex 3 (torusPhysFieldVecReal L τ q x) = torusPhysFieldVec L τ q x := by
  ext i
  simp only [torusPhysFieldVecReal, vecToComplex_apply, reVecC, WithLp.ofLp_toLp, torusPhysFieldVec]
  exact Complex.ext rfl (torusPhysField_im_eq_zero L τ q x i).symm

lemma torusPhysFieldVecReal_apply (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (i : Fin 3) :
    torusPhysFieldVecReal L τ q x i = (torusPhysField L τ q x i).re := rfl

lemma torusPhysFieldVecReal_linear (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (i : Fin 3) :
    torusPhysFieldVecReal L τ q x i =
      ∑ p : SincIdx L, q p * torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x i := by
  have hq : q = ∑ p : SincIdx L, q p • Pi.single p (1 : ℝ) := by
    funext r; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ (a b : SincIdx L → ℝ),
      torusPhysField L τ (a + b) x i = torusPhysField L τ a x i + torusPhysField L τ b x i := fun a b => by
    unfold torusPhysField sincToModeVec
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · have hadd : (fun m => ((a m + b m : ℝ) : ℂ)) = (fun m => (a m : ℂ)) + (fun m => (b m : ℂ)) := by
        funext m; simp
      change _ * ∑ c : Fin 3, _ * (torusFieldDFT L τ *ᵥ fun m => ((a m + b m : ℝ) : ℂ)) (k, c) = _
      rw [hadd, Matrix.mulVec_add, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun c _ => by simp [Pi.add_apply]; ring
    · simp
  have hsmul : ∀ (c : ℝ) (a : SincIdx L → ℝ),
      torusPhysField L τ (c • a) x i = (c : ℂ) * torusPhysField L τ a x i := fun c a => by
    unfold torusPhysField sincToModeVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · have hsc : (fun m => ((c * a m : ℝ) : ℂ)) = (c : ℂ) • fun m => (a m : ℂ) := by
        funext m; simp
      change _ * ∑ r : Fin 3, _ * (torusFieldDFT L τ *ᵥ fun m => ((c * a m : ℝ) : ℂ)) (k, r) = _
      rw [hsc, Matrix.mulVec_smul, ← mul_assoc, mul_comm (c : ℂ), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  have hsum : ∀ (S : Finset (SincIdx L)) (f : SincIdx L → SincIdx L → ℝ),
      torusPhysField L τ (∑ p ∈ S, f p) x i = ∑ p ∈ S, torusPhysField L τ (f p) x i := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold torusPhysField sincToModeVec
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs
      · have h0 : (fun _ : SincIdx L => ((0 : ℝ) : ℂ)) = 0 := rfl
        change _ * ∑ c : Fin 3, _ * (torusFieldDFT L τ *ᵥ fun _ => ((0 : ℝ) : ℂ)) (k, c) = 0
        rw [h0, Matrix.mulVec_zero]; simp
      · rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
  rw [torusPhysFieldVecReal_apply]
  conv_lhs => rw [hq]
  rw [hsum]
  simp_rw [hsmul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Uniform spatial bound on `torusPhysFieldVecReal L τ q x` (finite trigonometric polynomial). -/
lemma norm_torusPhysFieldVecReal_le (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Vec3, ‖torusPhysFieldVecReal L τ q x‖ ≤ M := by
  have hcont : ∀ (p : SincIdx L) (i : Fin 3),
      Continuous (fun x : Vec3 => torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x i) := fun p i => by
    have hc : Continuous (fun x : Vec3 => torusPhysField L τ (Pi.single p (1 : ℝ)) x i) := by
      unfold torusPhysField
      refine continuous_finsetSum _ fun k _ => ?_
      split_ifs
      · unfold torusPlaneWave; fun_prop
      · exact continuous_const
    exact Complex.continuous_re.comp hc
  -- Bound directly from `torusPhysField` definition (each plane wave has norm `L^{-3/2}`).
  let C : ℝ := ∑ k : cubicModes L,
    if k.1 ∈ torusBallModes L then
      ((L : ℝ) ^ (-(3 / 2 : ℝ))) *
        ∑ i : Fin 3, ∑ a : Fin 3,
          |transverseProjMat (torusLatticeWaveVec L k.1) i a| * ‖sincToModeVec L τ q (k, a)‖
    else 0
  refine ⟨C, Finset.sum_nonneg fun k _ => by split_ifs <;> positivity, fun x => ?_⟩
  have hcomp : ∀ i : Fin 3, ‖torusPhysField L τ q x i‖ ≤
      ∑ k : cubicModes L,
        if k.1 ∈ torusBallModes L then
          ((L : ℝ) ^ (-(3 / 2 : ℝ))) *
            ∑ a : Fin 3, |transverseProjMat (torusLatticeWaveVec L k.1) i a| * ‖sincToModeVec L τ q (k, a)‖
        else 0 := fun i => by
    unfold torusPhysField
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    split_ifs
    · rw [norm_mul]
      have hpw : ‖torusPlaneWave L k.1 x‖ = (L : ℝ) ^ (-(3 / 2 : ℝ)) := by
        unfold torusPlaneWave
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [hpw]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · simp
  have hnorm_le_sum : ‖torusPhysFieldVecReal L τ q x‖ ≤ ∑ i : Fin 3, |torusPhysFieldVecReal L τ q x i| := by
    have hsq : ‖torusPhysFieldVecReal L τ q x‖ ^ 2 ≤ (∑ i : Fin 3, |torusPhysFieldVecReal L τ q x i|) ^ 2 := by
      rw [norm_sq_vec, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [← sq_abs (torusPhysFieldVecReal L τ q x 0), ← sq_abs (torusPhysFieldVecReal L τ q x 1),
        ← sq_abs (torusPhysFieldVecReal L τ q x 2)]
      nlinarith [abs_nonneg (torusPhysFieldVecReal L τ q x 0), abs_nonneg (torusPhysFieldVecReal L τ q x 1),
        abs_nonneg (torusPhysFieldVecReal L τ q x 2)]
    nlinarith [norm_nonneg (torusPhysFieldVecReal L τ q x),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (torusPhysFieldVecReal L τ q x i)]
  refine hnorm_le_sum.trans ?_
  calc ∑ i : Fin 3, |torusPhysFieldVecReal L τ q x i|
      ≤ ∑ i : Fin 3, ‖torusPhysField L τ q x i‖ :=
        Finset.sum_le_sum fun i _ => Complex.abs_re_le_norm _
    _ ≤ ∑ i : Fin 3, ∑ k : cubicModes L,
          if k.1 ∈ torusBallModes L then
            ((L : ℝ) ^ (-(3 / 2 : ℝ))) *
              ∑ a : Fin 3, |transverseProjMat (torusLatticeWaveVec L k.1) i a| * ‖sincToModeVec L τ q (k, a)‖
          else 0 := Finset.sum_le_sum fun i _ => hcomp i
    _ = C := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [← Finset.mul_sum]
        · simp

/-- Normalized electron state in `H¹_0(U)` (extended by zero to `ℝ³`), matching Paper I §6.5. -/
structure ElectronState (U : Set Vec3) where
  val : Vec3 → ℂ
  grad : Vec3 → Vec3C
  hasWeakGrad : HasWeakGradOn Set.univ val grad
  vanish_outside : ∀ x, x ∉ U → val x = 0
  norm_sq_eq_one : ∫ x in U, ‖val x‖ ^ 2 = 1

/-- Every nonempty open set `U ⊆ ℝ³` possesses at least one normalized electron state `ψ ∈ H¹_0(U)`. -/
lemma electronState_nonempty {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    Nonempty (ElectronState U) := by
  rcases hU_ne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.1 hU_open x₀ hx₀ with ⟨r, hr, hball⟩
  let δ : ℝ := r / 2
  have hδ : 0 < δ := by positivity
  let φ : Vec3 → ℝ := fun x => imsWindowScaled 3 δ (x - x₀)
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((contDiff_imsWindowScaled 3 δ).of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hφ_supp : tsupport φ ⊆ openCubeD x₀ δ := tsupport_imsWindowScaled_translate_subset 3 hδ x₀
  have hcube_sub : openCubeD x₀ δ ⊆ U := fun x hx => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖x - x₀‖ ^ 2 < r ^ 2 := by
      rw [norm_sq_vec]
      have hcoord : ∀ i : Fin 3, ((x - x₀) i) ^ 2 < (δ / 2) ^ 2 := fun i => by
        have hi := hx i
        simp only [PiLp.sub_apply, Set.mem_Ioo] at hi ⊢
        have habs : |x i - x₀ i| < δ / 2 := abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
        rw [← sq_abs]
        exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
      calc ∑ i : Fin 3, ((x - x₀) i) ^ 2
          < ∑ _i : Fin 3, (δ / 2) ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcoord i
        _ = 3 * (r / 4) ^ 2 := by simp [δ]; ring
        _ < r ^ 2 := by nlinarith
    nlinarith [norm_nonneg (x - x₀)]
  have hφ_cs : HasCompactSupport φ := by
    have hcb : IsCompact (closedBox (fun i => x₀ i - δ / 2) (fun i => x₀ i + δ / 2)) :=
      isCompact_closedBox _ _
    exact hcb.of_isClosed_subset isClosed_closure (hφ_supp.trans (openBox_subset_closedBox _ _))
  have hφ_van : ∀ x, x ∉ U → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (hcube_sub (hφ_supp hm))
  have hφ_norm : ∫ x : Vec3, (φ x) ^ 2 = 1 := by
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun y : Vec3 => (imsWindowScaled 3 δ y) ^ 2) x₀
    dsimp only [φ]
    rw [h1]
    exact integral_imsWindowScaled_sq 3 hδ
  have hφC_cd : ContDiff ℝ 1 (fun x : Vec3 => (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ_cd
  have hφC_cs : HasCompactSupport (fun x : Vec3 => (φ x : ℂ)) :=
    hφ_cs.comp_left Complex.ofReal_zero
  have hwg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) hφC_cd hφC_cs
  refine ⟨⟨fun x => (φ x : ℂ), _, hwg, fun x hx => by simp [hφ_van x hx], ?_⟩⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ_van x hx])]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hφ_norm

lemma electronState_grad_eq_zero_ae_outside {U : Set Vec3} (ψ : ElectronState U) :
    ∀ᵐ x ∂volume, x ∉ U → ψ.grad x = 0 := by
  have h0 := HasWeakGradOn.eq_zero_ae_on_zero_set isOpen_univ ψ.hasWeakGrad
  rw [Measure.restrict_univ] at h0
  filter_upwards [h0] with x hx hnot
  exact hx (ψ.vanish_outside x hnot)

lemma electronState_integrable_magGradSq {U : Set Vec3} (_hU : MeasurableSet U)
    (_lam e : ℝ) (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (ψ : ElectronState U) :
    Integrable (magGradSq (fun y => e • torusPhysFieldVecReal L τ q y) ψ.val ψ.grad)
      (volume.restrict U) := by
  obtain ⟨M, hM0, hM⟩ := norm_torusPhysFieldVecReal_le L τ q
  have hwg1 : MemLp ψ.val 2 volume := by
    simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have hwg2 : MemLp ψ.grad 2 volume := by
    simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.2.1
  have hb_cont : Continuous (fun y : Vec3 => e • torusPhysFieldVecReal L τ q y) := by
    have hcomp : ∀ i : Fin 3, Continuous (fun y : Vec3 => torusPhysField L τ q y i) := fun i => by
      unfold torusPhysField
      refine continuous_finsetSum _ fun k _ => ?_
      split_ifs
      · unfold torusPlaneWave; fun_prop
      · exact continuous_const
    exact (continuous_const : Continuous fun _ : Vec3 => e).smul
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => Complex.continuous_re.comp (hcomp i)))
  have hmeas : AEStronglyMeasurable
      (magGradSq (fun y => e • torusPhysFieldVecReal L τ q y) ψ.val ψ.grad) (volume.restrict U) := by
    unfold magGradSq
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
    have hg_i : AEStronglyMeasurable (fun y : Vec3 => ψ.grad y i) (volume.restrict U) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
        (hwg2.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
    have hb_i : AEStronglyMeasurable (fun y : Vec3 => ((e • torusPhysFieldVecReal L τ q y) i : ℂ))
        (volume.restrict U) :=
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hb_cont)).aestronglyMeasurable
    have hv : AEStronglyMeasurable ψ.val (volume.restrict U) :=
      hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    exact (hg_i.add ((aestronglyMeasurable_const.mul hb_i).mul hv)).norm.pow 2
  have hdom : Integrable (fun y : Vec3 => 2 * ‖ψ.grad y‖ ^ 2 + 2 * (e * M) ^ 2 * ‖ψ.val y‖ ^ 2)
      (volume.restrict U) :=
    ((hwg2.norm.integrable_sq.const_mul 2).add
      (hwg1.norm.integrable_sq.const_mul (2 * (e * M) ^ 2))).mono_measure
      Measure.restrict_le_self
  refine hdom.mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (magGradSq_nonneg _ _ _ _)]
  unfold magGradSq
  have hpt : ∀ i : Fin 3,
      ‖ψ.grad y i + Complex.I * (((e • torusPhysFieldVecReal L τ q y) i : ℝ) : ℂ) * ψ.val y‖ ^ 2 ≤
        2 * ‖ψ.grad y i‖ ^ 2 + 2 * ((e • torusPhysFieldVecReal L τ q y) i) ^ 2 * ‖ψ.val y‖ ^ 2 := fun i => by
    set a := ψ.grad y i
    set b := Complex.I * (((e • torusPhysFieldVecReal L τ q y) i : ℝ) : ℂ) * ψ.val y
    have htri := norm_add_le a b
    have hnb : ‖b‖ ^ 2 = ((e • torusPhysFieldVecReal L τ q y) i) ^ 2 * ‖ψ.val y‖ ^ 2 := by
      simp only [b, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]
  calc ∑ i : Fin 3, ‖ψ.grad y i + Complex.I * (((e • torusPhysFieldVecReal L τ q y) i : ℝ) : ℂ) * ψ.val y‖ ^ 2
      ≤ ∑ i : Fin 3, (2 * ‖ψ.grad y i‖ ^ 2 + 2 * ((e • torusPhysFieldVecReal L τ q y) i) ^ 2 * ‖ψ.val y‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = 2 * ‖ψ.grad y‖ ^ 2 + 2 * ‖e • torusPhysFieldVecReal L τ q y‖ ^ 2 * ‖ψ.val y‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← norm_sq_vecC, ← Finset.sum_mul,
          ← Finset.mul_sum, ← norm_sq_vec]
    _ ≤ 2 * ‖ψ.grad y‖ ^ 2 + 2 * (e * M) ^ 2 * ‖ψ.val y‖ ^ 2 := by
        have hnb : ‖e • torusPhysFieldVecReal L τ q y‖ ^ 2 ≤ (e * M) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM y) 2) (sq_nonneg e)
        nlinarith [sq_nonneg ‖ψ.val y‖]

/-- Electron magnetic kinetic energy `(λ / 2) ∫_U |(∇ + i e B_q) ψ|²`. -/
def electronEnergy (U : Set Vec3) (lam e : ℝ) (L : ℕ) (τ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState U) : ℝ :=
  (lam / 2) * ∫ x in U, magGradSq (fun y => e • torusPhysFieldVecReal L τ q.ofLp y) ψ.val ψ.grad x

/-- Electron ground-state energy `W_U(q) := inf_{ψ ∈ H¹_0(U), ‖ψ‖ = 1} (λ / 2) ∫_U |(∇ + i e B_q) ψ|²`. -/
def electronGroundEnergy (U : Set Vec3) (lam e : ℝ) (L : ℕ) (τ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) : ℝ :=
  ⨅ ψ : ElectronState U, electronEnergy U lam e L τ q ψ

/-- Kinetic energy of the modulus `T(|ψ|) := (λ / 2) ∫_{ℝ³} |∇ |ψ||²`. -/
def kineticAbsEnergy {U : Set Vec3} (lam : ℝ) (ψ : ElectronState U) : ℝ :=
  (lam / 2) * ∫ x : Vec3, ‖absWeakGrad ψ.val ψ.grad x‖ ^ 2

lemma kineticAbsEnergy_nonneg {U : Set Vec3} {lam : ℝ} (hlam : 0 ≤ lam) (ψ : ElectronState U) :
    0 ≤ kineticAbsEnergy lam ψ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

lemma electronEnergy_nonneg {U : Set Vec3} {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState U) :
    0 ≤ electronEnergy U lam e L τ q ψ :=
  mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => magGradSq_nonneg _ _ _ _))

lemma electronGroundEnergy_nonneg {U : Set Vec3} {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) :
    0 ≤ electronGroundEnergy U lam e L τ q :=
  Real.iInf_nonneg fun ψ => electronEnergy_nonneg hlam e L τ q ψ

/-- Continuity of `q ↦ electronEnergy U lam e L τ q ψ` (quadratic polynomial in `q`). -/
lemma continuous_electronEnergy {U : Set Vec3} (_hU : MeasurableSet U)
    (lam e : ℝ) (L : ℕ) (τ : Vec3) (ψ : ElectronState U) :
    Continuous (fun q : EuclideanSpace ℝ (SincIdx L) => electronEnergy U lam e L τ q ψ) := by
  let b : SincIdx L → Vec3 → Fin 3 → ℝ := fun p x i =>
    torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x i
  have hb_bd : ∀ p : SincIdx L, ∃ M : ℝ, 0 ≤ M ∧ ∀ x i, |b p x i| ≤ M := fun p => by
    obtain ⟨M, hM0, hM⟩ := norm_torusPhysFieldVecReal_le L τ (Pi.single p (1 : ℝ))
    refine ⟨M, hM0, fun x i => ?_⟩
    have h1 : |b p x i| ≤ ‖torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x‖ := by
      simpa [b, Real.norm_eq_abs] using PiLp.norm_apply_le (torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x) i
    exact h1.trans (hM x)
  have hb_cont : ∀ p i, Continuous (fun x : Vec3 => b p x i) := fun p i => by
    have hc : Continuous (fun x : Vec3 => torusPhysField L τ (Pi.single p (1 : ℝ)) x i) := by
      unfold torusPhysField
      refine continuous_finsetSum _ fun k _ => ?_
      split_ifs
      · unfold torusPlaneWave; fun_prop
      · exact continuous_const
    exact Complex.continuous_re.comp hc
  have hwg1 : MemLp ψ.val 2 volume := by
    simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have hwg2 : MemLp ψ.grad 2 volume := by
    simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.2.1
  have hA_int : IntegrableOn (fun x : Vec3 => ‖ψ.grad x‖ ^ 2) U volume :=
    hwg2.norm.integrable_sq.mono_measure Measure.restrict_le_self
  have hB_int : ∀ p : SincIdx L, IntegrableOn (fun x : Vec3 =>
      ∑ i : Fin 3, 2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ) U volume := fun p => by
    obtain ⟨M, hM0, hM⟩ := hb_bd p
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hmeas : AEStronglyMeasurable (fun x : Vec3 => 2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ)
        (volume.restrict U) := by
      have hg_i : AEStronglyMeasurable (fun x : Vec3 => ψ.grad x i) (volume.restrict U) :=
        (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
          (hwg2.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      have hv : AEStronglyMeasurable (fun x : Vec3 => Complex.I * ψ.val x) (volume.restrict U) :=
        aestronglyMeasurable_const.mul (hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      exact (aestronglyMeasurable_const.mul (hb_cont p i).aestronglyMeasurable).mul
        (continuous_inner.comp_aestronglyMeasurable (hg_i.prodMk hv))
    have hdom : Integrable (fun x : Vec3 => |e| * M * (‖ψ.grad x‖ ^ 2 + ‖ψ.val x‖ ^ 2))
        (volume.restrict U) :=
      ((hwg2.norm.integrable_sq.add hwg1.norm.integrable_sq).const_mul
        (|e| * M)).mono_measure Measure.restrict_le_self
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hin : |⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ| ≤ ‖ψ.grad x i‖ * ‖ψ.val x‖ := by
      have h1 := abs_real_inner_le_norm (ψ.grad x i) (Complex.I * ψ.val x)
      simpa only [norm_mul, Complex.norm_I, one_mul] using h1
    have hgi : ‖ψ.grad x i‖ ≤ ‖ψ.grad x‖ := PiLp.norm_apply_le (ψ.grad x) i
    have h2ab : 2 * (‖ψ.grad x i‖ * ‖ψ.val x‖) ≤ ‖ψ.grad x‖ ^ 2 + ‖ψ.val x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ψ.grad x‖ - ‖ψ.val x‖), norm_nonneg (ψ.grad x), norm_nonneg (ψ.val x)]
    have hmb : |b p x i| ≤ M := hM x i
    have hmul1 : |b p x i| * (2 * |⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ|) ≤
        M * (‖ψ.grad x‖ ^ 2 + ‖ψ.val x‖ ^ 2) :=
      mul_le_mul hmb (by linarith) (by positivity) hM0
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (abs_nonneg e)
    linarith
  have hC_int : ∀ p r : SincIdx L, IntegrableOn (fun x : Vec3 =>
      ∑ i : Fin 3, e ^ 2 * b p x i * b r x i * ‖ψ.val x‖ ^ 2) U volume := fun p r => by
    obtain ⟨Mp, hMp0, hMp⟩ := hb_bd p
    obtain ⟨Mr, hMr0, hMr⟩ := hb_bd r
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hmeas : AEStronglyMeasurable (fun x : Vec3 => e ^ 2 * b p x i * b r x i * ‖ψ.val x‖ ^ 2)
        (volume.restrict U) :=
      (((aestronglyMeasurable_const.mul (hb_cont p i).aestronglyMeasurable).mul
        (hb_cont r i).aestronglyMeasurable).mul
        ((hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.pow 2))
    have hdom : Integrable (fun x : Vec3 => e ^ 2 * Mp * Mr * ‖ψ.val x‖ ^ 2) (volume.restrict U) :=
      (hwg1.norm.integrable_sq.const_mul (e ^ 2 * Mp * Mr)).mono_measure Measure.restrict_le_self
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e),
      abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
    have hprod : |b p x i| * |b r x i| ≤ Mp * Mr :=
      mul_le_mul (hMp x i) (hMr x i) (abs_nonneg _) hMp0
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖ψ.val x‖)) (sq_nonneg e)
    linarith
  have hpoly : ∀ q : EuclideanSpace ℝ (SincIdx L),
      electronEnergy U lam e L τ q ψ =
        (lam / 2) * ((∫ x in U, ‖ψ.grad x‖ ^ 2) +
          (∑ p : SincIdx L, q.ofLp p * ∫ x in U, ∑ i : Fin 3, 2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ) +
          (∑ p : SincIdx L, ∑ r : SincIdx L, q.ofLp p * q.ofLp r *
            ∫ x in U, ∑ i : Fin 3, e ^ 2 * b p x i * b r x i * ‖ψ.val x‖ ^ 2)) := fun q => by
    unfold electronEnergy
    congr 1
    have hpt : ∀ x : Vec3,
        magGradSq (fun y => e • torusPhysFieldVecReal L τ q.ofLp y) ψ.val ψ.grad x =
          ‖ψ.grad x‖ ^ 2 +
            (∑ p : SincIdx L, q.ofLp p * (∑ i : Fin 3, 2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ)) +
            (∑ p : SincIdx L, ∑ r : SincIdx L, q.ofLp p * q.ofLp r *
              (∑ i : Fin 3, e ^ 2 * b p x i * b r x i * ‖ψ.val x‖ ^ 2)) := fun x => by
      unfold magGradSq
      have hcoord : ∀ i : Fin 3,
          ‖ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q.ofLp x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 =
            ‖ψ.grad x i‖ ^ 2 +
              2 * (e * torusPhysFieldVecReal L τ q.ofLp x i) * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ +
              (e * torusPhysFieldVecReal L τ q.ofLp x i) ^ 2 * ‖ψ.val x‖ ^ 2 := fun i => by
        set c : ℝ := e * torusPhysFieldVecReal L τ q.ofLp x i
        have hrew : ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q.ofLp x) i : ℝ) : ℂ) * ψ.val x =
            ψ.grad x i + c • (Complex.I * ψ.val x) := by
          simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, c]; push_cast; ring
        rw [hrew, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          norm_mul Complex.I, Complex.norm_I, one_mul, mul_pow, sq_abs]
        ring
      simp_rw [hcoord, Finset.sum_add_distrib, ← norm_sq_vecC]
      congr 1
      · congr 1
        simp_rw [torusPhysFieldVecReal_linear L τ q.ofLp x]
        trans ∑ i : Fin 3, ∑ p : SincIdx L, q.ofLp p * (2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by simp only [b]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      · simp_rw [torusPhysFieldVecReal_linear L τ q.ofLp x]
        trans ∑ i : Fin 3, ∑ p : SincIdx L, ∑ r : SincIdx L,
            q.ofLp p * q.ofLp r * (e ^ 2 * b p x i * b r x i * ‖ψ.val x‖ ^ 2)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, sq (∑ p : SincIdx L, _), Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by simp only [b]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpt]
    have hint1 : Integrable (fun x : Vec3 => ∑ p : SincIdx L,
        q.ofLp p * ∑ i : Fin 3, 2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ) (volume.restrict U) :=
      integrable_finsetSum _ fun p _ => (hB_int p).const_mul (q.ofLp p)
    have hint2 : Integrable (fun x : Vec3 => ∑ p : SincIdx L, ∑ r : SincIdx L,
        q.ofLp p * q.ofLp r * ∑ i : Fin 3, e ^ 2 * b p x i * b r x i * ‖ψ.val x‖ ^ 2) (volume.restrict U) :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hC_int p r).const_mul _
    have hA1 : Integrable (fun x : Vec3 => ‖ψ.grad x‖ ^ 2 +
        ∑ p : SincIdx L, q.ofLp p * ∑ i : Fin 3, 2 * e * b p x i * ⟪ψ.grad x i, Complex.I * ψ.val x⟫_ℝ)
        (volume.restrict U) :=
      Integrable.add hA_int hint1
    rw [integral_add hA1 hint2, integral_add hA_int hint1,
      integral_finsetSum _ fun p _ => (hB_int p).const_mul _,
      integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hC_int p r).const_mul _]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ => integral_const_mul _ _
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun r _ => (hC_int p r).const_mul _]
      refine Finset.sum_congr rfl fun r _ => integral_const_mul _ _
  simp_rw [hpoly]
  refine continuous_const.mul ((continuous_const.add ?_).add ?_)
  · refine continuous_finsetSum _ fun p _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous).mul continuous_const
  · refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun r _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous)).mul continuous_const

/-- `W_U` is upper semicontinuous (infimum of continuous functions bounded below by `0`), hence
Borel measurable on `EuclideanSpace ℝ (SincIdx L)`. -/
lemma upperSemicontinuous_electronGroundEnergy {U : Set Vec3} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3) :
    UpperSemicontinuous (electronGroundEnergy U lam e L τ) := by
  have : Nonempty (ElectronState U) := electronState_nonempty hU_open hU_ne
  intro q y hy
  have hex : ∃ ψ : ElectronState U, electronEnergy U lam e L τ q ψ < y := by
    by_contra hall; push Not at hall
    have hle : y ≤ electronGroundEnergy U lam e L τ q := le_ciInf hall
    linarith
  rcases hex with ⟨ψ, hψ⟩
  have hopen : IsOpen {q' : EuclideanSpace ℝ (SincIdx L) | electronEnergy U lam e L τ q' ψ < y} :=
    isOpen_lt (continuous_electronEnergy hU_open.measurableSet lam e L τ ψ) continuous_const
  filter_upwards [hopen.mem_nhds hψ] with q' hq'
  have hbdd : BddBelow (Set.range fun ψ' : ElectronState U => electronEnergy U lam e L τ q' ψ') :=
    ⟨0, by rintro _ ⟨ψ', rfl⟩; exact electronEnergy_nonneg hlam e L τ q' ψ'⟩
  exact lt_of_le_of_lt (ciInf_le hbdd ψ) hq'

lemma measurable_electronGroundEnergy {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3) :
    Measurable (electronGroundEnergy U lam e L τ) :=
  (upperSemicontinuous_electronGroundEnergy hU_open hU_ne hlam e L τ).measurable

/-- Application of Lemma 6.4(b) (`paperI_lemma_6_4_phase_b`) to `ψ ∈ ElectronState U` when
`U ⊆ blockBox n₀ τ m s`. -/
lemma electronEnergy_ge_phase_blocks {U : Set Vec3} (hU_open : IsOpen U)
    {m s ν : ℕ} (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ) (τ : Vec3) (hU_sub : U ⊆ blockBox n₀ τ m s)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ₀ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState U) :
    (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
      ∑ k : Fin 3 → Fin m,
        electronMass (blkCube n₀ τ s k) ψ.val *
          ((lam / (2 * (ν : ℝ) ^ 2)) *
            neumannMagEnergy (blkCube n₀ τ s k)
              (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp y))
    ≤ electronEnergy U lam e L τ₀ q ψ := by
  let B := blockBox n₀ τ m s
  have hB_open : IsOpen B := isOpen_blockBox n₀ τ m s
  have hwg_B : HasWeakGradOn B ψ.val ψ.grad := hasWeakGradOn_mono (Set.subset_univ B) ψ.hasWeakGrad
  have hmag_zero : ∀ᵐ x ∂volume, x ∉ U →
      magGradSq (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) ψ.val ψ.grad x = 0 := by
    filter_upwards [electronState_grad_eq_zero_ae_outside ψ] with x hx hnot
    unfold magGradSq
    refine Finset.sum_eq_zero fun i _ => by simp [ψ.vanish_outside x hnot, hx hnot]
  have habs_zero : ∀ᵐ x ∂volume, x ∉ U → ‖absWeakGrad ψ.val ψ.grad x‖ ^ 2 = 0 := by
    filter_upwards [electronState_grad_eq_zero_ae_outside ψ] with x hx hnot
    have h0 : absWeakGrad ψ.val ψ.grad x = 0 := by
      ext i; simp [absWeakGrad, ψ.vanish_outside x hnot, WithLp.equiv_symm_apply]
    simp [h0]
  have hint_U : Integrable (magGradSq (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) ψ.val ψ.grad)
      (volume.restrict U) :=
    electronState_integrable_magGradSq hU_open.measurableSet lam e L τ₀ q.ofLp ψ
  have hint_B : Integrable (magGradSq (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) ψ.val ψ.grad)
      (volume.restrict B) := by
    have hU_ind : Integrable (U.indicator (magGradSq (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) ψ.val ψ.grad))
        volume := (integrable_indicator_iff hU_open.measurableSet).2 hint_U
    refine (hU_ind.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_of_ae hmag_zero] with x hx
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp [hxU, hx hxU]
  have hpb := paperI_lemma_6_4_phase_b hB_open Finset.univ (blkCube n₀ τ s)
    (fun k _ => isOpen_blkCube n₀ τ s k)
    (fun k _ => blkCube_subset_blockBox n₀ τ s k)
    (blkCube_pairwiseDisjoint n₀ τ s)
    hlam (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) hwg_B hν hint_B
  have hsmul_eq : (fun y : Vec3 => (ν : ℝ) • (e • torusPhysFieldVecReal L τ₀ q.ofLp y)) =
      fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp y := by
    funext y; rw [smul_smul]
  rw [hsmul_eq] at hpb
  have hB_eq_U : ∫ x in B, magGradSq (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) ψ.val ψ.grad x =
      ∫ x in U, magGradSq (fun y => e • torusPhysFieldVecReal L τ₀ q.ofLp y) ψ.val ψ.grad x := by
    rw [← integral_indicator hB_open.measurableSet, ← integral_indicator hU_open.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hmag_zero] with x hx
    by_cases hxU : x ∈ U
    · have hxB : x ∈ B := hU_sub hxU
      simp [hxU, hxB]
    · by_cases hxB : x ∈ B <;> simp [hxU, hxB, hx hxU]
  have habs_eq : ∫ x in B, ‖absWeakGrad ψ.val ψ.grad x‖ ^ 2 =
      ∫ x : Vec3, ‖absWeakGrad ψ.val ψ.grad x‖ ^ 2 := by
    rw [← integral_indicator hB_open.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [habs_zero] with x hx
    by_cases hxB : x ∈ B
    · simp [hxB]
    · have hxU : x ∉ U := fun hm => hxB (hU_sub hm)
      simp [hxB, hx hxU]
  rw [hB_eq_U, habs_eq] at hpb
  have hrew_sum : (lam / (2 * (ν : ℝ) ^ 2)) *
        ∑ k : Fin 3 → Fin m,
          neumannMagEnergy (blkCube n₀ τ s k) (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp y) *
            electronMass (blkCube n₀ τ s k) ψ.val =
      ∑ k : Fin 3 → Fin m,
        electronMass (blkCube n₀ τ s k) ψ.val *
          ((lam / (2 * (ν : ℝ) ^ 2)) *
            neumannMagEnergy (blkCube n₀ τ s k) (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew_sum] at hpb
  simpa only [one_div, kineticAbsEnergy, electronEnergy] using hpb

/-- Equivalence of `PhaseMultiplication.neumannMagEnergy` and `MagneticNeumann.E0Neumann` on any open set. -/
lemma neumannMagEnergy_eq_E0Neumann {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3) :
    neumannMagEnergy Q b = E0Neumann Q b :=
  (E0Neumann_eq_sInf_hasWeakGradOn hQ b).symm

end ElectronStates

/-! ### Section 3: Concrete Block Quantities, `AbstractBOHyp`, and Proposition 6.9 (i)–(iv) -/

section ConfigBOConcrete

/-- Projected block field mass `u'_Q(q) := ‖P'_Q 1_Q B_q‖²_{L²(Q)}` on `blockCube a₀ s`. -/
def torusBlockFieldMass (L : ℕ) (τ₀ a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ))
    (q : EuclideanSpace ℝ (SincIdx L)) : ℝ :=
  ‖projFieldMapTorus L τ₀ a₀ s hs q‖ ^ 2

lemma torusBlockFieldMass_nonneg (L : ℕ) (τ₀ a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ))
    (q : EuclideanSpace ℝ (SincIdx L)) :
    0 ≤ torusBlockFieldMass L τ₀ a₀ s hs q :=
  sq_nonneg _

/-- Block weighted gradient energy `ℰ_Q(q) := ∫_{(0,L)³} w_Q(x) |∇ B_q(x)|² dx`. -/
def torusBlockGradEnergy (L : ℕ) (τ₀ a₀ : Vec3) (s : ℕ)
    (q : EuclideanSpace ℝ (SincIdx L)) : ℝ :=
  ∫ x in openOriginCube (L : ℝ),
    torusWeight (L : ℝ) (fun i => x i) (fun i => a₀ i) (s : ℝ) *
      ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ₀ q.ofLp x α i‖ ^ 2

lemma torusBlockGradEnergy_nonneg (L : ℕ) (τ₀ a₀ : Vec3) (s : ℕ)
    (q : EuclideanSpace ℝ (SincIdx L)) :
    0 ≤ torusBlockGradEnergy L τ₀ a₀ s q := by
  unfold torusBlockGradEnergy
  refine setIntegral_nonneg_of_ae (Eventually.of_forall fun x => ?_)
  refine mul_nonneg (by unfold torusWeight; positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Section 6.1 block-box weight `θ(z) := (1/2) (∑_k w_{Q_k}(z)) / C_w` with `θ₀ = 1/2`, `C_w = 43`. -/
def torusBlockWeight (L m s : ℕ) (n₀ : Fin 3 → ℤ) (τ : Vec3) (z : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
    torusWeight (L : ℝ) (fun i => z i) (fun i => blkCorner n₀ τ s k i) (s : ℝ)) / Cw

/-- Section 6.1 weight matrix `Θ := weightMatSinc L τ₀ θ` on `SincIdx L`. -/
def torusWeightMat (L m s : ℕ) (n₀ : Fin 3 → ℤ) (τ₀ τ : Vec3) :
    Matrix (SincIdx L) (SincIdx L) ℝ :=
  weightMatSinc L τ₀ (torusBlockWeight L m s n₀ τ)

/-- Inner zero-point energy `𝒱_0 := (1/2) Tr(P_in ω P_in)` for the block box. -/
def torusBlockV0 {L m s : ℕ} (hLpos : 0 < L) (n₀ : Fin 3 → ℤ) (τ₀ : Vec3) : ℝ :=
  let P_in : Matrix (SincIdx L) (SincIdx L) ℝ :=
    Matrix.diagonal fun p => if p.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀ then 1 else 0
  (1 / 2 : ℝ) * (P_in * freqSinc L τ₀ * P_in).trace

/-- Vacuum mismatch `𝒟_θ := (1/2) Tr(ω - (ω² - Θ)^{1/2})` for the block box. -/
def torusBlockDtheta (L m s : ℕ) (n₀ : Fin 3 → ℤ) (τ₀ τ : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (freqSinc L τ₀ - CFC.sqrt (freqSqSinc L τ₀ - torusWeightMat L m s n₀ τ₀ τ)).trace

/-- Condition `(F)` (Paper I, Section 6.5, Eq. `(F)`): for every block cube `Q = blockCube a₀ s`
and every field configuration `q`,
`ℰ_Q(q) ≤ Υ u'_Q(q) → E_0^N(Q; ν e B_q) ≥ ν² (1 - η) e² min(u'_Q(q), u_b) / s³`. -/
def NeumannLowerBoundCond (L s ν : ℕ) (η e u_b Υ : ℝ) (τ₀ : Vec3) : Prop :=
  ∀ (a₀ : Vec3) (hs : 0 < (s : ℝ)) (q : EuclideanSpace ℝ (SincIdx L)),
    torusBlockGradEnergy L τ₀ a₀ s q ≤ Υ * torusBlockFieldMass L τ₀ a₀ s hs q →
    ((ν : ℝ) ^ 2) * (1 - η) * e ^ 2 * min (torusBlockFieldMass L τ₀ a₀ s hs q) u_b / (s : ℝ) ^ 3 ≤
      neumannMagEnergy (blockCube a₀ s) (fun x => ((ν : ℝ) * e) • torusPhysFieldVecReal L τ₀ q.ofLp x)

/-- Free-field harmonic-oscillator quadratic form `⟨Ψ, H_f Ψ⟩` on `C¹_c(ℝ^{3 L³}, ℂ)`:
`½ ∫ (|∇Ψ|² + (q · ω² q)|Ψ|²) - ½ Tr(ω) ∫ |Ψ|²`. -/
def torusHfForm (L : ℕ) (τ₀ : Vec3)
    (μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3))))
    (Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin (3 * L ^ 3),
        ∫ q, ‖fderiv ℝ Ψ q (EuclideanSpace.basisFun (Fin (3 * L ^ 3)) ℝ i)‖ ^ 2 ∂μ)
      + ∫ q, quadForm (reindexSincMat L (freqSqSinc L τ₀)) q * ‖Ψ q‖ ^ 2 ∂μ)
    - (1 / 2 : ℝ) * (CFC.sqrt (reindexSincMat L (freqSqSinc L τ₀))).trace * ∫ q, ‖Ψ q‖ ^ 2 ∂μ

/-- Shifted configuration-wise block functional `J_q(ψ) + 𝒱_0 + 𝒟_θ` in `ℝ≥0∞`, handling
`u'_Q(q) = 0` with the exact convention `h_Q² / (8 · 0) = +∞` when `h_Q > 0` and `0` when `h_Q = 0`. -/
def torusBlockJShift {U : Set Vec3} {m s : ℕ} (hs : 0 < (s : ℝ))
    (L ν : ℕ) (lam γ u_b : ℝ) (n₀ : Fin 3 → ℤ) (τ₀ τ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState U) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ) +
    ∑ k : Fin 3 → Fin m,
      (blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs)
          (torusBlockFieldMass L τ₀ (blkCorner n₀ τ s k) s hs q) +
        ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
          min (torusBlockFieldMass L τ₀ (blkCorner n₀ τ s k) s hs q) u_b))

/-- Nonnegative Hardy + gradient-weight density `𝒜_τ(q)` in `ℝ≥0∞` for translation `τ`. -/
def torusBlockHardyWeight {m s : ℕ} (hs : 0 < (s : ℝ))
    (L : ℕ) (n₀ : Fin 3 → ℤ) (τ₀ τ : Vec3) (q : EuclideanSpace ℝ (SincIdx L)) : ℝ≥0∞ :=
  ∑ k : Fin 3 → Fin m,
    (blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs)
        (torusBlockFieldMass L τ₀ (blkCorner n₀ τ s k) s hs q) +
      ENNReal.ofReal ((1 / (4 * Cw)) * torusBlockGradEnergy L τ₀ (blkCorner n₀ τ s k) s q))

/-- Isometric translation of `Lp Vec3 2 (volume.restrict (blockCube a₀ s))` onto the fixed
reference space `Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ)))`. -/
private def translateRealCubeLp (a₀ : Vec3) (s : ℕ) :
    Lp Vec3 2 (volume.restrict (blockCube a₀ s)) ≃ₗᵢ[ℝ]
      Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ))) :=
  let a := blockCenter a₀ s - originCubeCenter (s : ℝ)
  have hmp_add : MeasurePreserving (fun y : Vec3 => y + a)
      (volume.restrict (openOriginCube (s : ℝ))) (volume.restrict (blockCube a₀ s)) := by
    rw [blockCube, ← preimage_add_openCube (blockCenter a₀ s) (s : ℝ)]
    exact (measurePreserving_add_right (volume : Measure Vec3) a).restrict_preimage (measurableSet_openCube _ _)
  have hmp_sub : MeasurePreserving (fun x : Vec3 => x - a)
      (volume.restrict (blockCube a₀ s)) (volume.restrict (openOriginCube (s : ℝ))) := by
    rw [blockCube, ← preimage_sub_openOriginCube (blockCenter a₀ s) (s : ℝ)]
    exact (measurePreserving_sub_right (volume : Measure Vec3) a).restrict_preimage (measurableSet_openBox _ _)
  let toF : Lp Vec3 2 (volume.restrict (blockCube a₀ s)) →
      Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ))) :=
    fun f => (Lp.memLp f |>.comp_measurePreserving hmp_add).toLp _
  let invF : Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ))) →
      Lp Vec3 2 (volume.restrict (blockCube a₀ s)) :=
    fun g => (Lp.memLp g |>.comp_measurePreserving hmp_sub).toLp _
  have hnorm : ∀ f, ‖toF f‖ = ‖f‖ := fun f => by
    dsimp only [toF]
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (Lp.memLp f |>.comp_measurePreserving hmp_add).coeFn_toLp]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp_add
  { toFun := toF
    invFun := invF
    map_add' := fun f₁ f₂ => by
      apply Lp.ext
      filter_upwards [(Lp.memLp (f₁ + f₂) |>.comp_measurePreserving hmp_add).coeFn_toLp,
        Lp.coeFn_add (toF f₁) (toF f₂),
        (Lp.memLp f₁ |>.comp_measurePreserving hmp_add).coeFn_toLp,
        (Lp.memLp f₂ |>.comp_measurePreserving hmp_add).coeFn_toLp,
        hmp_add.quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)] with y h1 h2 h3 h4 h5
      change (toF (f₁ + f₂) : Vec3 → Vec3) y = (toF f₁ + toF f₂ : Lp Vec3 2 _) y
      rw [h1, h2, Pi.add_apply, h3, h4, Function.comp_apply, Function.comp_apply, Function.comp_apply, h5]
      rfl
    map_smul' := fun c f => by
      apply Lp.ext
      simp only [RingHom.id_apply]
      filter_upwards [(Lp.memLp (c • f) |>.comp_measurePreserving hmp_add).coeFn_toLp,
        Lp.coeFn_smul c (toF f),
        (Lp.memLp f |>.comp_measurePreserving hmp_add).coeFn_toLp,
        hmp_add.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with y h1 h2 h3 h4
      change (toF (c • f) : Vec3 → Vec3) y = (c • toF f : Lp Vec3 2 _) y
      rw [h1, h2, Pi.smul_apply, h3, Function.comp_apply, Function.comp_apply, h4]
      rfl
    left_inv := fun f => by
      apply Lp.ext
      filter_upwards [(Lp.memLp (toF f) |>.comp_measurePreserving hmp_sub).coeFn_toLp,
        hmp_sub.quasiMeasurePreserving.ae (Lp.memLp f |>.comp_measurePreserving hmp_add).coeFn_toLp] with x h1 h2
      rw [h1, Function.comp_apply, h2, Function.comp_apply, sub_add_cancel]
    right_inv := fun g => by
      apply Lp.ext
      filter_upwards [(Lp.memLp (invF g) |>.comp_measurePreserving hmp_add).coeFn_toLp,
        hmp_add.quasiMeasurePreserving.ae (Lp.memLp g |>.comp_measurePreserving hmp_sub).coeFn_toLp] with y h1 h2
      rw [h1, Function.comp_apply, h2, Function.comp_apply, add_sub_cancel_right]
    norm_map' := fun f => hnorm f }

/-- Common-codomain projected field map `r_k : ℝ^{3 L³} →L[ℝ] L²((0, s)³; ℝ³)` for block `k`. -/
private def blkFieldCLM {m s : ℕ} (L : ℕ) (τ₀ : Vec3) (n₀ : Fin 3 → ℤ) (τ : Vec3) (hs : 0 < (s : ℝ))
    (k : Fin 3 → Fin m) :
    EuclideanSpace ℝ (Fin (3 * L ^ 3)) →L[ℝ] Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ))) :=
  ((translateRealCubeLp (blkCorner n₀ τ s k) s).toLinearIsometry.toContinuousLinearMap).comp
    ((projFieldMapTorus L τ₀ (blkCorner n₀ τ s k) s hs).comp
      (sincVecEquiv L).symm.toLinearIsometry.toContinuousLinearMap)

private lemma norm_blkFieldCLM {m s : ℕ} (L : ℕ) (τ₀ : Vec3) (n₀ : Fin 3 → ℤ) (τ : Vec3)
    (hs : 0 < (s : ℝ)) (k : Fin 3 → Fin m) (q : EuclideanSpace ℝ (Fin (3 * L ^ 3))) :
    ‖blkFieldCLM L τ₀ n₀ τ hs k q‖ =
      ‖projFieldMapTorus L τ₀ (blkCorner n₀ τ s k) s hs ((sincVecEquiv L).symm q)‖ := by
  unfold blkFieldCLM
  exact (translateRealCubeLp (blkCorner n₀ τ s k) s).norm_map _

/-- Block subspace `S^τ_k ⊂ ℝ^{3 L³}`: image of the coordinate span of `blkSite ... k` under
the orthogonal transformation `O_τᵀ`. -/
private def blkSubspaceFin {L m : ℕ} (s : ℕ) (hLpos : 0 < L) (n₀ : Fin 3 → ℤ) (τ₀ τ : Vec3)
    (k : Fin 3 → Fin m) : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3))) :=
  Submodule.span ℝ (Set.range fun idx : Fin (3 * s ^ 3) =>
    sincVecEquiv L (WithLp.toLp 2 ((sincShiftOrth L τ₀ τ)ᵀ *ᵥ (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp)))

/-- Real orthogonal map `O_τᵀ` as a linear isometry equivalence on `EuclideanSpace ℝ (SincIdx L)`. -/
private def sincShiftOrthTransposeLIE {L : ℕ} (hL : Odd L) (τ₀ τ : Vec3) :
    EuclideanSpace ℝ (SincIdx L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (SincIdx L) :=
  let O := sincShiftOrth L τ₀ τ
  have hO1 : Oᵀ * O = 1 := sincShiftOrth_transpose_mul_self hL τ₀ τ
  have hO2 : O * Oᵀ = 1 := sincShiftOrth_mul_transpose hL τ₀ τ
  { toFun := fun v => WithLp.toLp 2 (Oᵀ *ᵥ v.ofLp)
    invFun := fun v => WithLp.toLp 2 (O *ᵥ v.ofLp)
    map_add' := fun u v => by ext p; simp [Matrix.mulVec_add]
    map_smul' := fun c u => by ext p; simp [Matrix.mulVec_smul]
    left_inv := fun v => by
      ext p; simp only [Matrix.mulVec_mulVec, hO2, Matrix.one_mulVec]
    right_inv := fun v => by
      ext p; simp only [Matrix.mulVec_mulVec, hO1, Matrix.one_mulVec]
    norm_map' := fun v => by
      change ‖(WithLp.toLp 2 (Oᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ (SincIdx L))‖ = ‖v‖
      have hsq : ‖(WithLp.toLp 2 (Oᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ (SincIdx L))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hdot : ∀ u : SincIdx L → ℝ, ∑ p : SincIdx L, ‖u p‖ ^ 2 = u ⬝ᵥ u := fun u => by
          unfold dotProduct; refine Finset.sum_congr rfl fun p _ => by simp [sq]
        rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          hO2, Matrix.one_mulVec]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Oᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ (SincIdx L)), norm_nonneg v] }

/-- Action of `subspaceProjMatrix S` on any vector equals the orthogonal projection `S.starProjection`. -/
private lemma subspaceProjMatrix_mulVec {d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    subspaceProjMatrix S *ᵥ v.ofLp = (S.starProjection v).ofLp := by
  let b := stdOrthonormalBasis ℝ S
  let pS : S := ⟨S.starProjection v, Submodule.starProjection_apply_mem S v⟩
  ext i
  have hrepr : (S.starProjection v : EuclideanSpace ℝ (Fin d)) =
      ∑ a : Fin (Module.finrank ℝ S), ⟪b a, pS⟫_ℝ • (b a : EuclideanSpace ℝ (Fin d)) := by
    have h := (b.sum_repr' pS).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h
  have hinner : ∀ a : Fin (Module.finrank ℝ S),
      ∑ j : Fin d, (b a : EuclideanSpace ℝ (Fin d)).ofLp j * v.ofLp j = ⟪b a, pS⟫_ℝ := fun a => by
    have h1 : ∑ j : Fin d, (b a : EuclideanSpace ℝ (Fin d)).ofLp j * v.ofLp j =
        ⟪(b a : EuclideanSpace ℝ (Fin d)), v⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have h2 : ⟪v - S.starProjection v, (b a : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (K := S) v (b a : EuclideanSpace ℝ (Fin d)) (b a).2
    rw [inner_sub_left, sub_eq_zero, real_inner_comm (b a : EuclideanSpace ℝ (Fin d)) v,
      real_inner_comm (b a : EuclideanSpace ℝ (Fin d)) (S.starProjection v)] at h2
    exact h1.trans h2
  simp only [Matrix.mulVec, dotProduct, subspaceProjMatrix, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial, subspaceIsometry, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hrew : ∑ a : Fin (Module.finrank ℝ S), ∑ j : Fin d,
        (b a : EuclideanSpace ℝ (Fin d)).ofLp i * ((b a : EuclideanSpace ℝ (Fin d)).ofLp j * v.ofLp j) =
      ∑ a : Fin (Module.finrank ℝ S),
        (b a : EuclideanSpace ℝ (Fin d)).ofLp i * ⟪b a, pS⟫_ℝ :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hinner a]
  rw [hrew, hrepr, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]

/-- Exact trace identity `½ Tr(P^τ_in ω P^τ_in) = torusBlockV0` (independent of `τ`). -/
private lemma blkSubspaceFin_V0_eq {L m s : ℕ} (hL : Odd L) (hLpos : 0 < L)
    (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    (1 / 2 : ℝ) *
      (subspaceProjMatrix (⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k) *
        CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) *
        subspaceProjMatrix (⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k)).trace =
      torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec := by
  let eShift : EuclideanSpace ℝ (Fin (3 * L ^ 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
    ((sincVecEquiv L).symm.trans (sincShiftOrthTransposeLIE hL halfVec τ)).trans (sincVecEquiv L)
  let v0 : (Fin 3 → Fin m) → Fin (3 * s ^ 3) → EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
    fun k idx => sincVecEquiv L (blockBasisVec L s (blkSite hLpos n₀ k) idx)
  let vτ : (Fin 3 → Fin m) → Fin (3 * s ^ 3) → EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
    fun k idx => eShift (v0 k idx)
  have hvτ_eq : ∀ k idx, vτ k idx =
      sincVecEquiv L (WithLp.toLp 2 ((sincShiftOrth L halfVec τ)ᵀ *ᵥ
        (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp)) := fun k idx => by
    simp [vτ, v0, eShift, sincShiftOrthTransposeLIE]
  have hblk_eq_span : ∀ k : Fin 3 → Fin m,
      blkSubspaceFin s hLpos n₀ halfVec τ k = Submodule.span ℝ (Set.range (vτ k)) := fun k => by
    unfold blkSubspaceFin
    congr 1; ext v; simp [hvτ_eq]
  let S_in0 : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3))) :=
    Submodule.span ℝ (Set.range fun p : {p : SincIdx L // p.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀} =>
      sincVecEquiv L (EuclideanSpace.single p.1 (1 : ℝ)))
  let S_inτ : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3))) :=
    ⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k
  have hS_map : S_inτ = Submodule.map eShift.toLinearEquiv.toLinearMap S_in0 := by
    have hS0 : S_in0 = ⨆ k : Fin 3 → Fin m, Submodule.span ℝ (Set.range (v0 k)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨⟨site, b⟩, hsite⟩, rfl⟩
        unfold blkSiteSet at hsite
        rcases Finset.mem_image.1 hsite with ⟨⟨k, j⟩, _, rfl⟩
        refine Submodule.mem_iSup_of_mem k (Submodule.subset_span ?_)
        refine ⟨(blockModeEquiv s).symm (j, b), ?_⟩
        simp [v0, blockBasisVec]
      · refine iSup_le fun k => Submodule.span_le.2 ?_
        rintro _ ⟨idx, rfl⟩
        exact Submodule.subset_span ⟨⟨(blkSite hLpos n₀ k (blockModeEquiv s idx).1, (blockModeEquiv s idx).2),
          Finset.mem_image.2 ⟨(k, (blockModeEquiv s idx).1), Finset.mem_univ _, rfl⟩⟩, rfl⟩
    rw [hS0, Submodule.map_iSup]
    refine iSup_congr fun k => ?_
    rw [hblk_eq_span k, Submodule.map_span, ← Set.range_comp]
    rfl
  let P_in : Matrix (SincIdx L) (SincIdx L) ℝ :=
    Matrix.diagonal fun p => if p.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀ then 1 else 0
  have hP0_eq : subspaceProjMatrix S_in0 = reindexSincMat L P_in := by
    have hmul : ∀ v : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
        subspaceProjMatrix S_in0 *ᵥ v.ofLp = reindexSincMat L P_in *ᵥ v.ofLp := fun v => by
      have hproj : WithLp.toLp 2 (reindexSincMat L P_in *ᵥ v.ofLp) = S_in0.starProjection v := by
        refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := S_in0) ?_ ?_).symm
        · have hsum : (WithLp.toLp 2 (reindexSincMat L P_in *ᵥ v.ofLp) :
                EuclideanSpace ℝ (Fin (3 * L ^ 3))) =
              ∑ p : {p : SincIdx L // p.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀},
                v.ofLp (sincIdxEquiv L p.1) • sincVecEquiv L (EuclideanSpace.single p.1 (1 : ℝ)) := by
            ext i
            simp only [Matrix.mulVec, dotProduct, reindexSincMat, Matrix.reindex_apply,
              Matrix.submatrix_apply, P_in, Matrix.diagonal_apply, WithLp.ofLp_sum, Finset.sum_apply,
              PiLp.smul_apply, smul_eq_mul, sincVecEquiv_apply, EuclideanSpace.single,
              PiLp.ofLp_single, Pi.single_apply]
            set q := (sincIdxEquiv L).symm i
            have hlhs : ∑ j : Fin (3 * L ^ 3),
                  (if q = (sincIdxEquiv L).symm j then if q.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀ then (1 : ℝ) else 0 else 0) *
                    v.ofLp j =
                if q.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀ then v.ofLp i else 0 := by
              rw [Finset.sum_eq_single i]
              · simp [q]
              · intro j _ hj
                have hne : q ≠ (sincIdxEquiv L).symm j := fun h => hj ((sincIdxEquiv L).symm.injective h).symm
                simp [hne]
              · intro h; exact (h (Finset.mem_univ i)).elim
            rw [hlhs]
            by_cases hmem : q.1 ∈ blkSiteSet (m := m) (s := s) hLpos n₀
            · simp only [hmem, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨q, hmem⟩]
              · simp [q]
              · intro p _ hp
                have hne : q ≠ p.1 := fun h => hp (Subtype.ext h.symm)
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · simp only [hmem, ↓reduceIte]
              refine (Finset.sum_eq_zero fun p _ => ?_).symm
              have hne : q ≠ p.1 := fun h => hmem (h ▸ p.2)
              simp [hne]
          rw [hsum]
          exact Submodule.sum_mem _ fun p _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
        · intro w hw
          induction hw using Submodule.span_induction with
          | mem u hu =>
            rcases hu with ⟨⟨p, hp⟩, rfl⟩
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp only [star_trivial, PiLp.sub_apply, sincVecEquiv_apply,
              EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
            rw [Finset.sum_eq_single (sincIdxEquiv L p)]
            · simp only [Equiv.symm_apply_apply, ↓reduceIte, Matrix.mulVec, dotProduct,
                reindexSincMat, Matrix.reindex_apply, Matrix.submatrix_apply, P_in, Matrix.diagonal_apply]
              rw [Finset.sum_eq_single (sincIdxEquiv L p)]
              · simp [hp]
              · intro j _ hj
                have hne : p ≠ (sincIdxEquiv L).symm j := fun h => hj ((sincIdxEquiv L).symm_apply_eq.1 h.symm)
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro i _ hi
              have hne : (sincIdxEquiv L).symm i ≠ p := fun h => hi ((sincIdxEquiv L).symm_apply_eq.1 h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | zero => simp
          | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
          | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
      have hproj2 : WithLp.toLp 2 (subspaceProjMatrix S_in0 *ᵥ v.ofLp) = S_in0.starProjection v := by
        rw [subspaceProjMatrix_mulVec]
      exact congrArg WithLp.ofLp (hproj2.trans hproj.symm)
    ext i j
    have h := congrFun (hmul (EuclideanSpace.single j (1 : ℝ))) i
    simpa [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single] using h
  let O_fin : Matrix (Fin (3 * L ^ 3)) (Fin (3 * L ^ 3)) ℝ :=
    reindexSincMat L (sincShiftOrth L halfVec τ)
  have hO_tr : O_finᵀ = reindexSincMat L (sincShiftOrth L halfVec τ)ᵀ := by
    ext i j; simp [O_fin, reindexSincMat]
  have hO2_fin : O_fin * O_finᵀ = 1 := by
    rw [hO_tr]; dsimp only [O_fin]
    rw [← reindexSincMat_mul, sincShiftOrth_mul_transpose hL halfVec τ]
    ext i j; simp [reindexSincMat, Matrix.one_apply]
  have hPτ_eq : subspaceProjMatrix S_inτ = O_finᵀ * reindexSincMat L P_in * O_fin := by
    have hmul : ∀ v : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
        subspaceProjMatrix S_inτ *ᵥ v.ofLp = (O_finᵀ * reindexSincMat L P_in * O_fin) *ᵥ v.ofLp := fun v => by
      have hstar : S_inτ.starProjection v = eShift (S_in0.starProjection (eShift.symm v)) := by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := S_inτ) ?_ ?_
        · rw [hS_map]; exact ⟨S_in0.starProjection (eShift.symm v), Submodule.starProjection_apply_mem _ _, rfl⟩
        · intro w hw
          rw [hS_map] at hw
          rcases hw with ⟨u, hu, rfl⟩
          change ⟪v - eShift (S_in0.starProjection (eShift.symm v)), eShift u⟫_ℝ = 0
          rw [← eShift.apply_symm_apply v, ← map_sub, eShift.inner_map_map, eShift.symm_apply_apply]
          exact Submodule.starProjection_inner_eq_zero (K := S_in0) (eShift.symm v) u hu
      have heShift_mat1 : ∀ u : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
          (eShift u).ofLp = O_finᵀ *ᵥ u.ofLp := fun u => by
        ext i
        simp only [eShift, LinearIsometryEquiv.trans_apply,
          sincShiftOrthTransposeLIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, sincVecEquiv_apply, sincVecEquiv_symm_apply,
          Matrix.mulVec, dotProduct, O_fin, reindexSincMat,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
        simpa only [Equiv.apply_symm_apply] using ((sincIdxEquiv L).symm.sum_comp (fun p =>
          sincShiftOrth L halfVec τ p ((sincIdxEquiv L).symm i) * u.ofLp (sincIdxEquiv L p))).symm
      have heShift_mat2 : ∀ u : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
          (eShift.symm u).ofLp = O_fin *ᵥ u.ofLp := fun u => by
        calc (eShift.symm u).ofLp
            = (1 : Matrix (Fin (3 * L ^ 3)) (Fin (3 * L ^ 3)) ℝ) *ᵥ (eShift.symm u).ofLp :=
              (Matrix.one_mulVec _).symm
          _ = (O_fin * O_finᵀ) *ᵥ (eShift.symm u).ofLp := by rw [hO2_fin]
          _ = O_fin *ᵥ (O_finᵀ *ᵥ (eShift.symm u).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = O_fin *ᵥ (eShift (eShift.symm u)).ofLp := by rw [← heShift_mat1]
          _ = O_fin *ᵥ u.ofLp := by rw [eShift.apply_symm_apply]
      have hS0_mat : ∀ u : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
          (S_in0.starProjection u).ofLp = reindexSincMat L P_in *ᵥ u.ofLp := fun u => by
        rw [← hP0_eq, subspaceProjMatrix_mulVec]
      rw [subspaceProjMatrix_mulVec, hstar, heShift_mat1, hS0_mat, heShift_mat2,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ext i j
    have h := congrFun (hmul (EuclideanSpace.single j (1 : ℝ))) i
    simpa [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single] using h
  change (1 / 2 : ℝ) * (subspaceProjMatrix S_inτ * CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) *
    subspaceProjMatrix S_inτ).trace = _
  rw [hPτ_eq, cfc_sqrt_reindexSincMat (freqSqSinc_posDef hL halfVec).posSemidef,
    cfc_sqrt_freqSqSinc hL halfVec, hO_tr]
  dsimp only [O_fin]
  simp only [← reindexSincMat_mul]
  rw [reindexSincMat_trace]
  unfold torusBlockV0
  congr 1
  set O := sincShiftOrth L halfVec τ
  have hcomm := (sincShiftOrth_conj_freqSinc hL halfVec τ).1
  have hOO : O * Oᵀ = 1 := sincShiftOrth_mul_transpose hL halfVec τ
  calc (Oᵀ * P_in * O * freqSinc L halfVec * (Oᵀ * P_in * O)).trace
      = (Oᵀ * (P_in * (O * freqSinc L halfVec * Oᵀ) * P_in * O)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((P_in * (O * freqSinc L halfVec * Oᵀ) * P_in * O) * Oᵀ).trace :=
        Matrix.trace_mul_comm Oᵀ _
    _ = (P_in * (O * freqSinc L halfVec * Oᵀ) * P_in * (O * Oᵀ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (P_in * freqSinc L halfVec * P_in).trace := by
        rw [hcomm, hOO, Matrix.mul_one]

/-- Exact invariance of `V_0` and `D_θ` and block Hardy constants under orthogonal lattice shift `O_τ`. -/
private lemma blkSubspaceFin_properties {L m s : ℕ} (hL : Odd L) (hLpos : 0 < L)
    (hm : 0 < m) (hs : 0 < (s : ℝ)) (hnbL : m * s ≤ L) (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    (∀ k₁ k₂ : Fin 3 → Fin m, k₁ ≠ k₂ →
      ∀ x ∈ blkSubspaceFin s hLpos n₀ halfVec τ k₁, ∀ y ∈ blkSubspaceFin s hLpos n₀ halfVec τ k₂,
        ⟪x, y⟫_ℝ = 0) ∧
    (∀ (k : Fin 3 → Fin m) (y : Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ)))),
      ∑ a : Fin (Module.finrank ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)),
        ⟪blkFieldCLM L halfVec n₀ τ hs k
          (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
            EuclideanSpace ℝ (Fin (3 * L ^ 3))), y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2) ∧
    (∀ k : Fin 3 → Fin m,
      max ((∑ a : Fin (Module.finrank ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)),
        ‖blkFieldCLM L halfVec n₀ τ hs k
          (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
            EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2) - 2) 0 =
        hardyGapTorus L (blkCorner n₀ τ s k) s hs) ∧
    ((1 / 2 : ℝ) *
        (subspaceProjMatrix (⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k) *
          CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) *
          subspaceProjMatrix (⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k)).trace =
      torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec) := by
  let eShift : EuclideanSpace ℝ (Fin (3 * L ^ 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
    ((sincVecEquiv L).symm.trans (sincShiftOrthTransposeLIE hL halfVec τ)).trans (sincVecEquiv L)
  have hsL : s ≤ L := by
    calc s = 1 * s := (one_mul s).symm
      _ ≤ m * s := Nat.mul_le_mul_right s hm
      _ ≤ L := hnbL
  -- Orthonormal basis vector for block `k` and index `idx`.
  let v0 : (Fin 3 → Fin m) → Fin (3 * s ^ 3) → EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
    fun k idx => sincVecEquiv L (blockBasisVec L s (blkSite hLpos n₀ k) idx)
  let vτ : (Fin 3 → Fin m) → Fin (3 * s ^ 3) → EuclideanSpace ℝ (Fin (3 * L ^ 3)) :=
    fun k idx => eShift (v0 k idx)
  have hvτ_eq : ∀ k idx, vτ k idx =
      sincVecEquiv L (WithLp.toLp 2 ((sincShiftOrth L halfVec τ)ᵀ *ᵥ
        (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp)) := fun k idx => by
    simp [vτ, v0, eShift, sincShiftOrthTransposeLIE]
  have hv0_orth_all : ∀ k₁ k₂ idx₁ idx₂, (k₁, idx₁) ≠ (k₂, idx₂) → ⟪v0 k₁ idx₁, v0 k₂ idx₂⟫_ℝ = 0 := by
    intro k₁ k₂ idx₁ idx₂ hne
    dsimp only [v0]
    rw [(sincVecEquiv L).inner_map_map]
    unfold blockBasisVec
    rw [EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_trivial, one_mul, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply]
    have hneq : (blkSite hLpos n₀ k₁ (blockModeEquiv s idx₁).1, (blockModeEquiv s idx₁).2) ≠
        (blkSite hLpos n₀ k₂ (blockModeEquiv s idx₂).1, (blockModeEquiv s idx₂).2) := fun heq => by
      have hp := Prod.mk.inj heq
      have hkj := blkSite_injective hLpos hnbL n₀
        (a₁ := (k₁, (blockModeEquiv s idx₁).1)) (a₂ := (k₂, (blockModeEquiv s idx₂).1)) hp.1
      have hkj' := Prod.mk.inj hkj
      have hidx := (blockModeEquiv s).injective (Prod.ext hkj'.2 hp.2)
      exact hne (Prod.ext hkj'.1 hidx)
    simp [hneq]
  have hv0_orth_k : ∀ k : Fin 3 → Fin m, Orthonormal ℝ (v0 k) := fun k => by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij
      dsimp only [v0]; rw [(sincVecEquiv L).inner_map_map]
      exact (orthonormal_iff_ite.1 (orthonormal_blockBasisVec
        (fun j₁ j₂ hj => (Prod.mk.inj (blkSite_injective hLpos hnbL n₀
          (a₁ := (k, j₁)) (a₂ := (k, j₂)) hj)).2))) i i |>.trans (by simp)
    · rw [ite_eq_right hij]
      exact hv0_orth_all k k i j (fun h => hij (Prod.mk.inj h).2)
  have hvτ_orth_k : ∀ k : Fin 3 → Fin m, Orthonormal ℝ (vτ k) := fun k => by
    rw [orthonormal_iff_ite]; intro i j
    dsimp only [vτ]; rw [eShift.inner_map_map]
    exact (orthonormal_iff_ite.1 (hv0_orth_k k)) i j
  have hblk_eq_span : ∀ k : Fin 3 → Fin m,
      blkSubspaceFin s hLpos n₀ halfVec τ k = Submodule.span ℝ (Set.range (vτ k)) := fun k => by
    unfold blkSubspaceFin
    congr 1; ext v; simp [hvτ_eq]
  -- (1) Mutual orthogonality of distinct block subspaces.
  have horth : ∀ k₁ k₂ : Fin 3 → Fin m, k₁ ≠ k₂ →
      ∀ x ∈ blkSubspaceFin s hLpos n₀ halfVec τ k₁, ∀ y ∈ blkSubspaceFin s hLpos n₀ halfVec τ k₂,
        ⟪x, y⟫_ℝ = 0 := fun k₁ k₂ hne x hx y hy => by
    rw [hblk_eq_span] at hx hy
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨idx₁, rfl⟩
      induction hy using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨idx₂, rfl⟩
        dsimp only [vτ]; rw [eShift.inner_map_map]
        exact hv0_orth_all k₁ k₂ idx₁ idx₂ (fun h => hne (Prod.mk.inj h).1)
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  -- Helper: orthonormal basis `b_k` of `blkSubspaceFin k` indexed by `Fin (3 * s ^ 3)`.
  have hbasis_k : ∀ k : Fin 3 → Fin m, ∃ bk : OrthonormalBasis (Fin (3 * s ^ 3)) ℝ
      (blkSubspaceFin s hLpos n₀ halfVec τ k),
      ∀ idx, (bk idx : EuclideanSpace ℝ (Fin (3 * L ^ 3))) = vτ k idx := fun k => by
    let bsub : Fin (3 * s ^ 3) → blkSubspaceFin s hLpos n₀ halfVec τ k :=
      fun idx => ⟨vτ k idx, by rw [hblk_eq_span]; exact Submodule.subset_span ⟨idx, rfl⟩⟩
    have hb_orth : Orthonormal ℝ bsub := by
      rw [orthonormal_iff_ite]; intro i j
      exact (orthonormal_iff_ite.1 (hvτ_orth_k k)) i j
    have hb_span : ⊤ ≤ Submodule.span ℝ (Set.range bsub) := by
      intro x _
      have hx : (x : EuclideanSpace ℝ (Fin (3 * L ^ 3))) ∈ Submodule.span ℝ (Set.range (vτ k)) := by
        rw [← hblk_eq_span]; exact x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      rcases hx with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      simpa [bsub, Submodule.coe_sum, Submodule.coe_smul] using hc
    let bk := OrthonormalBasis.mkOfOrthogonalEqBot hb_orth (by
      rw [Submodule.orthogonal_eq_bot_iff]; exact top_le_iff.1 hb_span)
    refine ⟨bk, fun idx => ?_⟩
    simp [bk, bsub]
  -- Helper: action of `blkFieldCLM` on `vτ k idx` equals `translateRealCubeLp` of `projFieldMapTorus` at `halfVec + τ`!
  have haction : ∀ (k : Fin 3 → Fin m) (idx : Fin (3 * s ^ 3)),
      blkFieldCLM L halfVec n₀ τ hs k (vτ k idx) =
        translateRealCubeLp (blkCorner n₀ τ s k) s
          (projFieldMapTorus L (halfVec + τ) (blkCorner n₀ τ s k) s hs
            (blockBasisVec L s (blkSite hLpos n₀ k) idx)) := fun k idx => by
    change translateRealCubeLp (blkCorner n₀ τ s k) s
      (projFieldMapTorus L halfVec (blkCorner n₀ τ s k) s hs ((sincVecEquiv L).symm (vτ k idx))) = _
    refine congrArg (translateRealCubeLp (blkCorner n₀ τ s k) s) ?_
    have hv_symm : (sincVecEquiv L).symm (vτ k idx) =
        WithLp.toLp 2 ((sincShiftOrth L halfVec τ)ᵀ *ᵥ (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp) := by
      rw [hvτ_eq, (sincVecEquiv L).symm_apply_apply]
    rw [hv_symm]
    -- Show `torusPhysFieldL2` is unchanged under `(O_τᵀ q, halfVec) ↔ (q, halfVec + τ)`.
    have hL2 : torusPhysFieldL2 L halfVec (blkCorner n₀ τ s k) s
          ((WithLp.toLp 2 ((sincShiftOrth L halfVec τ)ᵀ *ᵥ
            (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp) : EuclideanSpace ℝ (SincIdx L)).ofLp) =
        torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s
          (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp := by
      apply Lp.ext
      filter_upwards [torusPhysFieldL2_coeFn_ae L halfVec (blkCorner n₀ τ s k) s _,
        torusPhysFieldL2_coeFn_ae L (halfVec + τ) (blkCorner n₀ τ s k) s _] with x h1 h2
      rw [h1, h2]
      ext i
      simp only [torusPhysFieldVec, WithLp.ofLp_toLp]
      have hsh := (torusPhysField_sincShiftOrth hL halfVec τ
        ((sincShiftOrth L halfVec τ)ᵀ *ᵥ (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp) x).1 i
      have hOO : sincShiftOrth L halfVec τ *ᵥ ((sincShiftOrth L halfVec τ)ᵀ *ᵥ
          (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp) =
          (blockBasisVec L s (blkSite hLpos n₀ k) idx).ofLp := by
        rw [Matrix.mulVec_mulVec, sincShiftOrth_mul_transpose hL, Matrix.one_mulVec]
      rw [hOO] at hsh
      exact hsh.symm
    change reVecFieldL2 _ (divFreeProjCube _ hs (torusPhysFieldL2 _ _ _ _ _)) =
      reVecFieldL2 _ (divFreeProjCube _ hs (torusPhysFieldL2 _ _ _ _ _))
    rw [hL2]
  -- (2) Frame bound `‖G'_{Q+τ}‖ ≤ 1` and (3) Gram trace `h_blk = hardyGapTorus` via Parseval on `blkSubspaceFin k`.
  have hG_and_h :
      (∀ (k : Fin 3 → Fin m) (y : Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ)))),
        ∑ a : Fin (Module.finrank ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)),
          ⟪blkFieldCLM L halfVec n₀ τ hs k
            (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
              EuclideanSpace ℝ (Fin (3 * L ^ 3))), y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2) ∧
      (∀ k : Fin 3 → Fin m,
        max ((∑ a : Fin (Module.finrank ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)),
          ‖blkFieldCLM L halfVec n₀ τ hs k
            (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
              EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2) - 2) 0 =
          hardyGapTorus L (blkCorner n₀ τ s k) s hs) := by
    have hsum_inner : ∀ (k : Fin 3 → Fin m) (y : Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ)))),
        ∑ a : Fin (Module.finrank ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)),
          ⟪blkFieldCLM L halfVec n₀ τ hs k
            (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
              EuclideanSpace ℝ (Fin (3 * L ^ 3))), y⟫_ℝ ^ 2 =
        ∑ idx : Fin (3 * s ^ 3), ⟪blkFieldCLM L halfVec n₀ τ hs k (vτ k idx), y⟫_ℝ ^ 2 := fun k y => by
      rcases hbasis_k k with ⟨bk, hbk⟩
      let Lfun : blkSubspaceFin s hLpos n₀ halfVec τ k →L[ℝ] ℝ :=
        (innerSL ℝ y).comp ((blkFieldCLM L halfVec n₀ τ hs k).comp (blkSubspaceFin s hLpos n₀ halfVec τ k).subtypeL)
      have h1 : ∑ a, ⟪blkFieldCLM L halfVec n₀ τ hs k
            (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
              EuclideanSpace ℝ (Fin (3 * L ^ 3))), y⟫_ℝ ^ 2 =
          ∑ a, ‖Lfun (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => by simp [Lfun, real_inner_comm]
      have h2 : ∑ idx : Fin (3 * s ^ 3), ⟪blkFieldCLM L halfVec n₀ τ hs k (vτ k idx), y⟫_ℝ ^ 2 =
          ∑ idx : Fin (3 * s ^ 3), ‖Lfun (bk idx)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun idx _ => by simp [Lfun, hbk idx, real_inner_comm]
      rw [h1, h2]
      let hR := InnerProductSpace.toDual ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) |>.symm Lfun
      have hl1 : ∀ u, Lfun u = ⟪hR, u⟫_ℝ := fun u => by simp [hR]
      simp_rw [hl1, Real.norm_eq_abs, sq_abs]
      have hp1 := (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)).sum_sq_inner_left hR
      have hp2 := bk.sum_sq_inner_left hR
      linarith
    have hsum_norm : ∀ k : Fin 3 → Fin m,
        ∑ a : Fin (Module.finrank ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)),
          ‖blkFieldCLM L halfVec n₀ τ hs k
            (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a :
              EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 =
        ∑ idx : Fin (3 * s ^ 3), ‖blkFieldCLM L halfVec n₀ τ hs k (vτ k idx)‖ ^ 2 := fun k => by
      rcases hbasis_k k with ⟨bk, hbk⟩
      let T : blkSubspaceFin s hLpos n₀ halfVec τ k →L[ℝ] Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ))) :=
        (blkFieldCLM L halfVec n₀ τ hs k).comp (blkSubspaceFin s hLpos n₀ halfVec τ k).subtypeL
      have h1 : ∀ a, ‖T (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a)‖ ^ 2 =
          ∑ idx₁ : Fin (3 * s ^ 3), ∑ idx₂ : Fin (3 * s ^ 3),
            ⟪bk idx₁, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ *
            ⟪bk idx₂, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ *
            ⟪T (bk idx₁), T (bk idx₂)⟫_ℝ := fun a => by
        have hexp := (bk.sum_repr' (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a)).symm
        calc ‖T (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a)‖ ^ 2
            = ⟪T (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a),
                T (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a)⟫_ℝ :=
              (real_inner_self_eq_norm_sq _).symm
          _ = ⟪T (∑ idx₁, ⟪bk idx₁, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ • bk idx₁),
                T (∑ idx₂, ⟪bk idx₂, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ • bk idx₂)⟫_ℝ := by
              conv_lhs => rw [hexp]
          _ = _ := by
              simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
                conj_trivial, Finset.mul_sum, mul_assoc]
              refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by
                rw [real_inner_comm (T (bk idx₂))]
      change ∑ a, ‖T (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a)‖ ^ 2 = _
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ idx₁ : Fin (3 * s ^ 3), ∑ idx₂ : Fin (3 * s ^ 3),
          (∑ a, ⟪bk idx₁, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ *
            ⟪bk idx₂, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ) *
          ⟪T (bk idx₁), T (bk idx₂)⟫_ℝ
      · refine Finset.sum_congr rfl fun idx₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx₂ _ => (Finset.sum_mul _ _ _).symm
      · refine Finset.sum_congr rfl fun idx₁ _ => ?_
        have hpar : ∀ idx₂ : Fin (3 * s ^ 3),
            (∑ a, ⟪bk idx₁, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ *
              ⟪bk idx₂, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ) =
            if idx₁ = idx₂ then 1 else 0 := fun idx₂ => by
          have hp := (stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k)).sum_inner_mul_inner
            (bk idx₁) (bk idx₂)
          have hsw : ∑ a, ⟪bk idx₁, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ *
              ⟪bk idx₂, stdOrthonormalBasis ℝ (blkSubspaceFin s hLpos n₀ halfVec τ k) a⟫_ℝ =
              ⟪bk idx₁, bk idx₂⟫_ℝ := by
            rw [← hp]
            refine Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (bk idx₂)]
          rw [hsw, (orthonormal_iff_ite.1 bk.orthonormal) idx₁ idx₂]
        simp_rw [hpar]
        rw [Finset.sum_eq_single idx₁]
        · simp only [↓reduceIte, one_mul, real_inner_self_eq_norm_sq]
          simp [T, hbk idx₁]
        · intro idx₂ _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ idx₁)).elim
    constructor
    · intro k y
      rw [hsum_inner k y]
      simp_rw [haction k]
      let y' := (translateRealCubeLp (blkCorner n₀ τ s k) s).symm y
      have hmap : ∀ idx, ⟪translateRealCubeLp (blkCorner n₀ τ s k) s
            (projFieldMapTorus L (halfVec + τ) (blkCorner n₀ τ s k) s hs
              (blockBasisVec L s (blkSite hLpos n₀ k) idx)), y⟫_ℝ =
          ⟪projFieldMapTorus L (halfVec + τ) (blkCorner n₀ τ s k) s hs
            (blockBasisVec L s (blkSite hLpos n₀ k) idx), y'⟫_ℝ := fun idx => by
        rw [← (translateRealCubeLp (blkCorner n₀ τ s k) s).apply_symm_apply y,
          (translateRealCubeLp (blkCorner n₀ τ s k) s).inner_map_map]
      simp_rw [hmap]
      have hny : ‖y'‖ = ‖y‖ := (translateRealCubeLp (blkCorner n₀ τ s k) s).symm.norm_map y
      rw [← hny]
      simpa only [one_mul] using frame_bound_projFieldMapTorus hL hs hsL (halfVec + τ) (blkCorner n₀ τ s k)
        (orthonormal_blockBasisVec (fun j₁ j₂ hj => (Prod.mk.inj (blkSite_injective hLpos hnbL n₀
          (a₁ := (k, j₁)) (a₂ := (k, j₂)) hj)).2)) y'
    · intro k
      rw [hsum_norm k]
      simp_rw [haction k, (translateRealCubeLp (blkCorner n₀ τ s k) s).norm_map]
      have halign : ∀ j : Fin 3 → Fin s, ∃ n : Fin 3 → ℤ,
          siteVec (blkSite hLpos n₀ k j) + (halfVec + τ) =
            blockSincPt (blkCorner n₀ τ s k) j + (L : ℝ) • intVec n := fun j => by
        rw [add_comm halfVec τ]
        exact blkSite_align hLpos n₀ τ k j
      rw [sum_norm_sq_projFieldMapTorus_block_eq hL hs (halfVec + τ) (blkCorner n₀ τ s k) halign]
      unfold hardyGapTorus
      rw [max_comm]
  -- (4) Exact trace identity `½ Tr(P^τ_in ω P^τ_in) = torusBlockV0`.
  exact ⟨horth, hG_and_h.1, hG_and_h.2, blkSubspaceFin_V0_eq hL hLpos n₀ τ⟩

/-- Orthogonal conjugation commutes with `CFC.sqrt` for real positive semidefinite matrices. -/
private lemma cfc_sqrt_orth_conj {n : Type*} [Fintype n] [DecidableEq n]
    {O A B : Matrix n n ℝ} (hO1 : Oᵀ * O = 1) (hA : A.PosSemidef) (hAB : O * A * Oᵀ = B) :
    O * CFC.sqrt A * Oᵀ = CFC.sqrt B := by
  symm
  apply CFC.sqrt_unique
  · calc (O * CFC.sqrt A * Oᵀ) * (O * CFC.sqrt A * Oᵀ)
        = O * CFC.sqrt A * (Oᵀ * O) * CFC.sqrt A * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * (CFC.sqrt A * CFC.sqrt A) * Oᵀ := by rw [hO1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = O * A * Oᵀ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = B := hAB
  · have hpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
    have hconj_psd := hpsd.mul_mul_conjTranspose_same O
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hconj_psd.nonneg

/-- Bundled `paperI_prop_6_9_ii_Dtheta_bound` properties of `torusWeightMat` and `torusBlockDtheta`. -/
private lemma torusWeightMat_bounds {L m s : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (hs : 0 < s) (hm : 0 < m) (hnbL : m * s ≤ L) (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    (torusWeightMat L m s n₀ halfVec τ).PosSemidef ∧
    torusWeightMat L m s n₀ halfVec τ ≤ (1 / 2 : ℝ) • freqSqSinc L halfVec ∧
    (freqSqSinc L halfVec - torusWeightMat L m s n₀ halfVec τ).PosDef ∧
    0 ≤ torusBlockDtheta L m s n₀ halfVec τ ∧
    torusBlockDtheta L m s n₀ halfVec τ ≤ 30 * ((m * s : ℕ) : ℝ) ^ 3 := by
  have h := paperI_prop_6_9_ii_Dtheta_bound hL hL4 hs hm hnbL halfVec (fun i => (n₀ i : ℝ) + τ i)
  have hθ_eq : torusBlockWeight L m s n₀ τ = fun z =>
      (1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
        torusWeight (L : ℝ) (fun i => z i) (fun i => (n₀ i : ℝ) + τ i + (k i : ℝ) * (s : ℝ)) (s : ℝ)) / Cw := by
    funext z; unfold torusBlockWeight; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; funext i; simp [blkCorner]; ring
  exact ⟨by simpa only [torusWeightMat, hθ_eq] using h.1,
    by simpa only [torusWeightMat, hθ_eq] using h.2.1,
    by simpa only [torusWeightMat, hθ_eq] using h.2.2.1,
    by simpa only [torusBlockDtheta, torusWeightMat, hθ_eq] using h.2.2.2.1,
    by simpa only [torusBlockDtheta, torusWeightMat, hθ_eq] using h.2.2.2.2⟩

/-- Integrability of `(1 / 2) * (quadForm M q * ‖Ψ q‖²)` for compactly supported `C¹` `Ψ`. -/
private lemma integrable_quadForm_mul_norm_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    (M : Matrix (Fin d) (Fin d) ℝ)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    Integrable (fun q => (1 / 2 : ℝ) * (quadForm M q * ‖Ψ q‖ ^ 2)) μ := by
  have hM_cont : Continuous (quadForm M) := by
    unfold quadForm; simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hc2 : HasCompactSupport (fun q => ‖Ψ q‖ ^ 2) :=
    (hc.norm).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hcmul : HasCompactSupport (fun q => quadForm M q * ‖Ψ q‖ ^ 2) :=
    hc2.mul_left (f := quadForm M)
  exact ((hM_cont.mul (hΨ.continuous.norm.pow 2)).integrable_of_hasCompactSupport hcmul).const_mul (1 / 2 : ℝ)

/-- Exact `τ`-invariance of `𝒟_θ` (`torusBlockDtheta L m s n₀ halfVec τ = torusBlockDtheta L m s n₀ halfVec 0`). -/
lemma torusBlockDtheta_shift_invariant {L m s : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (hs : 0 < s) (hm : 0 < m) (hnbL : m * s ≤ L) (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    torusBlockDtheta L m s n₀ halfVec τ = torusBlockDtheta L m s n₀ halfVec 0 := by
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcont : ∀ t : Vec3, Continuous (torusBlockWeight L m s n₀ t) := fun t => by
    unfold torusBlockWeight
    exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_torusWeight hLr hsr _)).div_const Cw
  have hper : ∀ (x : Vec3) (j : Fin 3),
      torusBlockWeight L m s n₀ τ (x + (L : ℝ) • stdBasis j) = torusBlockWeight L m s n₀ τ x := fun x j => by
    unfold torusBlockWeight
    refine congrArg (fun v => (1 / 2 : ℝ) * v / Cw)
      (Finset.sum_congr rfl fun k _ => torusWeight_periodic_axis hLr _ x j)
  have hsh : ∀ x : Vec3, torusBlockWeight L m s n₀ τ (x + τ) = torusBlockWeight L m s n₀ 0 x := fun x => by
    unfold torusBlockWeight
    refine congrArg (fun v => (1 / 2 : ℝ) * v / Cw) (Finset.sum_congr rfl fun k _ => ?_)
    have hc : (fun i : Fin 3 => blkCorner n₀ τ s k i) = fun i => blkCorner n₀ 0 s k i + τ i := by
      funext i; simp [blkCorner]
    rw [hc]
    exact torusWeight_shift_invariant _ x τ
  have hconj := sincShiftOrth_conj_weightMatSinc hL halfVec τ (hcont 0) (hcont τ) hper hsh
  have hω2_conj := (sincShiftOrth_conj_freqSinc hL halfVec τ).2
  set O := sincShiftOrth L halfVec τ
  have hO1 : Oᵀ * O = 1 := sincShiftOrth_transpose_mul_self hL halfVec τ
  set Aτ := freqSqSinc L halfVec - torusWeightMat L m s n₀ halfVec τ
  set A0 := freqSqSinc L halfVec - torusWeightMat L m s n₀ halfVec 0
  have hdiff_conj : O * Aτ * Oᵀ = A0 := by
    dsimp only [Aτ, A0, torusWeightMat]
    rw [Matrix.mul_sub, Matrix.sub_mul, hω2_conj, hconj]
  have hpd_τ : Aτ.PosDef := (torusWeightMat_bounds hL hL4 hs hm hnbL n₀ τ).2.2.1
  have hsqrt_conj : O * CFC.sqrt Aτ * Oᵀ = CFC.sqrt A0 :=
    cfc_sqrt_orth_conj hO1 hpd_τ.posSemidef hdiff_conj
  unfold torusBlockDtheta
  change (1 / 2 : ℝ) * (freqSinc L halfVec - CFC.sqrt Aτ).trace =
    (1 / 2 : ℝ) * (freqSinc L halfVec - CFC.sqrt A0).trace
  rw [Matrix.trace_sub, Matrix.trace_sub, ← hsqrt_conj, Matrix.trace_mul_cycle, hO1, Matrix.one_mul]

/-- Exact quadratic-form identity `½ (q · Θ^τ q) = (1 / (4 C_w)) ∑_k ℰ_{Q_k + τ}(q)`. -/
lemma half_quadForm_torusWeightMat_eq {L m s : ℕ} (hLpos : 0 < L) (hs : 0 < s)
    (n₀ : Fin 3 → ℤ) (τ₀ τ : Vec3) (q : EuclideanSpace ℝ (Fin (3 * L ^ 3))) :
    (1 / 2 : ℝ) * quadForm (reindexSincMat L (torusWeightMat L m s n₀ τ₀ τ)) q =
      (1 / (4 * Cw)) * ∑ k : Fin 3 → Fin m,
        torusBlockGradEnergy L τ₀ (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcont_k : ∀ k : Fin 3 → Fin m, Continuous (fun x : Vec3 =>
      torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ) *
        ∑ α : Fin 3, ∑ i : Fin 3,
          ‖torusPhysFieldGrad L τ₀ ((sincVecEquiv L).symm q).ofLp x α i‖ ^ 2) := fun k => by
    refine (continuous_torusWeight hLr hsr _).mul
      (continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ => ?_)
    refine (continuous_finsetSum _ fun m' _ => ?_).norm.pow 2
    split_ifs
    · unfold torusPlaneWave; fun_prop
    · exact continuous_const
  have hint_k : ∀ k : Fin 3 → Fin m, IntegrableOn (fun x : Vec3 =>
      torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ) *
        ∑ α : Fin 3, ∑ i : Fin 3,
          ‖torusPhysFieldGrad L τ₀ ((sincVecEquiv L).symm q).ofLp x α i‖ ^ 2)
      (openOriginCube (L : ℝ)) volume := fun k =>
    ((hcont_k k).continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set
      (openBox_subset_closedBox _ _)
  have hθ_int : IntegrableOn (torusBlockWeight L m s n₀ τ) (openOriginCube (L : ℝ)) volume := by
    have hc : Continuous (torusBlockWeight L m s n₀ τ) := by
      unfold torusBlockWeight
      exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        continuous_torusWeight hLr hsr _)).div_const Cw
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set
      (openBox_subset_closedBox _ _)
  rw [quadForm_reindexSincMat, torusWeightMat, weightMatSinc_quadratic_form τ₀ hθ_int]
  have hpt : (fun x : Vec3 =>
      torusBlockWeight L m s n₀ τ x *
        ∑ α : Fin 3, ∑ i : Fin 3,
          ‖torusPhysFieldGrad L τ₀ ((sincVecEquiv L).symm q).ofLp x α i‖ ^ 2) =
      fun x => ((1 / 2 : ℝ) / Cw) * ∑ k : Fin 3 → Fin m,
        torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ) *
          ∑ α : Fin 3, ∑ i : Fin 3,
            ‖torusPhysFieldGrad L τ₀ ((sincVecEquiv L).symm q).ofLp x α i‖ ^ 2 := by
    funext x; unfold torusBlockWeight
    have h1 : ((1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
        torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ)) / Cw) *
        (∑ α : Fin 3, ∑ i : Fin 3,
          ‖torusPhysFieldGrad L τ₀ ((sincVecEquiv L).symm q).ofLp x α i‖ ^ 2) =
        ((1 / 2 : ℝ) / Cw) * ((∑ k : Fin 3 → Fin m,
          torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ)) *
          (∑ α : Fin 3, ∑ i : Fin 3,
            ‖torusPhysFieldGrad L τ₀ ((sincVecEquiv L).symm q).ofLp x α i‖ ^ 2)) := by ring
    rw [h1, Finset.sum_mul]
  rw [hpt, integral_const_mul, integral_finsetSum _ fun k _ => hint_k k]
  unfold torusBlockGradEnergy
  ring

/-- Concrete `AbstractBOHyp` instance for the finite-mode torus model at translation `τ` under `(F)`. -/
def configBOHyp {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {L m s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ) (τ : Vec3) (hU_sub : U ⊆ blockBox n₀ τ m s)
    {lam e η u_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (_hη0 : 0 < η) (hη1 : η < 1) (hub : 0 < u_b)
    (hF : NeumannLowerBoundCond L s ν η e u_b (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec) :
    AbstractBOHyp (3 * L ^ 3) (Fin 3 → Fin m)
      (Lp Vec3 2 (volume.restrict (openOriginCube (s : ℝ)))) (ElectronState U) :=
  let hLpos : 0 < L := by omega
  let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  let hprops := blkSubspaceFin_properties hL hLpos hm hs0 hnbL n₀ τ
  let hD := paperI_prop_6_9_ii_Dtheta_bound hL hL4 (by omega : 0 < s) hm hnbL halfVec
    (fun i => (n₀ i : ℝ) + τ i)
  have hθ_eq : torusBlockWeight L m s n₀ τ = fun z =>
      (1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
        torusWeight (L : ℝ) (fun i => z i) (fun i => (n₀ i : ℝ) + τ i + (k i : ℝ) * (s : ℝ)) (s : ℝ)) / Cw := by
    funext z; unfold torusBlockWeight; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; funext i; simp [blkCorner]; ring
  { P := Finset.univ
    vol := fun _ => (s : ℝ) ^ 3
    vol_pos := fun _ _ => by positivity
    ω2 := reindexSincMat L (freqSqSinc L halfVec)
    ω2_posDef := reindexSincMat_posDef (freqSqSinc_posDef hL halfVec)
    S := blkSubspaceFin s hLpos n₀ halfVec τ
    S_orth := fun k₁ _ k₂ _ hne => hprops.1 k₁ k₂ hne
    r := blkFieldCLM L halfVec n₀ τ hs0
    G_norm_le_one := fun k _ y => hprops.2.1 k y
    Θ := reindexSincMat L (torusWeightMat L m s n₀ halfVec τ)
    θ₀ := 1 / 2
    θ₀_pos := by norm_num
    θ₀_lt_one := by norm_num
    Θ_posSemidef := reindexSincMat_posSemidef (by simpa only [torusWeightMat, hθ_eq] using hD.1)
    Θ_le := by
      rw [← reindexSincMat_smul]
      exact reindexSincMat_le (by simpa only [torusWeightMat, hθ_eq] using hD.2.1)
    E_blk := fun k q => torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)
    E_blk_nonneg := fun k _ q => torusBlockGradEnergy_nonneg _ _ _ _ _
    E_blk_meas := fun k _ => by
      have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
      have hcont_E : Continuous (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
          torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)) := by
        let wk : Vec3 → ℝ := fun x =>
          torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ)
        have hwk_int : IntegrableOn wk (openOriginCube (L : ℝ)) volume :=
          ((continuous_torusWeight hLr hs0 _).continuousOn.integrableOn_compact
            (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
        have heq : (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
            torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)) =
            quadForm (reindexSincMat L (weightMatSinc L halfVec wk)) := by
          funext q
          rw [quadForm_reindexSincMat, weightMatSinc_quadratic_form halfVec hwk_int]
          rfl
        rw [heq]; unfold quadForm; simp only [dotProduct, Matrix.mulVec]; fun_prop
      exact hcont_E.measurable
    c_θ := 1 / (4 * Cw)
    c_θ_pos := by norm_num [Cw]
    weight_ge := fun q => (half_quadForm_torusWeightMat_eq hLpos (by omega : 0 < s) n₀ halfVec τ q).ge
    el_nonempty := electronState_nonempty hU_open hU_ne
    T_el := kineticAbsEnergy lam
    T_el_nonneg := kineticAbsEnergy_nonneg hlam.le
    m_el := fun k ψ => electronMass (blkCube n₀ τ s k) ψ.val
    m_el_nonneg := fun k _ ψ => setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
    m_el_sum_le_one := fun ψ => by
      have hwg1 : MemLp ψ.val 2 volume := by
        simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
      have hint_all : Integrable (fun x : Vec3 => ‖ψ.val x‖ ^ 2) volume :=
        hwg1.norm.integrable_sq
      have hsum_eq : ∑ k : Fin 3 → Fin m, electronMass (blkCube n₀ τ s k) ψ.val =
          ∫ x in ⋃ k : Fin 3 → Fin m, blkCube n₀ τ s k, ‖ψ.val x‖ ^ 2 := by
        have hbi_set : (⋃ k : Fin 3 → Fin m, blkCube n₀ τ s k) =
            ⋃ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)), blkCube n₀ τ s k := by
          ext x; simp
        rw [hbi_set]
        exact (integral_biUnion_finset Finset.univ (fun k _ => (isOpen_blkCube n₀ τ s k).measurableSet)
          (blkCube_pairwiseDisjoint n₀ τ s)
          (fun k _ => hint_all.integrableOn)).symm
      rw [hsum_eq, setIntegral_congr_set (blockBox_ae_eq_biUnion_blkCube (by omega : 0 < s) n₀ τ)]
      have hB_eq_U : ∫ x in blockBox n₀ τ m s, ‖ψ.val x‖ ^ 2 = ∫ x in U, ‖ψ.val x‖ ^ 2 := by
        rw [← integral_indicator (isOpen_blockBox n₀ τ m s).measurableSet,
          ← integral_indicator hU_open.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hxU : x ∈ U
        · simp [hxU, hU_sub hxU]
        · by_cases hxB : x ∈ blockBox n₀ τ m s <;> simp [hxU, hxB, ψ.vanish_outside x hxU]
      rw [hB_eq_U, ψ.norm_sq_eq_one]
    ν := (ν : ℝ)
    ν_ge_one := by exact_mod_cast hν
    f_blk := fun k q =>
      (lam / (2 * (ν : ℝ) ^ 2)) *
        neumannMagEnergy (blkCube n₀ τ s k)
          (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)
    f_blk_nonneg := fun k _ q => mul_nonneg (by positivity) (neumannMagEnergy_nonneg _ _)
    W := fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q)
    W_bddBelow := ⟨0, fun q => electronGroundEnergy_nonneg hlam.le e L halfVec _⟩
    W_meas := (measurable_electronGroundEnergy hU_open hU_ne hlam.le e L halfVec).comp
      (sincVecEquiv L).symm.continuous.measurable
    W_ge := fun q => by
      have : Nonempty (ElectronState U) := electronState_nonempty hU_open hU_ne
      refine le_ciInf fun ψ => ?_
      have hbdd : BddBelow (Set.range fun φ : ElectronState U =>
          (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam φ +
            ∑ k : Fin 3 → Fin m, electronMass (blkCube n₀ τ s k) φ.val *
              ((lam / (2 * (ν : ℝ) ^ 2)) *
                neumannMagEnergy (blkCube n₀ τ s k)
                  (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨φ, rfl⟩
        have h1 : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by
          have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
          rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
        exact add_nonneg (mul_nonneg h1 (kineticAbsEnergy_nonneg hlam.le φ))
          (Finset.sum_nonneg fun k _ => mul_nonneg
            (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))
            (mul_nonneg (by positivity) (neumannMagEnergy_nonneg _ _)))
      exact (ciInf_le hbdd ψ).trans (electronEnergy_ge_phase_blocks hU_open hν n₀ τ hU_sub hlam.le e L halfVec _ ψ)
    γ := (1 - η) * lam * e ^ 2 / 2
    u_b := u_b
    Υ := 2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3
    γ_pos := by
      have h1 : 0 < 1 - η := by linarith
      positivity
    u_b_pos := hub
    Υ_pos := by
      have h1 : 0 < 1 - η := by linarith
      have h2 : (0 : ℝ) < Cw := by norm_num [Cw]
      positivity
    f_blk_ge := fun k _ q hgrad => by
      have hnorm : ‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2 =
          torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q) := by
        rw [norm_blkFieldCLM]; rfl
      rw [hnorm] at hgrad ⊢
      have hFk := hF (blkCorner n₀ τ s k) hs0 ((sincVecEquiv L).symm q) hgrad
      have hν_ne : ((ν : ℝ) ^ 2) ≠ 0 := by positivity
      calc ((1 - η) * lam * e ^ 2 / 2) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b /
              (s : ℝ) ^ 3
          = (lam / (2 * (ν : ℝ) ^ 2)) *
              (((ν : ℝ) ^ 2) * (1 - η) * e ^ 2 *
                min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b /
                (s : ℝ) ^ 3) := by field_simp [hν_ne]
        _ ≤ (lam / (2 * (ν : ℝ) ^ 2)) *
              neumannMagEnergy (blkCube n₀ τ s k)
                (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y) :=
            mul_le_mul_of_nonneg_left hFk (by positivity)
    cθ_Υ_ge := fun _ _ => by
      have hCw : (Cw : ℝ) ≠ 0 := by norm_num [Cw]
      have hs3 : ((s : ℝ) ^ 3) ≠ 0 := by positivity
      have heq : 1 / (4 * Cw) * (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) =
          ((1 - η) * lam * e ^ 2 / 2) / (s : ℝ) ^ 3 := by
        field_simp [hCw, hs3]; ring
      exact heq.ge }

/-- **Proposition 6.9 (`prop:configBO`) (i)**:
Configuration-wise form lower bound `H_f + W_U ≥ 𝒥` on `C¹_c(ℝ^{3 L³}, ℂ)`, where
`𝒥_shift(q) = W_U(q) + 𝒜_τ(q)` is measurable in `[0, ∞]` and satisfies
`inf_{ψ ∈ H¹_0(U)} (J_q(ψ) + 𝒱_0 + 𝒟_θ) ≤ 𝒥_shift(q)` pointwise for every `q`, together with the
real-valued `Y_val - 𝒱_0 - 𝒟_θ` form lower bound from `Theorem 6.2(ii)`. -/
theorem paperI_proposition_6_9_i {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {L m s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ) (τ : Vec3) (hU_sub : U ⊆ blockBox n₀ τ m s)
    {lam e η u_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (hub : 0 < u_b)
    (hF : NeumannLowerBoundCond L s ν η e u_b (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec) :
    let hLpos : 0 < L := by omega
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let γ : ℝ := (1 - η) * lam * e ^ 2 / 2
    let Jshift : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q)) +
        torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q)
    let V0 := torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec
    let Dθ := torusBlockDtheta L m s n₀ halfVec τ
    Measurable Jshift ∧
    (∀ q : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
      (⨅ ψ : ElectronState U,
        torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ) ≤ Jshift q) ∧
    (∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      ∫⁻ q, Jshift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
          (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)) ∧
    (∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      ((configBOHyp hU_open hU_ne hL hL4 hm hs hnbL hν n₀ τ hU_sub hlam he hη0 hη1 hub hF).Y_val - V0 - Dθ) *
          ∫ q, ‖Ψ q‖ ^ 2 ∂μ ≤
        torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ) := by
  intro hLpos hs0 γ Jshift V0 Dθ
  let H := configBOHyp hU_open hU_ne hL hL4 hm hs hnbL hν n₀ τ hU_sub hlam he hη0 hη1 hub hF
  have hprops := blkSubspaceFin_properties hL hLpos hm hs0 hnbL n₀ τ
  have hH_h : ∀ k : Fin 3 → Fin m, H.h_blk k = hardyGapTorus L (blkCorner n₀ τ s k) s hs0 :=
    hprops.2.2.1
  have hSin : H.S_in = ⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k := by
    simp [H, AbstractBOHyp.S_in, configBOHyp]
  have hH_V0 : H.V_0 = V0 := by
    unfold AbstractBOHyp.V_0
    rw [hSin]
    exact hprops.2.2.2
  have hH_Dθ : H.D_θ = Dθ := by
    unfold AbstractBOHyp.D_θ Dθ torusBlockDtheta
    change (1 / 2 : ℝ) * (CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) -
      CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec) -
        reindexSincMat L (torusWeightMat L m s n₀ halfVec τ))).trace = _
    have hD := paperI_prop_6_9_ii_Dtheta_bound hL hL4 (by omega : 0 < s) hm hnbL halfVec
      (fun i => (n₀ i : ℝ) + τ i)
    have hθ_eq : torusBlockWeight L m s n₀ τ = fun z =>
        (1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
          torusWeight (L : ℝ) (fun i => z i) (fun i => (n₀ i : ℝ) + τ i + (k i : ℝ) * (s : ℝ)) (s : ℝ)) / Cw := by
      funext z; unfold torusBlockWeight; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; funext i; simp [blkCorner]; ring
    have hpd : (freqSqSinc L halfVec - torusWeightMat L m s n₀ halfVec τ).PosDef := by
      simpa only [torusWeightMat, hθ_eq] using hD.2.2.1
    rw [← reindexSincMat_sub, cfc_sqrt_reindexSincMat (freqSqSinc_posDef hL halfVec).posSemidef,
      cfc_sqrt_reindexSincMat hpd.posSemidef, cfc_sqrt_freqSqSinc hL halfVec, ← reindexSincMat_sub,
      reindexSincMat_trace]
  have hH_u : ∀ k q, H.u_blk k q =
      torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q) := fun k q => by
    unfold AbstractBOHyp.u_blk torusBlockFieldMass
    change ‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2 = _
    rw [norm_blkFieldCLM]
  -- (1) Measurability of `Jshift`.
  have hJ_meas : Measurable Jshift := by
    refine (ENNReal.continuous_ofReal.measurable.comp H.W_meas).add ?_
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    refine Measurable.add ?_ (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (H.E_blk_meas k (Finset.mem_univ k))))
    unfold blockHardyDensity
    simp_rw [← hH_u k]
    exact measurable_const.mul ((ENNReal.continuous_ofReal.comp ((H.r k).continuous.norm.pow 2)).measurable).inv
  -- (2) Pointwise lower bound `⨅ ψ, J_q(ψ) + V_0 + D_θ ≤ Jshift q`.
  have hJ_pt : ∀ q : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
      (⨅ ψ : ElectronState U,
        torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ) ≤ Jshift q := fun q => by
    have : Nonempty (ElectronState U) := H.el_nonempty
    -- For every `ψ`, `torusBlockJShift q ψ ≤ ofReal (T + ∑ m_k f_k) + torusBlockHardyWeight q`.
    have hψ_le : ∀ ψ : ElectronState U,
        torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ≤
          ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el ψ +
              ∑ k : Fin 3 → Fin m, H.m_el k ψ * H.f_blk k q) +
            torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) := fun ψ => by
      have h1 : 0 ≤ (1 - 1 / (ν : ℝ) ^ 2) * H.T_el ψ := by
        have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
        have hsub : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
        exact mul_nonneg hsub (H.T_el_nonneg ψ)
      have h2 : 0 ≤ ∑ k : Fin 3 → Fin m, H.m_el k ψ * H.f_blk k q :=
        Finset.sum_nonneg fun k _ => mul_nonneg (H.m_el_nonneg k (Finset.mem_univ k) ψ) (H.f_blk_nonneg k (Finset.mem_univ k) q)
      rw [ENNReal.ofReal_add h1 h2, add_assoc, ENNReal.ofReal_sum_of_nonneg
        (fun k _ => mul_nonneg (H.m_el_nonneg k (Finset.mem_univ k) ψ) (H.f_blk_nonneg k (Finset.mem_univ k) q))]
      unfold torusBlockJShift torusBlockHardyWeight
      refine add_le_add le_rfl ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hstep3 := H.step3_block_case (Finset.mem_univ k) q ψ
      rw [hH_u k q] at hstep3
      have h3enn : ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
            min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b) ≤
          ENNReal.ofReal (H.m_el k ψ * H.f_blk k q) +
            ENNReal.ofReal ((1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)) := by
        rw [← ENNReal.ofReal_add
          (mul_nonneg (H.m_el_nonneg k (Finset.mem_univ k) ψ) (H.f_blk_nonneg k (Finset.mem_univ k) q))
          (mul_nonneg (by norm_num [Cw]) (torusBlockGradEnergy_nonneg _ _ _ _ _))]
        exact ENNReal.ofReal_le_ofReal hstep3
      calc blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
              (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
            ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b)
          ≤ blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
              (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
            (ENNReal.ofReal (H.m_el k ψ * H.f_blk k q) +
              ENNReal.ofReal ((1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q))) :=
            add_le_add le_rfl h3enn
        _ = ENNReal.ofReal (H.m_el k ψ * H.f_blk k q) +
            (blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
              (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
              ENNReal.ofReal ((1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q))) := by
            abel
    -- Take infimum over `ψ` and use `H.W_ge q`.
    have hinf_le : (⨅ ψ : ElectronState U,
        torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ) ≤
        ENNReal.ofReal (⨅ ψ : ElectronState U,
          ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el ψ + ∑ k : Fin 3 → Fin m, H.m_el k ψ * H.f_blk k q)) +
          torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) := by
      have hbdd : BddBelow (Set.range fun ψ : ElectronState U =>
          (1 - 1 / (ν : ℝ) ^ 2) * H.T_el ψ + ∑ k : Fin 3 → Fin m, H.m_el k ψ * H.f_blk k q) := by
        refine ⟨0, ?_⟩; rintro _ ⟨ψ, rfl⟩
        have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
        have hsub : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
        exact add_nonneg (mul_nonneg hsub (H.T_el_nonneg ψ))
          (Finset.sum_nonneg fun k _ => mul_nonneg (H.m_el_nonneg k (Finset.mem_univ k) ψ) (H.f_blk_nonneg k (Finset.mem_univ k) q))
      -- For every `ε > 0`, pick `ψ` achieving `≤ inf + ε`.
      by_cases htop : torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) = ⊤
      · simp [htop]
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
        obtain ⟨ψ, hψ⟩ : ∃ ψ : ElectronState U,
            (1 - 1 / (ν : ℝ) ^ 2) * H.T_el ψ + ∑ k : Fin 3 → Fin m, H.m_el k ψ * H.f_blk k q <
              (⨅ φ : ElectronState U, ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el φ +
                ∑ k : Fin 3 → Fin m, H.m_el k φ * H.f_blk k q)) + (ε : ℝ) := by
          by_contra hall; push Not at hall
          have := le_ciInf hall; linarith
        have hnn_inf : 0 ≤ ⨅ φ : ElectronState U, ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el φ +
            ∑ k : Fin 3 → Fin m, H.m_el k φ * H.f_blk k q) :=
          Real.iInf_nonneg fun φ => by
            have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
            have hsub : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
            exact add_nonneg (mul_nonneg hsub (H.T_el_nonneg φ))
              (Finset.sum_nonneg fun k _ => mul_nonneg (H.m_el_nonneg k (Finset.mem_univ k) φ) (H.f_blk_nonneg k (Finset.mem_univ k) q))
        calc (⨅ φ : ElectronState U, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) φ)
            ≤ torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ := iInf_le _ ψ
          _ ≤ ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el ψ +
                ∑ k : Fin 3 → Fin m, H.m_el k ψ * H.f_blk k q) +
              torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) := hψ_le ψ
          _ ≤ ENNReal.ofReal ((⨅ φ : ElectronState U, ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el φ +
                ∑ k : Fin 3 → Fin m, H.m_el k φ * H.f_blk k q)) + (ε : ℝ)) +
              torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) :=
              add_le_add (ENNReal.ofReal_le_ofReal hψ.le) le_rfl
          _ = ENNReal.ofReal (⨅ φ : ElectronState U, ((1 - 1 / (ν : ℝ) ^ 2) * H.T_el φ +
                ∑ k : Fin 3 → Fin m, H.m_el k φ * H.f_blk k q)) +
              torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add hnn_inf hεr.le, ENNReal.ofReal_coe_nnreal]; abel
    exact hinf_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (H.W_ge q)) le_rfl)
  -- (3) Form lower bound `∫⁻ Jshift |Ψ|² ≤ ofReal(Hf Ψ + ∫ W |Ψ|² + (V0 + Dθ) ∫ |Ψ|²)`.
  have hform : ∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      ∫⁻ q, Jshift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
          (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := by
    intro μ _ Ψ hΨ hc hW_int
    have hstep1 := paperI_abstractBO_step1 (μ := μ) H.S_in H.ω2_posDef H.Θ_posSemidef H.θ₀_lt_one H.Θ_le hΨ hc
    have hstep2 := paperI_abstractBO_step2 (μ := μ) H.P H.S H.S_orth H.r H.G_norm_le_one hΨ hc
    have hW_nn : ∀ q, 0 ≤ H.W q := fun q => electronGroundEnergy_nonneg hlam.le e L halfVec _
    have hint_Θ : Integrable (fun q => (1 / 2 : ℝ) * (quadForm H.Θ q * ‖Ψ q‖ ^ 2)) μ :=
      integrable_quadForm_mul_norm_sq H.Θ hΨ hc
    have hΘ_nn : ∀ q, 0 ≤ (1 / 2 : ℝ) * quadForm H.Θ q := fun q =>
      mul_nonneg (by positivity) (by simpa [quadForm] using H.Θ_posSemidef.dotProduct_mulVec_nonneg q.ofLp)
    have hsplit_J : ∀ q, Jshift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) =
        (∑ k ∈ H.P, blockHardyDensity (H.h_blk k) (‖H.r k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) +
          ENNReal.ofReal ((H.W q + (1 / 2 : ℝ) * quadForm H.Θ q) * ‖Ψ q‖ ^ 2) := fun q => by
      have heq_w : (∑ k : Fin 3 → Fin m,
            ENNReal.ofReal ((1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q))) =
          ENNReal.ofReal ((1 / 2 : ℝ) * quadForm H.Θ q) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (by norm_num [Cw]) (torusBlockGradEnergy_nonneg _ _ _ _ _)),
          ← Finset.mul_sum, ← half_quadForm_torusWeightMat_eq hLpos (by omega : 0 < s) n₀ halfVec τ q]
        rfl
      have hsplit_A : torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) =
          (∑ k ∈ H.P, blockHardyDensity (H.h_blk k) (‖H.r k q‖ ^ 2)) +
            ENNReal.ofReal ((1 / 2 : ℝ) * quadForm H.Θ q) := by
        unfold torusBlockHardyWeight
        rw [Finset.sum_add_distrib, heq_w]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [hH_h k, ← hH_u k q]; rfl
      change (ENNReal.ofReal (H.W q) + torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q)) *
        ENNReal.ofReal (‖Ψ q‖ ^ 2) = _
      rw [hsplit_A, ← add_assoc, add_comm (ENNReal.ofReal (H.W q)), add_assoc,
        ← ENNReal.ofReal_add (hW_nn q) (hΘ_nn q), add_mul,
        ← ENNReal.ofReal_mul (add_nonneg (hW_nn q) (hΘ_nn q))]
    simp_rw [hsplit_J]
    have hmeas1 : Measurable fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
        (∑ k ∈ H.P, blockHardyDensity (H.h_blk k) (‖H.r k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) := by
      refine (Finset.measurable_sum H.P fun k _ => ?_).mul
        (ENNReal.continuous_ofReal.measurable.comp (hΨ.continuous.norm.pow 2).measurable)
      unfold blockHardyDensity
      exact measurable_const.mul ((ENNReal.continuous_ofReal.comp ((H.r k).continuous.norm.pow 2)).measurable).inv
    rw [lintegral_add_left hmeas1]
    have hW_int' : Integrable (fun q => H.W q * ‖Ψ q‖ ^ 2) μ := hW_int
    have hint_WΘ : Integrable (fun q => (H.W q + (1 / 2 : ℝ) * quadForm H.Θ q) * ‖Ψ q‖ ^ 2) μ := by
      have heq : (fun q => (H.W q + (1 / 2 : ℝ) * quadForm H.Θ q) * ‖Ψ q‖ ^ 2) =
          fun q => H.W q * ‖Ψ q‖ ^ 2 + (1 / 2 : ℝ) * (quadForm H.Θ q * ‖Ψ q‖ ^ 2) := by
        funext q; ring
      rw [heq]; exact hW_int'.add hint_Θ
    have h2_eq : ∫⁻ q, ENNReal.ofReal ((H.W q + (1 / 2 : ℝ) * quadForm H.Θ q) * ‖Ψ q‖ ^ 2) ∂μ =
        ENNReal.ofReal ((∫ q, H.W q * ‖Ψ q‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖Ψ q‖ ^ 2 ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_WΘ
        (Eventually.of_forall fun q => mul_nonneg (add_nonneg (hW_nn q) (hΘ_nn q)) (sq_nonneg _))]
      congr 1
      have heq : (fun q => (H.W q + (1 / 2 : ℝ) * quadForm H.Θ q) * ‖Ψ q‖ ^ 2) =
          fun q => H.W q * ‖Ψ q‖ ^ 2 + (1 / 2 : ℝ) * (quadForm H.Θ q * ‖Ψ q‖ ^ 2) := by
        funext q; ring
      rw [heq, integral_add hW_int' hint_Θ, integral_const_mul]
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ H.S_in),
        ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ H.S_in a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    have hWΘ_nn : 0 ≤ (∫ q, H.W q * ‖Ψ q‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖Ψ q‖ ^ 2 ∂μ :=
      add_nonneg (integral_nonneg fun q => mul_nonneg (hW_nn q) (sq_nonneg _))
        (mul_nonneg (by positivity) (integral_nonneg fun q =>
          mul_nonneg (by simpa [quadForm] using H.Θ_posSemidef.dotProduct_mulVec_nonneg q.ofLp) (sq_nonneg _)))
    calc (∫⁻ q, (∑ k ∈ H.P, blockHardyDensity (H.h_blk k) (‖H.r k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ) +
          ∫⁻ q, ENNReal.ofReal ((H.W q + (1 / 2 : ℝ) * quadForm H.Θ q) * ‖Ψ q‖ ^ 2) ∂μ
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ H.S_in),
            ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ H.S_in a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ) +
          ENNReal.ofReal ((∫ q, H.W q * ‖Ψ q‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖Ψ q‖ ^ 2 ∂μ) := by
          rw [h2_eq]; exact add_le_add hstep2 le_rfl
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ H.S_in),
            ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ H.S_in a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ +
            ((∫ q, H.W q * ‖Ψ q‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * ∫ q, quadForm H.Θ q * ‖Ψ q‖ ^ 2 ∂μ)) :=
          (ENNReal.ofReal_add hkin_nn hWΘ_nn).symm
      _ ≤ ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
            ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
            (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := by
          apply ENNReal.ofReal_le_ofReal
          have hV0_r : (1 / 2 : ℝ) * (subspaceProjMatrix H.S_in * CFC.sqrt H.ω2 * subspaceProjMatrix H.S_in).trace = V0 := hH_V0
          have hDθ_r : (1 / 2 : ℝ) * (CFC.sqrt H.ω2 - CFC.sqrt (H.ω2 - H.Θ)).trace = Dθ := hH_Dθ
          have hW_int_eq : (∫ q, H.W q * ‖Ψ q‖ ^ 2 ∂μ) =
              ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ := rfl
          have hω2_eq : H.ω2 = reindexSincMat L (freqSqSinc L halfVec) := rfl
          rw [hV0_r, hDθ_r, hω2_eq] at hstep1
          rw [hW_int_eq]
          unfold torusHfForm
          linarith
  -- (4) Direct `Y_val - V_0 - D_θ` lower bound via `paperI_theorem_6_2_abstractBO_ii`.
  have hY : ∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      (H.Y_val - V0 - Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ ≤
        torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ := by
    intro μ _ Ψ hΨ hc hW_int
    have h2 := paperI_theorem_6_2_abstractBO_ii (μ := μ) H hΨ hc hW_int
    rw [hH_V0, hH_Dθ] at h2
    exact h2
  exact ⟨hJ_meas, hJ_pt, hform, hY⟩

/-- **Proposition 6.9 (`prop:configBO`) (ii)**:
Explicit $L$-independent bounds on `𝒱_0`, `𝒟_θ`, and `h_Q`:
- `0 ≤ 𝒱_0 ≤ (3 π / 2) n_b³ ≤ (3 √3 π / 2) n_b³`,
- `0 ≤ 𝒟_θ ≤ 30 n_b³`,
- `max 0 (1 - 801 log(2 + s) / s) * ((π / 3) * s³) ≤ h_Q ≤ π * s³` for every `L ≥ max (gramThresholdL s) (m * s)`. -/
theorem paperI_proposition_6_9_ii {L m s : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L) (hLG : gramThresholdL s ≤ L)
    (n₀ : Fin 3 → ℤ) (τ : Vec3) :
    let hLpos : 0 < L := by omega
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    (0 ≤ torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec ∧
      torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec ≤ 3 * π / 2 * ((m * s : ℕ) : ℝ) ^ 3 ∧
      3 * π / 2 * ((m * s : ℕ) : ℝ) ^ 3 ≤ 3 * √3 * π / 2 * ((m * s : ℕ) : ℝ) ^ 3) ∧
    (0 ≤ torusBlockDtheta L m s n₀ halfVec τ ∧
      torusBlockDtheta L m s n₀ halfVec τ ≤ 30 * ((m * s : ℕ) : ℝ) ^ 3) ∧
    (∀ k : Fin 3 → Fin m,
      max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) ≤
        hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ∧
      hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ≤ π * (s : ℝ) ^ 3) := by
  intro hLpos hs0
  have hsL : s ≤ L := by
    calc s = 1 * s := (one_mul s).symm
      _ ≤ m * s := Nat.mul_le_mul_right s hm
      _ ≤ L := hnbL
  refine ⟨?_, ?_, ?_⟩
  · exact finiteMode_zero_point_bound hL halfVec (blkSiteSet (m := m) (s := s) hLpos n₀)
      (card_blkSiteSet hLpos hnbL n₀)
  · have hD := paperI_prop_6_9_ii_Dtheta_bound hL hL4 (by omega : 0 < s) hm hnbL halfVec
      (fun i => (n₀ i : ℝ) + τ i)
    have hθ_eq : torusBlockWeight L m s n₀ τ = fun z =>
        (1 / 2 : ℝ) * (∑ k : Fin 3 → Fin m,
          torusWeight (L : ℝ) (fun i => z i) (fun i => (n₀ i : ℝ) + τ i + (k i : ℝ) * (s : ℝ)) (s : ℝ)) / Cw := by
      funext z; unfold torusBlockWeight; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; funext i; simp [blkCorner]; ring
    exact ⟨by simpa only [torusBlockDtheta, torusWeightMat, hθ_eq] using hD.2.2.2.1,
      by simpa only [torusBlockDtheta, torusWeightMat, hθ_eq] using hD.2.2.2.2⟩
  · intro k
    have hc := paperI_corollary_6_7_c_torus (blkCorner n₀ τ s k) hs hLG
    exact ⟨hc.1, hc.2 hsL⟩

open Classical in
/-- **Proposition 6.9 (`prop:configBO`) (iii)**:
1. Pointwise completion-of-square inequality (extended-real form covering `u'_Q = 0`);
2. Block sum lower bound `∑_k h_k √(γ ρ̄_k(ψ) / 2) ≥ √(1 - η) max 0 (1 - 801 log(2 + s) / s) β ‖ψ‖₁`;
3. Full lower bound on `torusBlockJShift q ψ` with penalty restricted to blocks meeting `U`. -/
theorem paperI_proposition_6_9_iii {U : Set Vec3} {L m s ν : ℕ}
    (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hLG : gramThresholdL s ≤ L) (hν : 1 ≤ ν)
    (n₀ : Fin 3 → ℤ) (τ : Vec3) (hU_sub : U ⊆ blockBox n₀ τ m s)
    {lam e η u_b : ℝ} (hlam : 0 ≤ lam) (he : 0 ≤ e) (hη1 : η ≤ 1) (hub : 0 < u_b)
    (q : EuclideanSpace ℝ (SincIdx L)) (ψ : ElectronState U) :
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let γ : ℝ := (1 - η) * lam * e ^ 2 / 2
    let β : ℝ := π / 6 * e * √lam
    let κ₀ : ℝ := max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ))
    (∀ (k : Fin 3 → Fin m) {x : ℝ}, 0 ≤ x →
      ENNReal.ofReal (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 * √(x / 2) -
          (if 0 < x then hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) ≤
        blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
            (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 q) +
          ENNReal.ofReal (x * min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 q) u_b)) ∧
    (√(1 - η) * κ₀ * β * (∫ x : Vec3, ‖ψ.val x‖) ≤
      ∑ k : Fin 3 → Fin m,
        hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
          √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2)) ∧
    (ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
        √(1 - η) * κ₀ * β * (∫ x : Vec3, ‖ψ.val x‖) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 → Fin m => (blkCube n₀ τ s k ∩ U).Nonempty),
          hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b)) ≤
      torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ q ψ) := by
  intro hs0 γ β κ₀
  have h1 : ∀ (k : Fin 3 → Fin m) {x : ℝ}, 0 ≤ x →
      ENNReal.ofReal (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 * √(x / 2) -
          (if 0 < x then hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) ≤
        blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
            (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 q) +
          ENNReal.ofReal (x * min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 q) u_b) := by
    intro k x hx
    set h := hardyGapTorus L (blkCorner n₀ τ s k) s hs0
    set u := torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 q
    have hh : 0 ≤ h := hardyGapTorus_nonneg _ _ _ _
    have hu : 0 ≤ u := sq_nonneg _
    have her := prop_configBO_iii_pointwise_ereal hh hx hu hub
    rw [← coe_blockHardyDensity_eq_ereal hh hu] at her
    have hrhs_eq : (blockHardyDensity h u : EReal) + ((x * min u u_b : ℝ) : EReal) =
        ((blockHardyDensity h u + ENNReal.ofReal (x * min u u_b) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hx (le_min hu hub.le))]
    rw [hrhs_eq] at her
    rcases le_total (h * √(x / 2) - if 0 < x then h ^ 2 / (2 * u_b) else 0) 0 with hle | hge
    · rw [ENNReal.ofReal_of_nonpos hle]; exact zero_le
    · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hge]
      exact her
  have hL_ii := (paperI_proposition_6_9_ii hL hL4 hm hs hnbL hLG n₀ τ).2.2
  have hL1_eq : ∫ x : Vec3, ‖ψ.val x‖ = ∫ x in blockBox n₀ τ m s, ‖ψ.val x‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hxU : x ∉ U := fun hm => hx (hU_sub hm)
    simp [ψ.vanish_outside x hxU]
  have hwg1 : MemLp ψ.val 2 volume := by
    simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
  have hcs := integral_norm_blockBox_le_sum_sqrt_electronMass (m := m) (by omega : 0 < s) n₀ τ
    (hwg1.mono_measure Measure.restrict_le_self)
  have h2 : √(1 - η) * κ₀ * β * (∫ x : Vec3, ‖ψ.val x‖) ≤
      ∑ k : Fin 3 → Fin m,
        hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
          √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) := by
    have hsum := prop_configBO_iii_sum (Finset.univ : Finset (Fin 3 → Fin m))
      (fun k => hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
      (fun _ => (s : ℝ) ^ 3)
      (fun k => electronMass (blkCube n₀ τ s k) ψ.val)
      (le_max_left 0 _) hη1 hlam he
      (fun _ _ => by positivity)
      (fun _ _ => setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))
      (fun k _ => by
        have hk := (hL_ii k).1
        simpa only [mul_assoc] using hk)
    rw [hL1_eq]
    have hcoeff_nn : 0 ≤ √(1 - η) * κ₀ * β := by
      have hpi := pi_pos
      have hκ : 0 ≤ κ₀ := le_max_left 0 _
      have hβ : 0 ≤ β := by positivity
      positivity
    exact (mul_le_mul_of_nonneg_left hcs hcoeff_nn).trans hsum
  have h3 : ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
        √(1 - η) * κ₀ * β * (∫ x : Vec3, ‖ψ.val x‖) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 → Fin m => (blkCube n₀ τ s k ∩ U).Nonempty),
          hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b)) ≤
      torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ q ψ := by
    classical
    have hpen_le : ∀ k : Fin 3 → Fin m,
        (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
          hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0) ≤
        (if (blkCube n₀ τ s k ∩ U).Nonempty then
          hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0) := fun k => by
      split_ifs with hpos hne
      · exact le_rfl
      · exfalso
        have hdisj : Disjoint (blkCube n₀ τ s k) U := Set.not_nonempty_iff_eq_empty.1 hne |> Set.disjoint_iff_inter_eq_empty.2
        have hm0 : electronMass (blkCube n₀ τ s k) ψ.val = 0 :=
          electronMass_eq_zero_of_disjoint ψ.vanish_outside hdisj
        rw [hm0] at hpos; simp at hpos
      · exact div_nonneg (sq_nonneg _) (by positivity)
      · exact le_rfl
    have hsum_pen : ∑ k : Fin 3 → Fin m,
          (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
            hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 → Fin m => (blkCube n₀ τ s k ∩ U).Nonempty),
          hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) := by
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun k _ => hpen_le k
    have hreal_le : (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
          √(1 - η) * κ₀ * β * (∫ x : Vec3, ‖ψ.val x‖) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 → Fin m => (blkCube n₀ τ s k ∩ U).Nonempty),
            hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) ≤
        (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
          ∑ k : Fin 3 → Fin m,
            (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
              √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
              (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) := by
      rw [Finset.sum_sub_distrib]; linarith
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
    have hT_nn : 0 ≤ (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ := by
      have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      have hsub : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      exact mul_nonneg hsub (kineticAbsEnergy_nonneg hlam ψ)
    calc ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
            ∑ k : Fin 3 → Fin m,
              (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                  hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)))
        ≤ ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ) +
            ENNReal.ofReal (∑ k : Fin 3 → Fin m,
              (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                  hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0))) :=
          ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ) +
            ∑ k : Fin 3 → Fin m, ENNReal.ofReal
              (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                  hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) := by
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal (∑ k : Fin 3 → Fin m,
                  (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                    √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                    (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                      hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)))
              ≤ ENNReal.ofReal (∑ k : Fin 3 → Fin m,
                  max (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                    √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                    (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                      hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) 0) :=
                ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => le_max_left _ 0)
            _ = ∑ k : Fin 3 → Fin m, ENNReal.ofReal
                  (max (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                    √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                    (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                      hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) 0) :=
                ENNReal.ofReal_sum_of_nonneg fun k _ => le_max_right _ 0
            _ = _ := Finset.sum_congr rfl fun k _ => by
                rcases le_total (hardyGapTorus L (blkCorner n₀ τ s k) s hs0 *
                    √(γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) / 2) -
                    (if 0 < γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) then
                      hardyGapTorus L (blkCorner n₀ τ s k) s hs0 ^ 2 / (2 * u_b) else 0)) 0 with hle | hge
                · rw [max_eq_right hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]
                · rw [max_eq_left hge]
      _ ≤ torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ q ψ := by
          unfold torusBlockJShift
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
          have hγ_nn : 0 ≤ γ := by
            dsimp only [γ]
            have h1η : 0 ≤ 1 - η := by linarith
            positivity
          have hx_nn : 0 ≤ γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) :=
            mul_nonneg hγ_nn (div_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity))
          exact h1 k hx_nn
  exact ⟨h1, h2, h3⟩

/-- **Proposition 6.9 (`prop:configBO`) (iv)**:
Joint translation invariance of `u'_Q`, `ℰ_Q`, `h_Q`, `𝒱_0`, and `𝒟_θ` when the block box, blocks,
sinc lattice, and field are translated jointly by any `τ ∈ ℝ³`. -/
theorem paperI_proposition_6_9_iv {L m s : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (_hm : 0 < m) (hs : 1 ≤ s) (_hnbL : m * s ≤ L)
    (n₀ : Fin 3 → ℤ) (τ : Vec3) (q : EuclideanSpace ℝ (SincIdx L)) :
    let hLpos : 0 < L := by omega
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    (∀ k : Fin 3 → Fin m,
      torusBlockFieldMass L (halfVec + τ) (blkCorner n₀ τ s k) s hs0 q =
        torusBlockFieldMass L halfVec (blkCorner n₀ 0 s k) s hs0 q) ∧
    (∀ k : Fin 3 → Fin m,
      torusBlockGradEnergy L (halfVec + τ) (blkCorner n₀ τ s k) s q =
        torusBlockGradEnergy L halfVec (blkCorner n₀ 0 s k) s q) ∧
    (∀ k : Fin 3 → Fin m,
      hardyGapTorus L (blkCorner n₀ τ s k) s hs0 = hardyGapTorus L (blkCorner n₀ 0 s k) s hs0) ∧
    (torusBlockV0 (m := m) (s := s) hLpos n₀ (halfVec + τ) =
      torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec) ∧
    (torusBlockDtheta L m s n₀ (halfVec + τ) τ = torusBlockDtheta L m s n₀ halfVec 0) := by
  intro hLpos hs0
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Joint translation invariance of `u'_Q`.
    intro k
    unfold torusBlockFieldMass
    rw [norm_sq_projFieldMapTorus_eq, norm_sq_projFieldMapTorus_eq]
    have htr_eq : translateCubeLp (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ)
        ((translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)).symm
          (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp)) =
        torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp := by
      apply Lp.ext
      set f0 := (translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)).symm
        (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp)
      have ha1 : blockCenter (blkCorner n₀ τ s k) s - originCubeCenter (s : ℝ) = blkCorner n₀ τ s k := by
        ext i; simp [blockCenter, originCubeCenter]
      have ha0 : blockCenter (blkCorner n₀ 0 s k) s - originCubeCenter (s : ℝ) = blkCorner n₀ 0 s k := by
        ext i; simp [blockCenter, originCubeCenter]
      have hmp1 : MeasurePreserving (fun x : Vec3 => x - (blockCenter (blkCorner n₀ τ s k) s - originCubeCenter (s : ℝ)))
          (volume.restrict (blockCube (blkCorner n₀ τ s k) s)) (volume.restrict (openOriginCube (s : ℝ))) := by
        rw [blockCube, ← preimage_sub_openOriginCube _ _]
        exact (measurePreserving_sub_right (volume : Measure Vec3) _).restrict_preimage (measurableSet_openBox _ _)
      have hmp0 : MeasurePreserving (fun y : Vec3 => y + (blockCenter (blkCorner n₀ 0 s k) s - originCubeCenter (s : ℝ)))
          (volume.restrict (openOriginCube (s : ℝ))) (volume.restrict (blockCube (blkCorner n₀ 0 s k) s)) := by
        rw [blockCube, ← preimage_add_openCube _ _]
        exact (measurePreserving_add_right (volume : Measure Vec3) _).restrict_preimage (measurableSet_openCube _ _)
      have hf0_ae : (f0 : Vec3 → Vec3C) =ᵐ[volume.restrict (openOriginCube (s : ℝ))] fun y =>
          torusPhysFieldVec L halfVec q.ofLp (y + blkCorner n₀ 0 s k) := by
        let g0 : VecFieldL2 (openCube (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)) :=
          torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp
        have hg0_ae : (g0 : Vec3 → Vec3C) =ᵐ[volume.restrict (blockCube (blkCorner n₀ 0 s k) s)]
            fun x => torusPhysFieldVec L halfVec q.ofLp x :=
          torusPhysFieldL2_coeFn_ae L halfVec (blkCorner n₀ 0 s k) s q.ofLp
        filter_upwards [translateCubeLp_symm_coeFn_ae (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ) g0,
          hmp0.quasiMeasurePreserving.ae hg0_ae] with y h1 h2
        exact h1.trans (h2.trans (by rw [ha0]))
      let gτ : VecFieldL2 (openCube (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ)) :=
        torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp
      have hmode_ae : (gτ : Vec3 → Vec3C) =ᵐ[volume.restrict (openCube (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ))]
          fun x => torusPhysFieldVec L (halfVec + τ) q.ofLp x :=
        torusPhysFieldL2_coeFn_ae L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp
      filter_upwards [translateCubeLp_coeFn_ae (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ) f0,
        hmp1.quasiMeasurePreserving.ae hf0_ae, hmode_ae] with x h1 h2 h3
      have hLHS : ((translateCubeLp (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ) f0 :
            VecFieldL2 (openCube (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ))) : Vec3 → Vec3C) x =
          torusPhysFieldVec L halfVec q.ofLp (x - blkCorner n₀ τ s k + blkCorner n₀ 0 s k) := by
        exact h1.trans (h2.trans (by rw [ha1]))
      refine hLHS.trans (Eq.trans ?_ h3.symm)
      ext i
      simp only [torusPhysFieldVec, WithLp.ofLp_toLp]
      have hsh := (torusPhysField_shift_invariant L (halfVec + τ) q.ofLp (x - halfVec - τ)).1 i
      have hsh0 := (torusPhysField_shift_invariant L halfVec q.ofLp (x - halfVec - τ)).1 i
      have heq1 : x - halfVec - τ + (halfVec + τ) = x := by abel
      have heq2 : x - halfVec - τ + halfVec = x - blkCorner n₀ τ s k + blkCorner n₀ 0 s k := by
        rw [blkCorner_add_shift]; abel
      rw [heq1] at hsh; rw [heq2] at hsh0
      rw [hsh, ← hsh0]
    set f0 := (translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)).symm
      (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp)
    have hL1 : divFreeProjCube (blockCenter (blkCorner n₀ τ s k) s) hs0
          (torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp) =
        translateCubeLp (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ)
          (((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs0) f0) := by
      have hg : (torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp :
          VecFieldL2 (openCube (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ))) =
          translateCubeLp (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ) f0 := htr_eq.symm
      change divFreeProjCube (blockCenter (blkCorner n₀ τ s k) s) hs0
        (torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp :
          VecFieldL2 (openCube (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ))) = _
      rw [hg]
      exact translateCubeLp_divFreeProjCube (blockCenter (blkCorner n₀ τ s k) s) hs0 f0
    have hL0 : divFreeProjCube (blockCenter (blkCorner n₀ 0 s k) s) hs0
          (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp) =
        translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)
          (((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs0) f0) := by
      have hg : (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp :
          VecFieldL2 (openCube (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ))) =
          translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ) f0 := by
        exact ((translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)).apply_symm_apply _).symm
      change divFreeProjCube (blockCenter (blkCorner n₀ 0 s k) s) hs0
        (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp :
          VecFieldL2 (openCube (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ))) = _
      rw [hg]
      exact translateCubeLp_divFreeProjCube (blockCenter (blkCorner n₀ 0 s k) s) hs0 f0
    have hn1 : ‖divFreeProjCube (blockCenter (blkCorner n₀ τ s k) s) hs0
        (torusPhysFieldL2 L (halfVec + τ) (blkCorner n₀ τ s k) s q.ofLp)‖ =
        ‖((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs0) f0‖ := by
      rw [hL1]; exact (translateCubeLp (blockCenter (blkCorner n₀ τ s k) s) (s : ℝ)).norm_map _
    have hn0 : ‖divFreeProjCube (blockCenter (blkCorner n₀ 0 s k) s) hs0
        (torusPhysFieldL2 L halfVec (blkCorner n₀ 0 s k) s q.ofLp)‖ =
        ‖((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs0) f0‖ := by
      rw [hL0]; exact (translateCubeLp (blockCenter (blkCorner n₀ 0 s k) s) (s : ℝ)).norm_map _
    rw [hn1, hn0]
  · -- (2) Joint translation invariance of `ℰ_Q`.
    intro k
    unfold torusBlockGradEnergy
    let F_g : Vec3 → ℝ := fun x =>
      torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ) *
        ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L (halfVec + τ) q.ofLp x α i‖ ^ 2
    have hcont : Continuous F_g := by
      refine (continuous_torusWeight hLr hs0 _).mul
        (continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ => ?_)
      refine (continuous_finsetSum _ fun m' _ => ?_).norm.pow 2
      split_ifs
      · unfold torusPlaneWave; fun_prop
      · exact continuous_const
    have hper : ∀ (x : Vec3) (j : Fin 3), F_g (x + (L : ℝ) • stdBasis j) = F_g x := fun x j => by
      dsimp only [F_g]
      rw [torusWeight_periodic_axis hLr _ x j]
      refine congrArg (torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ τ s k i) (s : ℝ) * ·)
        (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_)
      rw [(torusPhysField_periodic_axis hLpos (halfVec + τ) q.ofLp x j).2 α i]
    change ∫ x in openOriginCube (L : ℝ), F_g x = _
    rw [← setIntegral_openOriginCube_periodic_add hLr F_g hcont hper τ]
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
    dsimp only [F_g]
    have hc : (fun i : Fin 3 => blkCorner n₀ τ s k i) = fun i => blkCorner n₀ 0 s k i + τ i := by
      funext i; simp [blkCorner]
    rw [hc, torusWeight_shift_invariant]
    refine congrArg (torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ 0 s k i) (s : ℝ) * ·)
      (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_)
    have hsh := (torusPhysField_shift_invariant L (halfVec + τ) q.ofLp (x - halfVec)).2 α i
    have hsh0 := (torusPhysField_shift_invariant L halfVec q.ofLp (x - halfVec)).2 α i
    have ha1 : x - halfVec + (halfVec + τ) = x + τ := by abel
    have ha2 : x - halfVec + halfVec = x := by abel
    rw [ha1] at hsh; rw [ha2] at hsh0
    rw [hsh, ← hsh0]
  · -- (3) Translation invariance of `h_Q`.
    intro k
    exact (hardyGapTorus_eq_zero_corner _ _ _ _).trans (hardyGapTorus_eq_zero_corner _ _ _ _).symm
  · -- (4) Translation invariance of `𝒱_0`.
    unfold torusBlockV0
    rw [(freqSinc_shift_invariant L (halfVec + τ)).1, (freqSinc_shift_invariant L halfVec).1]
  · -- (5) Joint translation invariance of `𝒟_θ`.
    have hwt : torusWeightMat L m s n₀ (halfVec + τ) τ = torusWeightMat L m s n₀ halfVec 0 := by
      have hcont : ∀ t : Vec3, Continuous (torusBlockWeight L m s n₀ t) := fun t => by
        unfold torusBlockWeight
        exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
          continuous_torusWeight hLr hs0 _)).div_const Cw
      have hper : ∀ (x : Vec3) (j : Fin 3),
          torusBlockWeight L m s n₀ τ (x + (L : ℝ) • stdBasis j) = torusBlockWeight L m s n₀ τ x := fun x j => by
        unfold torusBlockWeight; congr 2
        refine Finset.sum_congr rfl fun k _ => torusWeight_periodic_axis hLr _ x j
      have hsh : ∀ x : Vec3, torusBlockWeight L m s n₀ τ (x + τ) = torusBlockWeight L m s n₀ 0 x := fun x => by
        unfold torusBlockWeight; congr 2
        refine Finset.sum_congr rfl fun k _ => by
          have hc : (fun i : Fin 3 => blkCorner n₀ τ s k i) = fun i => blkCorner n₀ 0 s k i + τ i := by
            funext i; simp [blkCorner]
          rw [hc]; exact torusWeight_shift_invariant _ x τ
      have hconj := sincShiftOrth_conj_weightMatSinc hL halfVec τ (hcont 0) (hcont τ) hper hsh
      -- Also `ofRealMatrix (weightMatSinc L (halfVec + τ) θ_τ) = O * ofRealMatrix (weightMatSinc L halfVec θ_τ) * Oᵀ`!
      have hC : ofRealMatrix (torusWeightMat L m s n₀ (halfVec + τ) τ) =
          ofRealMatrix (sincShiftOrth L halfVec τ * torusWeightMat L m s n₀ halfVec τ *
            (sincShiftOrth L halfVec τ)ᵀ) := by
        have hT : ofRealMatrix (sincShiftOrth L halfVec τ)ᵀ = (ofRealMatrix (sincShiftOrth L halfVec τ))ᴴ := by
          ext i j; simp [ofRealMatrix]
        rw [ofRealMatrix_mul, ofRealMatrix_mul, hT, ofRealMatrix_sincShiftOrth,
          torusWeightMat, torusWeightMat, ofRealMatrix_weightMatSinc, ofRealMatrix_weightMatSinc,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (torusFieldDFT L (halfVec + τ))ᴴ * weightMatMode L (torusBlockWeight L m s n₀ τ) *
                torusFieldDFT L (halfVec + τ)
            = (torusFieldDFT L (halfVec + τ))ᴴ * (torusFieldDFT L halfVec * (torusFieldDFT L halfVec)ᴴ) *
                weightMatMode L (torusBlockWeight L m s n₀ τ) *
                (torusFieldDFT L halfVec * (torusFieldDFT L halfVec)ᴴ) *
                torusFieldDFT L (halfVec + τ) := by
              rw [torusFieldDFT_mul_conjTranspose hL halfVec, Matrix.mul_one, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      have h1 : torusWeightMat L m s n₀ (halfVec + τ) τ =
          sincShiftOrth L halfVec τ * torusWeightMat L m s n₀ halfVec τ * (sincShiftOrth L halfVec τ)ᵀ := by
        ext i j; exact Complex.ofReal_injective (congrFun (congrFun hC i) j)
      rw [h1]
      exact hconj
    unfold torusBlockDtheta
    rw [hwt, (freqSinc_shift_invariant L (halfVec + τ)).1, (freqSinc_shift_invariant L halfVec).1,
      (freqSinc_shift_invariant L (halfVec + τ)).2, (freqSinc_shift_invariant L halfVec).2]

end ConfigBOConcrete

/-! ### Section 4: Proposition 6.9(v) (Translation Averaging over a Borel Probability Measure `μ`) -/

section ConfigBOAveraging

/-- Joint continuity of `(τ, q) ↦ torusBlockFieldMass L τ₀ (blkCorner n₀ τ s k) s hs q`. -/
private lemma continuous_torusBlockFieldMass_uncurry {L m s : ℕ} (hs : 0 < (s : ℝ))
    (n₀ : Fin 3 → ℤ) (τ₀ : Vec3) (k : Fin 3 → Fin m) :
    Continuous (fun p : Vec3 × EuclideanSpace ℝ (SincIdx L) =>
      torusBlockFieldMass L τ₀ (blkCorner n₀ p.1 s k) s hs p.2) := by
  -- Translate to the fixed cube `(0, s)³`: `‖P'_{Q_0}(B_q(· + a_k + τ))‖²` is jointly continuous in `(τ, q)`!
  have hrew : ∀ p : Vec3 × EuclideanSpace ℝ (SincIdx L),
      torusBlockFieldMass L τ₀ (blkCorner n₀ p.1 s k) s hs p.2 =
        ‖((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs)
          ((translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)).symm
            (torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp))‖ ^ 2 := fun p => by
    unfold torusBlockFieldMass
    rw [norm_sq_projFieldMapTorus_eq]
    set f0 := (translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)).symm
      (torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp)
    have hg : (torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp :
        VecFieldL2 (openCube (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ))) =
        translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ) f0 :=
      ((translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)).apply_symm_apply _).symm
    have hdiv : divFreeProjCube (blockCenter (blkCorner n₀ p.1 s k) s) hs
          (torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp) =
        translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)
          (((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs) f0) := by
      rw [hg]
      exact translateCubeLp_divFreeProjCube (blockCenter (blkCorner n₀ p.1 s k) s) hs f0
    have hn : ‖divFreeProjCube (blockCenter (blkCorner n₀ p.1 s k) s) hs
          (torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp)‖ =
        ‖((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs) f0‖ := by
      rw [hdiv]; exact (translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)).norm_map _
    rw [hn]
  simp_rw [hrew]
  -- Continuity of `p ↦ f0(p) ∈ VecFieldL2 (openOriginCube s)` via explicit `L²` norm difference.
  let F0 : Vec3 × EuclideanSpace ℝ (SincIdx L) → VecFieldL2 (openOriginCube (s : ℝ)) := fun p =>
    (translateCubeLp (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)).symm
      (torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp)
  have hF0_ae : ∀ p : Vec3 × EuclideanSpace ℝ (SincIdx L),
      (F0 p : Vec3 → Vec3C) =ᵐ[volume.restrict (openOriginCube (s : ℝ))] fun y =>
        torusPhysFieldVec L τ₀ p.2.ofLp (y + blkCorner n₀ p.1 s k) := fun p => by
    have ha : blockCenter (blkCorner n₀ p.1 s k) s - originCubeCenter (s : ℝ) = blkCorner n₀ p.1 s k := by
      ext i; simp [blockCenter, originCubeCenter]
    have hmp : MeasurePreserving (fun y : Vec3 => y + (blockCenter (blkCorner n₀ p.1 s k) s - originCubeCenter (s : ℝ)))
        (volume.restrict (openOriginCube (s : ℝ))) (volume.restrict (blockCube (blkCorner n₀ p.1 s k) s)) := by
      rw [blockCube, ← preimage_add_openCube _ _]
      exact (measurePreserving_add_right (volume : Measure Vec3) _).restrict_preimage (measurableSet_openCube _ _)
    let gp : VecFieldL2 (openCube (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ)) :=
      torusPhysFieldL2 L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp
    have hgp_ae : (gp : Vec3 → Vec3C) =ᵐ[volume.restrict (blockCube (blkCorner n₀ p.1 s k) s)]
        fun x => torusPhysFieldVec L τ₀ p.2.ofLp x :=
      torusPhysFieldL2_coeFn_ae L τ₀ (blkCorner n₀ p.1 s k) s p.2.ofLp
    filter_upwards [translateCubeLp_symm_coeFn_ae (blockCenter (blkCorner n₀ p.1 s k) s) (s : ℝ) gp,
      hmp.quasiMeasurePreserving.ae hgp_ae] with y h1 h2
    exact h1.trans (h2.trans (by rw [ha]))
  have hF0_cont : Continuous F0 := by
    -- Express `F0 (τ, q)` as finite sum of `q_r • F0 (τ, e_r)` where each `τ ↦ F0 (τ, e_r)` is continuous!
    have hcont_basis : ∀ r : SincIdx L, Continuous (fun τ : Vec3 => F0 (τ, EuclideanSpace.single r (1 : ℝ))) := fun r => by
      rw [continuous_iff_continuousAt]
      intro τ₁
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      suffices hsq : Tendsto (fun τ : Vec3 => ‖F0 (τ, EuclideanSpace.single r (1 : ℝ)) -
          F0 (τ₁, EuclideanSpace.single r (1 : ℝ))‖ ^ 2) (𝓝 τ₁) (𝓝 0) by
        have hrt := hsq.sqrt
        simp only [Real.sqrt_zero] at hrt
        exact hrt.congr fun τ => Real.sqrt_sq (norm_nonneg _)
      have hrew_int : ∀ τ : Vec3,
          ‖F0 (τ, EuclideanSpace.single r (1 : ℝ)) - F0 (τ₁, EuclideanSpace.single r (1 : ℝ))‖ ^ 2 =
            ∫ y in openOriginCube (s : ℝ),
              ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ s k) -
                torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ₁ s k)‖ ^ 2 := fun τ => by
        rw [lp_norm_sq_eq_integral']
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (F0 (τ, EuclideanSpace.single r (1 : ℝ))) (F0 (τ₁, EuclideanSpace.single r (1 : ℝ))),
          hF0_ae (τ, EuclideanSpace.single r (1 : ℝ)), hF0_ae (τ₁, EuclideanSpace.single r (1 : ℝ))] with y hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      simp_rw [hrew_int]
      obtain ⟨M, hM0, hM⟩ := norm_torusPhysFieldVecReal_le L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp
      have hnorm_v : ∀ x : Vec3, ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp x‖ ≤ M := fun x => by
        rw [← vecToComplex_torusPhysFieldVecReal, (vecToComplex 3).norm_map]; exact hM x
      have hcont_v : Continuous (torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
        unfold torusPhysField
        refine continuous_finsetSum _ fun m' _ => ?_
        split_ifs
        · unfold torusPlaneWave; fun_prop
        · exact continuous_const
      have h0 : ∫ _y in openOriginCube (s : ℝ), (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * M) ^ 2)
        (Eventually.of_forall fun τ => by
          have hc : Continuous (fun y : Vec3 =>
              ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ s k) -
                torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ₁ s k)‖ ^ 2) :=
            ((hcont_v.comp (continuous_id.add continuous_const)).sub
              (hcont_v.comp (continuous_id.add continuous_const))).norm.pow 2
          exact hc.aestronglyMeasurable)
        (Eventually.of_forall fun τ => Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htri : ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ s k) -
              torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ₁ s k)‖ ≤ 2 * M := by
            calc _ ≤ ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ s k)‖ +
                  ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ₁ s k)‖ := norm_sub_le _ _
              _ ≤ M + M := add_le_add (hnorm_v _) (hnorm_v _)
              _ = 2 * M := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2)
        (integrableOn_const (hs := (volume_openBox_lt_top _ _).ne))
        (Eventually.of_forall fun y => by
          have hc_blk : Continuous (fun τ : Vec3 => y + blkCorner n₀ τ s k) := by
            refine continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
            exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
          have hc_y : Continuous (fun τ : Vec3 =>
              ‖torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ s k) -
                torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ τ₁ s k)‖ ^ 2) :=
            ((hcont_v.comp hc_blk).sub continuous_const).norm.pow 2
          have hct := hc_y.continuousAt (x := τ₁)
          rw [ContinuousAt] at hct
          simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using hct)
    have hlin : ∀ p : Vec3 × EuclideanSpace ℝ (SincIdx L),
        F0 p = ∑ r : SincIdx L, (p.2.ofLp r : ℂ) • F0 (p.1, EuclideanSpace.single r (1 : ℝ)) := fun p => by
      apply Lp.ext
      have hsum_ae : ∀ (S : Finset (SincIdx L)),
          ((∑ r ∈ S, (p.2.ofLp r : ℂ) • F0 (p.1, EuclideanSpace.single r (1 : ℝ)) : VecFieldL2 (openOriginCube (s : ℝ))) :
            Vec3 → Vec3C) =ᵐ[volume.restrict (openOriginCube (s : ℝ))] fun y =>
            ∑ r ∈ S, (p.2.ofLp r : ℂ) • torusPhysFieldVec L τ₀ (EuclideanSpace.single r (1 : ℝ)).ofLp (y + blkCorner n₀ p.1 s k) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((p.2.ofLp a : ℂ) • F0 (p.1, EuclideanSpace.single a (1 : ℝ)))
              (∑ r ∈ t, (p.2.ofLp r : ℂ) • F0 (p.1, EuclideanSpace.single r (1 : ℝ))),
            Lp.coeFn_smul (p.2.ofLp a : ℂ) (F0 (p.1, EuclideanSpace.single a (1 : ℝ))),
            hF0_ae (p.1, EuclideanSpace.single a (1 : ℝ)), ih] with y h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
      filter_upwards [hF0_ae p, hsum_ae Finset.univ] with y h1 h2
      rw [h1, h2]
      ext i
      rw [← vecToComplex_torusPhysFieldVecReal, vecToComplex_apply, torusPhysFieldVecReal_linear L τ₀ p.2.ofLp]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← vecToComplex_torusPhysFieldVecReal, vecToComplex_apply]
      congr 2
    have hfun : F0 = fun p : Vec3 × EuclideanSpace ℝ (SincIdx L) =>
        ∑ r : SincIdx L, (p.2.ofLp r : ℂ) • F0 (p.1, EuclideanSpace.single r (1 : ℝ)) := funext hlin
    rw [hfun]
    exact continuous_finsetSum Finset.univ fun r _ =>
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp continuous_snd)).smul
        ((hcont_basis r).comp continuous_fst)
  exact ((((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs).continuous.comp
    hF0_cont).norm.pow 2)

/-- Joint continuity of `(τ, q) ↦ torusBlockGradEnergy L τ₀ (blkCorner n₀ τ s k) s q`. -/
private lemma continuous_torusBlockGradEnergy_uncurry {L m s : ℕ} (hLpos : 0 < L) (hs : 0 < (s : ℝ))
    (n₀ : Fin 3 → ℤ) (τ₀ : Vec3) (k : Fin 3 → Fin m) :
    Continuous (fun p : Vec3 × EuclideanSpace ℝ (SincIdx L) =>
      torusBlockGradEnergy L τ₀ (blkCorner n₀ p.1 s k) s p.2) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₁, q₁⟩
  rw [ContinuousAt]
  unfold torusBlockGradEnergy
  let W : Vec3 × Vec3 → ℝ := fun p =>
    torusWeight (L : ℝ) (fun i => p.2 i) (fun i => blkCorner n₀ p.1 s k i) (s : ℝ)
  let G : EuclideanSpace ℝ (SincIdx L) × Vec3 → ℝ := fun p =>
    ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ₀ p.1.ofLp p.2 α i‖ ^ 2
  have hcont_w : Continuous W := by
    dsimp only [W]
    unfold torusWeight cubeDistTorus
    have h1d : ∀ i : Fin 3, Continuous (fun p : Vec3 × Vec3 =>
        torusArcDist1D (L : ℝ) (p.2 i) (blkCorner n₀ p.1 s k i) (s : ℝ)) := fun i => by
      have heq : (fun p : Vec3 × Vec3 => torusArcDist1D (L : ℝ) (p.2 i) (blkCorner n₀ p.1 s k i) (s : ℝ)) =
          fun p => torusArcDist1D (L : ℝ) (p.2 i - blkCorner n₀ p.1 s k i) 0 (s : ℝ) := by
        funext ⟨τ, x⟩
        unfold torusArcDist1D
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_Icc, zero_add]
        constructor
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          refine ⟨y - blkCorner n₀ τ s k i, ⟨by linarith, by linarith⟩, ?_⟩
          unfold torusDist1D; congr 2; ring
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          refine ⟨y + blkCorner n₀ τ s k i, ⟨by linarith, by linarith⟩, ?_⟩
          unfold torusDist1D; congr 2; ring
      rw [heq]
      refine (torusArcDist1D_lipschitz_local hLr hs.le 0).continuous.comp ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).sub
        (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst))
    have hdist : Continuous (fun p : Vec3 × Vec3 =>
        √(∑ i : Fin 3, torusArcDist1D (L : ℝ) (p.2 i) (blkCorner n₀ p.1 s k i) (s : ℝ) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (h1d i).pow 2)
    refine ((continuous_const.add (hdist.div_const (s : ℝ))).pow 4).inv₀ fun p => ?_
    have hnn : 0 ≤ √(∑ i : Fin 3, torusArcDist1D (L : ℝ) (p.2 i) (blkCorner n₀ p.1 s k i) (s : ℝ) ^ 2) / (s : ℝ) := by
      positivity
    change (1 + √(∑ i : Fin 3, torusArcDist1D (L : ℝ) (p.2 i) (blkCorner n₀ p.1 s k i) (s : ℝ) ^ 2) / (s : ℝ)) ^ 4 ≠ 0
    exact pow_ne_zero 4 (by linarith)
  have hcont_g : Continuous G := by
    dsimp only [G]
    refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ => ?_
    refine (continuous_finsetSum _ fun m' _ => ?_).norm.pow 2
    split_ifs
    · refine (continuous_const.mul ?_).mul (continuous_finsetSum _ fun a _ => continuous_const.mul ?_)
      · unfold torusPlaneWave
        exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_snd))))
      · unfold sincToModeVec
        exact continuous_finsetSum _ fun r _ => continuous_const.mul
          (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp continuous_fst))
    · exact continuous_const
  -- Dominated convergence on `Metric.closedBall q₁ 1 × closedBox 0 L`!
  have hcomp_set : IsCompact (Metric.closedBall q₁ 1 ×ˢ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (L : ℝ))) :=
    (isCompact_closedBall q₁ 1).prod (isCompact_closedBox _ _)
  obtain ⟨M, hM⟩ := hcomp_set.exists_bound_of_continuousOn hcont_g.continuousOn
  change Tendsto (fun p : Vec3 × EuclideanSpace ℝ (SincIdx L) =>
      ∫ x in openOriginCube (L : ℝ), W (p.1, x) * G (p.2, x))
    (𝓝 (τ₁, q₁)) (𝓝 (∫ x in openOriginCube (L : ℝ), W (τ₁, x) * G (q₁, x)))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0)
    (Eventually.of_forall fun p =>
      ((hcont_w.comp (continuous_const.prodMk continuous_id)).mul
        (hcont_g.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ?_ (integrableOn_const (hs := (volume_openBox_lt_top _ _).ne))
    (Eventually.of_forall fun x =>
      ((hcont_w.comp (continuous_fst.prodMk continuous_const)).mul
        (hcont_g.comp (continuous_snd.prodMk continuous_const))).continuousAt)
  have hnbd : (Set.univ ×ˢ Metric.closedBall q₁ 1 : Set (Vec3 × EuclideanSpace ℝ (SincIdx L))) ∈ 𝓝 (τ₁, q₁) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod Filter.univ_mem (Metric.closedBall_mem_nhds q₁ zero_lt_one)
  filter_upwards [hnbd] with p hp
  filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with x hx
  have hmem : (p.2, x) ∈ Metric.closedBall q₁ 1 ×ˢ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (L : ℝ)) :=
    ⟨hp.2, openBox_subset_closedBox _ _ hx⟩
  have hgn : ‖G (p.2, x)‖ ≤ max M 0 :=
    (hM (p.2, x) hmem).trans (le_max_left M 0)
  have hw_le : |W (p.1, x)| ≤ 1 := by
    dsimp only [W]
    have hnn : 0 ≤ torusWeight (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ p.1 s k i) (s : ℝ) := by
      unfold torusWeight; positivity
    rw [abs_of_nonneg hnn]
    unfold torusWeight
    have hd_nn : 0 ≤ cubeDistTorus (L : ℝ) (fun i => x i) (fun i => blkCorner n₀ p.1 s k i) (s : ℝ) / (s : ℝ) := by
      unfold cubeDistTorus; positivity
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  rw [Real.norm_eq_abs, abs_mul]
  calc |W (p.1, x)| * |G (p.2, x)|
      ≤ 1 * max M 0 := mul_le_mul hw_le (by simpa [Real.norm_eq_abs] using hgn) (abs_nonneg _) zero_le_one
    _ = max M 0 := one_mul _

/-- Standalone Step 1+2 form bound for the shifted block Hardy weight `𝒜_τ` (used in Proposition 6.9(v)). -/
private lemma torusBlockHardyWeight_form_le {L m s : ℕ} (hL : Odd L) (hL4 : 4 ≤ L)
    (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L) (n₀ : Fin 3 → ℤ) (τ : Vec3)
    {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
    {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    let hLpos : 0 < L := by omega
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let V0 := torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec
    let Dθ := torusBlockDtheta L m s n₀ halfVec 0
    (0 ≤ torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) ∧
    (∫⁻ q, torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) *
        ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)) := by
  intro hLpos hs0 V0 Dθ
  have hprops := blkSubspaceFin_properties hL hLpos hm hs0 hnbL n₀ τ
  have hB := torusWeightMat_bounds hL hL4 (by omega : 0 < s) hm hnbL n₀ τ
  let Θτ := reindexSincMat L (torusWeightMat L m s n₀ halfVec τ)
  have hΘ_psd : Θτ.PosSemidef := reindexSincMat_posSemidef hB.1
  have hΘ_le : Θτ ≤ (1 / 2 : ℝ) • reindexSincMat L (freqSqSinc L halfVec) := by
    rw [← reindexSincMat_smul]; exact reindexSincMat_le hB.2.1
  let S_inτ : Submodule ℝ (EuclideanSpace ℝ (Fin (3 * L ^ 3))) :=
    ⨆ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)), blkSubspaceFin s hLpos n₀ halfVec τ k
  have hS_in_eq : S_inτ = ⨆ k : Fin 3 → Fin m, blkSubspaceFin s hLpos n₀ halfVec τ k := by
    simp [S_inτ]
  have hstep1 := paperI_abstractBO_step1 (μ := μ) S_inτ
    (reindexSincMat_posDef (freqSqSinc_posDef hL halfVec)) hΘ_psd (by norm_num) hΘ_le hΨ hc
  have hstep2 := paperI_abstractBO_step2 (μ := μ) (Finset.univ : Finset (Fin 3 → Fin m))
    (blkSubspaceFin s hLpos n₀ halfVec τ)
    (fun k₁ _ k₂ _ hne => hprops.1 k₁ k₂ hne)
    (blkFieldCLM L halfVec n₀ τ hs0)
    (fun k _ y => hprops.2.1 k y) hΨ hc
  have hDθ_eq : (1 / 2 : ℝ) * (CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) -
      CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec) - Θτ)).trace = Dθ := by
    dsimp only [Θτ]
    rw [← reindexSincMat_sub, cfc_sqrt_reindexSincMat (freqSqSinc_posDef hL halfVec).posSemidef,
      cfc_sqrt_reindexSincMat hB.2.2.1.posSemidef, cfc_sqrt_freqSqSinc hL halfVec, ← reindexSincMat_sub,
      reindexSincMat_trace]
    exact torusBlockDtheta_shift_invariant hL hL4 (by omega : 0 < s) hm hnbL n₀ τ
  have hV0_eq : (1 / 2 : ℝ) * (subspaceProjMatrix S_inτ *
      CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) * subspaceProjMatrix S_inτ).trace = V0 := by
    rw [hS_in_eq]; exact hprops.2.2.2
  have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ S_inτ),
      ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ S_inτ a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hq_nn : 0 ≤ (1 / 2 : ℝ) * ∫ q, quadForm Θτ q * ‖Ψ q‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun q =>
      mul_nonneg (by simpa [quadForm] using hΘ_psd.dotProduct_mulVec_nonneg q.ofLp) (sq_nonneg _))
  rw [hV0_eq, hDθ_eq] at hstep1
  have hHf_nn : 0 ≤ torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ := by
    unfold torusHfForm; linarith
  refine ⟨hHf_nn, ?_⟩
  have hsplit_A : ∀ q, torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) *
        ENNReal.ofReal (‖Ψ q‖ ^ 2) =
      (∑ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)),
        blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
          (‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) +
        ENNReal.ofReal ((1 / 2 : ℝ) * quadForm Θτ q * ‖Ψ q‖ ^ 2) := fun q => by
    have heq_w : (∑ k : Fin 3 → Fin m,
          ENNReal.ofReal ((1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q))) =
        ENNReal.ofReal ((1 / 2 : ℝ) * quadForm Θτ q) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (by norm_num [Cw]) (torusBlockGradEnergy_nonneg _ _ _ _ _)),
        ← Finset.mul_sum, ← half_quadForm_torusWeightMat_eq hLpos (by omega : 0 < s) n₀ halfVec τ q]
    have hΘ_nn : 0 ≤ (1 / 2 : ℝ) * quadForm Θτ q :=
      mul_nonneg (by positivity) (by simpa [quadForm] using hΘ_psd.dotProduct_mulVec_nonneg q.ofLp)
    unfold torusBlockHardyWeight
    rw [Finset.sum_add_distrib, heq_w, add_mul, ← ENNReal.ofReal_mul hΘ_nn]
    congr 2; refine Finset.sum_congr rfl fun k _ => by rw [norm_blkFieldCLM]; rfl
  simp_rw [hsplit_A]
  have hmeas1 : Measurable fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      (∑ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)),
        blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
          (‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) := by
    refine (Finset.measurable_sum Finset.univ fun k _ => ?_).mul
      (ENNReal.continuous_ofReal.measurable.comp (hΨ.continuous.norm.pow 2).measurable)
    unfold blockHardyDensity
    exact measurable_const.mul ((ENNReal.continuous_ofReal.comp
      ((blkFieldCLM L halfVec n₀ τ hs0 k).continuous.norm.pow 2)).measurable).inv
  rw [lintegral_add_left hmeas1]
  have hint_Θ : Integrable (fun q => (1 / 2 : ℝ) * quadForm Θτ q * ‖Ψ q‖ ^ 2) μ :=
    (integrable_quadForm_mul_norm_sq Θτ hΨ hc).congr (Eventually.of_forall fun q => by ring)
  have h2_eq : ∫⁻ q, ENNReal.ofReal ((1 / 2 : ℝ) * quadForm Θτ q * ‖Ψ q‖ ^ 2) ∂μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ q, quadForm Θτ q * ‖Ψ q‖ ^ 2 ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Θ
      (Eventually.of_forall fun q => mul_nonneg
        (mul_nonneg (by positivity) (by simpa [quadForm] using hΘ_psd.dotProduct_mulVec_nonneg q.ofLp)) (sq_nonneg _)),
      ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hstep2' : ∫⁻ q, (∑ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)),
        blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
          (‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ S_inτ),
        ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ S_inτ a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ) := by
    simpa only [hprops.2.2.1] using hstep2
  calc (∫⁻ q, (∑ k ∈ (Finset.univ : Finset (Fin 3 → Fin m)),
          blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
            (‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2)) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ) +
        ∫⁻ q, ENNReal.ofReal ((1 / 2 : ℝ) * quadForm Θτ q * ‖Ψ q‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ S_inτ),
          ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ S_inτ a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ) +
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ q, quadForm Θτ q * ‖Ψ q‖ ^ 2 ∂μ) := by
        rw [h2_eq]; exact add_le_add hstep2' le_rfl
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ S_inτ),
          ∫ q, ‖fderiv ℝ Ψ q (stdOrthonormalBasis ℝ S_inτ a : EuclideanSpace ℝ (Fin (3 * L ^ 3)))‖ ^ 2 ∂μ +
          (1 / 2 : ℝ) * ∫ q, quadForm Θτ q * ‖Ψ q‖ ^ 2 ∂μ) := (ENNReal.ofReal_add hkin_nn hq_nn).symm
    _ ≤ ENNReal.ofReal (torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := by
        apply ENNReal.ofReal_le_ofReal
        unfold torusHfForm
        linarith

/-- **Proposition 6.9 (`prop:configBO`) (v)** (average over translations of the blocks):
Let `ν_tr` be a Borel probability measure on `ℝ³` such that `U ⊆ blockBox n₀ τ m s` for `ν_tr`-a.e. `τ`
(in particular whenever `U ⊆ ⋂_{τ ∈ supp ν_tr} (𝒞_b + τ)`). Keeping the field and coordinates `q` fixed,
define `𝒥_{ν_tr}_shift(q) := ofReal(W_U(q)) + ∫⁻ τ, 𝒜_τ(q) dν_tr(τ)`. Then:
1. `𝒥_{ν_tr}_shift` is Borel measurable;
2. `∫⁻ q, 𝒥_{ν_tr}_shift(q) * ofReal ‖Ψ q‖² ≤ ofReal (H_f Ψ + ∫ W_U |Ψ|² + (𝒱_0 + 𝒟_θ) ∫ |Ψ|²)`
   for every `Ψ ∈ C¹_c(ℝ^{3 L³}, ℂ)`, with `𝒱_0` and `𝒟_θ` independent of `τ`;
3. `⨅ ψ : ElectronState U, (∫⁻ τ, torusBlockJShift q ψ dν_tr(τ)) ≤ 𝒥_{ν_tr}_shift(q)` for every `q`;
4. `h_Q`, `𝒱_0`, `𝒟_θ` do not depend on `τ`, and Proposition 6.9(iii) applies to `torusBlockJShift` for each `τ`. -/
theorem paperI_proposition_6_9_v {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {L m s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ)
    {ν_tr : Measure Vec3} [IsProbabilityMeasure ν_tr]
    (hU_ae : ∀ᵐ τ ∂ν_tr, U ⊆ blockBox n₀ τ m s)
    {lam e η u_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (hub : 0 < u_b)
    (hF : NeumannLowerBoundCond L s ν η e u_b (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec) :
    let hLpos : 0 < L := by omega
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let γ : ℝ := (1 - η) * lam * e ^ 2 / 2
    let V0 := torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec
    let Dθ := torusBlockDtheta L m s n₀ halfVec 0
    let JavgShift : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q)) +
        ∫⁻ τ, torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q) ∂ν_tr
    Measurable JavgShift ∧
    (∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      ∫⁻ q, JavgShift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
          (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ)) ∧
    (∀ q : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
      (⨅ ψ : ElectronState U,
        ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr) ≤
        JavgShift q) := by
  intro hLpos hs0 γ V0 Dθ JavgShift
  -- Joint measurability of `A(τ, q) = torusBlockHardyWeight τ q`.
  let A : Vec3 → EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℝ≥0∞ := fun τ q =>
    torusBlockHardyWeight (m := m) hs0 L n₀ halfVec τ ((sincVecEquiv L).symm q)
  have hA_meas : Measurable (Function.uncurry A) := by
    let mapP : Vec3 × EuclideanSpace ℝ (Fin (3 * L ^ 3)) → Vec3 × EuclideanSpace ℝ (SincIdx L) :=
      fun p => (p.1, (sincVecEquiv L).symm p.2)
    let fM : (Fin 3 → Fin m) → Vec3 × EuclideanSpace ℝ (SincIdx L) → ℝ := fun k p =>
      torusBlockFieldMass L halfVec (blkCorner n₀ p.1 s k) s hs0 p.2
    let gE : (Fin 3 → Fin m) → Vec3 × EuclideanSpace ℝ (SincIdx L) → ℝ := fun k p =>
      torusBlockGradEnergy L halfVec (blkCorner n₀ p.1 s k) s p.2
    have hfun : Function.uncurry A = fun p : Vec3 × EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
        ∑ k : Fin 3 → Fin m,
          (blockHardyDensity (hardyGapTorus L 0 s hs0) (fM k (mapP p)) +
            ENNReal.ofReal ((1 / (4 * Cw)) * gE k (mapP p))) := by
      funext ⟨τ, q⟩
      unfold Function.uncurry A torusBlockHardyWeight
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hardyGapTorus_eq_zero_corner]
    rw [hfun]
    have hmap : Measurable mapP :=
      measurable_fst.prodMk ((sincVecEquiv L).symm.continuous.measurable.comp measurable_snd)
    refine Finset.measurable_sum Finset.univ fun k _ => Measurable.add ?_ ?_
    · unfold blockHardyDensity
      have hfm : Measurable (fM k) := (continuous_torusBlockFieldMass_uncurry hs0 n₀ halfVec k).measurable
      exact measurable_const.mul ((ENNReal.continuous_ofReal.measurable.comp (hfm.comp hmap)).inv)
    · have hge : Measurable (gE k) := (continuous_torusBlockGradEnergy_uncurry hLpos hs0 n₀ halfVec k).measurable
      exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (hge.comp hmap))
  -- (1) Measurability of `JavgShift`.
  have hW_meas : Measurable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
      electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q)) :=
    (measurable_electronGroundEnergy hU_open hU_ne hlam.le e L halfVec).comp
      (sincVecEquiv L).symm.continuous.measurable
  have hJavg_meas : Measurable JavgShift :=
    (ENNReal.continuous_ofReal.measurable.comp hW_meas).add
      (Measurable.lintegral_prod_left hA_meas)
  -- (2) Form lower bound via Steps 1–2 for each `τ` and Tonelli (`lintegral_avg_mul_le`).
  have hform : ∀ {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
      {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
      (hW_int : Integrable (fun q => electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ),
      ∫⁻ q, JavgShift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
          ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
          (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := by
    intro μ _ Ψ hΨ hc hW_int
    have hA_bound : ∀ τ : Vec3,
        ∫⁻ q, A τ q * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := fun τ =>
      (torusBlockHardyWeight_form_le hL hL4 hm hs hnbL n₀ τ hΨ hc).2
    have havg := lintegral_avg_mul_le (ν := ν_tr) (μ := μ) hA_meas
      (ENNReal.continuous_ofReal.measurable.comp (hΨ.continuous.norm.pow 2).measurable) hA_bound
    have hW_nn : ∀ q, 0 ≤ electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) := fun q =>
      electronGroundEnergy_nonneg hlam.le e L halfVec _
    have hsplit : ∀ q, JavgShift q * ENNReal.ofReal (‖Ψ q‖ ^ 2) =
        ENNReal.ofReal (electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) +
          (∫⁻ τ, A τ q ∂ν_tr) * ENNReal.ofReal (‖Ψ q‖ ^ 2) := fun q => by
      dsimp only [JavgShift, A]
      rw [add_mul, ← ENNReal.ofReal_mul (hW_nn q)]
    simp_rw [hsplit]
    have hmeasW : Measurable (fun q : EuclideanSpace ℝ (Fin (3 * L ^ 3)) =>
        ENNReal.ofReal (electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp (hW_meas.mul (hΨ.continuous.norm.pow 2).measurable)
    rw [lintegral_add_left hmeasW]
    have hW_int_eq : ∫⁻ q, ENNReal.ofReal (electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) ∂μ =
        ENNReal.ofReal (∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hW_int
        (Eventually.of_forall fun q => mul_nonneg (hW_nn q) (sq_nonneg _))).symm
    rw [hW_int_eq]
    have hW_int_nn : 0 ≤ ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ :=
      integral_nonneg fun q => mul_nonneg (hW_nn q) (sq_nonneg _)
    have hHf_nn : 0 ≤ torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ :=
      (torusBlockHardyWeight_form_le hL hL4 hm hs hnbL n₀ 0 hΨ hc).1
    have havg' : ∫⁻ q, (∫⁻ τ, A τ q ∂ν_tr) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := havg
    calc ENNReal.ofReal (∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ) +
          ∫⁻ q, (∫⁻ τ, A τ q ∂ν_tr) * ENNReal.ofReal (‖Ψ q‖ ^ 2) ∂μ
        ≤ ENNReal.ofReal (∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ) +
            ENNReal.ofReal (torusHfForm L halfVec μ Ψ + (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) :=
          add_le_add le_rfl havg'
      _ = ENNReal.ofReal (torusHfForm L halfVec μ Ψ +
            ∫ q, electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ +
            (V0 + Dθ) * ∫ q, ‖Ψ q‖ ^ 2 ∂μ) := by
          rw [← ENNReal.ofReal_add hW_int_nn hHf_nn]; congr 1; ring
  -- (3) Pointwise infimum lower bound: `⨅ ψ, ∫⁻ τ, J^τ_shift(q, ψ) dν_tr ≤ JavgShift q`.
  have hinf_pt : ∀ q : EuclideanSpace ℝ (Fin (3 * L ^ 3)),
      (⨅ ψ : ElectronState U,
        ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr) ≤
        JavgShift q := fun q => by
    have : Nonempty (ElectronState U) := electronState_nonempty hU_open hU_ne
    -- For every `ψ : ElectronState U`, show `∫⁻ τ, J^τ_shift(q, ψ) dν_tr ≤ ofReal(electronEnergy q ψ) + ∫⁻ τ, A τ q dν_tr`.
    have hψ_le : ∀ ψ : ElectronState U,
        ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr ≤
          ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) +
            ∫⁻ τ, A τ q ∂ν_tr := fun ψ => by
      have hae : ∀ᵐ τ ∂ν_tr,
          torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ≤
            ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) + A τ q := by
        filter_upwards [hU_ae] with τ hU_sub
        -- Apply Step 3 blockwise for this `τ` using `electronEnergy_ge_phase_blocks` and `(F)`.
        have hpb := electronEnergy_ge_phase_blocks hU_open hν n₀ τ hU_sub hlam.le e L halfVec
          ((sincVecEquiv L).symm q) ψ
        have hT_nn : 0 ≤ (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ := by
          have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
          have hsub : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
          exact mul_nonneg hsub (kineticAbsEnergy_nonneg hlam.le ψ)
        have hsum_nn : 0 ≤ ∑ k : Fin 3 → Fin m, electronMass (blkCube n₀ τ s k) ψ.val *
            ((lam / (2 * (ν : ℝ) ^ 2)) *
              neumannMagEnergy (blkCube n₀ τ s k)
                (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) :=
          Finset.sum_nonneg fun k _ => mul_nonneg
            (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))
            (mul_nonneg (by positivity) (neumannMagEnergy_nonneg _ _))
        have hstep3 : ∀ k : Fin 3 → Fin m,
            γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
              min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b ≤
            electronMass (blkCube n₀ τ s k) ψ.val *
              ((lam / (2 * (ν : ℝ) ^ 2)) *
                neumannMagEnergy (blkCube n₀ τ s k)
                  (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) +
              (1 / (4 * Cw)) * torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) := fun k => by
          let Hτ := configBOHyp hU_open hU_ne hL hL4 hm hs hnbL hν n₀ τ hU_sub hlam he hη0 hη1 hub hF
          have hs3 := Hτ.step3_block_case (Finset.mem_univ k) q ψ
          have hu_eq : Hτ.u_blk k q =
              torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q) := by
            unfold AbstractBOHyp.u_blk torusBlockFieldMass
            change ‖blkFieldCLM L halfVec n₀ τ hs0 k q‖ ^ 2 = _
            rw [norm_blkFieldCLM]
          rw [hu_eq] at hs3
          exact hs3
        have hnn_blk : ∀ k : Fin 3 → Fin m,
            0 ≤ electronMass (blkCube n₀ τ s k) ψ.val *
              ((lam / (2 * (ν : ℝ) ^ 2)) *
                neumannMagEnergy (blkCube n₀ τ s k)
                  (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y)) := fun k =>
          mul_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _))
            (mul_nonneg (by positivity) (neumannMagEnergy_nonneg _ _))
        calc torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ
            ≤ ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ) +
                ∑ k : Fin 3 → Fin m,
                  (ENNReal.ofReal (electronMass (blkCube n₀ τ s k) ψ.val *
                      ((lam / (2 * (ν : ℝ) ^ 2)) *
                        neumannMagEnergy (blkCube n₀ τ s k)
                          (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
                    (blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
                        (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
                      ENNReal.ofReal ((1 / (4 * Cw)) *
                        torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)))) := by
                unfold torusBlockJShift
                refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
                have h3k : ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                      min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b) ≤
                    ENNReal.ofReal (electronMass (blkCube n₀ τ s k) ψ.val *
                      ((lam / (2 * (ν : ℝ) ^ 2)) *
                        neumannMagEnergy (blkCube n₀ τ s k)
                          (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
                    ENNReal.ofReal ((1 / (4 * Cw)) *
                      torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q)) := by
                  have hg_nn : 0 ≤ (1 / (4 * Cw)) *
                      torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q) :=
                    mul_nonneg (by norm_num [Cw]) (torusBlockGradEnergy_nonneg _ _ _ _ _)
                  rw [← ENNReal.ofReal_add (hnn_blk k) hg_nn]
                  exact ENNReal.ofReal_le_ofReal (hstep3 k)
                calc blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
                        (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
                      ENNReal.ofReal (γ * (electronMass (blkCube n₀ τ s k) ψ.val / (s : ℝ) ^ 3) *
                        min (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) u_b)
                    ≤ blockHardyDensity (hardyGapTorus L (blkCorner n₀ τ s k) s hs0)
                        (torusBlockFieldMass L halfVec (blkCorner n₀ τ s k) s hs0 ((sincVecEquiv L).symm q)) +
                      (ENNReal.ofReal (electronMass (blkCube n₀ τ s k) ψ.val *
                        ((lam / (2 * (ν : ℝ) ^ 2)) *
                          neumannMagEnergy (blkCube n₀ τ s k)
                            (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
                        ENNReal.ofReal ((1 / (4 * Cw)) *
                          torusBlockGradEnergy L halfVec (blkCorner n₀ τ s k) s ((sincVecEquiv L).symm q))) :=
                      add_le_add le_rfl h3k
                  _ = _ := by abel
          _ = ENNReal.ofReal ((1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ +
                ∑ k : Fin 3 → Fin m, electronMass (blkCube n₀ τ s k) ψ.val *
                  ((lam / (2 * (ν : ℝ) ^ 2)) *
                    neumannMagEnergy (blkCube n₀ τ s k)
                      (fun y => ((ν : ℝ) * e) • torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm q).ofLp y))) +
                A τ q := by
                rw [Finset.sum_add_distrib, ← add_assoc,
                  ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn_blk k),
                  ← ENNReal.ofReal_add hT_nn hsum_nn]
                rfl
          _ ≤ ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) + A τ q :=
                add_le_add (ENNReal.ofReal_le_ofReal hpb) le_rfl
      calc ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr
          ≤ ∫⁻ τ, (ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) + A τ q) ∂ν_tr :=
            lintegral_mono_ae hae
        _ = ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) + ∫⁻ τ, A τ q ∂ν_tr := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    -- Pass to the infimum over `ψ` using `ε`-approximations of `W_U(q)`.
    by_cases htop : ∫⁻ τ, A τ q ∂ν_tr = ⊤
    · simp [JavgShift, A, htop]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      obtain ⟨ψ, hψ⟩ : ∃ ψ : ElectronState U,
          electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ <
            electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) + (ε : ℝ) := by
        by_contra hall; push Not at hall
        have := le_ciInf hall
        unfold electronGroundEnergy at this
        linarith
      have hW_nn : 0 ≤ electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) :=
        electronGroundEnergy_nonneg hlam.le e L halfVec _
      calc (⨅ φ : ElectronState U,
              ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) φ ∂ν_tr)
          ≤ ∫⁻ τ, torusBlockJShift (m := m) hs0 L ν lam γ u_b n₀ halfVec τ ((sincVecEquiv L).symm q) ψ ∂ν_tr :=
            iInf_le _ ψ
        _ ≤ ENNReal.ofReal (electronEnergy U lam e L halfVec ((sincVecEquiv L).symm q) ψ) + ∫⁻ τ, A τ q ∂ν_tr :=
            hψ_le ψ
        _ ≤ ENNReal.ofReal (electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm q) + (ε : ℝ)) +
              ∫⁻ τ, A τ q ∂ν_tr := add_le_add (ENNReal.ofReal_le_ofReal hψ.le) le_rfl
        _ = JavgShift q + (ε : ℝ≥0∞) := by
            dsimp only [JavgShift, A]
            rw [ENNReal.ofReal_add hW_nn hεr.le, ENNReal.ofReal_coe_nnreal]; abel
  exact ⟨hJavg_meas, hform, hinf_pt⟩

end ConfigBOAveraging

/-! ### Section 5: Corollary 6.10 (`thm:blockBO`, Block Born–Oppenheimer Lower Bound) -/

section CorollaryBlockBO

/-- Scaling helper for `pfFinfH1`: for `a, b ∈ [0, 1]` and `λ, β > 0`,
`min a b * pfFinfH1 3 lam β ≤ pfFinfH1 3 (a * lam) (b * β)`. -/
private lemma min_mul_pfFinfH1_le {a b lam β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : 0 < lam) (hβ : 0 < β) :
    min a b * pfFinfH1 3 lam β ≤ pfFinfH1 3 (a * lam) (b * β) := by
  have hF_nn : 0 ≤ pfFinfH1 3 (a * lam) (b * β) := by
    unfold pfFinfH1
    refine Real.sInf_nonneg ?_
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold pfCompEnergy
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
  by_cases ha0 : a = 0
  · subst ha0; rw [min_eq_left hb, zero_mul]; exact hF_nn
  · by_cases hb0 : b = 0
    · subst hb0; rw [min_eq_right ha, zero_mul]; exact hF_nn
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hF1_nn : 0 ≤ pfFinfH1 3 1 1 := by
        unfold pfFinfH1
        refine Real.sInf_nonneg ?_
        rintro E ⟨u, g, _, _, _, rfl⟩
        unfold pfCompEnergy
        exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
          (mul_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _))
      rw [pfFinfH1_lambda_scaling_dim3 (mul_pos ha_pos hlam) (mul_pos hb_pos hβ),
        pfFinfH1_lambda_scaling_dim3 hlam hβ,
        Real.mul_rpow ha hlam.le, Real.mul_rpow hb hβ.le]
      have hmin := min_le_rpow_three_four_sevenths ha hb
      have hrhs : a ^ (3 / 7 : ℝ) * lam ^ (3 / 7 : ℝ) * (b ^ (4 / 7 : ℝ) * β ^ (4 / 7 : ℝ)) * pfFinfH1 3 1 1 =
          (a ^ (3 / 7 : ℝ) * b ^ (4 / 7 : ℝ)) * (lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * pfFinfH1 3 1 1) := by ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right hmin (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hF1_nn)

/-- **Corollary 6.10 (`thm:blockBO`, Block Born–Oppenheimer Lower Bound)**:
In the setting of Proposition 6.9 with `U = 𝒞_e := blockBox n₀ 0 m s` (of side `n_e = m * s`),
`β = (π / 6) e √λ`, `κ_s = √(1 - η) max 0 (1 - 801 log(2 + s) / s)`, and `u_b = N_b / (ν² e²)`,
every `Ψ ∈ C¹_c(ℝ^{3 L³}, ℂ)` satisfies:
`(min (1 - 1/ν²) κ_s * F_λ[β] - (3 √3 π / 2 + 30) n_e³ - (π² / 2) ν² e² n_e³ s³ / N_b) ∫ |Ψ|²`
`  ≤ ⟨Ψ, (H_f + W_{𝒞_e}) Ψ⟩`. -/
theorem paperI_corollary_6_10_blockBO
    {L m s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hLG : gramThresholdL s ≤ L) (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ)
    {lam e η N_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (hNb : 0 < N_b)
    (hF : NeumannLowerBoundCond L s ν η e (N_b / ((ν : ℝ) ^ 2 * e ^ 2))
      (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec)
    {μ : Measure (EuclideanSpace ℝ (Fin (3 * L ^ 3)))} [μ.IsAddHaarMeasure]
    {Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hW_int : Integrable (fun q =>
      electronGroundEnergy (blockBox n₀ 0 m s) lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2) μ) :
    let n_e : ℝ := ((m * s : ℕ) : ℝ)
    let β : ℝ := π / 6 * e * √lam
    let κ_s : ℝ := √(1 - η) * max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ))
    (min (1 - 1 / (ν : ℝ) ^ 2) κ_s * pfFinfH1 3 lam β -
        (3 * √3 * π / 2 + 30) * n_e ^ 3 -
        (π ^ 2 / 2) * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)) *
      ∫ q, ‖Ψ q‖ ^ 2 ∂μ ≤
      torusHfForm L halfVec μ Ψ +
        ∫ q, electronGroundEnergy (blockBox n₀ 0 m s) lam e L halfVec ((sincVecEquiv L).symm q) * ‖Ψ q‖ ^ 2 ∂μ := by
  intro n_e β κ_s
  let U := blockBox n₀ 0 m s
  have hU_open : IsOpen U := isOpen_blockBox n₀ 0 m s
  have hms_pos : (0 : ℝ) < n_e := by
    dsimp only [n_e]
    exact_mod_cast (Nat.mul_pos hm (by omega : 0 < s))
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 fun i : Fin 3 => (n₀ i : ℝ) + n_e / 2, fun i => ?_⟩
    change (n₀ i : ℝ) + (0 : Vec3) i < (n₀ i : ℝ) + n_e / 2 ∧
      (n₀ i : ℝ) + n_e / 2 < (n₀ i : ℝ) + (0 : Vec3) i + n_e
    simp only [PiLp.zero_apply, add_zero]
    exact ⟨by linarith, by linarith⟩
  have hLpos : 0 < L := by omega
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  set u_b : ℝ := N_b / ((ν : ℝ) ^ 2 * e ^ 2)
  have hub : 0 < u_b := by positivity
  let H := configBOHyp hU_open hU_ne hL hL4 hm hs hnbL hν n₀ 0 (Set.Subset.refl U) hlam he hη0 hη1 hub hF
  have h69i := paperI_proposition_6_9_i hU_open hU_ne hL hL4 hm hs hnbL hν n₀ 0 (Set.Subset.refl U) hlam he hη0 hη1 hub hF
  have h69ii := paperI_proposition_6_9_ii hL hL4 hm hs hnbL hLG n₀ 0
  have hprops := blkSubspaceFin_properties hL hLpos hm hs0 hnbL n₀ 0
  have hH_h : ∀ k : Fin 3 → Fin m, H.h_blk k = hardyGapTorus L (blkCorner n₀ 0 s k) s hs0 := hprops.2.2.1
  -- Lower bound `H.Y_val` using `paperI_proposition_6_9_iii`, `pfFinfH1`, and `prop_blockBO_error_sum`.
  have hY_ge : min (1 - 1 / (ν : ℝ) ^ 2) κ_s * pfFinfH1 3 lam β -
      (π ^ 2 / 2) * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) ≤ H.Y_val := by
    unfold AbstractBOHyp.Y_val
    have hinf_ge : min (1 - 1 / (ν : ℝ) ^ 2) κ_s * pfFinfH1 3 lam β ≤
        ⨅ ψ : ElectronState U,
          ((1 - 1 / H.ν ^ 2) * H.T_el ψ + ∑ k ∈ H.P, H.h_blk k * √(H.γ * H.rhoBar k ψ / 2)) := by
      have : Nonempty (ElectronState U) := H.el_nonempty
      refine le_ciInf fun ψ => ?_
      have hsum_ψ := (paperI_proposition_6_9_iii hL hL4 hm hs hnbL hLG hν n₀ 0 (Set.Subset.refl U)
        hlam.le he.le hη1.le hub 0 ψ).2.1
      have hsum_eq : ∑ k ∈ H.P, H.h_blk k * √(H.γ * H.rhoBar k ψ / 2) =
          ∑ k : Fin 3 → Fin m, hardyGapTorus L (blkCorner n₀ 0 s k) s hs0 *
            √(((1 - η) * lam * e ^ 2 / 2) * (electronMass (blkCube n₀ 0 s k) ψ.val / (s : ℝ) ^ 3) / 2) :=
        Finset.sum_congr rfl fun k _ => by rw [hH_h k]; rfl
      rw [hsum_eq]
      -- Connect `(1 - 1/ν²) T(|ψ|) + κ_s β ‖ψ‖₁` to `pfFinfH1 3 ((1 - 1/ν²) lam) (κ_s β)`.
      have habs_wg : HasWeakGradOn Set.univ (fun x => (‖ψ.val x‖ : ℂ)) (absWeakGrad ψ.val ψ.grad) :=
        HasWeakGradOn.norm_abs isOpen_univ ψ.hasWeakGrad
      have habs_int : Integrable (fun x : Vec3 => (‖ψ.val x‖ : ℂ)) volume := by
        have hfin : IsFiniteMeasure (volume.restrict U) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
        have hwg1 : MemLp ψ.val 2 volume := by
          simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
        have h1 : IntegrableOn ψ.val U volume :=
          memLp_one_iff_integrable.1 ((hwg1.mono_measure Measure.restrict_le_self).mono_exponent one_le_two)
        have h1_all : Integrable ψ.val volume := by
          refine ((integrable_indicator_iff hU_open.measurableSet).2 h1).congr (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ U <;> simp [hx, ψ.vanish_outside]
        exact Complex.ofRealCLM.integrable_comp h1_all.norm
      have hnorm_all : ∫ x : Vec3, ‖(‖ψ.val x‖ : ℂ)‖ ^ 2 = 1 := by
        have heq : (fun x : Vec3 => ‖(‖ψ.val x‖ : ℂ)‖ ^ 2) = fun x => ‖ψ.val x‖ ^ 2 := by
          funext x; simp
        rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [ψ.vanish_outside x hx]),
          ψ.norm_sq_eq_one]
      have hcomp_eq : pfCompEnergy ((1 - 1 / (ν : ℝ) ^ 2) * lam) (κ_s * β)
            (fun x => (‖ψ.val x‖ : ℂ)) (absWeakGrad ψ.val ψ.grad) =
          (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ + κ_s * β * ∫ x : Vec3, ‖ψ.val x‖ := by
        unfold pfCompEnergy kineticAbsEnergy
        have hnorm1 : (fun x : Vec3 => ‖(‖ψ.val x‖ : ℂ)‖) = fun x => ‖ψ.val x‖ := by funext x; simp
        rw [hnorm1]; ring
      have hbdd_F : BddBelow { E : ℝ | ∃ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
          HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
          (∫ x : Vec3, ‖u x‖ ^ 2 = 1) ∧
          E = pfCompEnergy ((1 - 1 / (ν : ℝ) ^ 2) * lam) (κ_s * β) u g } := by
        refine ⟨0, ?_⟩
        rintro E ⟨u, g, _, _, _, rfl⟩
        unfold pfCompEnergy
        have h1 : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by
          have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
          rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
        have hκ : 0 ≤ κ_s := mul_nonneg (Real.sqrt_nonneg _) (le_max_left 0 _)
        have hβ : 0 ≤ β := by have := pi_pos; positivity
        exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
          (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
      have hF_le_ψ : pfFinfH1 3 ((1 - 1 / (ν : ℝ) ^ 2) * lam) (κ_s * β) ≤
          (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ + κ_s * β * ∫ x : Vec3, ‖ψ.val x‖ := by
        rw [← hcomp_eq]
        exact csInf_le hbdd_F ⟨fun x => (‖ψ.val x‖ : ℂ), absWeakGrad ψ.val ψ.grad,
          habs_wg, habs_int, hnorm_all, rfl⟩
      have h1_nn : 0 ≤ 1 - 1 / (ν : ℝ) ^ 2 := by
        have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      have hκ_nn : 0 ≤ κ_s := mul_nonneg (Real.sqrt_nonneg _) (le_max_left 0 _)
      have hβ_pos : 0 < β := by have := pi_pos; positivity
      have hsc := min_mul_pfFinfH1_le h1_nn hκ_nn hlam hβ_pos
      have hT_eq : (1 - 1 / H.ν ^ 2) * H.T_el ψ = (1 - 1 / (ν : ℝ) ^ 2) * kineticAbsEnergy lam ψ := rfl
      rw [hT_eq]
      have hsum_ψ' : κ_s * β * ∫ x : Vec3, ‖ψ.val x‖ ≤
          ∑ k : Fin 3 → Fin m, hardyGapTorus L (blkCorner n₀ 0 s k) s hs0 *
            √(((1 - η) * lam * e ^ 2 / 2) * (electronMass (blkCube n₀ 0 s k) ψ.val / (s : ℝ) ^ 3) / 2) := by
        simpa only [κ_s, β, mul_assoc] using hsum_ψ
      linarith
    have herr_le : ∑ k ∈ H.P, H.h_blk k ^ 2 / (2 * H.u_b) ≤
        (π ^ 2 / 2) * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) := by
      have hcard : (H.P.card : ℝ) = (n_e / (s : ℝ)) ^ 3 := by
        change ((Finset.univ : Finset (Fin 3 → Fin m)).card : ℝ) = (n_e / (s : ℝ)) ^ 3
        simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
          Nat.cast_pow, n_e, Nat.cast_mul]
        rw [mul_div_cancel_right₀ _ hs0.ne']
      have hterm : ∀ k ∈ H.P, H.h_blk k ^ 2 / (2 * H.u_b) ≤ (π * (s : ℝ) ^ 3) ^ 2 / (2 * u_b) := fun k _ => by
        rw [hH_h k]
        change hardyGapTorus L (blkCorner n₀ 0 s k) s hs0 ^ 2 / (2 * u_b) ≤ _
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (hardyGapTorus_nonneg _ _ _ _) (h69ii.2.2 k).2 2)
          (by linarith [hub] : 0 < 2 * u_b).le
      calc ∑ k ∈ H.P, H.h_blk k ^ 2 / (2 * H.u_b)
          ≤ ∑ _k ∈ H.P, ((π * (s : ℝ) ^ 3) ^ 2 / (2 * u_b)) := Finset.sum_le_sum hterm
        _ = (H.P.card : ℝ) * ((π * (s : ℝ) ^ 3) ^ 2 / (2 * u_b)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (π ^ 2 / 2) * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) := by
            rw [hcard]; dsimp only [u_b]
            have hne_s : (s : ℝ) ≠ 0 := hs0.ne'
            have hne_Nb : N_b ≠ 0 := hNb.ne'
            have hne_ν : (ν : ℝ) ≠ 0 := by positivity
            have hne_e : e ≠ 0 := he.ne'
            field_simp [hne_s, hne_Nb, hne_ν, hne_e]
    linarith
  have hnorm_nn : 0 ≤ ∫ q, ‖Ψ q‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hV0_le : torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec ≤ 3 * √3 * π / 2 * n_e ^ 3 :=
    h69ii.1.2.1.trans h69ii.1.2.2
  have hDθ_le : torusBlockDtheta L m s n₀ halfVec 0 ≤ 30 * n_e ^ 3 := h69ii.2.1.2
  have hcoeff_le : min (1 - 1 / (ν : ℝ) ^ 2) κ_s * pfFinfH1 3 lam β -
        (3 * √3 * π / 2 + 30) * n_e ^ 3 -
        (π ^ 2 / 2) * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b) ≤
      H.Y_val - torusBlockV0 (m := m) (s := s) hLpos n₀ halfVec -
        torusBlockDtheta L m s n₀ halfVec 0 := by linarith
  exact (mul_le_mul_of_nonneg_right hcoeff_le hnorm_nn).trans (h69i.2.2.2 hΨ hc hW_int)

end CorollaryBlockBO

end PauliFierzUV.PaperI
