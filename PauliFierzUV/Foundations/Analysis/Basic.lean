import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Basic Euclidean Geometry and Cube Primitives

Foundational type abbreviations and basic geometric/measure-theoretic helpers for
`d`-dimensional Euclidean space `Vec d := EuclideanSpace ℝ (Fin d)`, its complexification
`VecC d := EuclideanSpace ℂ (Fin d)`, and axis-aligned open/closed boxes and cubes.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace PauliFierzUV.Foundations.Analysis

/-- `d`-dimensional real Euclidean space `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `d`-dimensional complex Euclidean space `ℂ^d`. -/
abbrev VecC (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Physical 3-dimensional real Euclidean space `ℝ³`. -/
abbrev Vec3 := Vec 3

/-- Physical 3-dimensional complex Euclidean space `ℂ³`. -/
abbrev Vec3C := VecC 3

/-- The `i`-th standard orthonormal basis vector of `Vec d`. -/
noncomputable def stdBasis {d : ℕ} (i : Fin d) : Vec d :=
  EuclideanSpace.single i 1

/-- The `i`-th standard orthonormal basis vector of `VecC d`. -/
noncomputable def stdBasisC {d : ℕ} (i : Fin d) : VecC d :=
  EuclideanSpace.single i 1

/-- Real-to-complex isometric embedding `Vec d →ₗᵢ[ℝ] VecC d`. -/
noncomputable def vecToComplex (d : ℕ) : Vec d →ₗᵢ[ℝ] VecC d where
  toFun v := (WithLp.equiv 2 (Fin d → ℂ)).symm (fun i => (v i : ℂ))
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.norm_real]

@[simp]
lemma vecToComplex_apply {d : ℕ} (v : Vec d) (i : Fin d) :
    vecToComplex d v i = (v i : ℂ) := rfl

@[simp]
lemma stdBasis_apply {d : ℕ} (i j : Fin d) :
    stdBasis i j = if j = i then 1 else 0 := by
  simp [stdBasis]

@[simp]
lemma stdBasisC_apply {d : ℕ} (i j : Fin d) :
    stdBasisC i j = if j = i then 1 else 0 := by
  simp [stdBasisC]

@[simp]
lemma stdBasis_self {d : ℕ} (i : Fin d) : stdBasis i i = 1 := by simp

@[simp]
lemma norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis]

lemma orthonormal_stdBasis (d : ℕ) : Orthonormal ℝ (stdBasis (d := d)) := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
  have heq : (⇑(EuclideanSpace.basisFun (Fin d) ℝ) : Fin d → Vec d) = stdBasis := by
    ext i j
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rwa [heq] at h

@[simp]
lemma inner_stdBasis_right {d : ℕ} (x : Vec d) (i : Fin d) :
    ⟪x, stdBasis i⟫_ℝ = x i := by
  simpa [stdBasis, EuclideanSpace.basisFun_apply] using
    EuclideanSpace.inner_basisFun_real (Fin d) x i

@[simp]
lemma inner_stdBasis_left {d : ℕ} (i : Fin d) (x : Vec d) :
    ⟪stdBasis i, x⟫_ℝ = x i := by
  rw [real_inner_comm, inner_stdBasis_right]

lemma vec_eq_sum_stdBasis {d : ℕ} (x : Vec d) :
    x = ∑ i : Fin d, x i • stdBasis i := by
  ext j
  simp [Finset.sum_apply, stdBasis_apply]

@[simp]
lemma norm_sq_vec {d : ℕ} (x : Vec d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

@[simp]
lemma norm_sq_vecC {d : ℕ} (x : VecC d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq x

/-- Open axis-aligned box `∏ i, (a i, b i)` in `Vec d`. -/
def openBox {d : ℕ} (a b : Fin d → ℝ) : Set (Vec d) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

/-- Closed axis-aligned box `∏ i, [a i, b i]` in `Vec d`. -/
def closedBox {d : ℕ} (a b : Fin d → ℝ) : Set (Vec d) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Open cube in `Vec d` with center `c` and side length `s`. -/
def openCubeD {d : ℕ} (c : Vec d) (s : ℝ) : Set (Vec d) :=
  openBox (fun i => c i - s / 2) (fun i => c i + s / 2)

/-- Open cube `(0, s)^d` in `Vec d`. -/
def openOriginCubeD {d : ℕ} (s : ℝ) : Set (Vec d) :=
  openBox (fun _ => 0) (fun _ => s)

/-- Open cube in `ℝ³` with center `c` and side length `s`. -/
def openCube (c : Vec3) (s : ℝ) : Set Vec3 :=
  openCubeD c s

/-- Open cube `(0, s)³` in `ℝ³`. -/
def openOriginCube (s : ℝ) : Set Vec3 :=
  openOriginCubeD s

lemma mem_openBox {d : ℕ} {a b : Fin d → ℝ} {x : Vec d} :
    x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i := Iff.rfl

lemma mem_closedBox {d : ℕ} {a b : Fin d → ℝ} {x : Vec d} :
    x ∈ closedBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

lemma openBox_subset_closedBox {d : ℕ} (a b : Fin d → ℝ) :
    openBox a b ⊆ closedBox a b :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

lemma openBox_eq_preimage_pi {d : ℕ} (a b : Fin d → ℝ) :
    openBox a b = (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun i => Set.Ioo (a i) (b i)) := by
  ext x; simp [openBox]

lemma closedBox_eq_preimage_pi {d : ℕ} (a b : Fin d → ℝ) :
    closedBox a b = (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun i => Set.Icc (a i) (b i)) := by
  ext x; simp [closedBox, Pi.le_def, forall_and]

lemma isOpen_openBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBox a b) := by
  rw [openBox_eq_preimage_pi]
  exact (isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))

lemma isClosed_closedBox {d : ℕ} (a b : Fin d → ℝ) : IsClosed (closedBox a b) := by
  rw [closedBox_eq_preimage_pi]
  exact (isClosed_set_pi fun i _ => isClosed_Icc).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))

lemma isCompact_closedBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (closedBox a b) := by
  have hpi : IsCompact (Set.univ.pi (fun i => Set.Icc (a i) (b i))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have heq : closedBox a b =
      (WithLp.toLp (p := 2) (V := Fin d → ℝ)) '' Set.univ.pi (fun i => Set.Icc (a i) (b i)) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
  rw [heq]
  exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

lemma measurableSet_openBox {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (openBox a b) :=
  (isOpen_openBox a b).measurableSet

lemma measurableSet_closedBox {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (closedBox a b) :=
  (isClosed_closedBox a b).measurableSet

lemma isOpen_openCubeD {d : ℕ} (c : Vec d) (s : ℝ) : IsOpen (openCubeD c s) :=
  isOpen_openBox _ _

lemma isOpen_openOriginCubeD {d : ℕ} (s : ℝ) : IsOpen (openOriginCubeD (d := d) s) :=
  isOpen_openBox _ _

lemma isOpen_openCube (c : Vec3) (s : ℝ) : IsOpen (openCube c s) :=
  isOpen_openCubeD c s

lemma isOpen_openOriginCube (s : ℝ) : IsOpen (openOriginCube s) :=
  isOpen_openOriginCubeD s

lemma measurableSet_openCube (c : Vec3) (s : ℝ) : MeasurableSet (openCube c s) :=
  (isOpen_openCube c s).measurableSet

lemma measurableSet_openOriginCube (s : ℝ) : MeasurableSet (openOriginCube s) :=
  (isOpen_openOriginCube s).measurableSet

lemma volume_openBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (openBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [openBox_eq_preimage_pi]
  have hmeas : MeasurableSet (Set.univ.pi fun i => Set.Ioo (a i) (b i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => Real.volume_Ioo

lemma volume_closedBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (closedBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [closedBox_eq_preimage_pi]
  have hmeas : MeasurableSet (Set.univ.pi fun i => Set.Icc (a i) (b i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => Real.volume_Icc

lemma volume_openCubeD {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 ≤ s) :
    volume (openCubeD c s) = ENNReal.ofReal (s ^ d) := by
  rw [openCubeD, volume_openBox]
  have hsub : ∀ i : Fin d, c i + s / 2 - (c i - s / 2) = s := fun i => by ring
  simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs]

lemma volume_openOriginCubeD {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    volume (openOriginCubeD (d := d) s) = ENNReal.ofReal (s ^ d) := by
  rw [openOriginCubeD, volume_openBox]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs]

lemma volume_openCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    volume (openCube c s) = ENNReal.ofReal (s ^ 3) :=
  volume_openCubeD c hs

lemma volume_openOriginCube {s : ℝ} (hs : 0 ≤ s) :
    volume (openOriginCube s) = ENNReal.ofReal (s ^ 3) :=
  volume_openOriginCubeD hs

lemma volume_openBox_lt_top {d : ℕ} (a b : Fin d → ℝ) :
    volume (openBox a b) < ⊤ := by
  rw [volume_openBox]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

lemma volume_openCube_lt_top (c : Vec3) (s : ℝ) :
    volume (openCube c s) < ⊤ :=
  volume_openBox_lt_top _ _

lemma volume_openOriginCube_lt_top (s : ℝ) :
    volume (openOriginCube s) < ⊤ :=
  volume_openBox_lt_top _ _

/-- Equivalence between `Vec d` and `Fin d → ℝ` as a measure-preserving homeomorphism. -/
noncomputable def vecMeasurableEquivPi (d : ℕ) : Vec d ≃ᵐ (Fin d → ℝ) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).toMeasurableEquiv

lemma measurePreserving_vecMeasurableEquivPi (d : ℕ) :
    MeasurePreserving (vecMeasurableEquivPi d) volume volume :=
  PiLp.volume_preserving_ofLp (Fin d)

lemma measurePreserving_vecMeasurableEquivPi_symm (d : ℕ) :
    MeasurePreserving (vecMeasurableEquivPi d).symm volume volume :=
  PiLp.volume_preserving_toLp (Fin d)

end PauliFierzUV.Foundations.Analysis
