import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Paper II, Part I: The 24-element chiral octahedral group `O ⊂ SO(3)`

Paper II is arXiv:2610.34125. Part I uses rotational averaging in `SO(3)` to eliminate linear
vector expectations (`⟨V⟩_av = 0`, `⟨A(k_μ f)⟩_av = 0`) and to isotropize quadratic forms
(`avg (R ε · V) B (R ε · V) = (1/3) ∑_μ V_μ B V_μ`). Averaging over the finite 24-element
chiral octahedral group `O ⊂ SO(3)` gives exact algebraic identities with zero Haar-measure
overhead and without requiring rotational invariance of an approximate ground state.

We parametrize `OctElem ≃ Equiv.Perm (Fin 3) × Bool × Bool`: for `(π, b₀, b₁)`, the matrix
`octMat g` acts by `(octApplyFun g v) i = octSign g i * v (π i)`, where the third sign is chosen
so that `∏ i, octSign g i = (Equiv.Perm.sign π : ℝ)`, ensuring `det (octMat g) = 1`.
-/

open scoped BigOperators Matrix RealInnerProductSpace

namespace PauliFierzUV.PaperII.PartI

/-- Index type for the 24 elements of the chiral octahedral group `O ⊂ SO(3)`:
a permutation `π ∈ S₃` and two independent signs `(b₀, b₁)`, with the third sign fixed by
`det = +1`. -/
abbrev OctElem := Equiv.Perm (Fin 3) × Bool × Bool

lemma card_octElem : Fintype.card OctElem = 24 := by
  simp [OctElem, Fintype.card_perm, Nat.factorial]

/-- Auxiliary sign `±1` from a `Bool`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_abs (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

lemma sum_boolSign : ∑ b : Bool, boolSign b = 0 := by
  simp [boolSign]

/-- The real sign vector `s ∈ {±1}³` associated with `g = (π, b₀, b₁)` such that
`s 0 * s 1 * s 2 = Equiv.Perm.sign π`. -/
def octSign (g : OctElem) : Fin 3 → ℝ
  | 0 => boolSign g.2.1
  | 1 => boolSign g.2.2
  | 2 => (Equiv.Perm.sign g.1 : ℤ) * boolSign g.2.1 * boolSign g.2.2

lemma perm_sign_cast_sq (π : Equiv.Perm (Fin 3)) : ((Equiv.Perm.sign π : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

lemma octSign_sq (g : OctElem) (i : Fin 3) : octSign g i ^ 2 = 1 := by
  fin_cases i
  · exact boolSign_sq g.2.1
  · exact boolSign_sq g.2.2
  · simp only [octSign, mul_pow, perm_sign_cast_sq, boolSign_sq, mul_one]

lemma octSign_prod (g : OctElem) :
    ∏ i : Fin 3, octSign g i = (Equiv.Perm.sign g.1 : ℤ) := by
  rw [Fin.prod_univ_three]
  simp only [octSign]
  have h1 : boolSign g.2.1 * boolSign g.2.1 = 1 := by
    rw [← sq]; exact boolSign_sq g.2.1
  have h2 : boolSign g.2.2 * boolSign g.2.2 = 1 := by
    rw [← sq]; exact boolSign_sq g.2.2
  calc
    boolSign g.2.1 * boolSign g.2.2 *
        ((Equiv.Perm.sign g.1 : ℤ) * boolSign g.2.1 * boolSign g.2.2)
        = (Equiv.Perm.sign g.1 : ℤ) * (boolSign g.2.1 * boolSign g.2.1) *
            (boolSign g.2.2 * boolSign g.2.2) := by ring
    _ = (Equiv.Perm.sign g.1 : ℤ) := by rw [h1, h2, mul_one, mul_one]

/-- The `3 × 3` real matrix of `g ∈ O`: `(octMat g) i j = octSign g i` if `j = g.1 i`, else `0`. -/
def octMat (g : OctElem) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = g.1 i then octSign g i else 0

/-- Direct coordinate action of `g ∈ O` on `Fin 3 → ℝ`. -/
def octApplyFun (g : OctElem) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => octSign g i * v (g.1 i)

lemma octMat_mulVec (g : OctElem) (v : Fin 3 → ℝ) :
    (octMat g).mulVec v = octApplyFun g v := by
  ext i
  simp [octMat, octApplyFun, Matrix.mulVec, dotProduct]

lemma octMat_mul_transpose (g : OctElem) : octMat g * (octMat g)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, octMat, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (g.1 j)]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, octSign_sq]
  · have hne : g.1 j ≠ g.1 i := fun h => hij (g.1.injective h).symm
    simp [hij, hne]

lemma octMat_transpose_mul (g : OctElem) : (octMat g)ᵀ * octMat g = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, octMat, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  have hrew : ∀ k : Fin 3,
      (if i = g.1 k then if j = g.1 k then octSign g k * octSign g k else 0 else 0) =
      if k = g.1.symm i then if j = i then 1 else 0 else 0 := by
    intro k
    by_cases hk : k = g.1.symm i
    · subst hk
      simp only [Equiv.apply_symm_apply, ↓reduceIte, ← sq, octSign_sq]
    · have hne : i ≠ g.1 k := fun h => hk ((g.1.eq_symm_apply).2 h.symm)
      simp [hk, hne]
  have hsum : (∑ k : Fin 3,
      if j = g.1 k then if i = g.1 k then octSign g k * octSign g k else 0 else 0) =
      ∑ k : Fin 3, if k = g.1.symm i then if j = i then 1 else 0 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hrew k]
    by_cases h1 : i = g.1 k <;> by_cases h2 : j = g.1 k <;> simp [h1, h2]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (g.1.symm i)]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Every element of the chiral octahedral group has determinant `+1` (`O ⊂ SO(3)`). -/
theorem octMat_det (g : OctElem) : (octMat g).det = 1 := by
  rw [Matrix.det_apply]
  have hsingle : ∀ σ : Equiv.Perm (Fin 3), σ ≠ g.1⁻¹ →
      Equiv.Perm.sign σ • (∏ i : Fin 3, octMat g (σ i) i) = 0 := by
    intro σ hσ
    have hex : ∃ i : Fin 3, i ≠ g.1 (σ i) := by
      by_contra hall
      push Not at hall
      apply hσ
      ext i
      have hi : σ i = g.1.symm i := (g.1.eq_symm_apply).2 (hall i).symm
      exact congrArg Fin.val hi
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : octMat g (σ i₀) i₀ = 0 := by
      simp [octMat, hi₀]
    have hprod : ∏ i : Fin 3, octMat g (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    rw [hprod, smul_zero]
  rw [Finset.sum_eq_single g.1⁻¹ (fun σ _ hσ => hsingle σ hσ)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hterm : ∀ i : Fin 3, octMat g (g.1⁻¹ i) i = octSign g (g.1⁻¹ i) := by
    intro i
    simp [octMat]
  simp only [hterm, Equiv.prod_comp g.1⁻¹ (octSign g), octSign_prod, map_inv, Units.smul_def,
    zsmul_eq_mul]
  rw [show (((Equiv.Perm.sign g.1)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign g.1 : ℤ) by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h | h <;> simp [h]]
  rw [← sq]
  exact perm_sign_cast_sq g.1

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin 3)` induced by `g ∈ O`. -/
noncomputable def octLinearIsometryEquiv (g : OctElem) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (octApplyFun g (WithLp.equiv 2 _ v))
  map_add' v w := by
    ext i; simp [octApplyFun, mul_add]
  map_smul' c v := by
    ext i; simp [octApplyFun]; ring
  invFun v := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (fun j => octSign g (g.1.symm j) * (WithLp.equiv 2 _ v) (g.1.symm j))
  left_inv v := by
    ext j
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, octApplyFun, Equiv.apply_symm_apply]
    have hsq : octSign g (g.1.symm j) * octSign g (g.1.symm j) = 1 := by
      rw [← sq]; exact octSign_sq g (g.1.symm j)
    calc
      octSign g (g.1.symm j) * (octSign g (g.1.symm j) * v.ofLp j)
          = (octSign g (g.1.symm j) * octSign g (g.1.symm j)) * v.ofLp j := by ring
      _ = v.ofLp j := by rw [hsq, one_mul]
  right_inv v := by
    ext i
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, octApplyFun, Equiv.symm_apply_apply]
    have hsq : octSign g i * octSign g i = 1 := by rw [← sq]; exact octSign_sq g i
    calc
      octSign g i * (octSign g i * v.ofLp i) = (octSign g i * octSign g i) * v.ofLp i := by ring
      _ = v.ofLp i := by rw [hsq, one_mul]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp g.1 (fun k => ‖v.ofLp k‖ ^ 2))
    change ‖octSign g i * v.ofLp (g.1 i)‖ ^ 2 = ‖v.ofLp (g.1 i)‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, octSign_sq, one_mul]

@[simp]
lemma octLinearIsometryEquiv_apply (g : OctElem) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (octLinearIsometryEquiv g v).ofLp i = octSign g i * v.ofLp (g.1 i) := rfl

lemma octLinearIsometryEquiv_measurePreserving (g : OctElem) :
    MeasureTheory.MeasurePreserving (octLinearIsometryEquiv g)
      MeasureTheory.volume MeasureTheory.volume :=
  (octLinearIsometryEquiv g).measurePreserving

/-! ### Exact first- and second-moment averaging identities over the 24-element group `O` -/

lemma sum_bool_octSign (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    ∑ b : Bool × Bool, octSign (π, b) i = 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases i
  · simp [octSign, boolSign]
  · simp [octSign, boolSign]
  · simp [octSign, boolSign]

lemma sum_bool_octSign_mul_of_ne (π : Equiv.Perm (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    ∑ b : Bool × Bool, octSign (π, b) i * octSign (π, b) j = 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> simp_all [octSign, boolSign]

/-- **First-moment cancellation**: summing `R v` over the 24 octahedral rotations gives `0`. -/
theorem sum_octApplyFun (v : Fin 3 → ℝ) :
    ∑ g : OctElem, octApplyFun g v = 0 := by
  ext i
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [octApplyFun, Pi.zero_apply]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [← Finset.sum_mul, sum_bool_octSign π i, zero_mul]

/-- **First-moment cancellation** on `EuclideanSpace ℝ (Fin 3)`. -/
theorem sum_octLinearIsometryEquiv (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ g : OctElem, octLinearIsometryEquiv g v = 0 := by
  ext i
  have h := congr_fun (sum_octApplyFun (fun k => v.ofLp k)) i
  simpa [WithLp.ofLp_sum, octLinearIsometryEquiv_apply, octApplyFun, Finset.sum_apply] using h

/-- For fixed `i : Fin 3`, summing `f (π i)` over `π ∈ S₃` equals `2 * ∑ k, f k`. -/
lemma sum_perm_apply_fin3 (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ π : Equiv.Perm (Fin 3), f (π i) = 2 * ∑ k : Fin 3, f k := by
  have hfib : ∑ π : Equiv.Perm (Fin 3), f (π i) =
      ∑ k : Fin 3, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 3) => π i = k), f k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin 3) => π i)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun π hπ => ?_
    rw [(Finset.mem_filter.1 hπ).2]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun π : Equiv.Perm (Fin 3) => π i = k)).card = 2 := by
    fin_cases i <;> fin_cases k <;> decide
  exact_mod_cast hcard

/-- **Second-moment isotropy**: summing `(R v)_i (R v)_j` over the 24 octahedral rotations gives
`8 (∑_k v_k²) δ_{ij}` (i.e. average `(1/3) ‖v‖² δ_{ij}`). -/
theorem sum_octApplyFun_mul (v : Fin 3 → ℝ) (i j : Fin 3) :
    ∑ g : OctElem, octApplyFun g v i * octApplyFun g v j =
      if i = j then 8 * ∑ k : Fin 3, (v k) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, octApplyFun]
    have hinner : ∀ π : Equiv.Perm (Fin 3),
        ∑ b : Bool × Bool, (octSign (π, b) i * v (π i)) * (octSign (π, b) i * v (π i)) =
          4 * (v (π i)) ^ 2 := by
      intro π
      have hterm : ∀ b : Bool × Bool,
          (octSign (π, b) i * v (π i)) * (octSign (π, b) i * v (π i)) = (v (π i)) ^ 2 := by
        intro b
        calc
          (octSign (π, b) i * v (π i)) * (octSign (π, b) i * v (π i))
              = octSign (π, b) i ^ 2 * (v (π i)) ^ 2 := by ring
          _ = (v (π i)) ^ 2 := by rw [octSign_sq, one_mul]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul]
      norm_num
    simp only [hinner, ← Finset.mul_sum]
    rw [sum_perm_apply_fin3 i (fun k => (v k) ^ 2)]
    ring
  · simp only [hij, ↓reduceIte, octApplyFun]
    refine Finset.sum_eq_zero fun π _ => ?_
    have hrew : ∀ b : Bool × Bool,
        (octSign (π, b) i * v (π i)) * (octSign (π, b) j * v (π j)) =
          (octSign (π, b) i * octSign (π, b) j) * (v (π i) * v (π j)) := fun _ => by ring
    simp only [hrew, ← Finset.sum_mul, sum_bool_octSign_mul_of_ne π hij, zero_mul]

/-- Bilinear isotropic averaging over `O`:
for any `B : Fin 3 → Fin 3 → ℝ` and any vector `v : Fin 3 → ℝ`,
`(1/24) ∑_{g ∈ O} ∑_{i, j} (R v)_i (R v)_j B i j = (1/3) (∑_k v_k²) (∑_i B i i)`. -/
theorem avg_octApplyFun_quadratic (v : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ) :
    (1 / 24 : ℝ) * ∑ g : OctElem, ∑ i : Fin 3, ∑ j : Fin 3,
        octApplyFun g v i * octApplyFun g v j * B i j =
      (1 / 3 : ℝ) * (∑ k : Fin 3, (v k) ^ 2) * ∑ i : Fin 3, B i i := by
  have hswap : ∑ g : OctElem, ∑ i : Fin 3, ∑ j : Fin 3,
        octApplyFun g v i * octApplyFun g v j * B i j =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ g : OctElem, octApplyFun g v i * octApplyFun g v j) * B i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  rw [hswap]
  simp only [sum_octApplyFun_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

/-- Complexified coordinate action of `g ∈ O` on `EuclideanSpace ℂ (Fin 3)` (for transverse photon
vector fields `k ↦ R (f (R⁻¹ k))`). -/
noncomputable def octComplexLinearIsometryEquiv (g : OctElem) :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun v := (WithLp.equiv 2 (Fin 3 → ℂ)).symm
    (fun i => (octSign g i : ℂ) * (WithLp.equiv 2 _ v) (g.1 i))
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring
  invFun v := (WithLp.equiv 2 (Fin 3 → ℂ)).symm
    (fun j => (octSign g (g.1.symm j) : ℂ) * (WithLp.equiv 2 _ v) (g.1.symm j))
  left_inv v := by
    ext j
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, Equiv.apply_symm_apply]
    have hsq : (octSign g (g.1.symm j) : ℂ) * (octSign g (g.1.symm j) : ℂ) = 1 := by
      exact_mod_cast
        (by rw [← sq]; exact octSign_sq g (g.1.symm j) :
          octSign g (g.1.symm j) * octSign g (g.1.symm j) = 1)
    calc
      (octSign g (g.1.symm j) : ℂ) * ((octSign g (g.1.symm j) : ℂ) * v.ofLp j)
          = ((octSign g (g.1.symm j) : ℂ) * (octSign g (g.1.symm j) : ℂ)) * v.ofLp j := by ring
      _ = v.ofLp j := by rw [hsq, one_mul]
  right_inv v := by
    ext i
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, Equiv.symm_apply_apply]
    have hsq : (octSign g i : ℂ) * (octSign g i : ℂ) = 1 := by
      exact_mod_cast (by rw [← sq]; exact octSign_sq g i : octSign g i * octSign g i = 1)
    calc
      (octSign g i : ℂ) * ((octSign g i : ℂ) * v.ofLp i)
          = ((octSign g i : ℂ) * (octSign g i : ℂ)) * v.ofLp i := by ring
      _ = v.ofLp i := by rw [hsq, one_mul]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp g.1 (fun k => ‖v.ofLp k‖ ^ 2))
    change ‖(octSign g i : ℂ) * v.ofLp (g.1 i)‖ ^ 2 = ‖v.ofLp (g.1 i)‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, octSign_sq, one_mul]

@[simp]
lemma octComplexLinearIsometryEquiv_apply (g : OctElem) (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (octComplexLinearIsometryEquiv g v).ofLp i = (octSign g i : ℂ) * v.ofLp (g.1 i) := rfl

/-- Transversality preservation: `(R k) · (R v) = k · v` for `k ∈ ℝ³` and `v ∈ ℂ³`. -/
lemma oct_preserves_dot (g : OctElem) (k : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℂ (Fin 3)) :
    ∑ i : Fin 3, ((octLinearIsometryEquiv g k).ofLp i : ℂ) *
        (octComplexLinearIsometryEquiv g v).ofLp i =
      ∑ j : Fin 3, (k.ofLp j : ℂ) * v.ofLp j := by
  have hterm : ∀ i : Fin 3,
      ((octLinearIsometryEquiv g k).ofLp i : ℂ) *
        (octComplexLinearIsometryEquiv g v).ofLp i =
      (k.ofLp (g.1 i) : ℂ) * v.ofLp (g.1 i) := by
    intro i
    simp only [octLinearIsometryEquiv_apply, octComplexLinearIsometryEquiv_apply, Complex.ofReal_mul]
    have hsq : (octSign g i : ℂ) * (octSign g i : ℂ) = 1 := by
      exact_mod_cast (by rw [← sq]; exact octSign_sq g i : octSign g i * octSign g i = 1)
    calc
      (octSign g i : ℂ) * (k.ofLp (g.1 i) : ℂ) * ((octSign g i : ℂ) * v.ofLp (g.1 i))
          = ((octSign g i : ℂ) * (octSign g i : ℂ)) * ((k.ofLp (g.1 i) : ℂ) * v.ofLp (g.1 i)) := by
              ring
      _ = (k.ofLp (g.1 i) : ℂ) * v.ofLp (g.1 i) := by rw [hsq, one_mul]
  simp only [hterm]
  exact Equiv.sum_comp g.1 (fun j => (k.ofLp j : ℂ) * v.ofLp j)

end PauliFierzUV.PaperII.PartI
