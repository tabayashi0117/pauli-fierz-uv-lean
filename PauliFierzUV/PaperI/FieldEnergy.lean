import PauliFierzUV.Foundations.Fock.Bogoliubov.Oscillator
import PauliFierzUV.Foundations.Gaussian.FiniteSchrodinger
import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import PauliFierzUV.PaperI.CoherentBound
import PauliFierzUV.PaperI.ErrorKernel
import PauliFierzUV.PaperI.MatrixTraceBounds

/-!
# Paper I, Section 4.2 (`lem:Efield`, `eq:Efield`, `eq:Efield-upper`): Torus Field Energy

Paper I is arXiv:2610.34122. This module formalizes the finite-mode torus quadratic field-energy
problem on `𝕋_L = (ℝ / L ℤ)³` for every `L ≥ 1` with the exact ball mode set
`TorusModeIdx L := torusBallModes L × Fin 3`:

1. **Torus one-photon space, conjugation, frequency, and `cos`/`sin` real pairing**:
   - `TorusPhotonSpace L := EuclideanSpace ℂ (torusBallModes L × Fin 3)`,
   - Conjugation `(torusConj L v)(m, j) = conj (v (-m, j))`,
   - Diagonal frequency `torusFreqOp L` with entries `ω_L(m, j) = ‖torusWavevec L m‖ = (2π/L) ‖intVec m‖`,
   - Explicit `cos`/`sin` unitary `torusCosSinUnitary L` pairing `{m, -m}` into a `J`-real
     orthonormal basis `torusRealBasis L` in which `torusFreqOp L` remains diagonal.
2. **Torus field operator & exact oscillator unitary equivalence (`eq:Efield`)**:
   - `J`-real field vectors `torusFieldVec L x i (m, j) = ErrorKernel.derivTorusCoeff L 0 x m i j`,
   - Closed quadratic form `torusFieldForm` and self-adjoint Hamiltonian `torusFieldOp` for
     `dΓ(ω_L) + g ∫ ρ(x) |A^L(x)|² dx`,
   - Exact unitary equivalence `torusFieldOp_eq_conjUnitary_oscillatorOp` with
     `Oscillator.oscillatorOp` (`C_ρ = 2 g S_L M_ρ S_L†` in the real basis), yielding
     `inf σ(H_field^{𝕋_L}(ρ)) = ½ Tr((ω_L² + C_ρ)^{1/2} - ω_L)`.
3. **Hansen/trace upper bound matching `CoherentBound.torusModeEval L` (`eq:Efield-upper`)**:
   - Exact operator identity `V_L (realMatCLM C_{φ²}) V_L† = 2 g (TLφ ∘L TLφ†)` for
     `TLφ = (torusModeEval L).comp (coherentMulOp P)` whenever `2 R < L`,
   - `inf σ(H_field^{𝕋_L}(φ²)) ≤ (1/2) √(2 g) (opTrace bL (opSqrt (TLφ ∘L TLφ†))).toReal`,
   - Direct `limsup` corollaries wiring `paperI_proposition_4_3_b` and
     `paperI_remark_4_5_upper_rate_b`.
4. **Torus Q-space representation bridge**:
   - For every finite `J`-real Hilbert basis `b` of `TorusPhotonSpace L`, exact identification of
     `conjUnitaryForm (wisEquiv (torusConj L) b hb) (torusFieldForm ...)` with the Q-space form
     `q_{dΓ(ω_L)} + scalarMulForm (fun q => g ∫ ρ(x) |A^L_q(x)|² dx)` and equality of `formInf`
     with `infSpectrum (torusFieldOp ...).toPMap`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### Section 1: Torus Ball Mode Space, Conjugation, Frequency, and `cos`/`sin` Real Pairing -/

section TorusModeSpace

/-- Exact torus ball mode index set `(m, j) ∈ torusBallModes L × Fin 3`. -/
abbrev TorusModeIdx (L : ℕ) : Type := torusBallModes L × Fin 3

/-- One-photon Hilbert space `EuclideanSpace ℂ (torusBallModes L × Fin 3)` on `𝕋_L`. -/
abbrev TorusPhotonSpace (L : ℕ) : Type := EuclideanSpace ℂ (TorusModeIdx L)

/-- Number of real/complex one-photon modes `3 N_L`. -/
def torusBallDim (L : ℕ) : ℕ := Fintype.card (TorusModeIdx L)

/-- Canonical equivalence `TorusModeIdx L ≃ Fin (torusBallDim L)` for finite-matrix oscillator
interfacing. -/
def torusModeEquivFin (L : ℕ) : TorusModeIdx L ≃ Fin (torusBallDim L) :=
  Fintype.equivFin (TorusModeIdx L)

lemma torusWavevec_eq_torusLatticeWaveVec (L : ℕ) (m : Fin 3 → ℤ) :
    torusWavevec L m = torusLatticeWaveVec L m := by
  ext i
  simp [torusWavevec, torusLatticeWaveVec]

lemma torusWavevec_neg (L : ℕ) (m : Fin 3 → ℤ) :
    torusWavevec L (-m) = -torusWavevec L m := by
  rw [torusWavevec_eq_torusLatticeWaveVec, torusWavevec_eq_torusLatticeWaveVec,
    torusLatticeWaveVec, torusLatticeWaveVec, intVec_neg, smul_neg]

lemma neg_mem_torusBallModes {L : ℕ} {m : Fin 3 → ℤ} (hm : m ∈ torusBallModes L) :
    -m ∈ torusBallModes L := by
  rw [mem_torusBallModes] at hm ⊢
  exact ⟨neg_ne_zero.mpr hm.1, by rw [intVec_neg, norm_neg]; exact hm.2⟩

/-- Negation involution `m ↦ -m` on `torusBallModes L`. -/
def negTorusBallMode {L : ℕ} (m : torusBallModes L) : torusBallModes L :=
  ⟨-m.1, neg_mem_torusBallModes m.2⟩

@[simp]
lemma negTorusBallMode_val {L : ℕ} (m : torusBallModes L) :
    (negTorusBallMode m).1 = -m.1 := rfl

@[simp]
lemma negTorusBallMode_neg {L : ℕ} (m : torusBallModes L) :
    negTorusBallMode (negTorusBallMode m) = m := by
  ext i; simp [negTorusBallMode]

private lemma euclideanSingle_apply {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (c : ℂ) :
    (EuclideanSpace.single i c : EuclideanSpace ℂ α) j = if j = i then c else 0 := by
  change (Pi.single i c : α → ℂ) j = _
  simp [Pi.single_apply]

lemma negTorusBallMode_ne_self {L : ℕ} (m : torusBallModes L) :
    negTorusBallMode m ≠ m := by
  intro h
  have hm0 : m.1 ≠ 0 := (mem_torusBallModes.mp m.2).1
  apply hm0
  funext i
  have hi : -m.1 i = m.1 i := congrFun (congrArg Subtype.val h) i
  simp only [Pi.zero_apply]
  omega

lemma negTorusBallMode_injective {L : ℕ} :
    Function.Injective (negTorusBallMode (L := L)) :=
  Function.Involutive.injective negTorusBallMode_neg

/-- Exact equality of `TorusGeometry.torusBallModes L` and `(ballLatticeAll L).erase 0` for `L ≥ 1`. -/
lemma torusBallModes_eq_ballLatticeAll_erase {L : ℕ} (hL : 1 ≤ L) :
    torusBallModes L = (ballLatticeAll L).erase 0 := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpi := pi_pos
  ext m
  rw [mem_torusBallModes, Finset.mem_erase, mem_ballLatticeAll_iff_norm_lt_pi hL,
    torusWavevec_eq_torusLatticeWaveVec, torusLatticeWaveVec, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * π / (L : ℝ))]
  constructor
  · rintro ⟨hne, hlt⟩
    refine ⟨hne, ?_⟩
    calc (2 * π / (L : ℝ)) * ‖intVec m‖
        < (2 * π / (L : ℝ)) * ((L : ℝ) / 2) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = π := by field_simp [hLr.ne']
  · rintro ⟨hne, hlt⟩
    refine ⟨hne, ?_⟩
    have hmul : (2 * π / (L : ℝ)) * ‖intVec m‖ < (2 * π / (L : ℝ)) * ((L : ℝ) / 2) := by
      have hEq : (2 * π / (L : ℝ)) * ((L : ℝ) / 2) = π := by field_simp [hLr.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)

lemma norm_torusWavevec_pos_of_mem {L : ℕ} (hL : 1 ≤ L) {m : Fin 3 → ℤ}
    (hm : m ∈ torusBallModes L) : 0 < ‖torusWavevec L m‖ := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpi := pi_pos
  have hm0 : m ≠ 0 := (mem_torusBallModes.mp hm).1
  rw [torusWavevec_eq_torusLatticeWaveVec, torusLatticeWaveVec, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * π / (L : ℝ))]
  have hnorm : 0 < ‖intVec m‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hm0 (intVec_injective (by rwa [intVec_zero]))
  positivity

lemma torusWavevec_ne_zero_of_mem {L : ℕ} (hL : 1 ≤ L) {m : Fin 3 → ℤ}
    (hm : m ∈ torusBallModes L) : torusWavevec L m ≠ 0 :=
  norm_pos_iff.mp (norm_torusWavevec_pos_of_mem hL hm)

/-- Real-field conjugation on `TorusPhotonSpace L`: `(J_L v)(m, j) = conj (v (-m, j))`. -/
def torusConj (L : ℕ) : Conjugation (TorusPhotonSpace L) where
  toEquiv :=
    { toFun := fun v =>
        (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          starRingEnd ℂ (v (negTorusBallMode p.1, p.2))
      invFun := fun v =>
        (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          starRingEnd ℂ (v (negTorusBallMode p.1, p.2))
      left_inv := fun v => by
        ext p
        change starRingEnd ℂ (starRingEnd ℂ (v (negTorusBallMode (negTorusBallMode p.1), p.2))) = v p
        rw [negTorusBallMode_neg, starRingEnd_self_apply]
      right_inv := fun v => by
        ext p
        change starRingEnd ℂ (starRingEnd ℂ (v (negTorusBallMode (negTorusBallMode p.1), p.2))) = v p
        rw [negTorusBallMode_neg, starRingEnd_self_apply]
      map_add' := fun u v => by
        ext p
        change starRingEnd ℂ (u (negTorusBallMode p.1, p.2) + v (negTorusBallMode p.1, p.2)) = _
        rw [map_add]; rfl
      map_smul' := fun c v => by
        ext p
        change starRingEnd ℂ (c * v (negTorusBallMode p.1, p.2)) = _
        rw [map_mul]; rfl
      norm_map' := fun v => by
        change ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
          starRingEnd ℂ (v (negTorusBallMode p.1, p.2)))‖ = ‖v‖
        have hsq : ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
            starRingEnd ℂ (v (negTorusBallMode p.1, p.2)))‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          let e : TorusModeIdx L ≃ TorusModeIdx L :=
            { toFun := fun p => (negTorusBallMode p.1, p.2)
              invFun := fun p => (negTorusBallMode p.1, p.2)
              left_inv := fun p => Prod.ext (negTorusBallMode_neg p.1) rfl
              right_inv := fun p => Prod.ext (negTorusBallMode_neg p.1) rfl }
          refine Fintype.sum_equiv e _ _ fun p => ?_
          change ‖starRingEnd ℂ (v (e p))‖ ^ 2 = ‖v (e p)‖ ^ 2
          rw [Complex.norm_conj]
        nlinarith [norm_nonneg ((WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          starRingEnd ℂ (v (negTorusBallMode p.1, p.2))), norm_nonneg v] }
  involutive := fun v => by
    ext p
    change starRingEnd ℂ (starRingEnd ℂ (v (negTorusBallMode (negTorusBallMode p.1), p.2))) = v p
    rw [negTorusBallMode_neg, starRingEnd_self_apply]

@[simp]
lemma torusConj_apply {L : ℕ} (v : TorusPhotonSpace L) (p : TorusModeIdx L) :
    (torusConj L).toEquiv v p = starRingEnd ℂ (v (negTorusBallMode p.1, p.2)) := rfl

/-- Strictly lexicographically positive half-space indicator on `ℤ³ \ {0}`. -/
def isPosIntVec3 (m : Fin 3 → ℤ) : Bool :=
  decide (0 < m 0 ∨ (m 0 = 0 ∧ (0 < m 1 ∨ (m 1 = 0 ∧ 0 < m 2))))

lemma isPosIntVec3_neg {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    isPosIntVec3 (-m) = !isPosIntVec3 m := by
  unfold isPosIntVec3
  have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hm
    funext i
    fin_cases i <;> simp [hall]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  simp only [Pi.neg_apply]
  omega

lemma isPosIntVec3_neg_torusBallMode {L : ℕ} (m : torusBallModes L) :
    isPosIntVec3 (negTorusBallMode m).1 = !isPosIntVec3 m.1 :=
  isPosIntVec3_neg (mem_torusBallModes.mp m.2).1

/-- Explicit `cos`/`sin` unitary on `TorusPhotonSpace L` pairing each `{m, -m}` into a
`(torusConj L)`-real orthonormal basis while leaving every even diagonal multiplier (in particular
`ω_L(m, j) = |κ_m|`) completely unchanged. -/
def torusCosSinUnitary (L : ℕ) : TorusPhotonSpace L ≃ₗᵢ[ℂ] TorusPhotonSpace L where
  toFun v :=
    (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
      if isPosIntVec3 p.1.1 then
        ((Real.sqrt 2 : ℂ)⁻¹) * (v p + Complex.I * v (negTorusBallMode p.1, p.2))
      else
        ((Real.sqrt 2 : ℂ)⁻¹) * (v (negTorusBallMode p.1, p.2) - Complex.I * v p)
  invFun w :=
    (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
      if isPosIntVec3 p.1.1 then
        ((Real.sqrt 2 : ℂ)⁻¹) * (w p + w (negTorusBallMode p.1, p.2))
      else
        ((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (w p - w (negTorusBallMode p.1, p.2)))
  left_inv v := by
    ext p
    have hneg : isPosIntVec3 (negTorusBallMode p.1).1 = !isPosIntVec3 p.1.1 :=
      isPosIntVec3_neg_torusBallMode p.1
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only
    simp only [WithLp.equiv_symm_apply]
    cases hpos : isPosIntVec3 p.1.1
    · rw [hneg, hpos]
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, negTorusBallMode_neg]
      linear_combination (2 : ℂ) * v p * hsq +
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (-(2 : ℂ) * v p) * hI2
    · rw [hneg, hpos]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, negTorusBallMode_neg]
      linear_combination (2 : ℂ) * v p * hsq
  right_inv w := by
    ext p
    have hneg : isPosIntVec3 (negTorusBallMode p.1).1 = !isPosIntVec3 p.1.1 :=
      isPosIntVec3_neg_torusBallMode p.1
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only
    simp only [WithLp.equiv_symm_apply]
    cases hpos : isPosIntVec3 p.1.1
    · rw [hneg, hpos]
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, negTorusBallMode_neg]
      linear_combination (2 : ℂ) * w p * hsq +
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (w (negTorusBallMode p.1, p.2) - w p) * hI2
    · rw [hneg, hpos]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, negTorusBallMode_neg]
      linear_combination (2 : ℂ) * w p * hsq +
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (w (negTorusBallMode p.1, p.2) - w p) * hI2
  map_add' u v := by
    ext p
    dsimp only
    simp only [WithLp.equiv_symm_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext p
    dsimp only
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' v := by
    change ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
      if isPosIntVec3 p.1.1 then
        ((Real.sqrt 2 : ℂ)⁻¹) * (v p + Complex.I * v (negTorusBallMode p.1, p.2))
      else
        ((Real.sqrt 2 : ℂ)⁻¹) * (v (negTorusBallMode p.1, p.2) - Complex.I * v p))‖ = ‖v‖
    set w : TorusPhotonSpace L :=
      (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
        if isPosIntVec3 p.1.1 then
          ((Real.sqrt 2 : ℂ)⁻¹) * (v p + Complex.I * v (negTorusBallMode p.1, p.2))
        else
          ((Real.sqrt 2 : ℂ)⁻¹) * (v (negTorusBallMode p.1, p.2) - Complex.I * v p)
    suffices hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 by nlinarith [norm_nonneg w, norm_nonneg v]
    let e : TorusModeIdx L ≃ TorusModeIdx L :=
      { toFun := fun p => (negTorusBallMode p.1, p.2)
        invFun := fun p => (negTorusBallMode p.1, p.2)
        left_inv := fun p => Prod.ext (negTorusBallMode_neg p.1) rfl
        right_inv := fun p => Prod.ext (negTorusBallMode_neg p.1) rfl }
    have hpair : ∀ p : TorusModeIdx L,
        ‖w p‖ ^ 2 + ‖w (e p)‖ ^ 2 = ‖v p‖ ^ 2 + ‖v (e p)‖ ^ 2 := by
      intro p
      have hneg : isPosIntVec3 (negTorusBallMode p.1).1 = !isPosIntVec3 p.1.1 :=
        isPosIntVec3_neg_torusBallMode p.1
      have hrt : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          inv_pow, Real.sq_sqrt (by norm_num), one_div]
      have hpar : ∀ a b : ℂ,
          (1 / 2 : ℝ) * ‖a + Complex.I * b‖ ^ 2 + (1 / 2 : ℝ) * ‖a - Complex.I * b‖ ^ 2 =
            ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        intro a b
        have h1 := parallelogram_law_with_norm (𝕜 := ℂ) a (Complex.I * b)
        have hIb : ‖Complex.I * b‖ = ‖b‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        rw [hIb] at h1
        linarith
      cases hpos : isPosIntVec3 p.1.1
      · have hwp : w p = ((Real.sqrt 2 : ℂ)⁻¹) * (v (e p) - Complex.I * v p) := by
          change (if isPosIntVec3 p.1.1 then _ else _) = _
          rw [hpos]; simp [e]
        have hwep : w (e p) = ((Real.sqrt 2 : ℂ)⁻¹) * (v (e p) + Complex.I * v p) := by
          change (if isPosIntVec3 (negTorusBallMode p.1).1 then _ else _) = _
          rw [hneg, hpos]; simp [e]
        rw [hwp, hwep, norm_mul, norm_mul, mul_pow, mul_pow, hrt]
        linarith [hpar (v (e p)) (v p)]
      · have hwp : w p = ((Real.sqrt 2 : ℂ)⁻¹) * (v p + Complex.I * v (e p)) := by
          change (if isPosIntVec3 p.1.1 then _ else _) = _
          rw [hpos]; simp [e]
        have hwep : w (e p) = ((Real.sqrt 2 : ℂ)⁻¹) * (v p - Complex.I * v (e p)) := by
          change (if isPosIntVec3 (negTorusBallMode p.1).1 then _ else _) = _
          rw [hneg, hpos]; simp [e]
        rw [hwp, hwep, norm_mul, norm_mul, mul_pow, mul_pow, hrt]
        exact hpar (v p) (v (e p))
    have hsum_w : 2 * ‖w‖ ^ 2 = ∑ p : TorusModeIdx L, (‖w p‖ ^ 2 + ‖w (e p)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Fintype.sum_equiv e (fun p => ‖w (e p)‖ ^ 2) (fun p => ‖w p‖ ^ 2)
        (fun p => by simp [e]), EuclideanSpace.norm_sq_eq]; ring
    have hsum_v : 2 * ‖v‖ ^ 2 = ∑ p : TorusModeIdx L, (‖v p‖ ^ 2 + ‖v (e p)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Fintype.sum_equiv e (fun p => ‖v (e p)‖ ^ 2) (fun p => ‖v p‖ ^ 2)
        (fun p => by simp [e]), EuclideanSpace.norm_sq_eq]; ring
    have h2 : 2 * ‖w‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
      rw [hsum_w, hsum_v]; exact Finset.sum_congr rfl fun p _ => hpair p
    linarith

lemma torusCosSinUnitary_apply (L : ℕ) (v : TorusPhotonSpace L) (p : TorusModeIdx L) :
    torusCosSinUnitary L v p =
      if isPosIntVec3 p.1.1 then
        ((Real.sqrt 2 : ℂ)⁻¹) * (v p + Complex.I * v (negTorusBallMode p.1, p.2))
      else
        ((Real.sqrt 2 : ℂ)⁻¹) * (v (negTorusBallMode p.1, p.2) - Complex.I * v p) := rfl

lemma torusCosSinUnitary_symm_apply (L : ℕ) (w : TorusPhotonSpace L) (p : TorusModeIdx L) :
    (torusCosSinUnitary L).symm w p =
      if isPosIntVec3 p.1.1 then
        ((Real.sqrt 2 : ℂ)⁻¹) * (w p + w (negTorusBallMode p.1, p.2))
      else
        ((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (w p - w (negTorusBallMode p.1, p.2))) := rfl

/-- `torusCosSinUnitary L` maps coordinatewise conjugation to `torusConj L`. -/
lemma torusCosSinUnitary_conj (L : ℕ) (v : TorusPhotonSpace L) :
    (torusConj L).toEquiv (torusCosSinUnitary L v) =
      torusCosSinUnitary L ((WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p => starRingEnd ℂ (v p)) := by
  ext p
  rw [torusConj_apply, torusCosSinUnitary_apply, torusCosSinUnitary_apply]
  have hneg := isPosIntVec3_neg_torusBallMode p.1
  cases hpos : isPosIntVec3 p.1.1
  · simp only [hpos, hneg, Bool.false_eq_true, Bool.not_false, ↓reduceIte, negTorusBallMode_neg,
      map_mul, map_add, map_inv₀, Complex.conj_ofReal, Complex.conj_I, WithLp.equiv_symm_apply]
    ring
  · simp only [hpos, hneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, negTorusBallMode_neg,
      map_mul, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I, WithLp.equiv_symm_apply]
    ring

/-- Unitary reindexing `EuclideanSpace ℂ (Fin (torusBallDim L)) ≃ₗᵢ[ℂ] TorusPhotonSpace L`
into the `(torusConj L)`-real `cos`/`sin` basis. -/
def torusRealUnitary (L : ℕ) :
    EuclideanSpace ℂ (Fin (torusBallDim L)) ≃ₗᵢ[ℂ] TorusPhotonSpace L :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (torusModeEquivFin L).symm).trans
    (torusCosSinUnitary L)

/-- `(torusConj L)`-real orthonormal Hilbert basis of `TorusPhotonSpace L` indexed by
`TorusModeIdx L`. -/
def torusRealBasis (L : ℕ) : HilbertBasis (TorusModeIdx L) ℂ (TorusPhotonSpace L) :=
  ((EuclideanSpace.basisFun (TorusModeIdx L) ℂ).map (torusCosSinUnitary L)).toHilbertBasis

/-- `(torusConj L)`-real orthonormal Hilbert basis of `TorusPhotonSpace L` indexed by
`Fin (torusBallDim L)`. -/
def torusRealBasisFin (L : ℕ) : HilbertBasis (Fin (torusBallDim L)) ℂ (TorusPhotonSpace L) :=
  ((EuclideanSpace.basisFun (Fin (torusBallDim L)) ℂ).map (torusRealUnitary L)).toHilbertBasis

lemma torusRealUnitary_conj (L : ℕ) (v : EuclideanSpace ℂ (Fin (torusBallDim L))) :
    (torusConj L).toEquiv (torusRealUnitary L v) =
      torusRealUnitary L ((coordConj (torusBallDim L)).toEquiv v) := by
  dsimp only [torusRealUnitary, LinearIsometryEquiv.trans_apply]
  rw [torusCosSinUnitary_conj]
  congr 1

lemma torusRealUnitary_symm_isReal (L : ℕ) {w : TorusPhotonSpace L}
    (hw : (torusConj L).IsReal w) :
    (coordConj (torusBallDim L)).IsReal ((torusRealUnitary L).symm w) := by
  change (coordConj (torusBallDim L)).toEquiv ((torusRealUnitary L).symm w) =
    (torusRealUnitary L).symm w
  apply (torusRealUnitary L).injective
  rw [← torusRealUnitary_conj, LinearIsometryEquiv.apply_symm_apply]
  exact hw

lemma torusRealBasis_isReal (L : ℕ) (p : TorusModeIdx L) :
    (torusConj L).toEquiv (torusRealBasis L p) = torusRealBasis L p := by
  simp only [torusRealBasis, OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.map_apply]
  rw [torusCosSinUnitary_conj]
  congr 1
  ext q
  simp only [EuclideanSpace.basisFun_apply, WithLp.equiv_symm_apply, euclideanSingle_apply]
  by_cases hqp : q = p <;> simp [hqp]

lemma torusRealBasisFin_isReal (L : ℕ) (a : Fin (torusBallDim L)) :
    (torusConj L).toEquiv (torusRealBasisFin L a) = torusRealBasisFin L a := by
  simp only [torusRealBasisFin, OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.map_apply]
  rw [torusRealUnitary_conj]
  congr 1
  ext b
  simp only [coordConj_apply, EuclideanSpace.basisFun_apply, euclideanSingle_apply]
  by_cases hba : b = a <;> simp [hba]

/-- Diagonal one-photon frequency operator `ω_L(m, j) = ‖torusWavevec L m‖` on `TorusPhotonSpace L`. -/
def torusFreqCLM (L : ℕ) : TorusPhotonSpace L →L[ℂ] TorusPhotonSpace L :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          (‖torusWavevec L p.1.1‖ : ℂ) * v p
      map_add' := fun u v => by
        ext p; simp only [WithLp.equiv_symm_apply, PiLp.add_apply]; ring
      map_smul' := fun c v => by
        ext p; simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    (if h : 1 ≤ L then π else 0)
    fun v => by
      change ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
        (‖torusWavevec L p.1.1‖ : ℂ) * v p)‖ ≤ (if 1 ≤ L then π else 0) * ‖v‖
      by_cases hL : 1 ≤ L
      · simp only [hL, ↓reduceIte]
        have hpi := pi_pos
        have hsq : ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
            (‖torusWavevec L p.1.1‖ : ℂ) * v p)‖ ^ 2 ≤ (π * ‖v‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ => ?_
          change ‖(‖torusWavevec L p.1.1‖ : ℂ) * v p‖ ^ 2 ≤ π ^ 2 * ‖v p‖ ^ 2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
          have hlt : ‖torusWavevec L p.1.1‖ < π := by
            rw [torusWavevec_eq_torusLatticeWaveVec]
            exact norm_torusLatticeWaveVec_lt_pi_of_ball hL p.1.2
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (sq_nonneg _)
        nlinarith [norm_nonneg ((WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          (‖torusWavevec L p.1.1‖ : ℂ) * v p), norm_nonneg v,
          mul_nonneg hpi.le (norm_nonneg v)]
      · have hL0 : L = 0 := by omega
        subst hL0
        simp only [hL, ↓reduceIte, zero_mul]
        have hempty : ∀ p : TorusModeIdx 0, False := fun p => by
          have := (mem_torusBallModes.mp p.1.2).2
          simp only [Nat.cast_zero, zero_div] at this
          linarith [norm_nonneg (intVec p.1.1)]
        have hzero : (WithLp.equiv 2 (TorusModeIdx 0 → ℂ)).symm (fun p =>
            (‖torusWavevec 0 p.1.1‖ : ℂ) * v p) = 0 := by
          ext p; exact (hempty p).elim
        rw [hzero, norm_zero]

@[simp]
lemma torusFreqCLM_apply (L : ℕ) (v : TorusPhotonSpace L) (p : TorusModeIdx L) :
    torusFreqCLM L v p = (‖torusWavevec L p.1.1‖ : ℂ) * v p := rfl

lemma torusFreqCLM_isSelfAdjoint (L : ℕ) : IsSelfAdjoint (torusFreqCLM L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ⟪torusFreqCLM L u p, v p⟫_ℂ = ⟪u p, torusFreqCLM L v p⟫_ℂ
  simp only [torusFreqCLM_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma torusFreqCLM_inner_nonneg (L : ℕ) (v : TorusPhotonSpace L) :
    0 ≤ (⟪v, torusFreqCLM L v⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  simp only [torusFreqCLM_apply, RCLike.inner_apply]
  have hmul : (‖torusWavevec L p.1.1‖ : ℂ) * v p * starRingEnd ℂ (v p) =
      ((‖torusWavevec L p.1.1‖ * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]
  positivity

/-- Self-adjoint one-photon frequency operator `ω_L` on `TorusPhotonSpace L`. -/
def torusFreqOp (L : ℕ) : SelfAdjointOperator (TorusPhotonSpace L) :=
  SelfAdjointOperator.ofCLM (torusFreqCLM L) (torusFreqCLM_isSelfAdjoint L)

lemma torusFreqOp_isSemiboundedBelow_zero (L : ℕ) :
    (torusFreqOp L).toPMap.IsSemiboundedBelow 0 :=
  ⟨(torusFreqOp L).isSymmetric, fun x => by
    rw [zero_mul]; exact torusFreqCLM_inner_nonneg L x.1⟩

/-- Diagonal real frequency matrix `ω_L` indexed by `Fin (torusBallDim L)`. -/
def torusFreqMat (L : ℕ) : Matrix (Fin (torusBallDim L)) (Fin (torusBallDim L)) ℝ :=
  Matrix.diagonal fun a => ‖torusWavevec L ((torusModeEquivFin L).symm a).1.1‖

lemma torusFreqMat_posDef {L : ℕ} (hL : 1 ≤ L) : (torusFreqMat L).PosDef := by
  rw [torusFreqMat, Matrix.posDef_diagonal_iff]
  intro a
  exact norm_torusWavevec_pos_of_mem hL ((torusModeEquivFin L).symm a).1.2

/-- `torusCosSinUnitary L` commutes with `torusFreqCLM L` (since `‖κ_{-m}‖ = ‖κ_m‖`). -/
lemma torusFreqCLM_torusCosSinUnitary (L : ℕ) (v : TorusPhotonSpace L) :
    torusFreqCLM L (torusCosSinUnitary L v) = torusCosSinUnitary L (torusFreqCLM L v) := by
  ext p
  rw [torusFreqCLM_apply, torusCosSinUnitary_apply, torusCosSinUnitary_apply]
  have hnorm : ‖torusWavevec L (negTorusBallMode p.1).1‖ = ‖torusWavevec L p.1.1‖ := by
    rw [negTorusBallMode_val, torusWavevec_neg, norm_neg]
  split_ifs <;> simp only [torusFreqCLM_apply, hnorm] <;> ring

/-- `torusRealUnitary L` intertwines `realMatCLM (torusFreqMat L)` with `torusFreqCLM L`. -/
lemma torusRealUnitary_freqCLM (L : ℕ) (v : EuclideanSpace ℂ (Fin (torusBallDim L))) :
    torusFreqCLM L (torusRealUnitary L v) =
      torusRealUnitary L (realMatCLM (torusFreqMat L) v) := by
  dsimp only [torusRealUnitary, LinearIsometryEquiv.trans_apply]
  rw [torusFreqCLM_torusCosSinUnitary]
  refine congrArg (torusCosSinUnitary L) ?_
  ext p
  rw [torusFreqCLM_apply]
  change (‖torusWavevec L p.1.1‖ : ℂ) * v ((torusModeEquivFin L) p) =
    (realMatCLM (torusFreqMat L) v) ((torusModeEquivFin L) p)
  rw [realMatCLM_apply]
  simp only [torusFreqMat, Matrix.diagonal_apply, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

/-- Self-adjoint operator intertwining: `torusFreqOp L = (ofCLM (realMatCLM ω_L)).conjUnitary V_L`. -/
lemma torusFreqOp_eq_conjUnitary {L : ℕ} (hL : 1 ≤ L) :
    torusFreqOp L =
      (SelfAdjointOperator.ofCLM (realMatCLM (torusFreqMat L))
        (realMatCLM_isSelfAdjoint (torusFreqMat_posDef hL).1)).conjUnitary
          (torusRealUnitary L) := by
  ext1
  refine LinearPMap.ext ?_ ?_
  · change ⊤ = (⊤ : Submodule ℂ _).map (torusRealUnitary L).toLinearMap
    symm
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact (torusRealUnitary L).surjective
  · intro x hx hy
    change torusFreqCLM L x =
      torusRealUnitary L (realMatCLM (torusFreqMat L) ((torusRealUnitary L).symm x))
    rw [← torusRealUnitary_freqCLM, LinearIsometryEquiv.apply_symm_apply]

end TorusModeSpace

/-! ### Section 2: Torus Field Vector, Plane-Wave Vector, and Coupling Matrix `C_ρ` -/

section TorusFieldVectors

/-- Torus one-photon field vector `torusFieldVec L x i (m, j) := derivTorusCoeff L 0 x m i j`,
giving `A^L_i(x) = fieldOp (torusFieldVec L x i)`. -/
def torusFieldVec (L : ℕ) (x : Vec3) (i : Fin 3) : TorusPhotonSpace L :=
  (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
    derivTorusCoeff L 0 x p.1.1 i p.2

/-- Unweighted torus plane-wave transverse vector
`u_{x,i}(m, j) = L^{-3/2} e^{-i κ_m · x} P_⊥(κ_m)_{j,i}`. -/
def torusPlaneWaveVec (L : ℕ) (x : Vec3) (i : Fin 3) : TorusPhotonSpace L :=
  (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
    (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)) *
      (Pperp (torusWavevec L p.1.1) p.2 i : ℂ)

@[simp]
lemma torusFieldVec_apply (L : ℕ) (x : Vec3) (i : Fin 3) (p : TorusModeIdx L) :
    torusFieldVec L x i p = derivTorusCoeff L 0 x p.1.1 i p.2 := rfl

@[simp]
lemma torusPlaneWaveVec_apply (L : ℕ) (x : Vec3) (i : Fin 3) (p : TorusModeIdx L) :
    torusPlaneWaveVec L x i p =
      (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)) *
        (Pperp (torusWavevec L p.1.1) p.2 i : ℂ) := rfl

private lemma kPow_zero (k : EuclideanSpace ℝ (Fin 3)) : kPow 0 k = 1 := by
  simp [kPow]

private lemma Pperp_neg (k : EuclideanSpace ℝ (Fin 3)) (j i : Fin 3) :
    Pperp (-k) j i = Pperp k j i := by
  unfold Pperp
  by_cases hk : k = 0
  · subst hk; simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [hk, hnk, ↓reduceIte, PiLp.neg_apply, norm_neg, neg_mul, mul_neg, neg_neg]

private lemma inv_sqrt_cube_eq_rpow {L : ℕ} (hL : 1 ≤ L) :
    (Real.sqrt ((L : ℝ) ^ 3))⁻¹ = (L : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L : ℝ) 3, ← Real.rpow_mul hLr.le,
    ← Real.rpow_neg hLr.le]
  congr 1; norm_num

lemma torusFieldVec_isReal (L : ℕ) (x : Vec3) (i : Fin 3) :
    (torusConj L).IsReal (torusFieldVec L x i) := by
  ext p
  change starRingEnd ℂ (derivTorusCoeff L 0 x (-p.1.1) i p.2) = derivTorusCoeff L 0 x p.1.1 i p.2
  unfold derivTorusCoeff
  rw [kPow_zero, kPow_zero, torusWavevec_neg, norm_neg, Pperp_neg, inner_neg_left]
  simp only [map_mul, Complex.conj_ofReal, map_one, ← Complex.exp_conj, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

lemma torusPlaneWaveVec_isReal (L : ℕ) (x : Vec3) (i : Fin 3) :
    (torusConj L).IsReal (torusPlaneWaveVec L x i) := by
  ext p
  change starRingEnd ℂ (torusPlaneWaveVec L x i (negTorusBallMode p.1, p.2)) =
    torusPlaneWaveVec L x i p
  simp only [torusPlaneWaveVec_apply, negTorusBallMode_val, torusWavevec_neg, Pperp_neg,
    inner_neg_left, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

/-- Exact real coordinates `w_{x,i}(a) = ⟪b_a, u_{x,i}⟫` of `torusPlaneWaveVec L x i` in the
`(torusConj L)`-real basis `torusRealUnitary L`. -/
def torusPlaneWaveRealCoord (L : ℕ) (x : Vec3) (i : Fin 3) (a : Fin (torusBallDim L)) : ℝ :=
  (((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a).re

lemma ofReal_torusPlaneWaveRealCoord (L : ℕ) (x : Vec3) (i : Fin 3) (a : Fin (torusBallDim L)) :
    (torusPlaneWaveRealCoord L x i a : ℂ) =
      ((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a := by
  have hr := torusRealUnitary_symm_isReal L (torusPlaneWaveVec_isReal L x i)
  have hconj : starRingEnd ℂ (((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a) =
      ((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a := by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin (torusBallDim L)) => v a) hr
    simpa [coordConj_apply] using this
  have him : (((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  apply Complex.ext
  · simp [torusPlaneWaveRealCoord]
  · simp [him]

/-- Exact real-basis relation between `torusFieldVec` and `torusPlaneWaveVec`:
`V_L* f_{x,i} = ∑_a w_{x,i}(a) • ((√2)⁻¹ • ω_L^{-1/2} e_a)`. -/
lemma torusRealUnitary_symm_fieldVec_eq {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    let ω_nh := realMatFun (torusFreqMat_posDef hL).1 (fun t => (Real.sqrt t)⁻¹)
    (torusRealUnitary L).symm (torusFieldVec L x i) =
      ∑ a : Fin (torusBallDim L),
        (torusPlaneWaveRealCoord L x i a : ℂ) •
          (((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM ω_nh (EuclideanSpace.single a (1 : ℂ))) := by
  intro ω_nh
  have hω_diag : ∀ a : Fin (torusBallDim L),
      realMatCLM ω_nh (EuclideanSpace.single a (1 : ℂ)) =
        (((Real.sqrt ‖torusWavevec L ((torusModeEquivFin L).symm a).1.1‖)⁻¹ : ℝ) : ℂ) •
          EuclideanSpace.single a (1 : ℂ) := by
    intro a
    -- Use `ω_nh * ω_nh = ω⁻¹`, or directly `realMatFun` on diagonal matrix via `ω_h * ω_nh = 1`.
    set c : ℝ := (Real.sqrt ‖torusWavevec L ((torusModeEquivFin L).symm a).1.1‖)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr
      (norm_torusWavevec_pos_of_mem hL ((torusModeEquivFin L).symm a).1.2))
    set ω_h := realMatFun (torusFreqMat_posDef hL).1 Real.sqrt
    have hω_sq : ω_h * ω_h = torusFreqMat L := by
      rw [show ω_h = realMatFun (torusFreqMat_posDef hL).1 Real.sqrt from rfl, realMatFun_mul]
      have h1 : realMatFun (torusFreqMat_posDef hL).1 (fun t => Real.sqrt t * Real.sqrt t) =
          realMatFun (torusFreqMat_posDef hL).1 id := by
        rw [realMatFun, realMatFun]; congr 2; ext r s
        by_cases hrs : r = s
        · subst hrs; simp [Real.mul_self_sqrt ((torusFreqMat_posDef hL).eigenvalues_pos r).le]
        · simp [hrs]
      rw [h1, realMatFun_id]
    have hω_h_nh : ω_h * ω_nh = 1 := by
      rw [show ω_h = realMatFun (torusFreqMat_posDef hL).1 Real.sqrt from rfl,
        show ω_nh = realMatFun (torusFreqMat_posDef hL).1 (fun t => (Real.sqrt t)⁻¹) from rfl,
        realMatFun_mul]
      have h1 : realMatFun (torusFreqMat_posDef hL).1 (fun t => Real.sqrt t * (Real.sqrt t)⁻¹) =
          realMatFun (torusFreqMat_posDef hL).1 (fun _ => 1) := by
        rw [realMatFun, realMatFun]; congr 2; ext r s
        by_cases hrs : r = s
        · subst hrs
          simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr ((torusFreqMat_posDef hL).eigenvalues_pos r)).ne']
        · simp [hrs]
      rw [h1, realMatFun_one]
    -- Show `ω_h = diagonal (√‖κ‖)` by uniqueness of PSD square root!
    set D : Matrix (Fin (torusBallDim L)) (Fin (torusBallDim L)) ℝ :=
      Matrix.diagonal fun b => Real.sqrt ‖torusWavevec L ((torusModeEquivFin L).symm b).1.1‖
    have hD_psd : D.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro b; exact Real.sqrt_nonneg _
    have hD_sq : D * D = torusFreqMat L := by
      rw [Matrix.diagonal_mul_diagonal]
      unfold torusFreqMat
      congr 1; funext b
      exact Real.mul_self_sqrt (norm_nonneg _)
    have hωh_psd : ω_h.PosSemidef :=
      realMatFun_posSemidef (torusFreqMat_posDef hL).1 fun _ => Real.sqrt_nonneg _
    have hωh_eq_D : ω_h = D := by
      have h1 : CFC.sqrt (torusFreqMat L) = ω_h := CFC.sqrt_unique hω_sq hωh_psd.nonneg
      have h2 : CFC.sqrt (torusFreqMat L) = D := CFC.sqrt_unique hD_sq hD_psd.nonneg
      exact h1.symm.trans h2
    set Dinv : Matrix (Fin (torusBallDim L)) (Fin (torusBallDim L)) ℝ :=
      Matrix.diagonal fun b => (Real.sqrt ‖torusWavevec L ((torusModeEquivFin L).symm b).1.1‖)⁻¹
    have hDinv_mul : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext b₁ b₂
      by_cases hb : b₁ = b₂
      · subst hb
        simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr
          (norm_torusWavevec_pos_of_mem hL ((torusModeEquivFin L).symm b₁).1.2)).ne']
      · simp [hb]
    have hωnh_eq : ω_nh = Dinv := by
      calc ω_nh = 1 * ω_nh := (Matrix.one_mul _).symm
        _ = (Dinv * D) * ω_nh := by rw [hDinv_mul]
        _ = Dinv * (ω_h * ω_nh) := by rw [hωh_eq_D, Matrix.mul_assoc]
        _ = Dinv := by rw [hω_h_nh, Matrix.mul_one]
    rw [hωnh_eq]
    ext b
    simp only [realMatCLM_apply, Dinv, Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSingle_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, c]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  -- Now compare coordinates after applying `torusRealUnitary L`!
  apply (torusRealUnitary L).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hrhs_eq :
      ∑ a : Fin (torusBallDim L),
        (torusPlaneWaveRealCoord L x i a : ℂ) •
          (((Real.sqrt 2 : ℂ)⁻¹) • realMatCLM ω_nh (EuclideanSpace.single a (1 : ℂ))) =
      (WithLp.equiv 2 (Fin (torusBallDim L) → ℂ)).symm fun a =>
        (((Real.sqrt (2 * ‖torusWavevec L ((torusModeEquivFin L).symm a).1.1‖))⁻¹ : ℝ) : ℂ) *
          ((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a := by
    ext b
    simp_rw [hω_diag]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
      euclideanSingle_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ofReal_torusPlaneWaveRealCoord]
    rw [Real.sqrt_mul (by norm_num), mul_inv]
    push_cast
    ring
  rw [hrhs_eq]
  set v_vec : EuclideanSpace ℂ (Fin (torusBallDim L)) :=
    (WithLp.equiv 2 (Fin (torusBallDim L) → ℂ)).symm fun a =>
      (((Real.sqrt (2 * ‖torusWavevec L ((torusModeEquivFin L).symm a).1.1‖))⁻¹ : ℝ) : ℂ) *
        ((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a
  ext p
  rw [torusFieldVec_apply]
  dsimp only [torusRealUnitary, LinearIsometryEquiv.trans_apply]
  rw [torusCosSinUnitary_apply]
  have hnorm_neg : ‖torusWavevec L (negTorusBallMode p.1).1‖ = ‖torusWavevec L p.1.1‖ := by
    rw [negTorusBallMode_val, torusWavevec_neg, norm_neg]
  have h_symm : ∀ (w : TorusPhotonSpace L) (q : TorusModeIdx L),
      ((torusRealUnitary L).symm w) ((torusModeEquivFin L) q) =
        ((torusCosSinUnitary L).symm w) q := fun w q => by
    set u := (torusRealUnitary L).symm w
    have hu : torusRealUnitary L u = w := (torusRealUnitary L).apply_symm_apply w
    have hu2 : (torusCosSinUnitary L).symm w =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (torusModeEquivFin L).symm u := by
      rw [← hu]; exact (torusCosSinUnitary L).symm_apply_apply _
    rw [hu2]; rfl
  have hfac_eq : ∀ q : TorusModeIdx L,
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (torusModeEquivFin L).symm v_vec) q =
      (((Real.sqrt (2 * ‖torusWavevec L q.1.1‖))⁻¹ : ℝ) : ℂ) *
        ((torusCosSinUnitary L).symm (torusPlaneWaveVec L x i)) q := by
    intro q
    change v_vec ((torusModeEquivFin L) q) = _
    dsimp only [v_vec]
    simp only [WithLp.equiv_symm_apply, Equiv.symm_apply_apply, h_symm]
  rw [hfac_eq p, hfac_eq (negTorusBallMode p.1, p.2), hnorm_neg]
  have hpull :
      (if isPosIntVec3 p.1.1 then
        ((Real.sqrt 2 : ℂ)⁻¹) *
          ((((Real.sqrt (2 * ‖torusWavevec L p.1.1‖))⁻¹ : ℝ) : ℂ) *
              ((torusCosSinUnitary L).symm (torusPlaneWaveVec L x i)) p +
            Complex.I * ((((Real.sqrt (2 * ‖torusWavevec L p.1.1‖))⁻¹ : ℝ) : ℂ) *
              ((torusCosSinUnitary L).symm (torusPlaneWaveVec L x i)) (negTorusBallMode p.1, p.2)))
      else
        ((Real.sqrt 2 : ℂ)⁻¹) *
          ((((Real.sqrt (2 * ‖torusWavevec L p.1.1‖))⁻¹ : ℝ) : ℂ) *
              ((torusCosSinUnitary L).symm (torusPlaneWaveVec L x i)) (negTorusBallMode p.1, p.2) -
            Complex.I * ((((Real.sqrt (2 * ‖torusWavevec L p.1.1‖))⁻¹ : ℝ) : ℂ) *
              ((torusCosSinUnitary L).symm (torusPlaneWaveVec L x i)) p))) =
      (((Real.sqrt (2 * ‖torusWavevec L p.1.1‖))⁻¹ : ℝ) : ℂ) *
        (torusCosSinUnitary L ((torusCosSinUnitary L).symm (torusPlaneWaveVec L x i)) p) := by
    rw [torusCosSinUnitary_apply]
    split_ifs <;> ring
  rw [hpull, LinearIsometryEquiv.apply_symm_apply, torusPlaneWaveVec_apply]
  unfold derivTorusCoeff
  rw [kPow_zero, inv_sqrt_cube_eq_rpow hL]
  push_cast; ring

lemma continuous_torusPlaneWaveVec (L : ℕ) (i : Fin 3) :
    Continuous (fun x : Vec3 => torusPlaneWaveVec L x i) := by
  have hcoord : Continuous (fun x : Vec3 => fun p : TorusModeIdx L =>
      (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)) *
        (Pperp (torusWavevec L p.1.1) p.2 i : ℂ)) :=
    continuous_pi fun p => by fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : TorusModeIdx L => ℂ)).comp hcoord

lemma continuous_torusPlaneWaveRealCoord (L : ℕ) (i : Fin 3) (a : Fin (torusBallDim L)) :
    Continuous (fun x : Vec3 => torusPlaneWaveRealCoord L x i a) := by
  unfold torusPlaneWaveRealCoord
  exact Complex.continuous_re.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (torusBallDim L) => ℂ) a).comp
      ((torusRealUnitary L).symm.continuous.comp (continuous_torusPlaneWaveVec L i)))

lemma norm_torusPlaneWaveVec_le (L : ℕ) (x : Vec3) (i : Fin 3) :
    ‖torusPlaneWaveVec L x i‖ ≤
      Real.sqrt (torusBallDim L : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hsq : ‖torusPlaneWaveVec L x i‖ ^ 2 ≤
      (torusBallDim L : ℝ) * ((L : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ p : TorusModeIdx L,
        ‖torusPlaneWaveVec L x i p‖ ^ 2 ≤ ((L : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
      intro p
      rw [torusPlaneWaveVec_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _),
        Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [hexp, mul_one]
      have hle : (L : ℝ) ^ (-(3 : ℝ) / 2) * |Pperp (torusWavevec L p.1.1) p.2 i| ≤
          (L : ℝ) ^ (-(3 : ℝ) / 2) := by
        simpa using mul_le_mul_of_nonneg_left (abs_Pperp_le_one (torusWavevec L p.1.1) p.2 i)
          (Real.rpow_nonneg (Nat.cast_nonneg L) _)
      exact pow_le_pow_left₀ (by positivity) hle 2
    calc ∑ p : TorusModeIdx L, ‖torusPlaneWaveVec L x i p‖ ^ 2
        ≤ ∑ _p : TorusModeIdx L, ((L : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = (torusBallDim L : ℝ) * ((L : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
          simp [torusBallDim, Finset.sum_const, nsmul_eq_mul]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg L) _)] at hsqrt
  exact hsqrt

lemma abs_torusPlaneWaveRealCoord_le (L : ℕ) (x : Vec3) (i : Fin 3) (a : Fin (torusBallDim L)) :
    |torusPlaneWaveRealCoord L x i a| ≤
      Real.sqrt (torusBallDim L : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 2) := by
  calc |torusPlaneWaveRealCoord L x i a|
      ≤ ‖((torusRealUnitary L).symm (torusPlaneWaveVec L x i)) a‖ := Complex.abs_re_le_norm _
    _ ≤ ‖(torusRealUnitary L).symm (torusPlaneWaveVec L x i)‖ := PiLp.norm_apply_le _ a
    _ = ‖torusPlaneWaveVec L x i‖ := (torusRealUnitary L).symm.norm_map _
    _ ≤ Real.sqrt (torusBallDim L : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 2) := norm_torusPlaneWaveVec_le L x i

/-- Real symmetric coupling matrix `C_ρ = 2 g S_L M_ρ S_L†` in the real `cos`/`sin` basis
indexed by `Fin (torusBallDim L)`. -/
def torusCouplingMat (L : ℕ) (g : ℝ) (ρ : Vec3 → ℝ) :
    Matrix (Fin (torusBallDim L)) (Fin (torusBallDim L)) ℝ :=
  fun a b =>
    (2 * g) * ∫ x : Vec3, ρ x *
      ∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b

lemma integrable_rho_mul_planeWaveRealCoord_prod {L : ℕ} {ρ : Vec3 → ℝ}
    (hρ_int : Integrable ρ volume) (a b : Fin (torusBallDim L)) :
    Integrable (fun x : Vec3 => ρ x *
      ∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b) volume := by
  set M : ℝ := Real.sqrt (torusBallDim L : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 2)
  have hM : 0 ≤ M := by positivity
  refine (hρ_int.norm.const_mul (3 * M ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · refine hρ_int.aestronglyMeasurable.mul ?_
    exact (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_torusPlaneWaveRealCoord L i a).mul
        (continuous_torusPlaneWaveRealCoord L i b)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hsum : |∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b| ≤
        3 * M ^ 2 := by
      calc |∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b|
          ≤ ∑ i : Fin 3, |torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, M ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, sq]
            exact mul_le_mul (abs_torusPlaneWaveRealCoord_le L x i a)
              (abs_torusPlaneWaveRealCoord_le L x i b) (abs_nonneg _) hM
        _ = 3 * M ^ 2 := by simp
    calc |ρ x| * |∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b|
        ≤ |ρ x| * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = 3 * M ^ 2 * ‖ρ x‖ := by rw [Real.norm_eq_abs]; ring

lemma torusCouplingMat_posSemidef (L : ℕ) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (torusCouplingMat L g ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, torusCouplingMat]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ =>
      mul_comm (torusPlaneWaveRealCoord L x i b) (torusPlaneWaveRealCoord L x i a)
  · simp only [star_trivial, dotProduct, mulVec, torusCouplingMat]
    have hexpand : ∑ a : Fin (torusBallDim L), v a *
        ∑ b : Fin (torusBallDim L),
          (2 * g * ∫ x : Vec3, ρ x *
            ∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b) * v b =
        (2 * g) * ∫ x : Vec3, ρ x *
          ∑ i : Fin 3, (∑ a : Fin (torusBallDim L), v a * torusPlaneWaveRealCoord L x i a) ^ 2 := by
      have hint_ab : ∀ a b : Fin (torusBallDim L),
          Integrable (fun x : Vec3 => (v a * v b) * (ρ x *
            ∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b)) volume :=
        fun a b => (integrable_rho_mul_planeWaveRealCoord_prod hρ_int a b).const_mul (v a * v b)
      have hstep1 : ∀ a : Fin (torusBallDim L),
          v a * ∑ b : Fin (torusBallDim L),
            (2 * g * ∫ x : Vec3, ρ x *
              ∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b) * v b =
          (2 * g) * ∫ x : Vec3, ∑ b : Fin (torusBallDim L), (v a * v b) * (ρ x *
            ∑ i : Fin 3, torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b) := by
        intro a
        rw [integral_finsetSum _ fun b _ => hint_ab a b, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul]; ring
      simp_rw [hstep1, ← Finset.mul_sum]
      rw [← integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => hint_ab a b]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp_rw [Finset.mul_sum]
      calc ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L), ∑ i : Fin 3,
            v a * v b * (ρ x * (torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b))
          = ∑ i : Fin 3, ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
              ρ x * ((v a * torusPlaneWaveRealCoord L x i a) * (v b * torusPlaneWaveRealCoord L x i b)) := by
            rw [Finset.sum_comm]
            calc ∑ b : Fin (torusBallDim L), ∑ a : Fin (torusBallDim L), ∑ i : Fin 3, _
                = ∑ b : Fin (torusBallDim L), ∑ i : Fin 3, ∑ a : Fin (torusBallDim L), _ := by
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ i : Fin 3, ∑ b : Fin (torusBallDim L), ∑ a : Fin (torusBallDim L), _ :=
                  Finset.sum_comm
              _ = ∑ i : Fin 3, ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L), _ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ i : Fin 3, ρ x * (∑ a : Fin (torusBallDim L), v a * torusPlaneWaveRealCoord L x i a) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hexpand]
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hρ_nn] with x hx
    exact mul_nonneg hx (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end TorusFieldVectors

/-! ### Section 3: Torus Field-Energy Form, Self-Adjoint Operator, and Oscillator Equivalence -/

section TorusFieldEnergyOp

private lemma sa_form_congr {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T₁ T₂ : SelfAdjointOperator H} (h : T₁ = T₂) (hb₁ : T₁.toPMap.BddBelow)
    (hb₂ : T₂.toPMap.BddBelow) : T₁.form hb₁ = T₂.form hb₂ := by
  subst h; rfl

private lemma form_eval_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q₁ q₂ : SemiboundedForm H} (h : q₁ = q₂) {x : H} (hx₁ : x ∈ q₁.domain) (hx₂ : x ∈ q₂.domain) :
    q₁.eval ⟨x, hx₁⟩ = q₂.eval ⟨x, hx₂⟩ := by
  subst h; rfl

private lemma mem_fieldOp_domain_of_num {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) :
    ψ ∈ (fieldOp f).domain :=
  numFormDomain_le_createDomain f hψ

private lemma mem_segalField_domain_of_num {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) :
    ψ ∈ (segalField f).domain :=
  numFormDomain_le_createDomain f hψ

private lemma toSelfAdjointOperator_congr' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {q₁ q₂ : SemiboundedForm H} (hq₁ : q₁.IsClosed) (hq₂ : q₂.IsClosed)
    (hD₁ : Dense (q₁.domain : Set H)) (hD₂ : Dense (q₂.domain : Set H))
    (heq : q₁ = q₂) :
    q₁.toSelfAdjointOperator hq₁ hD₁ = q₂.toSelfAdjointOperator hq₂ hD₂ := by
  subst heq; rfl

private lemma toSelfAdjointOperator_infSpectrum_eq_formInf {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (q : SemiboundedForm H) (hcl : q.IsClosed) (hD : Dense (q.domain : Set H)) :
    infSpectrum (q.toSelfAdjointOperator hcl hD).toPMap = q.formInf := by
  have hcl_eq : q.closure = q := SemiboundedForm.closure_eq_self hcl
  have hfr : friedrichs q hcl.isClosable hD = q.toSelfAdjointOperator hcl hD :=
    toSelfAdjointOperator_congr' _ hcl _ hD hcl_eq
  rw [← hfr]
  exact (infSpectrum_friedrichs_eq_formInf q hcl.isClosable hD).1.trans
    (infSpectrum_friedrichs_eq_formInf q hcl.isClosable hD).2

/-- Unitary conjugation of the canonical closed form of a semibounded self-adjoint operator. -/
private lemma conjUnitaryForm_sa_form {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : SelfAdjointOperator H₁) (hB₁ : T.toPMap.BddBelow)
    (hB₂ : (T.conjUnitary U).toPMap.BddBelow) :
    conjUnitaryForm U (T.form hB₁) = (T.conjUnitary U).form hB₂ := by
  have hcl := conjUnitaryForm_isClosed U (T.form_isClosed hB₁)
  have hD₁ := T.form_dense_domain hB₁
  have hD₂ : Dense ((conjUnitaryForm U (T.form hB₁)).domain : Set H₂) := by
    have himg : ((conjUnitaryForm U (T.form hB₁)).domain : Set H₂) =
        U '' ((T.form hB₁).domain : Set H₁) := by
      ext y; simp [conjUnitaryForm, SetLike.mem_coe]
    rw [himg]
    exact U.toHomeomorph.surjective.denseRange.dense_image U.continuous hD₁
  have hop : (conjUnitaryForm U (T.form hB₁)).toSelfAdjointOperator hcl hD₂ = T.conjUnitary U := by
    rw [conjUnitaryForm_toSelfAdjointOperator U (T.form_isClosed hB₁) hD₁,
      T.form_toSelfAdjointOperator hB₁]
  have hfr := SelfAdjointOperator.form_friedrichs_eq (conjUnitaryForm U (T.form hB₁))
    hcl.isClosable hD₂
  rw [SemiboundedForm.closure_eq_self hcl] at hfr
  have hfr_eq : friedrichs (conjUnitaryForm U (T.form hB₁)) hcl.isClosable hD₂ = T.conjUnitary U := by
    have hcl_eq : (conjUnitaryForm U (T.form hB₁)).closure = conjUnitaryForm U (T.form hB₁) :=
      SemiboundedForm.closure_eq_self hcl
    have h1 : friedrichs (conjUnitaryForm U (T.form hB₁)) hcl.isClosable hD₂ =
        (conjUnitaryForm U (T.form hB₁)).toSelfAdjointOperator hcl hD₂ := by
      unfold friedrichs
      generalize_proofs h1' h2'
      revert h1' h2'
      rw [hcl_eq]
      intro _ _; rfl
    exact h1.trans hop
  have h2 : ((T.conjUnitary U).form hB₂) =
      (friedrichs (conjUnitaryForm U (T.form hB₁)) hcl.isClosable hD₂).form
        (friedrichs_bddBelow _ hcl.isClosable hD₂) := by
    revert hB₂
    rw [← hfr_eq]
    intro _; rfl
  exact hfr.symm.trans h2.symm

lemma secondQuantUnitary_mem_numFormDomain {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) {ψ : FockSpace ℌ₁} (hψ : ψ ∈ numFormDomain ℌ₁) :
    secondQuantUnitary U ψ ∈ numFormDomain ℌ₂ := by
  rw [mem_numFormDomain_iff] at hψ ⊢
  refine hψ.congr fun n => ?_
  rw [secondQuantUnitary_apply, LinearIsometryEquiv.norm_map]

lemma dGamma_torusFreqOp_form_eq_conjUnitary {L : ℕ} (hL : 1 ≤ L) :
    let Tω := SelfAdjointOperator.ofCLM (realMatCLM (torusFreqMat L))
      (realMatCLM_isSelfAdjoint (torusFreqMat_posDef hL).1)
    have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
      ⟨Tω.isSymmetric, fun x => by
        rw [zero_mul]; exact realMatCLM_inner_nonneg (torusFreqMat_posDef hL).posSemidef x.1⟩
    conjUnitaryForm (secondQuantUnitary (torusRealUnitary L))
        ((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)) =
      (dGamma (torusFreqOp L)).form
        (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)) := by
  intro Tω hTω0
  have hdG : (dGamma Tω).conjUnitary (secondQuantUnitary (torusRealUnitary L)) =
      dGamma (torusFreqOp L) := by
    rw [dGamma_conjUnitary, ← torusFreqOp_eq_conjUnitary hL]
  have h1 := conjUnitaryForm_sa_form (secondQuantUnitary (torusRealUnitary L)) (dGamma Tω)
    (dGamma_bddBelow_of_nonneg Tω hTω0)
    (by rw [hdG]; exact dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))
  exact h1.trans (sa_form_congr hdG _ _)

/-- The form domain of `dΓ(ω_L)` equals `numFormDomain (TorusPhotonSpace L)` for every `L ≥ 1`. -/
lemma dGamma_torusFreqOp_form_domain {L : ℕ} (hL : 1 ≤ L) :
    ((dGamma (torusFreqOp L)).form
      (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).domain =
      numFormDomain (TorusPhotonSpace L) := by
  rw [← dGamma_torusFreqOp_form_eq_conjUnitary hL]
  change (Submodule.map (secondQuantUnitary (torusRealUnitary L)).toLinearMap _) = _
  rw [dGamma_realMat_form_domain_eq_numFormDomain (torusFreqMat_posDef hL)]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact secondQuantUnitary_mem_numFormDomain (torusRealUnitary L) hφ
  · intro hψ
    refine ⟨(secondQuantUnitary (torusRealUnitary L)).symm ψ, ?_,
      (secondQuantUnitary (torusRealUnitary L)).apply_symm_apply ψ⟩
    rw [secondQuantUnitary_symm]
    exact secondQuantUnitary_mem_numFormDomain (torusRealUnitary L).symm hψ

/-- `ℝ`-linearity of `fieldOp` on `numFormDomain` for finite real linear combinations. -/
private lemma fieldOp_real_sum_num {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → ℌ) (ψ : numFormDomain ℌ) :
    fieldOp (∑ j ∈ s, (c j : ℂ) • v j) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩ =
      ∑ j ∈ s, (c j : ℂ) • fieldOp (v j) ⟨ψ.1, mem_fieldOp_domain_of_num (v j) ψ.2⟩ := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [fieldOp_num_apply 0 ψ,
      show (0 : ℌ) = (0 : ℂ) • (0 : ℌ) from (zero_smul _ _).symm,
      create_smul_arg, annihilate_smul_arg]
    simp
  | cons a s ha ih =>
    have hsum_eq : ∑ j ∈ Finset.cons a s ha, (c j : ℂ) • v j =
        (c a : ℂ) • v a + ∑ j ∈ s, (c j : ℂ) • v j := Finset.sum_cons ha
    rw [fieldOp_num_apply _ ψ, create_arg_eq hsum_eq ψ, annihilate_arg_eq hsum_eq ψ,
      create_add_arg, annihilate_add_arg, create_smul_arg, annihilate_smul_arg,
      Complex.conj_ofReal, Finset.sum_cons, ← ih,
      fieldOp_num_apply (v a) ψ, fieldOp_num_apply (∑ j ∈ s, (c j : ℂ) • v j) ψ, smul_add]
    abel

/-- Exact expansion of `A^L_i(x)` under `Γ(torusRealUnitary L)*` in terms of oscillator positions
`q_a = segalField (ω_L^{-1/2} e_a)`. -/
lemma secondQuantUnitary_symm_torusFieldOp_eq {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3)
    (ψ : numFormDomain (TorusPhotonSpace L)) :
    let V := torusRealUnitary L
    let ω_nh := realMatFun (torusFreqMat_posDef hL).1 (fun t => (Real.sqrt t)⁻¹)
    let q : Fin (torusBallDim L) → EuclideanSpace ℂ (Fin (torusBallDim L)) := fun a =>
      realMatCLM ω_nh (EuclideanSpace.single a (1 : ℂ))
    let φ : numFormDomain (EuclideanSpace ℂ (Fin (torusBallDim L))) :=
      ⟨(secondQuantUnitary V).symm ψ.1, by
        rw [secondQuantUnitary_symm]
        exact secondQuantUnitary_mem_numFormDomain V.symm ψ.2⟩
    (secondQuantUnitary V).symm
        (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) =
      ∑ a : Fin (torusBallDim L),
        (torusPlaneWaveRealCoord L x i a : ℂ) •
          segalField (q a) ⟨φ.1, mem_segalField_domain_of_num (q a) φ.2⟩ := by
  intro V ω_nh q φ
  have h1 : (secondQuantUnitary V).symm
      (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) =
      fieldOp (V.symm (torusFieldVec L x i)) ⟨φ.1, mem_fieldOp_domain_of_num _ φ.2⟩ := by
    have hs := secondQuantUnitary_fieldOp V.symm (torusFieldVec L x i)
      ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩
    simpa [secondQuantUnitary_symm, φ] using hs
  rw [h1]
  have harg : V.symm (torusFieldVec L x i) =
      ∑ a : Fin (torusBallDim L),
        (torusPlaneWaveRealCoord L x i a : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • q a) :=
    torusRealUnitary_symm_fieldVec_eq hL x i
  have hfeq : fieldOp (V.symm (torusFieldVec L x i)) ⟨φ.1, mem_fieldOp_domain_of_num _ φ.2⟩ =
      fieldOp (∑ a : Fin (torusBallDim L),
        (torusPlaneWaveRealCoord L x i a : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • q a))
        ⟨φ.1, mem_fieldOp_domain_of_num _ φ.2⟩ := by
    rw [fieldOp_num_apply _ φ, fieldOp_num_apply _ φ,
      create_arg_eq harg φ, annihilate_arg_eq harg φ]
  rw [hfeq, fieldOp_real_sum_num Finset.univ (fun a => torusPlaneWaveRealCoord L x i a)
    (fun a => ((Real.sqrt 2 : ℂ)⁻¹) • q a) φ]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg ((torusPlaneWaveRealCoord L x i a : ℂ) • ·) ?_
  rw [fieldOp_num_apply _ φ, segalField_num_apply (q a) φ, fieldOp_num_apply (q a) φ,
    create_smul_arg, annihilate_smul_arg, ← Complex.ofReal_inv, Complex.conj_ofReal, smul_add]

lemma integrable_torusField_sesq {L : ℕ} (hL : 1 ≤ L) {ρ : Vec3 → ℝ}
    (hρ_int : Integrable ρ volume)
    (ψ₁ ψ₂ : numFormDomain (TorusPhotonSpace L)) :
    Integrable (fun x : Vec3 => (ρ x : ℂ) * ∑ i : Fin 3,
      ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ ψ₁.2⟩,
        fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ ψ₂.2⟩⟫_ℂ) volume := by
  let V := torusRealUnitary L
  let ω_nh := realMatFun (torusFreqMat_posDef hL).1 (fun t => (Real.sqrt t)⁻¹)
  let q : Fin (torusBallDim L) → EuclideanSpace ℂ (Fin (torusBallDim L)) := fun a =>
    realMatCLM ω_nh (EuclideanSpace.single a (1 : ℂ))
  let φ₁ : numFormDomain (EuclideanSpace ℂ (Fin (torusBallDim L))) :=
    ⟨(secondQuantUnitary V).symm ψ₁.1, by
      rw [secondQuantUnitary_symm]; exact secondQuantUnitary_mem_numFormDomain V.symm ψ₁.2⟩
  let φ₂ : numFormDomain (EuclideanSpace ℂ (Fin (torusBallDim L))) :=
    ⟨(secondQuantUnitary V).symm ψ₂.1, by
      rw [secondQuantUnitary_symm]; exact secondQuantUnitary_mem_numFormDomain V.symm ψ₂.2⟩
  have hpt : (fun x : Vec3 => (ρ x : ℂ) * ∑ i : Fin 3,
      ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ ψ₁.2⟩,
        fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ ψ₂.2⟩⟫_ℂ) =
      fun x : Vec3 => ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
        ((ρ x * ∑ i : Fin 3,
          torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b : ℝ) : ℂ) *
        ⟪segalField (q a) ⟨φ₁.1, mem_segalField_domain_of_num (q a) φ₁.2⟩,
          segalField (q b) ⟨φ₂.1, mem_segalField_domain_of_num (q b) φ₂.2⟩⟫_ℂ := by
    funext x
    have hinner : ∀ i : Fin 3,
        ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ ψ₁.2⟩,
          fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ ψ₂.2⟩⟫_ℂ =
        ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
          ((torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b : ℝ) : ℂ) *
          ⟪segalField (q a) ⟨φ₁.1, mem_segalField_domain_of_num (q a) φ₁.2⟩,
            segalField (q b) ⟨φ₂.1, mem_segalField_domain_of_num (q b) φ₂.2⟩⟫_ℂ := fun i => by
      rw [← (secondQuantUnitary V).symm.inner_map_map,
        secondQuantUnitary_symm_torusFieldOp_eq hL x i ψ₁,
        secondQuantUnitary_symm_torusFieldOp_eq hL x i ψ₂, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hpt]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  exact (Complex.ofRealCLM.integrable_comp
    (integrable_rho_mul_planeWaveRealCoord_prod hρ_int a b)).mul_const _

/-- Exact identity between the integrated torus field potential sesquilinear form and the
oscillator position quadratic form `½ ∑ C_ρ(a, b) ⟪q_a φ₁, q_b φ₂⟫`. -/
lemma torusField_potential_eq_oscillator_position {L : ℕ} (hL : 1 ≤ L) (g : ℝ)
    {ρ : Vec3 → ℝ} (hρ_int : Integrable ρ volume)
    (ψ₁ ψ₂ : numFormDomain (TorusPhotonSpace L)) :
    let V := torusRealUnitary L
    let ω_nh := realMatFun (torusFreqMat_posDef hL).1 (fun t => (Real.sqrt t)⁻¹)
    let q : Fin (torusBallDim L) → EuclideanSpace ℂ (Fin (torusBallDim L)) := fun a =>
      realMatCLM ω_nh (EuclideanSpace.single a (1 : ℂ))
    let φ₁ : numFormDomain (EuclideanSpace ℂ (Fin (torusBallDim L))) :=
      ⟨(secondQuantUnitary V).symm ψ₁.1, by
        rw [secondQuantUnitary_symm]; exact secondQuantUnitary_mem_numFormDomain V.symm ψ₁.2⟩
    let φ₂ : numFormDomain (EuclideanSpace ℂ (Fin (torusBallDim L))) :=
      ⟨(secondQuantUnitary V).symm ψ₂.1, by
        rw [secondQuantUnitary_symm]; exact secondQuantUnitary_mem_numFormDomain V.symm ψ₂.2⟩
    (g : ℂ) * ∫ x : Vec3, (ρ x : ℂ) * ∑ i : Fin 3,
        ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ ψ₁.2⟩,
          fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ ψ₂.2⟩⟫_ℂ =
      (1 / 2 : ℂ) * ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
        (torusCouplingMat L g ρ a b : ℂ) *
        ⟪segalField (q a) ⟨φ₁.1, mem_segalField_domain_of_num (q a) φ₁.2⟩,
          segalField (q b) ⟨φ₂.1, mem_segalField_domain_of_num (q b) φ₂.2⟩⟫_ℂ := by
  intro V ω_nh q φ₁ φ₂
  have hpt : (fun x : Vec3 => (ρ x : ℂ) * ∑ i : Fin 3,
      ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ ψ₁.2⟩,
        fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ ψ₂.2⟩⟫_ℂ) =
      fun x : Vec3 => ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
        ((ρ x * ∑ i : Fin 3,
          torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b : ℝ) : ℂ) *
        ⟪segalField (q a) ⟨φ₁.1, mem_segalField_domain_of_num (q a) φ₁.2⟩,
          segalField (q b) ⟨φ₂.1, mem_segalField_domain_of_num (q b) φ₂.2⟩⟫_ℂ := by
    funext x
    have hinner : ∀ i : Fin 3,
        ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ ψ₁.2⟩,
          fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ ψ₂.2⟩⟫_ℂ =
        ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
          ((torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b : ℝ) : ℂ) *
          ⟪segalField (q a) ⟨φ₁.1, mem_segalField_domain_of_num (q a) φ₁.2⟩,
            segalField (q b) ⟨φ₂.1, mem_segalField_domain_of_num (q b) φ₂.2⟩⟫_ℂ := fun i => by
      rw [← (secondQuantUnitary V).symm.inner_map_map,
        secondQuantUnitary_symm_torusFieldOp_eq hL x i ψ₁,
        secondQuantUnitary_symm_torusFieldOp_eq hL x i ψ₂, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hint_ab : ∀ a b : Fin (torusBallDim L),
      Integrable (fun x : Vec3 =>
        ((ρ x * ∑ i : Fin 3,
          torusPlaneWaveRealCoord L x i a * torusPlaneWaveRealCoord L x i b : ℝ) : ℂ) *
        ⟪segalField (q a) ⟨φ₁.1, mem_segalField_domain_of_num (q a) φ₁.2⟩,
          segalField (q b) ⟨φ₂.1, mem_segalField_domain_of_num (q b) φ₂.2⟩⟫_ℂ) volume :=
    fun a b => (Complex.ofRealCLM.integrable_comp
      (integrable_rho_mul_planeWaveRealCoord_prod hρ_int a b)).mul_const _
  rw [hpt, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint_ab a b, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_complex_ofReal]
  unfold torusCouplingMat
  push_cast; ring

/-- The torus field-energy quadratic form `dΓ(ω_L) + g ∫ ρ(x) |A^L(x)|² dx` on
`numFormDomain (TorusPhotonSpace L)` (Paper I, Section 4.2). -/
def torusFieldForm (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    SemiboundedForm (FockSpace (TorusPhotonSpace L)) :=
  let qω := (dGamma (torusFreqOp L)).form
    (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))
  have hqω_dom : qω.domain = numFormDomain (TorusPhotonSpace L) :=
    dGamma_torusFreqOp_form_domain hL
  let v : qω.domain →ₗ⋆[ℂ] qω.domain →ₗ[ℂ] ℂ :=
    { toFun := fun ψ₁ =>
        { toFun := fun ψ₂ =>
            (g : ℂ) * ∫ x : Vec3, (ρ x : ℂ) * ∑ i : Fin 3,
              ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ₁.2)⟩,
                fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ₂.2)⟩⟫_ℂ
          map_add' := fun a b => by
            rw [← mul_add, ← integral_add
              (integrable_torusField_sesq hL hρ_int ⟨ψ₁.1, hqω_dom ▸ ψ₁.2⟩ ⟨a.1, hqω_dom ▸ a.2⟩)
              (integrable_torusField_sesq hL hρ_int ⟨ψ₁.1, hqω_dom ▸ ψ₁.2⟩ ⟨b.1, hqω_dom ▸ b.2⟩)]
            refine congrArg ((g : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
            dsimp only
            rw [← mul_add, ← Finset.sum_add_distrib]
            refine congrArg ((ρ x : ℂ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
            have hadd : (⟨(a + b).1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ (a + b).2)⟩ :
                (fieldOp (torusFieldVec L x i)).domain) =
                ⟨a.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ a.2)⟩ +
                ⟨b.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ b.2)⟩ := Subtype.ext rfl
            rw [hadd, LinearPMap.map_add, inner_add_right]
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [mul_left_comm c (g : ℂ), ← integral_const_mul c]
            refine congrArg ((g : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
            dsimp only
            rw [mul_left_comm c (ρ x : ℂ)]
            refine congrArg ((ρ x : ℂ) * ·) ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsm : (⟨(c • a).1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ (c • a).2)⟩ :
                (fieldOp (torusFieldVec L x i)).domain) =
                c • ⟨a.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ a.2)⟩ := Subtype.ext rfl
            rw [hsm, LinearPMap.map_smul, inner_smul_right] }
      map_add' := fun a b => by
        ext ψ₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← mul_add, ← integral_add
          (integrable_torusField_sesq hL hρ_int ⟨a.1, hqω_dom ▸ a.2⟩ ⟨ψ₂.1, hqω_dom ▸ ψ₂.2⟩)
          (integrable_torusField_sesq hL hρ_int ⟨b.1, hqω_dom ▸ b.2⟩ ⟨ψ₂.1, hqω_dom ▸ ψ₂.2⟩)]
        refine congrArg ((g : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
        dsimp only
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg ((ρ x : ℂ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
        have hadd : (⟨(a + b).1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ (a + b).2)⟩ :
            (fieldOp (torusFieldVec L x i)).domain) =
            ⟨a.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ a.2)⟩ +
            ⟨b.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ b.2)⟩ := Subtype.ext rfl
        rw [hadd, LinearPMap.map_add, inner_add_left]
      map_smul' := fun c a => by
        ext ψ₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [mul_left_comm (starRingEnd ℂ c) (g : ℂ), ← integral_const_mul (starRingEnd ℂ c)]
        refine congrArg ((g : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
        dsimp only
        rw [mul_left_comm (starRingEnd ℂ c) (ρ x : ℂ)]
        refine congrArg ((ρ x : ℂ) * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsm : (⟨(c • a).1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ (c • a).2)⟩ :
            (fieldOp (torusFieldVec L x i)).domain) =
            c • ⟨a.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ a.2)⟩ := Subtype.ext rfl
        rw [hsm, LinearPMap.map_smul, inner_smul_left] }
  addPosRelBoundedForm qω
    (fun ψ => by
      simpa using (dGamma (torusFreqOp L)).form_eval_nonneg
        (dGamma_isSemiboundedBelow_zero (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)) ψ)
    v
    (fun ψ₁ ψ₂ => by
      change starRingEnd ℂ ((g : ℂ) * ∫ x : Vec3, _) = (g : ℂ) * ∫ x : Vec3, _
      rw [map_mul, Complex.conj_ofReal]
      refine congrArg ((g : ℂ) * ·) ?_
      have hcomm := (Complex.conjCLE.integral_comp_comm
        (φ := fun x : Vec3 => (ρ x : ℂ) * ∑ i : Fin 3,
          ⟪fieldOp (torusFieldVec L x i) ⟨ψ₁.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ₁.2)⟩,
            fieldOp (torusFieldVec L x i) ⟨ψ₂.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ₂.2)⟩⟫_ℂ)
        (μ := volume)).symm
      simp only [Complex.conjCLE_apply] at hcomm
      rw [hcomm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, map_sum]
      exact congrArg ((ρ x : ℂ) * ·) (Finset.sum_congr rfl fun i _ => inner_conj_symm _ _))
    (fun ψ => by
      change 0 ≤ ((g : ℂ) * ∫ x : Vec3, _).re
      have hcongr : (fun x : Vec3 => (ρ x : ℂ) * ∑ i : Fin 3,
            ⟪fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ.2)⟩,
              fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ.2)⟩⟫_ℂ) =
          fun x : Vec3 => ((ρ x * ∑ i : Fin 3,
            ‖fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ (hqω_dom ▸ ψ.2)⟩‖ ^ 2 : ℝ) : ℂ) := by
        funext x
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [hcongr, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      refine mul_nonneg hg (integral_nonneg_of_ae ?_)
      filter_upwards [hρ_nn] with x hx
      exact mul_nonneg hx (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma torusFieldForm_domain (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain = numFormDomain (TorusPhotonSpace L) :=
  dGamma_torusFreqOp_form_domain hL

lemma torusFieldForm_eval (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (ψ : (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain) :
    let qω := (dGamma (torusFreqOp L)).form
      (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))
    (torusFieldForm L hL g hg ρ hρ_nn hρ_int).eval ψ =
      qω.eval ψ + g * ∫ x : Vec3, ρ x * ∑ i : Fin 3,
        ‖fieldOp (torusFieldVec L x i)
          ⟨ψ.1, mem_fieldOp_domain_of_num _ ((dGamma_torusFreqOp_form_domain hL) ▸ ψ.2)⟩‖ ^ 2 := by
  intro qω
  change qω.eval ψ + ((g : ℂ) * ∫ x : Vec3, _).re = _
  congr 1
  have hcongr : (fun x : Vec3 => (ρ x : ℂ) * ∑ i : Fin 3,
        ⟪fieldOp (torusFieldVec L x i)
            ⟨ψ.1, mem_fieldOp_domain_of_num _ ((dGamma_torusFreqOp_form_domain hL) ▸ ψ.2)⟩,
          fieldOp (torusFieldVec L x i)
            ⟨ψ.1, mem_fieldOp_domain_of_num _ ((dGamma_torusFreqOp_form_domain hL) ▸ ψ.2)⟩⟫_ℂ) =
      fun x : Vec3 => ((ρ x * ∑ i : Fin 3,
        ‖fieldOp (torusFieldVec L x i)
          ⟨ψ.1, mem_fieldOp_domain_of_num _ ((dGamma_torusFreqOp_form_domain hL) ▸ ψ.2)⟩‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [hcongr, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Exact unitary form equivalence**: conjugating `Oscillator.oscillatorForm` by
`Γ(torusRealUnitary L)` produces `torusFieldForm` verbatim. -/
theorem conjUnitaryForm_oscillatorForm_eq_torusFieldForm (L : ℕ) (hL : 1 ≤ L) (g : ℝ)
    (hg : 0 ≤ g) (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    conjUnitaryForm (secondQuantUnitary (torusRealUnitary L))
        (oscillatorForm (torusFreqMat_posDef hL) (torusCouplingMat_posSemidef L hg hρ_nn hρ_int)) =
      torusFieldForm L hL g hg ρ hρ_nn hρ_int := by
  set V := torusRealUnitary L
  set ΓV := secondQuantUnitary V
  set hω := torusFreqMat_posDef hL
  set hC := torusCouplingMat_posSemidef L hg hρ_nn hρ_int
  have hdom : (conjUnitaryForm ΓV (oscillatorForm hω hC)).domain =
      (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain := by
    rw [torusFieldForm_domain]
    change Submodule.map ΓV.toLinearMap (oscillatorForm hω hC).domain = _
    rw [oscillatorForm_domain]
    ext ψ
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨φ, hφ, rfl⟩; exact secondQuantUnitary_mem_numFormDomain V hφ
    · intro hψ
      refine ⟨ΓV.symm ψ, ?_, ΓV.apply_symm_apply ψ⟩
      rw [secondQuantUnitary_symm]
      exact secondQuantUnitary_mem_numFormDomain V.symm hψ
  refine SemiboundedForm.ext_eval hdom fun ψ hψ₁ hψ₂ => ?_
  have hψ_num : ψ ∈ numFormDomain (TorusPhotonSpace L) :=
    (torusFieldForm_domain L hL g hg ρ hρ_nn hρ_int) ▸ hψ₂
  set φ : numFormDomain (EuclideanSpace ℂ (Fin (torusBallDim L))) :=
    ⟨ΓV.symm ψ, by rw [secondQuantUnitary_symm]; exact secondQuantUnitary_mem_numFormDomain V.symm hψ_num⟩
  change ((oscillatorForm hω hC).toSesq ⟨φ.1, (oscillatorForm_domain hω hC).symm ▸ φ.2⟩
      ⟨φ.1, (oscillatorForm_domain hω hC).symm ▸ φ.2⟩).re =
    (torusFieldForm L hL g hg ρ hρ_nn hρ_int).eval ⟨ψ, hψ₂⟩
  rw [oscillatorForm_toSesq hω hC φ φ, oscillatorForm_potential_eq_position hω hC φ φ,
    ← torusField_potential_eq_oscillator_position hL g hρ_int ⟨ψ, hψ_num⟩ ⟨ψ, hψ_num⟩]
  -- Match the free-field term via `dGamma_torusFreqOp_form_eq_conjUnitary`.
  let Tω := SelfAdjointOperator.ofCLM (realMatCLM (torusFreqMat L)) (realMatCLM_isSelfAdjoint hω.1)
  have hTω0 : Tω.toPMap.IsSemiboundedBelow 0 :=
    ⟨Tω.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
  have hEq := dGamma_torusFreqOp_form_eq_conjUnitary hL
  have hψ_conj : ψ ∈ (conjUnitaryForm ΓV ((dGamma Tω).form
      (dGamma_bddBelow_of_nonneg Tω hTω0))).domain := by
    rw [hEq]; exact hψ₂
  have hfree :
      (((dGamma Tω).form (dGamma_bddBelow_of_nonneg Tω hTω0)).toSesq
        ⟨φ.1, (dGamma_realMat_form_domain_eq_numFormDomain hω).symm ▸ φ.2⟩
        ⟨φ.1, (dGamma_realMat_form_domain_eq_numFormDomain hω).symm ▸ φ.2⟩).re =
      ((dGamma (torusFreqOp L)).form
        (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).eval
          ⟨ψ, hψ₂⟩ :=
    form_eval_congr hEq hψ_conj hψ₂
  rw [Complex.add_re, hfree]
  rfl

lemma torusFieldForm_isClosed (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (torusFieldForm L hL g hg ρ hρ_nn hρ_int).IsClosed := by
  rw [← conjUnitaryForm_oscillatorForm_eq_torusFieldForm L hL g hg ρ hρ_nn hρ_int]
  exact conjUnitaryForm_isClosed _
    (oscillatorForm_isClosed (torusFreqMat_posDef hL) (torusCouplingMat_posSemidef L hg hρ_nn hρ_int))

/-- The self-adjoint torus field-energy Hamiltonian `H_field^{𝕋_L}(ρ) = dΓ(ω_L) + g ∫ ρ |A^L|²`. -/
def torusFieldOp (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    SelfAdjointOperator (FockSpace (TorusPhotonSpace L)) :=
  (torusFieldForm L hL g hg ρ hρ_nn hρ_int).toSelfAdjointOperator
    (torusFieldForm_isClosed L hL g hg ρ hρ_nn hρ_int)
    (by rw [torusFieldForm_domain]; exact dense_numFormDomain (ℌ := TorusPhotonSpace L))

/-- **Unitary equivalence of `torusFieldOp` with `Oscillator.oscillatorOp`** via `Γ(torusRealUnitary L)`. -/
theorem torusFieldOp_eq_conjUnitary_oscillatorOp (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    torusFieldOp L hL g hg ρ hρ_nn hρ_int =
      (oscillatorOp (torusFreqMat_posDef hL)
        (torusCouplingMat_posSemidef L hg hρ_nn hρ_int)).conjUnitary
          (secondQuantUnitary (torusRealUnitary L)) := by
  have hform := conjUnitaryForm_oscillatorForm_eq_torusFieldForm L hL g hg ρ hρ_nn hρ_int
  have hconj := conjUnitaryForm_toSelfAdjointOperator (secondQuantUnitary (torusRealUnitary L))
    (oscillatorForm_isClosed (torusFreqMat_posDef hL)
      (torusCouplingMat_posSemidef L hg hρ_nn hρ_int))
    (by rw [oscillatorForm_domain]; exact dense_numFormDomain (ℌ := EuclideanSpace ℂ (Fin (torusBallDim L))))
  unfold torusFieldOp oscillatorOp
  exact (toSelfAdjointOperator_congr' _ _ _ _ hform.symm).trans hconj

/-- **Paper I, Eq. (4.2) (`eq:Efield`)**: exact ground-state energy of the torus field-energy
Hamiltonian `E_field^{𝕋_L}(ρ) = ½ Tr((ω_L² + C_ρ)^{1/2} - ω_L)`. -/
theorem infSpectrum_torusFieldOp_eq_half_trace (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap =
      (1 / 2 : ℝ) *
        (oscillatorFreqMat (torusFreqMat_posDef hL)
          (torusCouplingMat_posSemidef L hg hρ_nn hρ_int) - torusFreqMat L).trace := by
  rw [torusFieldOp_eq_conjUnitary_oscillatorOp]
  change infSpectrum ((oscillatorOp _ _).toPMap.conjUnitary (secondQuantUnitary (torusRealUnitary L))) = _
  rw [infSpectrum_conjUnitary, infSpectrum_oscillatorOp_eq_half_trace]

/-- `CFC.sqrt` form of Paper I Eq. (4.2) (`eq:Efield`):
`E_field^{𝕋_L}(ρ) = ½ Tr(CFC.sqrt (ω_L² + C_ρ) - ω_L)`. -/
theorem infSpectrum_torusFieldOp_eq_half_trace_cfc (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap =
      (1 / 2 : ℝ) *
        (CFC.sqrt (torusFreqMat L * torusFreqMat L + torusCouplingMat L g ρ) -
          torusFreqMat L).trace := by
  rw [infSpectrum_torusFieldOp_eq_half_trace]
  have hEq : CFC.sqrt (torusFreqMat L * torusFreqMat L + torusCouplingMat L g ρ) =
      oscillatorFreqMat (torusFreqMat_posDef hL)
        (torusCouplingMat_posSemidef L hg hρ_nn hρ_int) :=
    CFC.sqrt_unique (oscillatorFreqMat_sq _ _) (oscillatorFreqMat_posDef _ _).posSemidef.nonneg
  rw [hEq]

/-- Nonnegativity `0 ≤ E_field^{𝕋_L}(ρ)`. -/
theorem infSpectrum_torusFieldOp_nonneg (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    0 ≤ infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap := by
  have : Nontrivial (FockSpace (TorusPhotonSpace L)) := ⟨⟨vacuum _, 0, fun h => by
    have := congrArg norm h; rw [norm_vacuum, norm_zero] at this; norm_num at this⟩⟩
  rw [torusFieldOp, toSelfAdjointOperator_infSpectrum_eq_formInf]
  have hvac_dom : vacuum (TorusPhotonSpace L) ∈
      (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain := by
    rw [torusFieldForm_domain, ← expVec_zero]; exact expVec_mem_numFormDomain 0
  refine le_csInf ⟨_, ⟨vacuum _, hvac_dom⟩, norm_vacuum, rfl⟩ ?_
  rintro _ ⟨ψ, _, rfl⟩
  rw [torusFieldForm_eval]
  refine add_nonneg ?_ (mul_nonneg hg (integral_nonneg_of_ae ?_))
  · simpa using (dGamma (torusFreqOp L)).form_eval_nonneg
      (dGamma_isSemiboundedBelow_zero (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)) ψ
  · filter_upwards [hρ_nn] with x hx
    exact mul_nonneg hx (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Paper I, Eq. (4.3) (`eq:Efield-upper`, general matrix form)**:
comparing with `A = 0` in Lemma 4.1(b) (`MatrixTraceBounds.trace_sqrt_add_sub_le_trace_sqrt_real`)
gives `E_field^{𝕋_L}(ρ) ≤ (1/2) Tr(C_ρ^{1/2})`. -/
theorem infSpectrum_torusFieldOp_le_half_trace_sqrt (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap ≤
      (1 / 2 : ℝ) * (CFC.sqrt (torusCouplingMat L g ρ)).trace := by
  rw [infSpectrum_torusFieldOp_eq_half_trace_cfc]
  have hω := torusFreqMat_posDef hL
  have hω2 : (torusFreqMat L * torusFreqMat L).PosSemidef := by
    rw [torusFreqMat, Matrix.diagonal_mul_diagonal, Matrix.posSemidef_diagonal_iff]
    intro a; positivity
  have hsqrt_ω2 : CFC.sqrt (torusFreqMat L * torusFreqMat L) = torusFreqMat L :=
    CFC.sqrt_unique rfl hω.posSemidef.nonneg
  have hle := trace_sqrt_add_sub_le_trace_sqrt_real hω2
    (torusCouplingMat_posSemidef L hg hρ_nn hρ_int)
  rw [hsqrt_ω2] at hle
  linarith

/-- Vacuum trial upper bound on `𝕋_L`:
`E_field^{𝕋_L}(ρ) ≤ g ∫ ρ(x) ∑_i ‖torusFieldVec L x i‖² dx`. -/
theorem infSpectrum_torusFieldOp_le_vacuum (L : ℕ) (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap ≤
      g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖torusFieldVec L x i‖ ^ 2 := by
  have : Nontrivial (FockSpace (TorusPhotonSpace L)) := ⟨⟨vacuum _, 0, fun h => by
    have := congrArg norm h; rw [norm_vacuum, norm_zero] at this; norm_num at this⟩⟩
  rw [torusFieldOp, toSelfAdjointOperator_infSpectrum_eq_formInf]
  have hvac_num : vacuum (TorusPhotonSpace L) ∈ numFormDomain (TorusPhotonSpace L) := by
    rw [← expVec_zero]; exact expVec_mem_numFormDomain 0
  have hvac_dom : vacuum (TorusPhotonSpace L) ∈
      (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain := by
    rw [torusFieldForm_domain]; exact hvac_num
  have hbdd : BddBelow {r : ℝ | ∃ x : (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain,
      ‖(x : FockSpace (TorusPhotonSpace L))‖ = 1 ∧
      r = (torusFieldForm L hL g hg ρ hρ_nn hρ_int).eval x} := by
    obtain ⟨m, hm⟩ := (torusFieldForm L hL g hg ρ hρ_nn hρ_int).bddBelow
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    simpa [SemiboundedForm.eval, hx1] using hm x
  have hle : (torusFieldForm L hL g hg ρ hρ_nn hρ_int).formInf ≤
      (torusFieldForm L hL g hg ρ hρ_nn hρ_int).eval ⟨vacuum (TorusPhotonSpace L), hvac_dom⟩ :=
    csInf_le hbdd ⟨⟨vacuum (TorusPhotonSpace L), hvac_dom⟩, norm_vacuum, rfl⟩
  rw [torusFieldForm_eval] at hle
  have hvac_free : ((dGamma (torusFreqOp L)).form
      (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).eval
        ⟨vacuum (TorusPhotonSpace L), hvac_dom⟩ = 0 := by
    have hmem : vacuum (TorusPhotonSpace L) ∈ (dGamma (torusFreqOp L)).toPMap.domain := by
      rw [← expVec_zero]
      exact expVec_mem_dGamma (torusFreqOp L) 0
    have h0 : (dGamma (torusFreqOp L)).toPMap ⟨vacuum (TorusPhotonSpace L), hmem⟩ = 0 := by
      have hd := dGamma_expVec (torusFreqOp L) 0
      have harg : (⟨vacuum (TorusPhotonSpace L), hmem⟩ : (dGamma (torusFreqOp L)).toPMap.domain) =
          ⟨expVec ((0 : (torusFreqOp L).toPMap.domain) : TorusPhotonSpace L),
            expVec_mem_dGamma (torusFreqOp L) 0⟩ :=
        Subtype.ext expVec_zero.symm
      have harg2 : (⟨expVec ((0 : (torusFreqOp L).toPMap.domain) : TorusPhotonSpace L),
            expVec_mem_createDomain _ _⟩ : (create (0 : TorusPhotonSpace L)).domain) =
          ⟨vacuum (TorusPhotonSpace L), vacuum_mem_createDomain 0⟩ :=
        Subtype.ext expVec_zero
      rw [harg, hd, (torusFreqOp L).toPMap.map_zero, harg2]
      ext n
      rw [create_vacuum_apply]
      rcases n with _ | _ | k
      · rfl
      · exact norm_eq_zero.mp (by rw [SymHilbert.norm_symPow, norm_zero, pow_one])
      · rfl
    have hfe := (dGamma (torusFreqOp L)).form_eval_domain
      (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))
      ⟨vacuum _, hmem⟩
    have hsub : (⟨vacuum (TorusPhotonSpace L), hvac_dom⟩ :
        ((dGamma (torusFreqOp L)).form
          (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).domain) =
        ⟨vacuum (TorusPhotonSpace L),
          ((dGamma (torusFreqOp L)).form_hasFormCore_domain _).le_domain hmem⟩ := Subtype.ext rfl
    rw [hsub, hfe, h0, inner_zero_right, Complex.zero_re]
  have hvac_field : ∀ (x : Vec3) (i : Fin 3),
      ‖fieldOp (torusFieldVec L x i)
        ⟨vacuum (TorusPhotonSpace L), mem_fieldOp_domain_of_num _ hvac_num⟩‖ ^ 2 =
        ‖torusFieldVec L x i‖ ^ 2 := fun x i => by
    have h1 := inner_fieldOp_vacuum (torusFieldVec L x i) (torusFieldVec L x i)
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq] at hre
    exact hre
  have hle' : (torusFieldForm L hL g hg ρ hρ_nn hρ_int).formInf ≤
      ((dGamma (torusFreqOp L)).form
        (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).eval
          ⟨vacuum (TorusPhotonSpace L), hvac_dom⟩ +
      g * ∫ x : Vec3, ρ x * ∑ i : Fin 3,
        ‖fieldOp (torusFieldVec L x i) ⟨vacuum (TorusPhotonSpace L), mem_fieldOp_domain_of_num _ hvac_num⟩‖ ^ 2 :=
    hle
  rw [hvac_free, zero_add] at hle'
  simpa only [hvac_field] using hle'

end TorusFieldEnergyOp

/-! ### Section 4: Exact Identification with `CoherentBound.torusModeEval L` and `eq:Efield-upper` -/

section CoherentBoundBridge

lemma coherentProfile_sq_integrable {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) :
    Integrable (fun x : Vec3 => φ x ^ 2) volume := by
  refine ((coherentProfile_integrable P).const_mul (L₁ * (R + 1))).mono'
    (P.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (φ x)), sq]
  have hbd := coherentProfile_sup_bound P x
  rw [abs_of_nonneg (P.nonneg x)] at hbd
  exact mul_le_mul_of_nonneg_right hbd (P.nonneg x)

lemma coherentProfile_eq_zero_of_notMem_openCube {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ}
    (P : CoherentProfile φ R L₁ L₂) {L : ℕ} (hLR : 2 * R < (L : ℝ))
    {y : Vec3} (hy : y ∉ openCube (0 : Vec3) (L : ℝ)) : φ y = 0 := by
  apply P.support_ball
  by_contra hle
  push Not at hle
  apply hy
  intro i
  change y i ∈ Set.Ioo ((0 : Vec3) i - (L : ℝ) / 2) ((0 : Vec3) i + (L : ℝ) / 2)
  have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have habs : |y i| < (L : ℝ) / 2 := by linarith
  have hlr := abs_lt.mp habs
  simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
  exact ⟨hlr.1, hlr.2⟩

/-- Coordinate formula for `transverseProjC k v` in terms of `ErrorKernel.Pperp`. -/
private lemma transverseProjC_apply_eq_sum_Pperp (k : Vec3) (v : Vec3C) (j : Fin 3) :
    (transverseProjC k v) j = ∑ i : Fin 3, (Pperp k j i : ℂ) * v i := by
  unfold transverseProjC Pperp
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecToComplex_apply, inner_vecToComplex_left]
    simp_rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      sub_mul, Finset.sum_sub_distrib]
    congr 1
    · have h1 : ∑ i : Fin 3, (((if j = i then (1 : ℝ) else 0) : ℝ) : ℂ) * v i = v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Ne.symm hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      exact h1.symm
    · rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact matrix-entry formula for `TLφ ∘L TLφ†` on `TorusPhotonSpace L` where
`TLφ = (torusModeEval L).comp (coherentMulOp P)` and `2 R < L`. -/
lemma inner_torusModeEval_coherentMulOp_comp_adjoint {L : ℕ} (_hL : 1 ≤ L)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (hLR : 2 * R < (L : ℝ)) (p p' : TorusModeIdx L) :
    let TLφ := (torusModeEval L).comp (coherentMulOp P)
    ⟪EuclideanSpace.single p (1 : ℂ), (TLφ.comp TLφ.adjoint) (EuclideanSpace.single p' (1 : ℂ))⟫_ℂ =
      ∫ y : Vec3, ((φ y ^ 2 : ℝ) : ℂ) *
        ∑ i : Fin 3, torusPlaneWaveVec L y i p * starRingEnd ℂ (torusPlaneWaveVec L y i p') := by
  intro TLφ
  -- Explicitly compute `TLφ.adjoint (EuclideanSpace.single q 1)` in `L²(ℝ³; ℂ³)`!
  have hadj : ∀ q : TorusModeIdx L,
      let gq : Vec3 → Vec3C := fun y =>
        (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
          (φ y : ℂ) * starRingEnd ℂ (torusPlaneWaveVec L y i q)
      ∃ hgq : MemLp gq 2 volume, TLφ.adjoint (EuclideanSpace.single q (1 : ℂ)) = hgq.toLp gq := by
    intro q gq
    have hcont_gq : Continuous gq := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
      exact (Complex.continuous_ofReal.comp P.continuous).mul
        (Complex.continuous_conj.comp
          ((PiLp.continuous_apply 2 (fun _ : TorusModeIdx L => ℂ) q).comp
            (continuous_torusPlaneWaveVec L i)))
    have hgq_mem : MemLp gq 2 volume := by
      refine memLp_two_iff_integrable_sq_norm hcont_gq.aestronglyMeasurable |>.2 ?_
      set M : ℝ := Real.sqrt (torusBallDim L : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 2)
      refine ((coherentProfile_sq_integrable P).const_mul (3 * M ^ 2)).mono'
        (hcont_gq.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 3, ‖gq y i‖ ^ 2 ≤ M ^ 2 * φ y ^ 2 := fun i => by
        change ‖(φ y : ℂ) * starRingEnd ℂ (torusPlaneWaveVec L y i q)‖ ^ 2 ≤ M ^ 2 * φ y ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg y), Complex.norm_conj,
          mul_pow]
        have hqle : ‖torusPlaneWaveVec L y i q‖ ≤ M :=
          (PiLp.norm_apply_le _ q).trans (norm_torusPlaneWaveVec_le L y i)
        have hq2 : ‖torusPlaneWaveVec L y i q‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hqle 2
        nlinarith [sq_nonneg (φ y)]
      calc ∑ i : Fin 3, ‖gq y i‖ ^ 2
          ≤ ∑ _i : Fin 3, (M ^ 2 * φ y ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = 3 * M ^ 2 * φ y ^ 2 := by simp; ring
    refine ⟨hgq_mem, ext_inner_right ℂ fun f => ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, L2.inner_def]
    -- Show `torusModeEval L (coherentMulOp P f) q = ∫ y, ⟪gq y, f y⟫`.
    have hvol_fin : (volume : Measure Vec3) (openCube (0 : Vec3) (L : ℝ)) < ⊤ := by
      rw [volume_openCube 0 (Nat.cast_nonneg L)]; exact ENNReal.ofReal_lt_top
    have hcube_eq :
        ∫ y : Vec3, ⟪(hgq_mem.toLp gq : Vec3 → Vec3C) y, (f : Vec3 → Vec3C) y⟫_ℂ =
        ∫ y in openCube (0 : Vec3) (L : ℝ),
          (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec q.1.1, y⟫_ℝ : ℂ)) *
              (transverseProjC ((2 * π / (L : ℝ)) • intVec q.1.1)
                ((coherentMulOp P f : Vec3 → Vec3C) y)) q.2) := by
      have hcongr1 : ∫ y : Vec3, ⟪(hgq_mem.toLp gq : Vec3 → Vec3C) y, (f : Vec3 → Vec3C) y⟫_ℂ =
          ∫ y : Vec3, ⟪gq y, (f : Vec3 → Vec3C) y⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [hgq_mem.coeFn_toLp] with y hy
        rw [hy]
      rw [hcongr1, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_ae (measurableSet_openCube 0 (L : ℝ)) ?_
        filter_upwards [mulRealOpVec3_coeFn_ae P.continuous.aestronglyMeasurable
          (mul_nonneg P.L₁_nonneg (by linarith [P.R_nonneg])) (coherentProfile_sup_bound P) f]
          with y hy _
        have hco : (coherentMulOp P f : Vec3 → Vec3C) y = (φ y : ℂ) • (f : Vec3 → Vec3C) y := hy
        rw [hco, transverseProjC_smul, PiLp.smul_apply, smul_eq_mul,
          transverseProjC_apply_eq_sum_Pperp, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [gq, WithLp.equiv_symm_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          starRingEnd_self_apply, torusPlaneWaveVec_apply, torusWavevec_eq_torusLatticeWaveVec,
          torusLatticeWaveVec]
        ring
      · intro y hy
        have h0 : φ y = 0 := coherentProfile_eq_zero_of_notMem_openCube P hLR hy
        have hgq0 : gq y = 0 := by ext i; simp [gq, h0]
        rw [hgq0, inner_zero_left]
    rw [hcube_eq, integral_const_mul]
    rfl
  obtain ⟨hgp, hTp⟩ := hadj p
  obtain ⟨hgp', hTp'⟩ := hadj p'
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hTp, hTp',
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hgp.coeFn_toLp, hgp'.coeFn_toLp] with y hyp hyp'
  rw [hyp, hyp', PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WithLp.equiv_symm_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply]
  push_cast; ring

/-- **Exact operator identity** matching `CoherentBound.torusModeEval L` verbatim:
`V_L (realMatCLM C_{φ²}) V_L† = (2 g) • (TLφ ∘L TLφ†)` for every `CoherentProfile` with `2 R < L`. -/
theorem torusCouplingOp_eq_smul_torusModeEval {L : ℕ} (hL : 1 ≤ L) (g : ℝ)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) (hLR : 2 * R < (L : ℝ)) :
    let V := torusRealUnitary L
    let TLφ := (torusModeEval L).comp (coherentMulOp P)
    (V.toLinearIsometry.toContinuousLinearMap.comp
      ((realMatCLM (torusCouplingMat L g (fun x => φ x ^ 2))).comp
        V.symm.toLinearIsometry.toContinuousLinearMap)) =
      ((2 * g : ℝ) : ℂ) • (TLφ.comp TLφ.adjoint) := by
  intro V TLφ
  have hbasis : ∀ p p' : TorusModeIdx L,
      ⟪EuclideanSpace.single p (1 : ℂ),
        (V.toLinearIsometry.toContinuousLinearMap.comp
          ((realMatCLM (torusCouplingMat L g (fun x => φ x ^ 2))).comp
            V.symm.toLinearIsometry.toContinuousLinearMap))
          (EuclideanSpace.single p' (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single p (1 : ℂ),
        (((2 * g : ℝ) : ℂ) • (TLφ.comp TLφ.adjoint)) (EuclideanSpace.single p' (1 : ℂ))⟫_ℂ := by
    intro p p'
    rw [_root_.smul_apply, inner_smul_right,
      inner_torusModeEval_coherentMulOp_comp_adjoint hL P hLR p p']
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← V.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    set vp := V.symm (EuclideanSpace.single p (1 : ℂ))
    set vp' := V.symm (EuclideanSpace.single p' (1 : ℂ))
    rw [PiLp.inner_apply]
    simp_rw [realMatCLM_apply, RCLike.inner_apply, torusCouplingMat, Finset.sum_mul]
    have hswap :
        ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
          (((2 * g : ℝ) : ℂ) *
            (((∫ y : Vec3, φ y ^ 2 *
              ∑ i : Fin 3, torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
            (vp' b * starRingEnd ℂ (vp a)))) =
        ((2 * g : ℝ) : ℂ) * ∫ y : Vec3, ((φ y ^ 2 : ℝ) : ℂ) *
          ∑ i : Fin 3,
            (∑ a : Fin (torusBallDim L), starRingEnd ℂ (vp a) * (torusPlaneWaveRealCoord L y i a : ℂ)) *
            (∑ b : Fin (torusBallDim L), (torusPlaneWaveRealCoord L y i b : ℂ) * vp' b) := by
      have hint_ab : ∀ a b : Fin (torusBallDim L),
          Integrable (fun y : Vec3 =>
            ((φ y ^ 2 * ∑ i : Fin 3,
              torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
            (vp' b * starRingEnd ℂ (vp a))) volume :=
        fun a b => (Complex.ofRealCLM.integrable_comp
          (integrable_rho_mul_planeWaveRealCoord_prod (coherentProfile_sq_integrable P) a b)).mul_const _
      calc ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
              ((2 * g : ℝ) : ℂ) *
                (((∫ y : Vec3, φ y ^ 2 *
                  ∑ i : Fin 3, torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
                (vp' b * starRingEnd ℂ (vp a)))
          = ((2 * g : ℝ) : ℂ) * ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
              ∫ y : Vec3, ((φ y ^ 2 * ∑ i : Fin 3,
                torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
              (vp' b * starRingEnd ℂ (vp a)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [integral_mul_const, integral_complex_ofReal]
        _ = ((2 * g : ℝ) : ℂ) * ∫ y : Vec3, ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
              ((φ y ^ 2 * ∑ i : Fin 3,
                torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
              (vp' b * starRingEnd ℂ (vp a)) := by
            congr 1
            rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
            refine Finset.sum_congr rfl fun a _ =>
              (integral_finsetSum _ fun b _ => hint_ab a b).symm
        _ = ((2 * g : ℝ) : ℂ) * ∫ y : Vec3, ((φ y ^ 2 : ℝ) : ℂ) *
              ∑ i : Fin 3,
                (∑ a : Fin (torusBallDim L), starRingEnd ℂ (vp a) * (torusPlaneWaveRealCoord L y i a : ℂ)) *
                (∑ b : Fin (torusBallDim L), (torusPlaneWaveRealCoord L y i b : ℂ) * vp' b) := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            let F : Fin (torusBallDim L) → Fin (torusBallDim L) → Fin 3 → ℂ := fun a b i =>
              ((φ y ^ 2 : ℝ) : ℂ) *
                ((torusPlaneWaveRealCoord L y i a : ℂ) * (torusPlaneWaveRealCoord L y i b : ℂ)) *
                (vp' b * starRingEnd ℂ (vp a))
            have hF_lhs :
                ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
                  ((φ y ^ 2 * ∑ i : Fin 3,
                    torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
                  (vp' b * starRingEnd ℂ (vp a)) =
                ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L), ∑ i : Fin 3, F a b i := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [F]; push_cast; ring
            dsimp only
            rw [hF_lhs]
            calc ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L), ∑ i : Fin 3, F a b i
                = ∑ a : Fin (torusBallDim L), ∑ i : Fin 3, ∑ b : Fin (torusBallDim L), F a b i :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ i : Fin 3, ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L), F a b i :=
                  Finset.sum_comm
              _ = ((φ y ^ 2 : ℝ) : ℂ) * ∑ i : Fin 3,
                    (∑ a : Fin (torusBallDim L), starRingEnd ℂ (vp a) * (torusPlaneWaveRealCoord L y i a : ℂ)) *
                    (∑ b : Fin (torusBallDim L), (torusPlaneWaveRealCoord L y i b : ℂ) * vp' b) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => by dsimp only [F]; ring
    -- Evaluate the two inner-product sums in `y`: `⟪vp, V* u_{y,i}⟫ = u_{y,i}(p)` and `⟪V* u_{y,i}, vp'⟫ = conj(u_{y,i}(p'))`!
    have hsum1 : ∀ (y : Vec3) (i : Fin 3),
        ∑ a : Fin (torusBallDim L), starRingEnd ℂ (vp a) * (torusPlaneWaveRealCoord L y i a : ℂ) =
          torusPlaneWaveVec L y i p := fun y i => by
      have h1 : ⟪vp, V.symm (torusPlaneWaveVec L y i)⟫_ℂ = torusPlaneWaveVec L y i p := by
        rw [show vp = V.symm (EuclideanSpace.single p (1 : ℂ)) from rfl, V.symm.inner_map_map,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      rw [← h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ofReal_torusPlaneWaveRealCoord, RCLike.inner_apply, mul_comm]
    have hsum2 : ∀ (y : Vec3) (i : Fin 3),
        ∑ b : Fin (torusBallDim L), (torusPlaneWaveRealCoord L y i b : ℂ) * vp' b =
          starRingEnd ℂ (torusPlaneWaveVec L y i p') := fun y i => by
      have h1 : ⟪V.symm (torusPlaneWaveVec L y i), vp'⟫_ℂ =
          starRingEnd ℂ (torusPlaneWaveVec L y i p') := by
        rw [show vp' = V.symm (EuclideanSpace.single p' (1 : ℂ)) from rfl, V.symm.inner_map_map,
          EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply]
      rw [← h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [RCLike.inner_apply, ← ofReal_torusPlaneWaveRealCoord, Complex.conj_ofReal, mul_comm]
    have hlhs_eq :
        ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
          (((2 * g * ∫ y : Vec3, φ y ^ 2 *
            ∑ i : Fin 3, torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b) : ℝ) : ℂ) *
            vp' b * starRingEnd ℂ (vp a) =
        ∑ a : Fin (torusBallDim L), ∑ b : Fin (torusBallDim L),
          (((2 * g : ℝ) : ℂ) *
            (((∫ y : Vec3, φ y ^ 2 *
              ∑ i : Fin 3, torusPlaneWaveRealCoord L y i a * torusPlaneWaveRealCoord L y i b : ℝ) : ℂ) *
            (vp' b * starRingEnd ℂ (vp a)))) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [Complex.ofReal_mul (2 * g)]; ring
    rw [hlhs_eq, hswap]
    refine congrArg (((2 * g : ℝ) : ℂ) * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine congrArg (((φ y ^ 2 : ℝ) : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun i _ => by rw [hsum1 y i, hsum2 y i]
  -- Conclude operator equality from equality of all matrix elements in the standard basis.
  ext1 x
  apply ext_inner_left ℂ
  intro y
  have hy : y = ∑ p : TorusModeIdx L, y p • EuclideanSpace.single p (1 : ℂ) := by
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp
  have hx : x = ∑ p' : TorusModeIdx L, x p' • EuclideanSpace.single p' (1 : ℂ) := by
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp
  conv_lhs => rw [hy, hx]
  conv_rhs => rw [hy, hx]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun p' _ => congrArg (x p' * ·) ?_
  refine Finset.sum_congr rfl fun p _ => congrArg (starRingEnd ℂ (y p) * ·) (hbasis p p')

/-- Uniqueness of the positive operator square root `opSqrt` via `cfc_comp`. -/
private lemma eq_opSqrt_of_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S B : H →L[ℂ] H} (hS : S.IsPositive) (hSB : S * S = B) :
    S = opSqrt B := by
  have hsa : IsSelfAdjoint S := isSelfAdjoint_of_isPositive hS
  have hsq : cfc (fun x : ℝ => x * x) S = B := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) S continuous_id.continuousOn
      continuous_id.continuousOn, cfc_id' ℝ S hsa, hSB]
  unfold opSqrt
  rw [← hsq, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) S hsa Real.continuous_sqrt.continuousOn
    (by fun_prop : Continuous fun x : ℝ => x * x).continuousOn]
  have hcongr : cfc (Real.sqrt ∘ fun x : ℝ => x * x) S = cfc (fun x : ℝ => x) S :=
    cfc_congr fun x hx => Real.sqrt_mul_self (spectrum_nonneg_of_isPositive hS x hx)
  rw [hcongr, cfc_id' ℝ S hsa]

/-- Polymorphic helper relating `(CFC.sqrt C).trace` to `opTrace bH (opSqrt B)` without unfolding
concrete torus definitions. -/
private lemma trace_sqrt_realMat_eq_opTrace {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι]
    (V : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] H) (bH : HilbertBasis ι ℂ H)
    {g : ℝ} (hg : 0 ≤ g) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef)
    {B : H →L[ℂ] H} (hB : B.IsPositive)
    (hEq : V.toLinearIsometry.toContinuousLinearMap.comp
      ((realMatCLM C).comp V.symm.toLinearIsometry.toContinuousLinearMap) =
      ((2 * g : ℝ) : ℂ) • B) :
    opTrace bH (opSqrt B) ≠ ⊤ ∧
    ENNReal.ofReal ((CFC.sqrt C).trace) = ENNReal.ofReal (Real.sqrt (2 * g)) * opTrace bH (opSqrt B) ∧
    (CFC.sqrt C).trace = Real.sqrt (2 * g) * (opTrace bH (opSqrt B)).toReal := by
  let S_mat : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt C
  have hS_psd : S_mat.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have hS_sq : S_mat * S_mat = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  let S_op : H →L[ℂ] H :=
    V.toLinearIsometry.toContinuousLinearMap.comp
      ((realMatCLM S_mat).comp V.symm.toLinearIsometry.toContinuousLinearMap)
  have hS_pos : S_op.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨?_, fun x => ?_⟩
    · intro x y
      change ⟪S_op x, y⟫_ℂ = ⟪x, S_op y⟫_ℂ
      simp only [S_op, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      rw [← V.symm.inner_map_map, ← V.symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
      exact (realMatCLM S_mat).isSelfAdjoint_iff_isSymmetric.mp
        (realMatCLM_isSelfAdjoint hS_psd.1) _ _
    · simp only [S_op, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      rw [← V.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
      have hre : 0 ≤ (⟪V.symm x, realMatCLM S_mat (V.symm x)⟫_ℂ).re :=
        realMatCLM_inner_nonneg hS_psd (V.symm x)
      have hsym : ⟪realMatCLM S_mat (V.symm x), V.symm x⟫_ℂ =
          ⟪V.symm x, realMatCLM S_mat (V.symm x)⟫_ℂ :=
        (realMatCLM S_mat).isSelfAdjoint_iff_isSymmetric.mp
          (realMatCLM_isSelfAdjoint hS_psd.1) (V.symm x) (V.symm x)
      have him : (⟪V.symm x, realMatCLM S_mat (V.symm x)⟫_ℂ).im = 0 := by
        have hconj := inner_conj_symm (𝕜 := ℂ) (V.symm x) (realMatCLM S_mat (V.symm x))
        rw [hsym] at hconj
        exact Complex.conj_eq_iff_im.mp hconj
      rw [RCLike.nonneg_iff, RCLike.re_to_complex, RCLike.im_to_complex, hsym]
      exact ⟨hre, him⟩
  have hS_op_sq : S_op * S_op = ((2 * g : ℝ) : ℂ) • B := by
    have hcomp : S_op * S_op =
        V.toLinearIsometry.toContinuousLinearMap.comp
          ((realMatCLM C).comp V.symm.toLinearIsometry.toContinuousLinearMap) := by
      ext1 x
      simp only [S_op, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
      refine congrArg V ?_
      rw [← mul_apply_eq_comp, ← realMatCLM_mul, hS_sq]
    exact hcomp.trans hEq
  let R_op : H →L[ℂ] H := ((Real.sqrt (2 * g) : ℝ) : ℂ) • opSqrt B
  have hR_pos : R_op.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    have hpos := (ContinuousLinearMap.isPositive_iff _).mp (opSqrt_isPositive hB)
    refine ⟨?_, fun x => ?_⟩
    · intro x y
      change ⟪R_op x, y⟫_ℂ = ⟪x, R_op y⟫_ℂ
      simp only [R_op, _root_.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact congrArg (((Real.sqrt (2 * g) : ℝ) : ℂ) * ·) (hpos.1 x y)
    · simp only [R_op, _root_.smul_apply, inner_smul_left, Complex.conj_ofReal]
      exact mul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).2 (Real.sqrt_nonneg _)) (hpos.2 x)
  have hR_sq : R_op * R_op = ((2 * g : ℝ) : ℂ) • B := by
    simp only [R_op, smul_mul_smul_comm, opSqrt_mul_self hB]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hS_eq_R : S_op = R_op :=
    (eq_opSqrt_of_mul_self hS_pos hS_op_sq).trans (eq_opSqrt_of_mul_self hR_pos hR_sq).symm
  have hfin : opTrace bH (opSqrt B) ≠ ⊤ := by
    unfold opTrace
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  let bV : HilbertBasis (Fin d) ℂ H := ((EuclideanSpace.basisFun (Fin d) ℂ).map V).toHilbertBasis
  have htr_lhs : opTrace bH S_op = ENNReal.ofReal S_mat.trace := by
    rw [opTrace_eq_of_hilbertBasis bH bV hS_pos]
    unfold opTrace
    rw [tsum_fintype]
    have hdiag : ∀ a : Fin d, (⟪bV a, S_op (bV a)⟫_ℂ).re = S_mat a a := fun a => by
      have hba : bV a = V (EuclideanSpace.single a (1 : ℂ)) := by
        simp only [bV, OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.map_apply,
          EuclideanSpace.basisFun_apply]
      rw [hba]
      simp only [S_op, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
      rw [V.inner_map_map, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
        realMatCLM_apply]
      simp only [euclideanSingle_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Complex.ofReal_re]
    simp_rw [hdiag]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hS_psd.diag_nonneg)]
    rfl
  have htr_rhs : opTrace bH R_op = ENNReal.ofReal (Real.sqrt (2 * g)) * opTrace bH (opSqrt B) := by
    unfold opTrace
    rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [R_op, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have henn : ENNReal.ofReal S_mat.trace =
      ENNReal.ofReal (Real.sqrt (2 * g)) * opTrace bH (opSqrt B) := by
    rw [← htr_lhs, hS_eq_R, htr_rhs]
  have hreal : S_mat.trace = Real.sqrt (2 * g) * (opTrace bH (opSqrt B)).toReal := by
    have h := congrArg ENNReal.toReal henn
    rw [ENNReal.toReal_ofReal hS_psd.trace_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
    exact h
  exact ⟨hfin, henn, hreal⟩

/-- Exact trace equality between `(CFC.sqrt C_{φ²}).trace` and
`√(2 g) * (opTrace bL (opSqrt (TLφ ∘L TLφ†))).toReal`. -/
theorem trace_sqrt_torusCouplingMat_eq_opTrace {L : ℕ} (hL : 1 ≤ L) {g : ℝ} (hg : 0 ≤ g)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) (hLR : 2 * R < (L : ℝ)) :
    let TLφ := (torusModeEval L).comp (coherentMulOp P)
    let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
    opTrace bL (opSqrt (TLφ.comp TLφ.adjoint)) ≠ ⊤ ∧
    ENNReal.ofReal ((CFC.sqrt (torusCouplingMat L g (fun x => φ x ^ 2))).trace) =
      ENNReal.ofReal (Real.sqrt (2 * g)) * opTrace bL (opSqrt (TLφ.comp TLφ.adjoint)) ∧
    (CFC.sqrt (torusCouplingMat L g (fun x => φ x ^ 2))).trace =
      Real.sqrt (2 * g) * (opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))).toReal :=
  trace_sqrt_realMat_eq_opTrace (torusRealUnitary L)
    (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis hg
    (torusCouplingMat_posSemidef L hg (Eventually.of_forall fun x => sq_nonneg (φ x))
      (coherentProfile_sq_integrable P))
    (ContinuousLinearMap.isPositive_self_comp_adjoint ((torusModeEval L).comp (coherentMulOp P)))
    (torusCouplingOp_eq_smul_torusModeEval hL g P hLR)

/-- **Paper I, Eq. (4.3) (`eq:Efield-upper`, matched verbatim to `CoherentBound.torusModeEval L`)**:
for `ρ = φ²` from any `CoherentProfile φ R L₁ L₂` with `2 R < L`,
`E_field^{𝕋_L}(φ²) ≤ (1/2) √(2 g) (opTrace bL (opSqrt (TLφ ∘L TLφ†))).toReal`. -/
theorem infSpectrum_torusFieldOp_le_coherentTrace {L : ℕ} (hL : 1 ≤ L)
    {g : ℝ} (hg : 0 ≤ g) {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (hLR : 2 * R < (L : ℝ)) :
    let TLφ := (torusModeEval L).comp (coherentMulOp P)
    let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
    infSpectrum (torusFieldOp L hL g hg (fun x => φ x ^ 2)
      (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P)).toPMap
      ≤ (1 / 2 : ℝ) * Real.sqrt (2 * g) * (opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))).toReal := by
  intro TLφ bL
  have hle := infSpectrum_torusFieldOp_le_half_trace_sqrt L hL g hg (fun x => φ x ^ 2)
    (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P)
  have htr := (trace_sqrt_torusCouplingMat_eq_opTrace hL hg P hLR).2.2
  rw [htr] at hle
  linarith

/-- `ENNReal` form of `infSpectrum_torusFieldOp_le_coherentTrace`, ready for `limsup` wiring into
`CoherentBound.paperI_proposition_4_3_b` and `paperI_remark_4_5_upper_rate_b`. -/
theorem ofReal_infSpectrum_torusFieldOp_le_coherentTrace {L : ℕ} (hL : 1 ≤ L)
    {g : ℝ} (hg : 0 ≤ g) {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (hLR : 2 * R < (L : ℝ)) :
    let TLφ := (torusModeEval L).comp (coherentMulOp P)
    let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
    ENNReal.ofReal (infSpectrum (torusFieldOp L hL g hg (fun x => φ x ^ 2)
        (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P)).toPMap)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          opTrace bL (opSqrt (TLφ.comp TLφ.adjoint)) := by
  intro TLφ bL
  obtain ⟨hfin, _, _⟩ := trace_sqrt_torusCouplingMat_eq_opTrace hL hg P hLR
  have hle := infSpectrum_torusFieldOp_le_coherentTrace hL hg P hLR
  dsimp only at hle hfin
  calc ENNReal.ofReal (infSpectrum (torusFieldOp L hL g hg (fun x => φ x ^ 2)
          (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P)).toPMap)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g) *
          (opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))).toReal) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          ENNReal.ofReal (opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))).toReal :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          opTrace bL (opSqrt (TLφ.comp TLφ.adjoint)) := by
        rw [ENNReal.ofReal_toReal hfin]

/-- Convenience total function `torusFieldEnergy L g ρ` (`0` for `L = 0`, `infSpectrum torusFieldOp`
for `L ≥ 1`) for clean `Filter.limsup` statements as `L → ∞`. -/
def torusFieldEnergy (L : ℕ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : ℝ :=
  if hL : 1 ≤ L then
    infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap
  else 0

lemma torusFieldEnergy_of_pos {L : ℕ} (hL : 1 ≤ L) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    torusFieldEnergy L g hg ρ hρ_nn hρ_int =
      infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap := by
  unfold torusFieldEnergy
  simp only [hL, ↓reduceDIte]

private lemma ennreal_limsup_const_mul_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    Filter.limsup (fun L : ℕ => c * f L) atTop ≤ c * Filter.limsup f atTop := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hconst : Filter.limsup (fun _ : ℕ => c) atTop = c := Filter.limsup_const c
    have h1 := ENNReal.limsup_mul_le' (u := fun _ : ℕ => c) (v := f) (f := atTop)
      (Or.inl (by rwa [hconst])) (Or.inl (by rwa [hconst]))
    rwa [hconst] at h1

/-- **Proposition 4.3(b) wired to `torusFieldEnergy`**:
for any `CoherentProfile φ R L₁ L₂`, `g ≥ 0`, and `t ≥ 1`,
`limsup_{L → ∞} E_field^{𝕋_L}(φ²) ≤ (1/2) √(2 g) ((π/3)(1 + C/t) ∫ φ + C (R + t)³ (L₁ t + L₂ + L₁/t))`. -/
theorem limsup_torusFieldEnergy_le_coherent {g : ℝ} (hg : 0 ≤ g)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) {t : ℝ} (ht : 1 ≤ t)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    Filter.limsup (fun L : ℕ =>
      ENNReal.ofReal (torusFieldEnergy L g hg (fun x => φ x ^ 2)
        (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P))) atTop
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g) *
          ((π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
            coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t))) := by
  have hev : ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (torusFieldEnergy L g hg (fun x => φ x ^ 2)
        (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P))
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          (let TLφ := (torusModeEval L).comp (coherentMulOp P)
           let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
           opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
    filter_upwards [eventually_ge_atTop (max 1 N)] with L hL
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hLN : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hL
    rw [torusFieldEnergy_of_pos hL1]
    exact ofReal_infSpectrum_torusFieldOp_le_coherentTrace hL1 hg P (lt_of_lt_of_le hN hLN)
  have h1 := (Filter.limsup_le_limsup hev).trans
    (ennreal_limsup_const_mul_le ENNReal.ofReal_ne_top _)
  have h2 := paperI_proposition_4_3_b P ht b
  calc Filter.limsup (fun L : ℕ =>
        ENNReal.ofReal (torusFieldEnergy L g hg (fun x => φ x ^ 2)
          (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P))) atTop
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          Filter.limsup (fun L : ℕ =>
            let TLφ := (torusModeEval L).comp (coherentMulOp P)
            let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
            opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop := h1
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          ENNReal.ofReal ((π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
            coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) :=
        mul_le_mul' le_rfl h2
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g) *
          ((π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
            coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t))) :=
        (ENNReal.ofReal_mul (by positivity)).symm

/-- **Remark 4.5 (`rem:upper-rate`) wired to `torusFieldEnergy`**:
applying `paperI_remark_4_5_upper_rate_b` directly to the rescaled `C^{1,1}` minimizer
`φ_R(x) = R^{-3/2} uStar(x / R)` yields the quantitative `O(R^{-1/2})` bound on
`limsup_{L → ∞} E_field^{𝕋_L}(φ_R²)` for every `R ≥ 1` and `g ≥ 0`. -/
theorem limsup_torusFieldEnergy_uStar_rescale_le {g : ℝ} (hg : 0 ≤ g) {R : ℝ} (hR : 1 ≤ R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale coherentProfile_uStar (by linarith : 0 < R)
    Filter.limsup (fun L : ℕ =>
      ENNReal.ofReal (torusFieldEnergy L g hg
        (fun x => (R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) ^ 2)
        (Eventually.of_forall fun x => sq_nonneg _) (coherentProfile_sq_integrable PR))) atTop
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g) *
          ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) *
            (1 + uStarRateConst / Real.sqrt R))) := by
  intro PR
  have hev : ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (torusFieldEnergy L g hg
        (fun x => (R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) ^ 2)
        (Eventually.of_forall fun x => sq_nonneg _) (coherentProfile_sq_integrable PR))
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          (let TLφ := (torusModeEval L).comp (coherentMulOp PR)
           let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
           opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (R * uStarProfileR))
    filter_upwards [eventually_ge_atTop (max 1 N)] with L hL
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hLN : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hL
    rw [torusFieldEnergy_of_pos hL1]
    exact ofReal_infSpectrum_torusFieldOp_le_coherentTrace hL1 hg PR (lt_of_lt_of_le hN hLN)
  have h1 := (Filter.limsup_le_limsup hev).trans
    (ennreal_limsup_const_mul_le ENNReal.ofReal_ne_top _)
  have h2 := paperI_remark_4_5_upper_rate_b hR b
  calc Filter.limsup (fun L : ℕ =>
        ENNReal.ofReal (torusFieldEnergy L g hg
          (fun x => (R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) ^ 2)
          (Eventually.of_forall fun x => sq_nonneg _) (coherentProfile_sq_integrable PR))) atTop
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          Filter.limsup (fun L : ℕ =>
            let TLφ := (torusModeEval L).comp (coherentMulOp PR)
            let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
            opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop := h1
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g)) *
          ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) *
            (1 + uStarRateConst / Real.sqrt R)) :=
        mul_le_mul' le_rfl h2
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g) *
          ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) *
            (1 + uStarRateConst / Real.sqrt R))) :=
        (ENNReal.ofReal_mul (by positivity)).symm

end CoherentBoundBridge

/-! ### Section 5: Torus Q-Space Bridge for `Periodization.lean` and `UpperBound.lean` -/

section TorusQSpaceBridge

variable {ι : Type*} [Fintype ι]

/-- Classical real-valued Gaussian torus vector potential `A^L_{q,i}(x) = ∑_a q_a Re ⟪b_a, f^i_x⟫`
in any finite `(torusConj L)`-real orthonormal basis `b` of `TorusPhotonSpace L`. -/
def torusClassicalField (L : ℕ) (b : HilbertBasis ι ℂ (TorusPhotonSpace L))
    (q : QSpace ι) (x : Vec3) (i : Fin 3) : ℝ :=
  ∑ a : ι, q a * (⟪b a, torusFieldVec L x i⟫_ℂ).re

/-- 3-vector version `A^L_q(x) ∈ ℝ³` of `torusClassicalField`. -/
def torusClassicalFieldVec (L : ℕ) (b : HilbertBasis ι ℂ (TorusPhotonSpace L))
    (q : QSpace ι) (x : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (torusClassicalField L b q x)

lemma norm_sq_torusClassicalFieldVec (L : ℕ) (b : HilbertBasis ι ℂ (TorusPhotonSpace L))
    (q : QSpace ι) (x : Vec3) :
    ‖torusClassicalFieldVec L b q x‖ ^ 2 = ∑ i : Fin 3, (torusClassicalField L b q x i) ^ 2 := by
  rw [norm_sq_vec]
  rfl

/-- Pointwise a.e. identification of `torusClassicalField L b · x i` with `qField b (torusFieldVec L x i)`. -/
lemma torusClassicalField_ae_eq_qField (L : ℕ) (b : HilbertBasis ι ℂ (TorusPhotonSpace L))
    (hb : ∀ a, (torusConj L).toEquiv (b a) = b a) (x : Vec3) (i : Fin 3) :
    (fun q : QSpace ι => (torusClassicalField L b q x i : ℂ)) =ᵐ[qMeasure ι]
      (qField b (torusFieldVec L x i) : QSpace ι → ℂ) := by
  classical
  set f := torusFieldVec L x i
  have hf_real : (torusConj L).IsReal f := torusFieldVec_isReal L x i
  have hcoord_real : ∀ a : ι, ((⟪b a, f⟫_ℂ).re : ℂ) = ⟪b a, f⟫_ℂ := fun a => by
    have hconj : starRingEnd ℂ ⟪b a, f⟫_ℂ = ⟪b a, f⟫_ℂ := by
      calc starRingEnd ℂ ⟪b a, f⟫_ℂ = ⟪f, b a⟫_ℂ := inner_conj_symm _ _
        _ = ⟪(torusConj L).toEquiv (b a), (torusConj L).toEquiv f⟫_ℂ :=
            ((torusConj L).inner_map_map (b a) f).symm
        _ = ⟪b a, f⟫_ℂ := by rw [hb a, hf_real]
    exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
  have hrepr : b.repr f = ∑ a : ι, ⟪b a, f⟫_ℂ • lp.single (E := fun _ : ι => ℂ) 2 a (1 : ℂ) := by
    ext a
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      HilbertBasis.repr_apply_apply]
  have hqf : qField b f = ∑ a : ι, ⟪b a, f⟫_ℂ • coordLp (ι := ι) a := by
    rw [qField, hrepr, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, gaussField_single]
  have hsum_ae : ∀ s : Finset ι,
      ((∑ a ∈ s, ⟪b a, f⟫_ℂ • coordLp (ι := ι) a : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => ∑ a ∈ s, ⟪b a, f⟫_ℂ * (q a : ℂ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (qMeasure ι)
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (⟪b a, f⟫_ℂ • coordLp (ι := ι) a)
          (∑ j ∈ s, ⟪b j, f⟫_ℂ • coordLp (ι := ι) j),
        Lp.coeFn_smul ⟪b a, f⟫_ℂ (coordLp (ι := ι) a), coordLp_coeFn a, ih]
        with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  have hq_ae := hsum_ae Finset.univ
  rw [← hqf] at hq_ae
  filter_upwards [hq_ae] with q hq
  rw [hq]
  unfold torusClassicalField
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_mul, hcoord_real a, mul_comm]

lemma norm_torusFieldVec_le {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    ‖torusFieldVec L x i‖ ≤
      Real.sqrt (∑ p : TorusModeIdx L, ((L : ℝ) ^ 3 * (2 * ‖torusWavevec L p.1.1‖))⁻¹) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsq : ‖torusFieldVec L x i‖ ^ 2 ≤
      ∑ p : TorusModeIdx L, ((L : ℝ) ^ 3 * (2 * ‖torusWavevec L p.1.1‖))⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [torusFieldVec_apply]
    unfold derivTorusCoeff
    rw [kPow_zero, mul_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have hexp : ‖Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    rw [hexp, mul_one, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_pow, mul_pow,
      inv_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (mul_nonneg (by norm_num) (norm_nonneg _)), ← mul_inv]
    have hP : |Pperp (torusWavevec L p.1.1) p.2 i| ^ 2 ≤ 1 := by
      have := abs_Pperp_le_one (torusWavevec L p.1.1) p.2 i
      nlinarith [abs_nonneg (Pperp (torusWavevec L p.1.1) p.2 i)]
    nlinarith [inv_nonneg.mpr (mul_nonneg (pow_nonneg hLr.le 3)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (torusWavevec L p.1.1))))]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

lemma continuous_torusFieldVec (L : ℕ) (i : Fin 3) :
    Continuous (fun x : Vec3 => torusFieldVec L x i) := by
  refine (PiLp.continuous_toLp 2 (fun _ : TorusModeIdx L => ℂ)).comp (continuous_pi fun p => ?_)
  unfold derivTorusCoeff
  simp only [kPow_zero, mul_one]
  fun_prop

/-- Continuous quadratic potential `W_{L, g, ρ}(q) = g ∫ ρ(x) |A^L_q(x)|² dx` on `QSpace ι`. -/
def torusFieldPotentialQ (L : ℕ) (g : ℝ) (ρ : Vec3 → ℝ)
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (q : QSpace ι) : ℝ :=
  g * ∫ x : Vec3, ρ x * ‖torusClassicalFieldVec L b q x‖ ^ 2

lemma torusFieldPotentialQ_nonneg (L : ℕ) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (q : QSpace ι) :
    0 ≤ torusFieldPotentialQ L g ρ b q := by
  unfold torusFieldPotentialQ
  refine mul_nonneg hg (integral_nonneg_of_ae ?_)
  filter_upwards [hρ_nn] with x hx
  exact mul_nonneg hx (sq_nonneg _)

lemma continuous_torusFieldPotentialQ {L : ℕ} (hL : 1 ≤ L) (g : ℝ) {ρ : Vec3 → ℝ}
    (hρ_int : Integrable ρ volume) (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) :
    Continuous (torusFieldPotentialQ L g ρ b) := by
  -- Expand as a finite quadratic form in `q : ι → ℝ`!
  set M : ℝ := Real.sqrt (∑ p : TorusModeIdx L, ((L : ℝ) ^ 3 * (2 * ‖torusWavevec L p.1.1‖))⁻¹)
  have hint_ab : ∀ (a c : ι),
      Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3,
        (⟪b a, torusFieldVec L x i⟫_ℂ).re * (⟪b c, torusFieldVec L x i⟫_ℂ).re) volume := by
    intro a c
    refine (hρ_int.norm.const_mul (3 * M ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · refine hρ_int.aestronglyMeasurable.mul ?_
      exact (continuous_finsetSum Finset.univ fun i _ =>
        (Complex.continuous_re.comp (continuous_const.inner (continuous_torusFieldVec L i))).mul
          (Complex.continuous_re.comp (continuous_const.inner (continuous_torusFieldVec L i)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hM : 0 ≤ M := Real.sqrt_nonneg _
      have hsum : |∑ i : Fin 3, (⟪b a, torusFieldVec L x i⟫_ℂ).re * (⟪b c, torusFieldVec L x i⟫_ℂ).re| ≤
          3 * M ^ 2 := by
        calc |∑ i : Fin 3, _|
            ≤ ∑ i : Fin 3, |(⟪b a, torusFieldVec L x i⟫_ℂ).re * (⟪b c, torusFieldVec L x i⟫_ℂ).re| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, M ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have ha_bd : |(⟪b a, torusFieldVec L x i⟫_ℂ).re| ≤ M := by
                calc |(⟪b a, torusFieldVec L x i⟫_ℂ).re|
                    ≤ ‖⟪b a, torusFieldVec L x i⟫_ℂ‖ := Complex.abs_re_le_norm _
                  _ ≤ ‖b a‖ * ‖torusFieldVec L x i‖ := norm_inner_le_norm _ _
                  _ = ‖torusFieldVec L x i‖ := by rw [b.orthonormal.1 a, one_mul]
                  _ ≤ M := norm_torusFieldVec_le hL x i
              have hc_bd : |(⟪b c, torusFieldVec L x i⟫_ℂ).re| ≤ M := by
                calc |(⟪b c, torusFieldVec L x i⟫_ℂ).re|
                    ≤ ‖⟪b c, torusFieldVec L x i⟫_ℂ‖ := Complex.abs_re_le_norm _
                  _ ≤ ‖b c‖ * ‖torusFieldVec L x i‖ := norm_inner_le_norm _ _
                  _ = ‖torusFieldVec L x i‖ := by rw [b.orthonormal.1 c, one_mul]
                  _ ≤ M := norm_torusFieldVec_le hL x i
              rw [abs_mul, sq]
              exact mul_le_mul ha_bd hc_bd (abs_nonneg _) hM
          _ = 3 * M ^ 2 := by simp
      calc |ρ x| * |∑ i : Fin 3, _| ≤ |ρ x| * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = 3 * M ^ 2 * ‖ρ x‖ := by rw [Real.norm_eq_abs]; ring
  have heq : torusFieldPotentialQ L g ρ b = fun q : QSpace ι =>
      g * ∑ a : ι, ∑ c : ι, (q a * q c) *
        ∫ x : Vec3, ρ x * ∑ i : Fin 3,
          (⟪b a, torusFieldVec L x i⟫_ℂ).re * (⟪b c, torusFieldVec L x i⟫_ℂ).re := by
    funext q
    unfold torusFieldPotentialQ
    congr 1
    have hpt : (fun x : Vec3 => ρ x * ‖torusClassicalFieldVec L b q x‖ ^ 2) =
        fun x : Vec3 => ∑ a : ι, ∑ c : ι, (q a * q c) * (ρ x * ∑ i : Fin 3,
          (⟪b a, torusFieldVec L x i⟫_ℂ).re * (⟪b c, torusFieldVec L x i⟫_ℂ).re) := by
      funext x
      rw [norm_sq_torusClassicalFieldVec]
      unfold torusClassicalField
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      calc ∑ i : Fin 3, ∑ a : ι, ∑ c : ι,
            ρ x * (q a * (⟪b a, torusFieldVec L x i⟫_ℂ).re * (q c * (⟪b c, torusFieldVec L x i⟫_ℂ).re))
          = ∑ a : ι, ∑ i : Fin 3, ∑ c : ι, _ := Finset.sum_comm
        _ = ∑ a : ι, ∑ c : ι, ∑ i : Fin 3, _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : ι, ∑ c : ι, ∑ i : Fin 3,
              q a * q c * (ρ x * ((⟪b a, torusFieldVec L x i⟫_ℂ).re * (⟪b c, torusFieldVec L x i⟫_ℂ).re)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun i _ => by ring
    rw [hpt, integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun c _ => (hint_ab a c).const_mul (q a * q c)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun c _ => (hint_ab a c).const_mul (q a * q c)]
    refine Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ => ?_)
  exact ((continuous_apply a).mul (continuous_apply c)).mul continuous_const

/-- **Exact Fubini / Q-space bridge for the torus field potential** in any finite
`(torusConj L)`-real Hilbert basis `b`:
for every `ψ ∈ numFormDomain (TorusPhotonSpace L)`, letting `Φ = wisEquiv (torusConj L) b hb ψ`,
`q ↦ W_{L,g,ρ}(q) ‖Φ(q)‖²` is integrable on `qMeasure ι` and its integral equals
`g ∫_x ρ(x) ∑_i ‖A^L_i(x) ψ‖² dx`. -/
theorem torusField_potential_eq_qSpace_integral {L : ℕ} (hL : 1 ≤ L) {g : ℝ} (_hg : 0 ≤ g)
    {ρ : Vec3 → ℝ} (_hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (hb : ∀ a, (torusConj L).toEquiv (b a) = b a)
    (ψ : numFormDomain (TorusPhotonSpace L)) :
    let U := wisEquiv (torusConj L) b hb
    Integrable (fun q : QSpace ι =>
      torusFieldPotentialQ L g ρ b q * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) ∧
    (g * ∫ x : Vec3, ρ x * ∑ i : Fin 3,
        ‖fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩‖ ^ 2) =
      ∫ q : QSpace ι, torusFieldPotentialQ L g ρ b q * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
  intro U
  set M : ℝ := Real.sqrt (∑ p : TorusModeIdx L, ((L : ℝ) ^ 3 * (2 * ‖torusWavevec L p.1.1‖))⁻¹)
  -- Step 1: For each `a : ι`, `q ↦ (q a)² ‖(U ψ)(q)‖²` is integrable on `qMeasure ι` because
  -- `q a * (U ψ)(q) = (U (fieldOp (b a) ψ))(q) ∈ L²(qMeasure ι)`!
  have hqa_int : ∀ a : ι,
      Integrable (fun q : QSpace ι => (q a) ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
    intro a
    classical
    have hfa := wisEquiv_fieldOp_real_coeFn (torusConj L) b hb (hb a)
      ⟨ψ.1, mem_fieldOp_domain_of_num (b a) ψ.2⟩
    have hqf_a : qField b (b a) = coordLp (ι := ι) a := by
      rw [qField, b.repr_self, gaussField_single]
    rw [hqf_a] at hfa
    have hmem : Integrable (fun q : QSpace ι =>
        ‖(U (fieldOp (b a) ⟨ψ.1, mem_fieldOp_domain_of_num (b a) ψ.2⟩) : QSpace ι → ℂ) q‖ ^ 2)
        (qMeasure ι) :=
      (Lp.memLp _).norm.integrable_sq
    refine hmem.congr ?_
    filter_upwards [hfa, coordLp_coeFn a] with q h1 h2
    have h1' : (U (fieldOp (b a) ⟨ψ.1, mem_fieldOp_domain_of_num (b a) ψ.2⟩) : QSpace ι → ℂ) q =
        (coordLp (ι := ι) a : QSpace ι → ℂ) q * (U ψ.1 : QSpace ι → ℂ) q := h1
    rw [h1', h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum_qa_int : Integrable (fun q : QSpace ι =>
      (∑ a : ι, (q a) ^ 2) * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
    have hrew : (fun q : QSpace ι => (∑ a : ι, (q a) ^ 2) * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) =
        fun q => ∑ a : ι, (q a) ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2 := by
      funext q; rw [Finset.sum_mul]
    rw [hrew]
    exact integrable_finsetSum _ fun a _ => hqa_int a
  -- Step 2: Joint integrability of `(x, q) ↦ ρ x * ‖A^L_q(x)‖² * ‖(U ψ)(q)‖²` on `volume × qMeasure ι`.
  have hjoint_meas : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
      ρ p.1 * ‖torusClassicalFieldVec L b p.2 p.1‖ ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) p.2‖ ^ 2)
      (volume.prod (qMeasure ι)) := by
    have hcont_A : Continuous (fun p : Vec3 × QSpace ι => ‖torusClassicalFieldVec L b p.2 p.1‖ ^ 2) := by
      simp_rw [norm_sq_torusClassicalFieldVec, torusClassicalField]
      refine continuous_finsetSum Finset.univ fun i _ => (continuous_finsetSum _ fun a _ => ?_).pow 2
      exact ((continuous_apply a).comp continuous_snd).mul
        ((Complex.continuous_re.comp (continuous_const.inner (continuous_torusFieldVec L i))).comp
          continuous_fst)
    exact ((hρ_int.aestronglyMeasurable.comp_fst).mul hcont_A.aestronglyMeasurable).mul
      (((Lp.aestronglyMeasurable (U ψ.1)).norm.pow 2).comp_snd)
  have hdom_int : Integrable (fun p : Vec3 × QSpace ι =>
      (3 * M ^ 2) * (‖ρ p.1‖ * ((∑ a : ι, (p.2 a) ^ 2) * ‖(U ψ.1 : QSpace ι → ℂ) p.2‖ ^ 2)))
      (volume.prod (qMeasure ι)) :=
    (hρ_int.norm.mul_prod hsum_qa_int).const_mul (3 * M ^ 2)
  have hjoint_int : Integrable (fun p : Vec3 × QSpace ι =>
      ρ p.1 * ‖torusClassicalFieldVec L b p.2 p.1‖ ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) p.2‖ ^ 2)
      (volume.prod (qMeasure ι)) := by
    refine hdom_int.mono' hjoint_meas (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ‖torusClassicalFieldVec L b p.2 p.1‖),
      abs_of_nonneg (sq_nonneg ‖(U ψ.1 : QSpace ι → ℂ) p.2‖)]
    -- Pointwise Cauchy–Schwarz in `a`: `(∑_a q_a c_a)² ≤ (∑_a q_a²)(∑_a c_a²) ≤ (∑_a q_a²) M²`!
    have hA_le : ‖torusClassicalFieldVec L b p.2 p.1‖ ^ 2 ≤
        (3 * M ^ 2) * ∑ a : ι, (p.2 a) ^ 2 := by
      rw [norm_sq_torusClassicalFieldVec]
      have hterm : ∀ i : Fin 3,
          (torusClassicalField L b p.2 p.1 i) ^ 2 ≤ M ^ 2 * ∑ a : ι, (p.2 a) ^ 2 := fun i => by
        unfold torusClassicalField
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun a : ι => p.2 a) (fun a : ι => (⟪b a, torusFieldVec L p.1 i⟫_ℂ).re)
        have hparseval : ∑ a : ι, ((⟪b a, torusFieldVec L p.1 i⟫_ℂ).re) ^ 2 ≤ M ^ 2 := by
          have hle1 : ∑ a : ι, ((⟪b a, torusFieldVec L p.1 i⟫_ℂ).re) ^ 2 ≤
              ∑ a : ι, ‖⟪b a, torusFieldVec L p.1 i⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun a _ =>
              pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2 |>.trans_eq' (sq_abs _)
          have hpar : ∑ a : ι, ‖⟪b a, torusFieldVec L p.1 i⟫_ℂ‖ ^ 2 =
              ‖torusFieldVec L p.1 i‖ ^ 2 := by
            have hs := b.hasSum_inner_mul_inner (torusFieldVec L p.1 i) (torusFieldVec L p.1 i)
            have hs' := hs.tsum_eq
            rw [tsum_fintype] at hs'
            have hre := congrArg Complex.re hs'
            rw [inner_self_re_eq_norm_sq, Complex.re_sum] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← inner_conj_symm (torusFieldVec L p.1 i) (b a), Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hpar] at hle1
          exact hle1.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_torusFieldVec_le hL p.1 i) 2)
        calc (∑ a : ι, p.2 a * (⟪b a, torusFieldVec L p.1 i⟫_ℂ).re) ^ 2
            ≤ (∑ a : ι, (p.2 a) ^ 2) * ∑ a : ι, ((⟪b a, torusFieldVec L p.1 i⟫_ℂ).re) ^ 2 := hcs
          _ ≤ (∑ a : ι, (p.2 a) ^ 2) * M ^ 2 :=
              mul_le_mul_of_nonneg_left hparseval (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = M ^ 2 * ∑ a : ι, (p.2 a) ^ 2 := mul_comm _ _
      calc ∑ i : Fin 3, (torusClassicalField L b p.2 p.1 i) ^ 2
          ≤ ∑ _i : Fin 3, (M ^ 2 * ∑ a : ι, (p.2 a) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = (3 * M ^ 2) * ∑ a : ι, (p.2 a) ^ 2 := by simp; ring
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA_le (abs_nonneg (ρ p.1))) (sq_nonneg ‖(U ψ.1 : QSpace ι → ℂ) p.2‖)
    calc |ρ p.1| * ‖torusClassicalFieldVec L b p.2 p.1‖ ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) p.2‖ ^ 2
        ≤ |ρ p.1| * ((3 * M ^ 2) * ∑ a : ι, (p.2 a) ^ 2) * ‖(U ψ.1 : QSpace ι → ℂ) p.2‖ ^ 2 := hmul
      _ = (3 * M ^ 2) * (‖ρ p.1‖ * ((∑ a : ι, (p.2 a) ^ 2) * ‖(U ψ.1 : QSpace ι → ℂ) p.2‖ ^ 2)) := by
          rw [Real.norm_eq_abs]; ring
  -- Step 3: Extract Q-integrability and apply Fubini (`integral_integral_swap`)!
  have hq_int : Integrable (fun q : QSpace ι =>
      torusFieldPotentialQ L g ρ b q * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
    have h1 := (hjoint_int.swap.integral_prod_left).const_mul g
    refine h1.congr (Eventually.of_forall fun q => ?_)
    dsimp only [torusFieldPotentialQ, Function.comp_apply, Prod.swap_prod_mk]
    rw [integral_mul_const]; ring
  refine ⟨hq_int, ?_⟩
  -- For each `x : Vec3`, equate `∑_i ‖A^L_i(x) ψ‖²` with `∫_q ‖A^L_q(x)‖² ‖(U ψ)(q)‖² dμ(q)`!
  have hfiber : ∀ x : Vec3,
      ∑ i : Fin 3, ‖fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩‖ ^ 2 =
        ∫ q : QSpace ι, ‖torusClassicalFieldVec L b q x‖ ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
    intro x
    have hcomp : ∀ i : Fin 3,
        ‖fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩‖ ^ 2 =
          ∫ q : QSpace ι, (torusClassicalField L b q x i) ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
      intro i
      rw [← U.norm_map]
      have hsq : ‖U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩)‖ ^ 2 =
          ∫ q : QSpace ι,
            ‖(U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q‖ ^ 2
              ∂qMeasure ι := by
        have hin := L2.inner_def (𝕜 := ℂ)
          (U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩))
          (U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩))
        have hre := congrArg Complex.re hin
        rw [inner_self_re_eq_norm_sq] at hre
        have hcongr : (fun q => ⟪(U (fieldOp (torusFieldVec L x i)
            ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q,
            (U (fieldOp (torusFieldVec L x i)
            ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q⟫_ℂ) =
            fun q => ((‖(U (fieldOp (torusFieldVec L x i)
              ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
          funext q; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [hcongr, integral_complex_ofReal, Complex.ofReal_re] at hre
        exact hre
      rw [hsq]
      refine integral_congr_ae ?_
      filter_upwards [wisEquiv_fieldOp_real_coeFn (torusConj L) b hb (torusFieldVec_isReal L x i)
          ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩,
        torusClassicalField_ae_eq_qField L b hb x i] with q h1 h2
      have h1' : (U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q =
          (qField b (torusFieldVec L x i) : QSpace ι → ℂ) q * (U ψ.1 : QSpace ι → ℂ) q := h1
      rw [h1', ← h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hcomp]
    have hint_i : ∀ i : Fin 3,
        Integrable (fun q : QSpace ι =>
          (torusClassicalField L b q x i) ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
      intro i
      have hmem : Integrable (fun q : QSpace ι =>
          ‖(U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q‖ ^ 2)
          (qMeasure ι) :=
        (Lp.memLp _).norm.integrable_sq
      refine hmem.congr ?_
      filter_upwards [wisEquiv_fieldOp_real_coeFn (torusConj L) b hb (torusFieldVec_isReal L x i)
          ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩,
        torusClassicalField_ae_eq_qField L b hb x i] with q h1 h2
      have h1' : (U (fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩) : QSpace ι → ℂ) q =
          (qField b (torusFieldVec L x i) : QSpace ι → ℂ) q * (U ψ.1 : QSpace ι → ℂ) q := h1
      rw [h1', ← h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← integral_finsetSum _ fun i _ => hint_i i]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [norm_sq_torusClassicalFieldVec, Finset.sum_mul]
  calc g * ∫ x : Vec3, ρ x * ∑ i : Fin 3,
        ‖fieldOp (torusFieldVec L x i) ⟨ψ.1, mem_fieldOp_domain_of_num _ ψ.2⟩‖ ^ 2
      = g * ∫ x : Vec3, ∫ q : QSpace ι,
          ρ x * ‖torusClassicalFieldVec L b q x‖ ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hfiber x, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun q => by ring)
    _ = g * ∫ q : QSpace ι, (∫ x : Vec3,
          ρ x * ‖torusClassicalFieldVec L b q x‖ ^ 2 * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
        rw [integral_integral_swap hjoint_int]
    _ = ∫ q : QSpace ι, torusFieldPotentialQ L g ρ b q * ‖(U ψ.1 : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only [torusFieldPotentialQ]
        rw [integral_mul_const]; ring

/-- **Exact Q-space form identity** (Deliverable (c)):
under `U = wisEquiv (torusConj L) b hb`, `torusFieldForm` becomes verbatim the form sum
`q_{dΓ(ω_L)} + scalarMulForm (fun q => g ∫ ρ(x) |A^L_q(x)|² dx)` on `L²(QSpace ι, qMeasure ι)`. -/
theorem conjUnitaryForm_torusFieldForm_eq_qSpace {L : ℕ} (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (hb : ∀ a, (torusConj L).toEquiv (b a) = b a) :
    let U := wisEquiv (torusConj L) b hb
    let q_f := conjUnitaryForm U ((dGamma (torusFreqOp L)).form
      (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)))
    let hW_meas : AEMeasurable (torusFieldPotentialQ L g ρ b) (qMeasure ι) :=
      (continuous_torusFieldPotentialQ hL g hρ_int b).measurable.aemeasurable
    let hW_bdd : ∃ m : ℝ, ∀ᵐ q ∂qMeasure ι, m ≤ torusFieldPotentialQ L g ρ b q :=
      ⟨0, Eventually.of_forall (torusFieldPotentialQ_nonneg L hg hρ_nn b)⟩
    conjUnitaryForm U (torusFieldForm L hL g hg ρ hρ_nn hρ_int) =
      q_f + scalarMulForm (𝔎 := ℂ) (torusFieldPotentialQ L g ρ b) hW_meas hW_bdd := by
  intro U q_f hW_meas hW_bdd
  have hdom : (conjUnitaryForm U (torusFieldForm L hL g hg ρ hρ_nn hρ_int)).domain =
      (q_f + scalarMulForm (𝔎 := ℂ) (torusFieldPotentialQ L g ρ b) hW_meas hW_bdd).domain := by
    change Submodule.map U.toLinearMap (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain =
      q_f.domain ⊓ scalarMulDomain (𝔎 := ℂ) (torusFieldPotentialQ L g ρ b) hW_meas hW_bdd
    have hqf_dom : q_f.domain =
        Submodule.map U.toLinearMap (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain := rfl
    rw [hqf_dom, eq_comm, inf_eq_left]
    intro Φ hΦ
    rcases Submodule.mem_map.mp hΦ with ⟨ψ, hψ, rfl⟩
    have hψ_num : ψ ∈ numFormDomain (TorusPhotonSpace L) :=
      (torusFieldForm_domain L hL g hg ρ hρ_nn hρ_int) ▸ hψ
    exact (torusField_potential_eq_qSpace_integral hL hg hρ_nn hρ_int b hb ⟨ψ, hψ_num⟩).1
  refine SemiboundedForm.ext_eval hdom fun Φ hΦ₁ hΦ₂ => ?_
  have hψ_dom : U.symm Φ ∈ (torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain := by
    rcases Submodule.mem_map.mp hΦ₁ with ⟨ψ, hψ, hψΦ⟩
    have hEq : U.symm Φ = ψ := by rw [← hψΦ]; exact U.symm_apply_apply ψ
    rwa [hEq]
  have hψ_num : U.symm Φ ∈ numFormDomain (TorusPhotonSpace L) :=
    (torusFieldForm_domain L hL g hg ρ hρ_nn hρ_int) ▸ hψ_dom
  rw [conjUnitaryForm_eval, SemiboundedForm.add_eval, conjUnitaryForm_eval, scalarMulForm_eval]
  have hfev := torusFieldForm_eval L hL g hg ρ hρ_nn hρ_int ⟨U.symm Φ, hψ_dom⟩
  dsimp only at hfev
  rw [hfev]
  congr 1
  have hqeq := (torusField_potential_eq_qSpace_integral hL hg hρ_nn hρ_int b hb
    ⟨U.symm Φ, hψ_num⟩).2
  dsimp only at hqeq
  rw [U.apply_symm_apply] at hqeq
  exact hqeq

/-- **Q-space `formInf` bridge** (Deliverable (c)):
the spectral infimum of `torusFieldOp` equals the `formInf` of the torus Q-space form
`q_{dΓ(ω_L)} + scalarMulForm (fun q => g ∫ ρ(x) |A^L_q(x)|² dx)`. -/
theorem torusFieldQSpaceForm_formInf_eq {L : ℕ} (hL : 1 ≤ L) (g : ℝ) (hg : 0 ≤ g)
    (ρ : Vec3 → ℝ) (hρ_nn : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (hb : ∀ a, (torusConj L).toEquiv (b a) = b a) :
    let U := wisEquiv (torusConj L) b hb
    let q_f := conjUnitaryForm U ((dGamma (torusFreqOp L)).form
      (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)))
    let hW_meas : AEMeasurable (torusFieldPotentialQ L g ρ b) (qMeasure ι) :=
      (continuous_torusFieldPotentialQ hL g hρ_int b).measurable.aemeasurable
    let hW_bdd : ∃ m : ℝ, ∀ᵐ q ∂qMeasure ι, m ≤ torusFieldPotentialQ L g ρ b q :=
      ⟨0, Eventually.of_forall (torusFieldPotentialQ_nonneg L hg hρ_nn b)⟩
    (q_f + scalarMulForm (𝔎 := ℂ) (torusFieldPotentialQ L g ρ b) hW_meas hW_bdd).formInf =
      infSpectrum (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap := by
  intro U q_f hW_meas hW_bdd
  have : Nontrivial (FockSpace (TorusPhotonSpace L)) := ⟨⟨vacuum _, 0, fun h => by
    have := congrArg norm h; rw [norm_vacuum, norm_zero] at this; norm_num at this⟩⟩
  have : Nontrivial (Lp ℂ 2 (qMeasure ι)) :=
    ⟨⟨U (vacuum _), 0, fun h => by
      have := congrArg norm h; rw [U.norm_map, norm_vacuum, norm_zero] at this; norm_num at this⟩⟩
  rw [← conjUnitaryForm_torusFieldForm_eq_qSpace hL g hg ρ hρ_nn hρ_int b hb]
  have hD : Dense ((torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain :
      Set (FockSpace (TorusPhotonSpace L))) := by
    rw [torusFieldForm_domain]; exact dense_numFormDomain (ℌ := TorusPhotonSpace L)
  have hcl := torusFieldForm_isClosed L hL g hg ρ hρ_nn hρ_int
  have hD' : Dense ((conjUnitaryForm U (torusFieldForm L hL g hg ρ hρ_nn hρ_int)).domain :
      Set (Lp ℂ 2 (qMeasure ι))) := by
    have himg : ((conjUnitaryForm U (torusFieldForm L hL g hg ρ hρ_nn hρ_int)).domain :
        Set (Lp ℂ 2 (qMeasure ι))) = U '' ((torusFieldForm L hL g hg ρ hρ_nn hρ_int).domain :
          Set (FockSpace (TorusPhotonSpace L))) := by
      ext y; simp [conjUnitaryForm, SetLike.mem_coe]
    rw [himg]
    exact U.toHomeomorph.surjective.denseRange.dense_image U.continuous hD
  rw [← toSelfAdjointOperator_infSpectrum_eq_formInf
      (conjUnitaryForm U (torusFieldForm L hL g hg ρ hρ_nn hρ_int))
      (conjUnitaryForm_isClosed U hcl) hD',
    conjUnitaryForm_toSelfAdjointOperator U hcl hD]
  exact infSpectrum_conjUnitary U (torusFieldOp L hL g hg ρ hρ_nn hρ_int).toPMap

end TorusQSpaceBridge

end PauliFierzUV.PaperI
