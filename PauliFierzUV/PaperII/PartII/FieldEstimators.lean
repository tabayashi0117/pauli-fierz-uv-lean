import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.PaperII.PartII.LevelMargin
import PauliFierzUV.PaperII.PartII.FieldKernels
import PauliFierzUV.PaperII.PartII.LiftedDenominator

/-!
# Paper II, Part II: Concrete Field Estimators, Local Levels, Gradients, and Covariance

This file formalizes the concrete configuration-space objects of Sections 7 and 10 and
Appendix F of Paper II (`arXiv:2610.34125`):

1. **Real vector-field Hilbert space and translation group**:
   `RealFieldL2 := Lp Vec3 2 (volume : Measure Vec3)` equipped with the unitary translation
   representation `(fieldTranslate a A)(x) = A(x - a)` (`τ_a`), strong continuity
   `continuous_fieldTranslate`, and closed cubes `closedCube c s`.
2. **Sharp cube-difference measure & Lipschitz continuity (`sec6_shell`, `appC_core`)**:
   `volume (closedCube Y L \ closedCube Y' L) ≤ ENNReal.ofReal (L ^ 2 * ∑ i, |Y i - Y' i|)`,
   yielding the exact factor-of-2-sharp Lipschitz bound for any cube average of a `[0, τ]`-valued
   function: `|g(Y) - g(Y')| ≤ (√3 * τ / L) * ‖Y - Y'‖`.
3. **Translation-covariant block projection family (`BlockProj`)**:
   for any closed subspace `K₀ ⊆ L²(Q₀; ℝ³)` supported in the reference block `Q₀ = closedCube 0 s`,
   the translated orthogonal projections `P_z = τ_z ∘ P₀ ∘ τ_{-z}`, block energy
   `u'_z(A) = ‖P_z A‖²`, saturated level `sat_τ(u'_z(A) / s³)`, exact Fréchet derivative
   `blockGrad` (`v_z`), uniform gradient norm bound `‖v_z‖² ≤ 2 τ / (e s³)` (via
   `FieldKernels.sat_grad_sq_le`), and disjoint-block orthogonality for `|z - z'|_∞ ≥ s`.
4. **Local field level `g_b^{(τ)}(Y; A)` and unprojected gradient `v_Y(A)`**:
   cube average over `closedCube Y (2 b + s)`, exact range `[0, τ]`, exact translation
   covariance `g_b(Y; τ_a A) = g_b(Y - a; A)`, exact Lipschitz constant `√3 τ / (2 b + s)`,
   exact Fréchet derivative under the integral sign (`hasFDerivAt_localFieldLevel`),
   continuous Hilbert-space Schur's test (`hilbert_schur_test_integral`), uniform gradient bound
   `‖v_Y‖² ≤ 2 τ / (e b³)` (Lemma 10.1 / Proposition 7.3), support radius `2(b + s)`, and
   projected overlap bound `∑_μ ‖P_T (∫ a_μ v_Y)‖² ≤ 64 (b + s)³ C̄_g ∫ ‖a‖²`
   (i.e. `K_S ≤ (4(b + s))³ / b³`).
5. **Lemma F.2 (`lem:T1T2`, Appendix F)**:
   exact properties `(T1)` and `(T2)` of the core depression indicator `d(y)` together with
   `u_s / u'_s → 1` as `ϑ, ϑ', f_+ → 0`.
6. **Remark 7.11 (`rem:cov`) and Core Locator Covariance (Proposition 7.3(b) `prop:Mprime`)**:
   exact translation identity for `X_w = X_c + Y_rel(X_c)` and chain rule
   `R_m(X_w) = (I + ∇_x Y_rel) R_m(X_c)` as well as exact vanishing of the covariance defect
   on the core good set.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ENNReal

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Real Field Space `L²(ℝ³; ℝ³)`, Translations, and Closed Cubes -/

/-- The real Hilbert space `L²(ℝ³; ℝ³)` of square-integrable vector fields. -/
abbrev RealFieldL2 := Lp Vec3 2 (volume : Measure Vec3)

/-- Closed cube in `ℝ³` with center `c` and side length `s`: `∏ i, [c i - s/2, c i + s/2]`. -/
def closedCube (c : Vec3) (s : ℝ) : Set Vec3 :=
  closedBox (fun i => c i - s / 2) (fun i => c i + s / 2)

lemma mem_closedCube {c x : Vec3} {s : ℝ} :
    x ∈ closedCube c s ↔ ∀ i : Fin 3, |x i - c i| ≤ s / 2 := by
  simp only [closedCube, mem_closedBox, abs_le]
  constructor
  · intro h i
    have hi := h i
    constructor <;> linarith
  · intro h i
    have hi := h i
    constructor <;> linarith

lemma isClosed_closedCube (c : Vec3) (s : ℝ) : IsClosed (closedCube c s) :=
  isClosed_closedBox _ _

lemma isCompact_closedCube (c : Vec3) (s : ℝ) : IsCompact (closedCube c s) :=
  isCompact_closedBox _ _

lemma measurableSet_closedCube (c : Vec3) (s : ℝ) : MeasurableSet (closedCube c s) :=
  measurableSet_closedBox _ _

lemma volume_closedCube (c : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedCube c s) = ENNReal.ofReal (s ^ 3) := by
  rw [closedCube, volume_closedBox]
  have hsub : ∀ i : Fin 3, c i + s / 2 - (c i - s / 2) = s := fun i => by ring
  simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs]

lemma volume_closedCube_lt_top (c : Vec3) (s : ℝ) : volume (closedCube c s) < ⊤ := by
  rw [closedCube, volume_closedBox]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

lemma mem_closedCube_sub_iff {c a x : Vec3} {s : ℝ} :
    x - a ∈ closedCube c s ↔ x ∈ closedCube (c + a) s := by
  simp only [mem_closedCube, PiLp.sub_apply, PiLp.add_apply]
  refine forall_congr' fun i => ?_
  have heq : x i - a i - c i = x i - (c i + a i) := by ring
  rw [heq]

lemma closedCube_inter_measure_zero_of_sep {z z' : Vec3} {s : ℝ} (_hs : 0 ≤ s)
    (hsep : ∃ i : Fin 3, s ≤ |z i - z' i|) :
    volume (closedCube z s ∩ closedCube z' s) = 0 := by
  obtain ⟨i, hi⟩ := hsep
  -- The intersection lies in a closed box whose `i`-th side has width `≤ 0`.
  let a : Fin 3 → ℝ := fun j => max (z j - s / 2) (z' j - s / 2)
  let b : Fin 3 → ℝ := fun j => min (z j + s / 2) (z' j + s / 2)
  have hsub : closedCube z s ∩ closedCube z' s ⊆ closedBox a b := by
    intro x ⟨hx1, hx2⟩ j
    have h1 := mem_closedBox.1 hx1 j
    have h2 := mem_closedBox.1 hx2 j
    exact ⟨max_le h1.1 h2.1, le_min h1.2 h2.2⟩
  have hle : b i ≤ a i := by
    dsimp only [a, b]
    rcases le_abs.1 hi with h | h
    · exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
    · exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))
  have hvol0 : volume (closedBox a b) = 0 := by
    rw [volume_closedBox]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact ENNReal.ofReal_eq_zero.2 (by linarith)
  exact measure_mono_null hsub hvol0

/-- Sharp bound on the volume of a translated cube difference:
`volume (closedCube Y L \ closedCube Y' L) ≤ ENNReal.ofReal (L ^ 2 * ∑ i, |Y i - Y' i|)`. -/
lemma volume_closedCube_diff_le {L : ℝ} (hL : 0 ≤ L) (Y Y' : Vec3) :
    volume (closedCube Y L \ closedCube Y' L) ≤
      ENNReal.ofReal (L ^ 2 * ∑ i : Fin 3, |Y i - Y' i|) := by
  -- Cover `closedCube Y L \ closedCube Y' L` by three thin slabs (one per coordinate `i`).
  let slab (i : Fin 3) : Set Vec3 :=
    closedBox
      (fun j => if j = i then
          if Y i ≤ Y' i then Y i - L / 2 else max (Y i - L / 2) (Y' i + L / 2)
        else Y j - L / 2)
      (fun j => if j = i then
          if Y i ≤ Y' i then min (Y i + L / 2) (Y' i - L / 2) else Y i + L / 2
        else Y j + L / 2)
  have hcov : closedCube Y L \ closedCube Y' L ⊆ ⋃ i : Fin 3, slab i := by
    intro x ⟨hxY, hxY'⟩
    simp only [closedCube, mem_closedBox, not_forall] at hxY hxY'
    obtain ⟨i, hi⟩ := hxY'
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      have hxj := hxY j
      by_cases hord : Y j ≤ Y' j
      · simp only [hord, ↓reduceIte]
        have hlt : x j < Y' j - L / 2 := by
          by_contra hge
          push Not at hge
          exact hi ⟨hge, by linarith [hxj.2]⟩
        exact ⟨hxj.1, le_min hxj.2 hlt.le⟩
      · simp only [hord, ↓reduceIte]
        have hgt : Y' j + L / 2 < x j := by
          by_contra hle
          push Not at hle
          exact hi ⟨by linarith [hxj.1], hle⟩
        exact ⟨max_le hxj.1 hgt.le, hxj.2⟩
    · simp only [hj, ↓reduceIte]
      exact hxY j
  have hslab : ∀ i : Fin 3, volume (slab i) ≤ ENNReal.ofReal (L ^ 2 * |Y i - Y' i|) := fun i => by
    dsimp only [slab]
    rw [volume_closedBox]
    have hwidth_i :
        (if Y i ≤ Y' i then min (Y i + L / 2) (Y' i - L / 2) else Y i + L / 2) -
        (if Y i ≤ Y' i then Y i - L / 2 else max (Y i - L / 2) (Y' i + L / 2)) ≤ |Y i - Y' i| := by
      split_ifs with hord
      · rw [abs_of_nonpos (by linarith)]
        have : min (Y i + L / 2) (Y' i - L / 2) ≤ Y' i - L / 2 := min_le_right _ _
        linarith
      · rw [abs_of_pos (by linarith)]
        have : Y' i + L / 2 ≤ max (Y i - L / 2) (Y' i + L / 2) := le_max_right _ _
        linarith
    have hprod_le :
        ∏ j : Fin 3, ENNReal.ofReal
          ((if j = i then if Y i ≤ Y' i then min (Y i + L / 2) (Y' i - L / 2) else Y i + L / 2
            else Y j + L / 2) -
           (if j = i then if Y i ≤ Y' i then Y i - L / 2 else max (Y i - L / 2) (Y' i + L / 2)
            else Y j - L / 2)) ≤
        ∏ j : Fin 3, ENNReal.ofReal (if j = i then |Y i - Y' i| else L) := by
      gcongr with j _
      by_cases hj : j = i
      · subst hj; simpa only [↓reduceIte] using hwidth_i
      · simp only [hj, ↓reduceIte]; linarith
    refine hprod_le.trans ?_
    have heval : ∏ j : Fin 3, ENNReal.ofReal (if j = i then |Y i - Y' i| else L) =
        ENNReal.ofReal (L ^ 2 * |Y i - Y' i|) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by split_ifs <;> positivity)]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i, (if j = i then |Y i - Y' i| else L) = L ^ 2 := by
        rw [Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.1 hj).1,
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      rw [hrest, mul_comm]
    exact heval.le
  calc
    volume (closedCube Y L \ closedCube Y' L)
        ≤ volume (⋃ i : Fin 3, slab i) := measure_mono hcov
    _ ≤ ∑' i : Fin 3, volume (slab i) := measure_iUnion_le slab
    _ = ∑ i : Fin 3, volume (slab i) := tsum_fintype _
    _ ≤ ∑ i : Fin 3, ENNReal.ofReal (L ^ 2 * |Y i - Y' i|) := Finset.sum_le_sum fun i _ => hslab i
    _ = ENNReal.ofReal (∑ i : Fin 3, L ^ 2 * |Y i - Y' i|) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg L) (abs_nonneg _)).symm
    _ = ENNReal.ofReal (L ^ 2 * ∑ i : Fin 3, |Y i - Y' i|) := by rw [← Finset.mul_sum]

/-- Cauchy–Schwarz on `ℝ³`: `∑ i : Fin 3, |v i| ≤ √3 * ‖v‖`. -/
lemma sum_abs_vec3_le (v : Vec3) : ∑ i : Fin 3, |v i| ≤ Real.sqrt 3 * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun _ => (1 : ℝ)) (fun i => |v i|)
  have h1 : ∑ _i : Fin 3, (1 : ℝ) ^ 2 = 3 := by simp
  have h2 : ∑ i : Fin 3, |v i| ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec]
    exact Finset.sum_congr rfl fun i _ => sq_abs (v i)
  have h3 : (∑ i : Fin 3, |v i|) ^ 2 ≤ (Real.sqrt 3 * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simpa [h1, h2] using hcs
  have hnn1 : 0 ≤ ∑ i : Fin 3, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hnn2 : 0 ≤ Real.sqrt 3 * ‖v‖ := by positivity
  nlinarith

/-- **Sharp Lipschitz bound for cube averages (`appC_core`, `sec6_shell`)**:
for any measurable `f : Vec3 → ℝ` satisfying `0 ≤ f z ≤ τ` everywhere and any cube side `L > 0`,
the normalized cube average `g(Y) = L⁻³ ∫_{closedCube Y L} f` is `(√3 τ / L)`-Lipschitz in `Y`
(using `|A - B| ≤ max A B` for `A, B ≥ 0`, avoiding any spurious factor of `2`). -/
theorem abs_cubeAvg_sub_le {f : Vec3 → ℝ} {τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 < L)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_le : ∀ z, f z ≤ τ) (Y Y' : Vec3) :
    |(L ^ 3)⁻¹ * (∫ z in closedCube Y L, f z) - (L ^ 3)⁻¹ * (∫ z in closedCube Y' L, f z)| ≤
      (Real.sqrt 3 * τ / L) * ‖Y - Y'‖ := by
  have hInt_on : ∀ c : Vec3, IntegrableOn f (closedCube c L) volume := fun c =>
    IntegrableOn.of_bound (volume_closedCube_lt_top c L) hf_meas.restrict τ
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf_nn z)]; exact hf_le z)
  let C1 := closedCube Y L
  let C2 := closedCube Y' L
  have hC1 : MeasurableSet C1 := measurableSet_closedCube Y L
  have hC2 : MeasurableSet C2 := measurableSet_closedCube Y' L
  have hsplit1 : ∫ z in C1, f z = (∫ z in C1 ∩ C2, f z) + ∫ z in C1 \ C2, f z := by
    have hdisj : Disjoint (C1 ∩ C2) (C1 \ C2) := disjoint_sdiff_self_right.mono_left inter_subset_right
    rw [← setIntegral_union hdisj (hC1.diff hC2)
      ((hInt_on Y).mono_set inter_subset_left) ((hInt_on Y).mono_set sdiff_subset),
      inter_union_sdiff]
  have hsplit2 : ∫ z in C2, f z = (∫ z in C1 ∩ C2, f z) + ∫ z in C2 \ C1, f z := by
    have heq : C2 ∩ C1 = C1 ∩ C2 := inter_comm C2 C1
    have hdisj : Disjoint (C2 ∩ C1) (C2 \ C1) := disjoint_sdiff_self_right.mono_left inter_subset_right
    rw [← heq, ← setIntegral_union hdisj (hC2.diff hC1)
      ((hInt_on Y').mono_set inter_subset_left) ((hInt_on Y').mono_set sdiff_subset),
      inter_union_sdiff]
  have hdiff : (∫ z in C1, f z) - (∫ z in C2, f z) =
      (∫ z in C1 \ C2, f z) - (∫ z in C2 \ C1, f z) := by
    rw [hsplit1, hsplit2]; ring
  have hA_nn : 0 ≤ ∫ z in C1 \ C2, f z := setIntegral_nonneg (hC1.diff hC2) fun z _ => hf_nn z
  have hB_nn : 0 ≤ ∫ z in C2 \ C1, f z := setIntegral_nonneg (hC2.diff hC1) fun z _ => hf_nn z
  have hbound_diff : ∀ U V : Vec3,
      ∫ z in closedCube U L \ closedCube V L, f z ≤ τ * (Real.sqrt 3 * L ^ 2 * ‖U - V‖) := fun U V => by
    have hvol_lt : volume (closedCube U L \ closedCube V L) < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) (volume_closedCube_lt_top U L)
    have hle1 : ∫ z in closedCube U L \ closedCube V L, f z ≤
        ∫ _z in closedCube U L \ closedCube V L, τ :=
      setIntegral_mono_on ((hInt_on U).mono_set sdiff_subset) (integrableOn_const hvol_lt.ne)
        ((measurableSet_closedCube U L).diff (measurableSet_closedCube V L)) fun z _ => hf_le z
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hle1
    have hvol_real : (volume (closedCube U L \ closedCube V L)).toReal ≤
        L ^ 2 * ∑ i : Fin 3, |U i - V i| := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_closedCube_diff_le hL.le U V)
      rwa [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg L)
        (Finset.sum_nonneg fun i _ => abs_nonneg _))] at h1
    have hcs : L ^ 2 * ∑ i : Fin 3, |U i - V i| ≤ Real.sqrt 3 * L ^ 2 * ‖U - V‖ := by
      have hsum := sum_abs_vec3_le (U - V)
      have hcoord : ∑ i : Fin 3, |U i - V i| = ∑ i : Fin 3, |(U - V) i| := by
        refine Finset.sum_congr rfl fun i _ => rfl
      rw [hcoord]
      nlinarith [sq_nonneg L]
    nlinarith [le_trans hvol_real hcs]
  have hA_le : ∫ z in C1 \ C2, f z ≤ τ * (Real.sqrt 3 * L ^ 2 * ‖Y - Y'‖) := hbound_diff Y Y'
  have hB_le : ∫ z in C2 \ C1, f z ≤ τ * (Real.sqrt 3 * L ^ 2 * ‖Y - Y'‖) := by
    simpa only [norm_sub_rev] using hbound_diff Y' Y
  have habs_int : |(∫ z in C1, f z) - (∫ z in C2, f z)| ≤ τ * (Real.sqrt 3 * L ^ 2 * ‖Y - Y'‖) := by
    rw [hdiff, abs_le]
    constructor <;> linarith
  have hfactor : (L ^ 3)⁻¹ * (∫ z in C1, f z) - (L ^ 3)⁻¹ * (∫ z in C2, f z) =
      (L ^ 3)⁻¹ * ((∫ z in C1, f z) - (∫ z in C2, f z)) := by ring
  rw [hfactor, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hL 3))]
  calc
    (L ^ 3)⁻¹ * |(∫ z in C1, f z) - (∫ z in C2, f z)|
        ≤ (L ^ 3)⁻¹ * (τ * (Real.sqrt 3 * L ^ 2 * ‖Y - Y'‖)) :=
          mul_le_mul_of_nonneg_left habs_int (inv_nonneg.2 (pow_nonneg hL.le 3))
    _ = (Real.sqrt 3 * τ / L) * ‖Y - Y'‖ := by field_simp [hL.ne']

/-! ### 2. Unitary Translation Representation on `RealFieldL2` -/

/-- Unitary spatial translation `(fieldTranslate a A)(x) = A(x - a)` on `RealFieldL2`. -/
def fieldTranslate (a : Vec3) : RealFieldL2 ≃ₗᵢ[ℝ] RealFieldL2 :=
  { toLinearEquiv :=
      { toFun := Lp.compMeasurePreserving (fun x : Vec3 => x - a)
          (MeasureTheory.measurePreserving_sub_right volume a)
        invFun := Lp.compMeasurePreserving (fun x : Vec3 => x - (-a))
          (MeasureTheory.measurePreserving_sub_right volume (-a))
        map_add' := fun A B => map_add _ A B
        map_smul' := fun c A => by
          apply Lp.ext
          filter_upwards [
            Lp.coeFn_compMeasurePreserving (c • A)
              (MeasureTheory.measurePreserving_sub_right volume a),
            Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x : Vec3 => x - a)
              (MeasureTheory.measurePreserving_sub_right volume a) A),
            (MeasureTheory.measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_smul c A),
            Lp.coeFn_compMeasurePreserving A
              (MeasureTheory.measurePreserving_sub_right volume a)] with x h1 h2 h3 h4
          simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at h1 h2 h3 h4 ⊢
          rw [h1, h3, h2, h4]
        left_inv := fun A => by
          apply Lp.ext
          filter_upwards [
            Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (fun x : Vec3 => x - a)
              (MeasureTheory.measurePreserving_sub_right volume a) A)
              (MeasureTheory.measurePreserving_sub_right volume (-a)),
            (MeasureTheory.measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving A
                (MeasureTheory.measurePreserving_sub_right volume a))] with x h1 h2
          simp only [Function.comp_apply] at h1 h2
          rw [h1, h2, sub_neg_eq_add, add_sub_cancel_right]
        right_inv := fun A => by
          apply Lp.ext
          filter_upwards [
            Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (fun x : Vec3 => x - (-a))
              (MeasureTheory.measurePreserving_sub_right volume (-a)) A)
              (MeasureTheory.measurePreserving_sub_right volume a),
            (MeasureTheory.measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving A
                (MeasureTheory.measurePreserving_sub_right volume (-a)))] with x h1 h2
          simp only [Function.comp_apply] at h1 h2
          rw [h1, h2, sub_neg_eq_add, sub_add_cancel] }
    norm_map' := fun A =>
      Lp.norm_compMeasurePreserving A (MeasureTheory.measurePreserving_sub_right volume a) }

lemma fieldTranslate_coeFn_ae (a : Vec3) (A : RealFieldL2) :
    (fun x : Vec3 => (fieldTranslate a A) x) =ᵐ[volume] fun x => A (x - a) :=
  Lp.coeFn_compMeasurePreserving A (MeasureTheory.measurePreserving_sub_right volume a)

lemma fieldTranslate_zero (A : RealFieldL2) : fieldTranslate 0 A = A := by
  apply Lp.ext
  filter_upwards [fieldTranslate_coeFn_ae 0 A] with x hx
  simpa only [sub_zero] using hx

lemma fieldTranslate_add (a b : Vec3) (A : RealFieldL2) :
    fieldTranslate (a + b) A = fieldTranslate a (fieldTranslate b A) := by
  apply Lp.ext
  filter_upwards [
    fieldTranslate_coeFn_ae (a + b) A,
    fieldTranslate_coeFn_ae a (fieldTranslate b A),
    (MeasureTheory.measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      (fieldTranslate_coeFn_ae b A)] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, sub_add_eq_sub_sub]

lemma fieldTranslate_symm (a : Vec3) (A : RealFieldL2) :
    (fieldTranslate a).symm A = fieldTranslate (-a) A := rfl

lemma fieldTranslate_neg_apply (a : Vec3) (A : RealFieldL2) :
    fieldTranslate (-a) (fieldTranslate a A) = A :=
  (fieldTranslate a).symm_apply_apply A

lemma fieldTranslate_apply_neg (a : Vec3) (A : RealFieldL2) :
    fieldTranslate a (fieldTranslate (-a) A) = A :=
  (fieldTranslate a).apply_symm_apply A

lemma inner_fieldTranslate_left (a : Vec3) (A B : RealFieldL2) :
    ⟪fieldTranslate a A, B⟫_ℝ = ⟪A, fieldTranslate (-a) B⟫_ℝ := by
  have h := (fieldTranslate a).inner_map_map A (fieldTranslate (-a) B)
  rwa [fieldTranslate_apply_neg] at h

/-- Strong continuity of spatial translation on `L²(ℝ³; ℝ³)`:
`a ↦ fieldTranslate a A` is continuous for every `A ∈ RealFieldL2`. -/
theorem continuous_fieldTranslate (A : RealFieldL2) :
    Continuous (fun a : Vec3 => fieldTranslate a A) := by
  rw [Metric.continuous_iff]
  intro a₀ ε hε
  -- Approximate `A` by a compactly supported continuous function `g` within `ε / 3`.
  have hmem : MemLp (fun x : Vec3 => A x) 2 volume := Lp.memLp A
  have hε3 : ENNReal.ofReal (ε / 3) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨g, hg_cs, hg_dist, hg_cont, hg_mem⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε3
  let G : RealFieldL2 := hg_mem.toLp g
  have hAG : ‖A - G‖ ≤ ε / 3 := by
    have hsub_ae : (fun x => (A - G) x) =ᵐ[volume] fun x => A x - g x := by
      filter_upwards [Lp.coeFn_sub A G, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
    rwa [ENNReal.toReal_ofReal (by linarith)] at hto
  -- Bound the support of `x ↦ g(x - a) - g(x - a₀)` for `‖a - a₀‖ < 1`.
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : Vec3)
  let B : Set Vec3 := Metric.closedBall a₀ (max R 0 + 2)
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set V : ℝ := (volume B).toReal + 1
  have hV_pos : 0 < V := by positivity
  -- Uniform continuity of `g` yields `δ' > 0` such that `‖x - y‖ < δ' → ‖g x - g y‖ < ε / (4 √V)`.
  have huc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ', hδ'_pos, hδ'⟩ := huc (ε / (4 * Real.sqrt V)) (by positivity)
  refine ⟨min 1 δ', lt_min zero_lt_one hδ'_pos, fun a ha => ?_⟩
  have ha1 : ‖a - a₀‖ < 1 := by
    rw [dist_eq_norm] at ha; exact lt_of_lt_of_le ha (min_le_left _ _)
  have haδ : ‖a - a₀‖ < δ' := by
    rw [dist_eq_norm] at ha; exact lt_of_lt_of_le ha (min_le_right _ _)
  have hGG : ‖fieldTranslate a G - fieldTranslate a₀ G‖ ≤ ε / 4 := by
    have hsq : ‖fieldTranslate a G - fieldTranslate a₀ G‖ ^ 2 ≤ (ε / 4) ^ 2 := by
      have hae : (fun x : Vec3 => ‖(fieldTranslate a G - fieldTranslate a₀ G) x‖ ^ 2) =ᵐ[volume]
          fun x => ‖g (x - a) - g (x - a₀)‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (fieldTranslate a G) (fieldTranslate a₀ G),
          fieldTranslate_coeFn_ae a G, fieldTranslate_coeFn_ae a₀ G,
          (MeasureTheory.measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
            hg_mem.coeFn_toLp,
          (MeasureTheory.measurePreserving_sub_right volume a₀).quasiMeasurePreserving.ae_eq_comp
            hg_mem.coeFn_toLp] with x h1 h2 h3 h4 h5
        simp only [Function.comp_apply] at h4 h5
        rw [h1, Pi.sub_apply, h2, h3, h4, h5]
      have hnorm_sq : ‖fieldTranslate a G - fieldTranslate a₀ G‖ ^ 2 =
          ∫ x : Vec3, ‖(fieldTranslate a G - fieldTranslate a₀ G) x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
      rw [hnorm_sq, integral_congr_ae hae]
      have hsupp : ∀ x ∉ B, ‖g (x - a) - g (x - a₀)‖ ^ 2 = 0 := fun x hx => by
        have hgt : max R 0 + 2 < ‖x - a₀‖ := by
          simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx
        have h1 : x - a₀ ∉ tsupport g := fun hm => by
          have := hR hm
          simp only [Metric.mem_closedBall, dist_zero_right] at this
          linarith [le_max_left R 0]
        have h2 : x - a ∉ tsupport g := fun hm => by
          have hxm := hR hm
          simp only [Metric.mem_closedBall, dist_zero_right] at hxm
          have htri : ‖x - a₀‖ ≤ ‖x - a‖ + ‖a - a₀‖ := by
            have heq : x - a₀ = (x - a) + (a - a₀) := by abel
            rw [heq]; exact norm_add_le _ _
          linarith [le_max_left R 0]
        rw [image_eq_zero_of_notMem_tsupport h2, image_eq_zero_of_notMem_tsupport h1, sub_self,
          norm_zero, zero_pow two_ne_zero]
      have hind_eq : (fun x : Vec3 => ‖g (x - a) - g (x - a₀)‖ ^ 2) =
          B.indicator (fun x : Vec3 => ‖g (x - a) - g (x - a₀)‖ ^ 2) := by
        ext x
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hsupp x hx]
      rw [hind_eq, integral_indicator hB_meas]
      have hpt : ∀ x ∈ B, ‖g (x - a) - g (x - a₀)‖ ^ 2 ≤ (ε / (4 * Real.sqrt V)) ^ 2 := fun x _ => by
        have hdist : dist (x - a) (x - a₀) < δ' := by
          rw [dist_eq_norm]
          have heq : (x - a) - (x - a₀) = -(a - a₀) := by abel
          rw [heq, norm_neg]; exact haδ
        have hlt := hδ' hdist
        rw [dist_eq_norm] at hlt
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      have hint_lhs : IntegrableOn (fun x : Vec3 => ‖g (x - a) - g (x - a₀)‖ ^ 2) B volume := by
        have hcont : Continuous (fun x : Vec3 => ‖g (x - a) - g (x - a₀)‖ ^ 2) :=
          ((hg_cont.comp (continuous_id.sub continuous_const)).sub
            (hg_cont.comp (continuous_id.sub continuous_const))).norm.pow 2
        exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      calc
        ∫ x in B, ‖g (x - a) - g (x - a₀)‖ ^ 2
            ≤ ∫ _x in B, (ε / (4 * Real.sqrt V)) ^ 2 :=
              setIntegral_mono_on hint_lhs (integrableOn_const hB_fin.ne) hB_meas hpt
        _ = (volume B).toReal * (ε / (4 * Real.sqrt V)) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ V * (ε / (4 * Real.sqrt V)) ^ 2 := by
              have hleV : (volume B).toReal ≤ V := by dsimp only [V]; linarith
              exact mul_le_mul_of_nonneg_right hleV (sq_nonneg _)
        _ = (ε / 4) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hV_pos.le]
              field_simp [hV_pos.ne']
    nlinarith [norm_nonneg (fieldTranslate a G - fieldTranslate a₀ G)]
  rw [dist_eq_norm]
  have htri : fieldTranslate a A - fieldTranslate a₀ A =
      fieldTranslate a (A - G) + (fieldTranslate a G - fieldTranslate a₀ G) +
      fieldTranslate a₀ (G - A) := by
    rw [map_sub, map_sub]; abel
  rw [htri]
  calc
    ‖fieldTranslate a (A - G) + (fieldTranslate a G - fieldTranslate a₀ G) +
        fieldTranslate a₀ (G - A)‖
        ≤ ‖fieldTranslate a (A - G) + (fieldTranslate a G - fieldTranslate a₀ G)‖ +
          ‖fieldTranslate a₀ (G - A)‖ := norm_add_le _ _
    _ ≤ (‖fieldTranslate a (A - G)‖ + ‖fieldTranslate a G - fieldTranslate a₀ G‖) +
          ‖fieldTranslate a₀ (G - A)‖ := by linarith [norm_add_le (fieldTranslate a (A - G)) (fieldTranslate a G - fieldTranslate a₀ G)]
    _ = ‖A - G‖ + ‖fieldTranslate a G - fieldTranslate a₀ G‖ + ‖A - G‖ := by
          rw [(fieldTranslate a).norm_map, (fieldTranslate a₀).norm_map, norm_sub_rev]
    _ ≤ ε / 3 + ε / 4 + ε / 3 := by linarith
    _ < ε := by linarith

/-! ### 3. Translation-Covariant Block Projection Family `BlockProj` -/

/-- A translation-covariant block projection family of side `s > 0` on `RealFieldL2`:
specified by a closed subspace `K₀ ⊆ RealFieldL2` of fields supported a.e. inside the
reference block `closedCube 0 s` (in Paper II, `K₀ = (∇ H¹(Q₀))⊥` inside `L²(Q₀; ℝ³)`). -/
structure BlockProj (s : ℝ) where
  hs : 0 < s
  K₀ : Submodule ℝ RealFieldL2
  isClosed_K₀ : IsClosed (K₀ : Set RealFieldL2)
  supp_K₀ : ∀ A ∈ K₀, ∀ᵐ x : Vec3, x ∉ closedCube 0 s → A x = 0

namespace BlockProj

variable {s : ℝ} (P : BlockProj s)

/-- Completeness instance on `P.K₀` from closedness in the Hilbert space `RealFieldL2`. -/
instance instCompleteSpaceK₀ : CompleteSpace P.K₀ := P.isClosed_K₀.completeSpace_coe

/-- Orthogonal projection onto `P.K₀` viewed as a bounded operator on `RealFieldL2`. -/
def proj₀ : RealFieldL2 →L[ℝ] RealFieldL2 :=
  P.K₀.subtypeL.comp P.K₀.orthogonalProjectionOnto

lemma proj₀_mem (A : RealFieldL2) : P.proj₀ A ∈ P.K₀ :=
  (P.K₀.orthogonalProjectionOnto A).2

lemma proj₀_idempotent (A : RealFieldL2) : P.proj₀ (P.proj₀ A) = P.proj₀ A := by
  dsimp only [proj₀, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (P.K₀.orthogonalProjectionOnto A))

lemma proj₀_symmetric (A B : RealFieldL2) : ⟪P.proj₀ A, B⟫_ℝ = ⟪A, P.proj₀ B⟫_ℝ := by
  have h1 : ⟪P.proj₀ A, B - P.proj₀ B⟫_ℝ = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal B) (P.proj₀ A) (P.proj₀_mem A)
  have h2 : ⟪A - P.proj₀ A, P.proj₀ B⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.sub_starProjection_mem_orthogonal A) (P.proj₀ B) (P.proj₀_mem B)
  rw [inner_sub_right] at h1
  rw [inner_sub_left] at h2
  linarith

lemma proj₀_norm_le (A : RealFieldL2) : ‖P.proj₀ A‖ ≤ ‖A‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le P.K₀ A

/-- Orthogonal projection `P'_{Q(z)} = τ_z ∘ P₀ ∘ τ_{-z}` onto the translated block `Q(z)`. -/
def projAt (z : Vec3) : RealFieldL2 →L[ℝ] RealFieldL2 :=
  (fieldTranslate z).toLinearIsometry.toContinuousLinearMap.comp
    (P.proj₀.comp (fieldTranslate (-z)).toLinearIsometry.toContinuousLinearMap)

lemma projAt_apply (z : Vec3) (A : RealFieldL2) :
    P.projAt z A = fieldTranslate z (P.proj₀ (fieldTranslate (-z) A)) := rfl

lemma projAt_idempotent (z : Vec3) (A : RealFieldL2) :
    P.projAt z (P.projAt z A) = P.projAt z A := by
  rw [projAt_apply, projAt_apply, fieldTranslate_neg_apply, P.proj₀_idempotent]

lemma projAt_symmetric (z : Vec3) (A B : RealFieldL2) :
    ⟪P.projAt z A, B⟫_ℝ = ⟪A, P.projAt z B⟫_ℝ := by
  rw [projAt_apply, projAt_apply, inner_fieldTranslate_left, P.proj₀_symmetric,
    ← (fieldTranslate z).inner_map_map, fieldTranslate_apply_neg]

lemma projAt_norm_le (z : Vec3) (A : RealFieldL2) : ‖P.projAt z A‖ ≤ ‖A‖ := by
  rw [projAt_apply, (fieldTranslate z).norm_map]
  exact (P.proj₀_norm_le _).trans ((fieldTranslate (-z)).norm_map A).le

lemma projAt_translate (z a : Vec3) (A : RealFieldL2) :
    P.projAt z (fieldTranslate a A) = fieldTranslate a (P.projAt (z - a) A) := by
  rw [projAt_apply, projAt_apply, ← fieldTranslate_add, ← fieldTranslate_add]
  have h1 : a + (z - a) = z := by abel
  have h2 : -z + a = -(z - a) := by abel
  rw [h1, h2]

lemma continuous_projAt_center (A : RealFieldL2) :
    Continuous (fun z : Vec3 => P.projAt z A) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.1
    (continuous_fieldTranslate (P.proj₀ (fieldTranslate (-z₀) A))) z₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.1
    ((continuous_fieldTranslate A).comp continuous_neg) z₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
  have hz1 : dist z z₀ < δ₁ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : dist z z₀ < δ₂ := lt_of_lt_of_le hz (min_le_right _ _)
  have hd1 : ‖fieldTranslate z (P.proj₀ (fieldTranslate (-z₀) A)) -
      fieldTranslate z₀ (P.proj₀ (fieldTranslate (-z₀) A))‖ < ε / 2 := by
    simpa only [dist_eq_norm] using h1 z hz1
  have hd2 : ‖fieldTranslate (-z) A - fieldTranslate (-z₀) A‖ < ε / 2 := by
    simpa only [dist_eq_norm, Function.comp_apply] using h2 z hz2
  rw [dist_eq_norm, projAt_apply, projAt_apply]
  have htri : fieldTranslate z (P.proj₀ (fieldTranslate (-z) A)) -
      fieldTranslate z₀ (P.proj₀ (fieldTranslate (-z₀) A)) =
      fieldTranslate z (P.proj₀ (fieldTranslate (-z) A - fieldTranslate (-z₀) A)) +
      (fieldTranslate z (P.proj₀ (fieldTranslate (-z₀) A)) -
       fieldTranslate z₀ (P.proj₀ (fieldTranslate (-z₀) A))) := by
    rw [map_sub, map_sub]; abel
  rw [htri]
  have hn1 : ‖fieldTranslate z (P.proj₀ (fieldTranslate (-z) A - fieldTranslate (-z₀) A))‖ ≤
      ‖fieldTranslate (-z) A - fieldTranslate (-z₀) A‖ := by
    rw [(fieldTranslate z).norm_map]
    exact P.proj₀_norm_le _
  have hn2 := norm_add_le
    (fieldTranslate z (P.proj₀ (fieldTranslate (-z) A - fieldTranslate (-z₀) A)))
    (fieldTranslate z (P.proj₀ (fieldTranslate (-z₀) A)) -
      fieldTranslate z₀ (P.proj₀ (fieldTranslate (-z₀) A)))
  linarith

/-- `P.projAt z A` vanishes a.e. outside `closedCube z s`. -/
lemma projAt_ae_zero_outside (z : Vec3) (A : RealFieldL2) :
    ∀ᵐ x : Vec3, x ∉ closedCube z s → (P.projAt z A) x = 0 := by
  have h0 := P.supp_K₀ _ (P.proj₀_mem (fieldTranslate (-z) A))
  have hcomp := (MeasureTheory.measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp
    (show (fun x => x ∉ closedCube 0 s → (P.proj₀ (fieldTranslate (-z) A)) x = 0) =ᵐ[volume]
      fun _ => True from by filter_upwards [h0] with x hx; exact eq_true hx)
  filter_upwards [fieldTranslate_coeFn_ae z (P.proj₀ (fieldTranslate (-z) A)), hcomp]
    with x h1 h2 hx
  have hnot : x - z ∉ closedCube 0 s := by
    rwa [mem_closedCube_sub_iff, zero_add]
  have htrue := of_eq_true h2
  rw [projAt_apply, h1]
  exact htrue hnot

/-- **Disjoint-block orthogonality**: if `|z i - z' i| ≥ s` for some coordinate `i`, then
`⟪P.projAt z A, P.projAt z' B⟫_ℝ = 0`. -/
theorem inner_projAt_eq_zero_of_sep {z z' : Vec3} (hsep : ∃ i : Fin 3, s ≤ |z i - z' i|)
    (A B : RealFieldL2) :
    ⟪P.projAt z A, P.projAt z' B⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hnull : (closedCube z s ∩ closedCube z' s)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact closedCube_inter_measure_zero_of_sep P.hs.le hsep
  have hzero : (fun x : Vec3 => ⟪(P.projAt z A) x, (P.projAt z' B) x⟫_ℝ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hnull, P.projAt_ae_zero_outside z A, P.projAt_ae_zero_outside z' B]
      with x hx h1 h2
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hx
    rcases hx with hx1 | hx2
    · rw [h1 hx1, inner_zero_left]
    · rw [h2 hx2, inner_zero_right]
  rw [integral_congr_ae hzero, integral_zero]

/-! ### 4. Block Energy `u'_{Q(z)}`, Saturated Level, and Block Gradient `v_z` -/

/-- Block projected squared field norm `u'_{Q(z)}(A) = ‖P'_{Q(z)} A‖²`. -/
def blockEnergy (z : Vec3) (A : RealFieldL2) : ℝ :=
  ‖P.projAt z A‖ ^ 2

lemma blockEnergy_nonneg (z : Vec3) (A : RealFieldL2) : 0 ≤ P.blockEnergy z A :=
  sq_nonneg _

lemma blockEnergy_translate (z a : Vec3) (A : RealFieldL2) :
    P.blockEnergy z (fieldTranslate a A) = P.blockEnergy (z - a) A := by
  simp only [blockEnergy, projAt_translate, (fieldTranslate a).norm_map]

lemma continuous_blockEnergy_center (A : RealFieldL2) :
    Continuous (fun z : Vec3 => P.blockEnergy z A) :=
  (P.continuous_projAt_center A).norm.pow 2

/-- Exact Fréchet derivative of `A ↦ ‖P_z A‖²`: `D(u'_z)(A) = ⟪2 P_z A, ·⟫`. -/
lemma hasFDerivAt_blockEnergy (z : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun B => P.blockEnergy z B) (innerSL ℝ ((2 : ℝ) • P.projAt z A)) A := by
  have h1 : HasFDerivAt (fun B : RealFieldL2 => ⟪P.projAt z B, P.projAt z B⟫_ℝ)
      ((innerSL ℝ (P.projAt z A)).comp (P.projAt z) +
       (innerSL ℝ (P.projAt z A)).comp (P.projAt z)) A := by
    have hp := (P.projAt z).hasFDerivAt (x := A)
    have hinner := hp.inner ℝ hp
    convert hinner using 1
    ext B
    simp [innerSL_apply_apply, real_inner_comm]
  have hfun : (fun B => P.blockEnergy z B) = fun B => ⟪P.projAt z B, P.projAt z B⟫_ℝ := by
    ext B; exact (real_inner_self_eq_norm_sq _).symm
  rw [hfun]
  convert h1 using 1
  ext B
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real]
  conv_rhs => rw [P.projAt_symmetric, P.projAt_idempotent]
  rw [P.projAt_symmetric]
  ring

/-- Saturated block level `sat_τ(u'_{Q(z)}(A) / |Q|)` with `|Q| = s³`. -/
def satLevel (τ : ℝ) (z : Vec3) (A : RealFieldL2) : ℝ :=
  sat τ (P.blockEnergy z A / s ^ 3)

lemma satLevel_range {τ : ℝ} (hτ : 0 < τ) (z : Vec3) (A : RealFieldL2) :
    0 ≤ P.satLevel τ z A ∧ P.satLevel τ z A ≤ τ := by
  have hu : 0 ≤ P.blockEnergy z A / s ^ 3 := div_nonneg (P.blockEnergy_nonneg z A) (pow_nonneg P.hs.le 3)
  exact ⟨sat_nonneg hτ hu, sat_le_tau hτ⟩

lemma satLevel_translate (τ : ℝ) (z a : Vec3) (A : RealFieldL2) :
    P.satLevel τ z (fieldTranslate a A) = P.satLevel τ (z - a) A := by
  simp only [satLevel, blockEnergy_translate]

lemma continuous_satLevel_center (τ : ℝ) (A : RealFieldL2) :
    Continuous (fun z : Vec3 => P.satLevel τ z A) := by
  unfold satLevel sat
  exact continuous_const.mul
    (continuous_const.sub (Real.continuous_exp.comp
      (((P.continuous_blockEnergy_center A).div_const (s ^ 3)).neg.div_const τ)))

/-- Unprojected block gradient `v_z(A) = (2 / s³) exp(-(u'_z(A)/s³)/τ) P_z A ∈ RealFieldL2`. -/
def blockGrad (τ : ℝ) (z : Vec3) (A : RealFieldL2) : RealFieldL2 :=
  ((2 / s ^ 3) * Real.exp (-(P.blockEnergy z A / s ^ 3) / τ)) • P.projAt z A

lemma blockGrad_translate (τ : ℝ) (z a : Vec3) (A : RealFieldL2) :
    P.blockGrad τ z (fieldTranslate a A) = fieldTranslate a (P.blockGrad τ (z - a) A) := by
  simp only [blockGrad, blockEnergy_translate, projAt_translate, map_smul]

lemma continuous_blockGrad_center (τ : ℝ) (A : RealFieldL2) :
    Continuous (fun z : Vec3 => P.blockGrad τ z A) := by
  unfold blockGrad
  exact (continuous_const.mul (Real.continuous_exp.comp
    (((P.continuous_blockEnergy_center A).div_const (s ^ 3)).neg.div_const τ))).smul
    (P.continuous_projAt_center A)

/-- Exact Fréchet derivative of `A ↦ sat_τ(u'_{Q(z)}(A) / s³)` (`D(satLevel) = ⟪v_z, ·⟫`). -/
theorem hasFDerivAt_satLevel {τ : ℝ} (hτ : 0 < τ) (z : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun B => P.satLevel τ z B) (innerSL ℝ (P.blockGrad τ z A)) A := by
  have hs3 : s ^ 3 ≠ 0 := (pow_pos P.hs 3).ne'
  have h1 : HasFDerivAt (fun B => P.blockEnergy z B / s ^ 3)
      ((s ^ 3)⁻¹ • innerSL ℝ ((2 : ℝ) • P.projAt z A)) A := by
    have hmul := (P.hasFDerivAt_blockEnergy z A).const_smul ((s ^ 3)⁻¹)
    have hfn : (fun B => P.blockEnergy z B / s ^ 3) = fun B => (s ^ 3)⁻¹ • P.blockEnergy z B := by
      ext B; simp [div_eq_inv_mul]
    rw [hfn]
    exact hmul
  have hsat : HasDerivAt (sat τ) (Real.exp (-(P.blockEnergy z A / s ^ 3) / τ))
      (P.blockEnergy z A / s ^ 3) := by
    unfold sat
    have hd1 : HasDerivAt (fun u : ℝ => -u / τ) (-1 / τ) (P.blockEnergy z A / s ^ 3) := by
      simpa using (hasDerivAt_id' (P.blockEnergy z A / s ^ 3)).neg.div_const τ
    have hd2 : HasDerivAt (fun u : ℝ => τ * (1 - Real.exp (-u / τ)))
        (τ * -(Real.exp (-(P.blockEnergy z A / s ^ 3) / τ) * (-1 / τ)))
        (P.blockEnergy z A / s ^ 3) :=
      (hd1.exp.const_sub 1).const_mul τ
    convert hd2 using 1
    field_simp [hτ.ne']
  have hcomp := hsat.comp_hasFDerivAt A h1
  have hfn : (fun B => P.satLevel τ z B) = sat τ ∘ fun B => P.blockEnergy z B / s ^ 3 := rfl
  rw [hfn]
  have hder : innerSL ℝ (P.blockGrad τ z A) =
      Real.exp (-(P.blockEnergy z A / s ^ 3) / τ) •
        ((s ^ 3)⁻¹ • innerSL ℝ ((2 : ℝ) • P.projAt z A)) := by
    ext B
    simp only [blockGrad, smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    field_simp [hs3]
  rw [hder]
  exact hcomp

/-- **Paper II, Lemma 10.1 (`lem:Mw`) block-gradient bound**:
`‖v_z(A)‖² ≤ 2 τ / (e s³)` uniformly in `z` and `A`. -/
theorem norm_sq_blockGrad_le {τ : ℝ} (hτ : 0 < τ) (z : Vec3) (A : RealFieldL2) :
    ‖P.blockGrad τ z A‖ ^ 2 ≤ 2 * τ / (Real.exp 1 * s ^ 3) := by
  have hs3 : 0 < s ^ 3 := pow_pos P.hs 3
  set u : ℝ := P.blockEnergy z A / s ^ 3
  have hu : 0 ≤ u := div_nonneg (P.blockEnergy_nonneg z A) hs3.le
  have hnorm : ‖P.blockGrad τ z A‖ ^ 2 = (s ^ 3)⁻¹ * (4 * u * Real.exp (-2 * u / τ)) := by
    unfold blockGrad
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow, div_pow,
      ← Real.exp_nat_mul]
    have hbe : ‖P.projAt z A‖ ^ 2 = u * s ^ 3 := by
      dsimp only [u, blockEnergy]; field_simp [P.hs.ne']
    rw [hbe]
    have hexp : (2 : ℕ) * (-(P.blockEnergy z A / s ^ 3) / τ) = -2 * u / τ := by
      dsimp only [u]; push_cast; ring
    rw [hexp]
    field_simp [hs3.ne']
    ring
  rw [hnorm]
  have hsat := sat_grad_sq_le hτ hu
  have hmul := mul_le_mul_of_nonneg_left hsat (inv_nonneg.2 hs3.le)
  calc
    (s ^ 3)⁻¹ * (4 * u * Real.exp (-2 * u / τ))
        ≤ (s ^ 3)⁻¹ * (2 * τ / Real.exp 1) := hmul
    _ = 2 * τ / (Real.exp 1 * s ^ 3) := by field_simp [hs3.ne', (Real.exp_pos 1).ne']

/-- Disjointness of unprojected block gradients: `|z i - z' i| ≥ s → ⟪v_z, v_{z'}⟫ = 0`. -/
lemma inner_blockGrad_eq_zero_of_sep {τ : ℝ} {z z' : Vec3}
    (hsep : ∃ i : Fin 3, s ≤ |z i - z' i|) (A B : RealFieldL2) :
    ⟪P.blockGrad τ z A, P.blockGrad τ z' B⟫_ℝ = 0 := by
  simp only [blockGrad, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    P.inner_projAt_eq_zero_of_sep hsep A B, mul_zero]

end BlockProj

/-! ### 5. Continuous Hilbert-Space Schur's Test -/

/-- **Continuous Hilbert-space Schur's test** (used in Lemma 10.1 `lem:Mw` and Proposition 7.3
`prop:Mprime`): for a real Hilbert space `H`, measurable family `v : Vec3 → H`, scalar weight
`a : Vec3 → ℝ`, and measurable set `S ⊆ ℝ³`, if `∀ z ∈ S, ∫ z' in S, |⟪v z, v z'⟫| ≤ M` (`M ≥ 0`),
then `‖∫ z in S, a z • v z‖² ≤ M * ∫ z in S, (a z)²`. -/
theorem hilbert_schur_test_setIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set Vec3} (hS : MeasurableSet S)
    {v : Vec3 → H} {a : Vec3 → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hv_meas : AEStronglyMeasurable v (volume.restrict S))
    (hav_int : IntegrableOn (fun z => a z • v z) S volume)
    (ha2_int : IntegrableOn (fun z => (a z) ^ 2) S volume)
    (hrow_int : ∀ z ∈ S, IntegrableOn (fun z' => |⟪v z, v z'⟫_ℝ|) S volume)
    (hrow : ∀ z ∈ S, ∫ z' in S, |⟪v z, v z'⟫_ℝ| ≤ M) :
    ‖∫ z in S, a z • v z‖ ^ 2 ≤ M * ∫ z in S, (a z) ^ 2 := by
  let μ := volume.restrict S
  have hinner_meas : AEStronglyMeasurable (fun p : Vec3 × Vec3 => |⟪v p.1, v p.2⟫_ℝ|) (μ.prod μ) :=
    continuous_abs.comp_aestronglyMeasurable ((hv_meas.comp_fst).inner (hv_meas.comp_snd))
  have hprod_sq1 : Integrable (fun p : Vec3 × Vec3 => (a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ|)
      (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ|)
        (μ.prod μ) := (ha2_int.aestronglyMeasurable.comp_fst).mul hinner_meas
    rw [MeasureTheory.integrable_prod_iff hm]
    constructor
    · filter_upwards [ae_restrict_mem hS] with z hz
      exact (hrow_int z hz).const_mul ((a z) ^ 2)
    · refine (ha2_int.const_mul M).mono' ?_ ?_
      · exact hm.norm.integral_prod_right'
      · filter_upwards [ae_restrict_mem hS] with z hz
        have hnorm_eq : ‖∫ z', ‖(a z) ^ 2 * |⟪v z, v z'⟫_ℝ|‖ ∂μ‖ =
            (a z) ^ 2 * ∫ z', |⟪v z, v z'⟫_ℝ| ∂μ := by
          have h1 : ∀ z', ‖(a z) ^ 2 * |⟪v z, v z'⟫_ℝ|‖ = (a z) ^ 2 * |⟪v z, v z'⟫_ℝ| := fun z' =>
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
          simp_rw [h1, integral_const_mul]
          exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ => abs_nonneg _))
        rw [hnorm_eq]
        have hle := mul_le_mul_of_nonneg_left (hrow z hz) (sq_nonneg (a z))
        linarith
  have hprod_sq2 : Integrable (fun p : Vec3 × Vec3 => (a p.2) ^ 2 * |⟪v p.1, v p.2⟫_ℝ|)
      (μ.prod μ) := by
    have hswap := ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).2 hprod_sq1
    refine hswap.congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, Prod.swap, real_inner_comm]
  have hprod_signed : Integrable (fun p : Vec3 × Vec3 => a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ)
      (μ.prod μ) := by
    refine ((hprod_sq1.add hprod_sq2).div_const 2).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hav_int.aestronglyMeasurable.comp_fst).inner
        (hav_int.aestronglyMeasurable.comp_snd)).congr (ae_of_all _ fun p => by
          simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          ring)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have ham : |a p.1| * |a p.2| ≤ ((a p.1) ^ 2 + (a p.2) ^ 2) / 2 := by
        have hsq : 0 ≤ (|a p.1| - |a p.2|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at hsq
        linarith
      have hmul := mul_le_mul_of_nonneg_right ham (abs_nonneg ⟪v p.1, v p.2⟫_ℝ)
      simp only [Pi.add_apply]
      linarith
  have hexp : ‖∫ z, a z • v z ∂μ‖ ^ 2 =
      ∫ z, ∫ z', a z * a z' * ⟪v z, v z'⟫_ℝ ∂μ ∂μ := by
    rw [← real_inner_self_eq_norm_sq]
    have hL : ⟪∫ z, a z • v z ∂μ, ∫ z', a z' • v z' ∂μ⟫_ℝ =
        ∫ z, ⟪a z • v z, ∫ z', a z' • v z' ∂μ⟫_ℝ ∂μ := by
      have hclm := (innerSL ℝ (∫ z', a z' • v z' ∂μ)).integral_comp_comm hav_int
      simpa only [innerSL_apply_apply, real_inner_comm] using hclm.symm
    rw [hL]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hR := (innerSL ℝ (a z • v z)).integral_comp_comm hav_int
    change ((innerSL ℝ) (a z • v z)) (∫ z', a z' • v z' ∂μ) = _
    rw [← hR]
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    simp only [innerSL_apply_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hbound_sq1 : ∫ p, (a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ| ∂(μ.prod μ) ≤
      M * ∫ z, (a z) ^ 2 ∂μ := by
    rw [integral_prod _ hprod_sq1, ← integral_const_mul]
    refine integral_mono_ae ?_ (ha2_int.const_mul M) ?_
    · exact hprod_sq1.integral_prod_left
    · filter_upwards [ae_restrict_mem hS] with z hz
      rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hrow z hz) (sq_nonneg (a z))
      linarith
  have hbound_sq2 : ∫ p, (a p.2) ^ 2 * |⟪v p.1, v p.2⟫_ℝ| ∂(μ.prod μ) =
      ∫ p, (a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ| ∂(μ.prod μ) := by
    rw [integral_prod_symm _ hprod_sq2, integral_prod _ hprod_sq1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    dsimp only
    rw [real_inner_comm]
  have hle_prod : ∫ p, a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ ∂(μ.prod μ) ≤
      ∫ p, ((a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ| + (a p.2) ^ 2 * |⟪v p.1, v p.2⟫_ℝ|) / 2 ∂(μ.prod μ) := by
    refine integral_mono hprod_signed ((hprod_sq1.add hprod_sq2).div_const 2) fun p => ?_
    have h1 : a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ ≤ |a p.1| * |a p.2| * |⟪v p.1, v p.2⟫_ℝ| := by
      calc a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ
          ≤ |a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ| := le_abs_self _
        _ = |a p.1| * |a p.2| * |⟪v p.1, v p.2⟫_ℝ| := by rw [abs_mul, abs_mul]
    have ham : |a p.1| * |a p.2| ≤ ((a p.1) ^ 2 + (a p.2) ^ 2) / 2 := by
      have hsq : 0 ≤ (|a p.1| - |a p.2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at hsq
      linarith
    have hmul := mul_le_mul_of_nonneg_right ham (abs_nonneg ⟪v p.1, v p.2⟫_ℝ)
    linarith
  rw [hexp, ← integral_prod _ hprod_signed]
  have hdiv : ∫ p, ((a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ| + (a p.2) ^ 2 * |⟪v p.1, v p.2⟫_ℝ|) / 2
        ∂(μ.prod μ) =
      ∫ p, (a p.1) ^ 2 * |⟪v p.1, v p.2⟫_ℝ| ∂(μ.prod μ) := by
    rw [integral_div, integral_add hprod_sq1 hprod_sq2, hbound_sq2]
    ring
  linarith

/-- Vector-valued (`ℝ³`) Hilbert-space Schur's test with optional contraction `P_T`:
`∑ μ : Fin 3, ‖P_T (∫ z in S, (a z μ) • v z)‖² ≤ M * ∫ z in S, ‖a z‖²`. -/
theorem hilbert_schur_test_vec3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P_T : H →L[ℝ] H) (hPT : ‖P_T‖ ≤ 1)
    {S : Set Vec3} (hS : MeasurableSet S)
    {v : Vec3 → H} {a : Vec3 → Vec3} {M : ℝ} (hM : 0 ≤ M)
    (hv_meas : AEStronglyMeasurable v (volume.restrict S))
    (hav_int : ∀ μ : Fin 3, IntegrableOn (fun z => (a z μ) • v z) S volume)
    (ha2_int : ∀ μ : Fin 3, IntegrableOn (fun z => (a z μ) ^ 2) S volume)
    (hrow_int : ∀ z ∈ S, IntegrableOn (fun z' => |⟪v z, v z'⟫_ℝ|) S volume)
    (hrow : ∀ z ∈ S, ∫ z' in S, |⟪v z, v z'⟫_ℝ| ≤ M) :
    ∑ μ : Fin 3, ‖P_T (∫ z in S, (a z μ) • v z)‖ ^ 2 ≤ M * ∫ z in S, ‖a z‖ ^ 2 := by
  have hcomp : ∀ μ : Fin 3,
      ‖P_T (∫ z in S, (a z μ) • v z)‖ ^ 2 ≤ M * ∫ z in S, (a z μ) ^ 2 := fun μ => by
    have hcon : ‖P_T (∫ z in S, (a z μ) • v z)‖ ≤ ‖∫ z in S, (a z μ) • v z‖ := by
      calc ‖P_T (∫ z in S, (a z μ) • v z)‖
          ≤ ‖P_T‖ * ‖∫ z in S, (a z μ) • v z‖ := P_T.le_opNorm _
        _ ≤ 1 * ‖∫ z in S, (a z μ) • v z‖ := mul_le_mul_of_nonneg_right hPT (norm_nonneg _)
        _ = ‖∫ z in S, (a z μ) • v z‖ := one_mul _
    exact (pow_le_pow_left₀ (norm_nonneg _) hcon 2).trans
      (hilbert_schur_test_setIntegral hS hM hv_meas (hav_int μ) (ha2_int μ) hrow_int hrow)
  calc
    ∑ μ : Fin 3, ‖P_T (∫ z in S, (a z μ) • v z)‖ ^ 2
        ≤ ∑ μ : Fin 3, M * ∫ z in S, (a z μ) ^ 2 := Finset.sum_le_sum fun μ _ => hcomp μ
    _ = M * ∑ μ : Fin 3, ∫ z in S, (a z μ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M * ∫ z in S, ∑ μ : Fin 3, (a z μ) ^ 2 := by
          rw [integral_finsetSum Finset.univ fun μ _ => ha2_int μ]
    _ = M * ∫ z in S, ‖a z‖ ^ 2 := by
          congr 1
          exact integral_congr_ae (ae_of_all _ fun z => (norm_sq_vec (a z)).symm)

namespace BlockProj

variable {s : ℝ} (P : BlockProj s)

/-! ### 6. Local Field Level `g_b^{(τ)}(Y; A)` and Unprojected Gradient `v_Y(A)` -/

/-- Local field level `g_b^{(τ)}(Y; A) = (2 b + s)⁻³ ∫_{closedCube Y (2 b + s)} sat_τ(u'_{Q(z)}(A) / |Q|) dz`
(`sec4_estimators`, Eq. (7.1)). -/
def localFieldLevel (τ b : ℝ) (Y : Vec3) (A : RealFieldL2) : ℝ :=
  ((2 * b + s) ^ 3)⁻¹ * ∫ z in closedCube Y (2 * b + s), P.satLevel τ z A

/-- Unprojected field gradient `v_Y(A) = (2 b + s)⁻³ ∫_{closedCube Y (2 b + s)} v_z(A) dz ∈ RealFieldL2`
(`sec7_proof`, `appC_core`). -/
def localFieldGrad (τ b : ℝ) (Y : Vec3) (A : RealFieldL2) : RealFieldL2 :=
  ((2 * b + s) ^ 3)⁻¹ • ∫ z in closedCube Y (2 * b + s), P.blockGrad τ z A

/-- `0 ≤ g_b^{(τ)}(Y; A) ≤ τ` for all `Y` and `A`. -/
theorem localFieldLevel_range {τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) (Y : Vec3) (A : RealFieldL2) :
    0 ≤ P.localFieldLevel τ b Y A ∧ P.localFieldLevel τ b Y A ≤ τ := by
  have hL : 0 < 2 * b + s := by linarith [P.hs]
  have hInt : IntegrableOn (fun z => P.satLevel τ z A) (closedCube Y (2 * b + s)) volume :=
    (P.continuous_satLevel_center τ A).continuousOn.integrableOn_compact
      (isCompact_closedCube Y (2 * b + s))
  unfold localFieldLevel
  constructor
  · exact mul_nonneg (inv_nonneg.2 (pow_nonneg hL.le 3))
      (setIntegral_nonneg (measurableSet_closedCube Y (2 * b + s)) fun z _ =>
        (P.satLevel_range hτ z A).1)
  · have hle : ∫ z in closedCube Y (2 * b + s), P.satLevel τ z A ≤
        ∫ _z in closedCube Y (2 * b + s), τ :=
      setIntegral_mono_on hInt (integrableOn_const (volume_closedCube_lt_top Y (2 * b + s)).ne)
        (measurableSet_closedCube Y (2 * b + s)) fun z _ => (P.satLevel_range hτ z A).2
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedCube Y hL.le,
      ENNReal.toReal_ofReal (pow_nonneg hL.le 3)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (pow_nonneg hL.le 3))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_pos hL 3).ne', one_mul] at hmul

/-- **Exact translation covariance of `g_b`** (`sec4_estimators`):
`g_b^{(τ)}(Y; τ_a A) = g_b^{(τ)}(Y - a; A)`. -/
theorem localFieldLevel_translate (τ b : ℝ) (Y a : Vec3) (A : RealFieldL2) :
    P.localFieldLevel τ b Y (fieldTranslate a A) = P.localFieldLevel τ b (Y - a) A := by
  unfold localFieldLevel
  congr 1
  simp_rw [P.satLevel_translate τ _ a A]
  have hpre : (fun z : Vec3 => z - a) ⁻¹' closedCube (Y - a) (2 * b + s) =
      closedCube Y (2 * b + s) := by
    ext z
    simp only [Set.mem_preimage, mem_closedCube_sub_iff, sub_add_cancel]
  have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) a
  have hemb : MeasurableEmbedding (fun z : Vec3 => z - a) :=
    (Homeomorph.subRight a).measurableEmbedding
  have hset := hmp.setIntegral_preimage_emb hemb (fun z => P.satLevel τ z A)
    (closedCube (Y - a) (2 * b + s))
  rwa [hpre] at hset

/-- **Sharp spatial Lipschitz bound for `g_b`** (`appC_core`, `sec6_shell`):
`|g_b^{(τ)}(Y; A) - g_b^{(τ)}(Y'; A)| ≤ (√3 τ / (2 b + s)) ‖Y - Y'‖`. -/
theorem localFieldLevel_lipschitz {τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b)
    (Y Y' : Vec3) (A : RealFieldL2) :
    |P.localFieldLevel τ b Y A - P.localFieldLevel τ b Y' A| ≤
      (Real.sqrt 3 * τ / (2 * b + s)) * ‖Y - Y'‖ :=
  abs_cubeAvg_sub_le hτ.le (by linarith [P.hs])
    (P.continuous_satLevel_center τ A).aestronglyMeasurable
    (fun z => (P.satLevel_range hτ z A).1)
    (fun z => (P.satLevel_range hτ z A).2) Y Y'

/-- Translation covariance of the unprojected field gradient `v_Y`:
`v_Y(τ_a A) = τ_a (v_{Y - a}(A))`. -/
theorem localFieldGrad_translate (τ b : ℝ) (Y a : Vec3) (A : RealFieldL2) :
    P.localFieldGrad τ b Y (fieldTranslate a A) =
      fieldTranslate a (P.localFieldGrad τ b (Y - a) A) := by
  unfold localFieldGrad
  rw [map_smul]
  congr 1
  simp_rw [P.blockGrad_translate τ _ a A]
  have hInt : IntegrableOn (fun z => P.blockGrad τ (z - a) A)
      (closedCube Y (2 * b + s)) volume :=
    ((P.continuous_blockGrad_center τ A).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedCube Y (2 * b + s))
  have hclm := (fieldTranslate a).toLinearIsometry.toContinuousLinearMap.integral_comp_comm hInt
  change ∫ z in closedCube Y (2 * b + s),
      (fieldTranslate a).toLinearIsometry.toContinuousLinearMap (P.blockGrad τ (z - a) A) =
    (fieldTranslate a).toLinearIsometry.toContinuousLinearMap
      (∫ z in closedCube (Y - a) (2 * b + s), P.blockGrad τ z A)
  rw [hclm]
  congr 1
  have hpre : (fun z : Vec3 => z - a) ⁻¹' closedCube (Y - a) (2 * b + s) =
      closedCube Y (2 * b + s) := by
    ext z
    simp only [Set.mem_preimage, mem_closedCube_sub_iff, sub_add_cancel]
  have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) a
  have hemb : MeasurableEmbedding (fun z : Vec3 => z - a) :=
    (Homeomorph.subRight a).measurableEmbedding
  have hset := hmp.setIntegral_preimage_emb hemb (fun z => P.blockGrad τ z A)
    (closedCube (Y - a) (2 * b + s))
  rwa [hpre] at hset

/-- **Exact Fréchet derivative of `A ↦ g_b^{(τ)}(Y; A)`** under the integral sign:
`D_A g_b^{(τ)}(Y; A) = ⟪v_Y(A), ·⟫`. -/
theorem hasFDerivAt_localFieldLevel {τ b : ℝ} (hτ : 0 < τ) (_hb : 0 ≤ b)
    (Y : Vec3) (A : RealFieldL2) :
    HasFDerivAt (fun B => P.localFieldLevel τ b Y B)
      (innerSL ℝ (P.localFieldGrad τ b Y A)) A := by
  let C := closedCube Y (2 * b + s)
  let μ := volume.restrict C
  have hC_fin : volume C < ⊤ := volume_closedCube_lt_top Y (2 * b + s)
  have hF_meas : ∀ᶠ B in 𝓝 A, AEStronglyMeasurable (fun z => P.satLevel τ z B) μ :=
    Eventually.of_forall fun B => (P.continuous_satLevel_center τ B).aestronglyMeasurable
  have hF_int : Integrable (fun z => P.satLevel τ z A) μ :=
    (P.continuous_satLevel_center τ A).continuousOn.integrableOn_compact (isCompact_closedCube _ _)
  have hF'_meas : AEStronglyMeasurable (fun z => innerSL ℝ (P.blockGrad τ z A)) μ :=
    ((innerSL ℝ (E := RealFieldL2)).continuous.comp
      (P.continuous_blockGrad_center τ A)).aestronglyMeasurable
  set M₀ : ℝ := Real.sqrt (2 * τ / (Real.exp 1 * s ^ 3))
  have hbound : ∀ᵐ z ∂μ, ∀ B ∈ Set.univ, ‖innerSL ℝ (P.blockGrad τ z B)‖ ≤ M₀ :=
    ae_of_all _ fun z B _ => by
      have hop : ‖innerSL ℝ (P.blockGrad τ z B)‖ ≤ ‖P.blockGrad τ z B‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          by simpa [innerSL_apply_apply] using abs_real_inner_le_norm (P.blockGrad τ z B) v
      exact hop.trans (Real.le_sqrt_of_sq_le (P.norm_sq_blockGrad_le hτ z B))
  have hbound_int : Integrable (fun _ : Vec3 => M₀) μ := integrableOn_const hC_fin.ne
  have hdiff : ∀ᵐ z ∂μ, ∀ B ∈ Set.univ,
      HasFDerivAt (fun B' => P.satLevel τ z B') (innerSL ℝ (P.blockGrad τ z B)) B :=
    ae_of_all _ fun z B _ => P.hasFDerivAt_satLevel hτ z B
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun B z => P.satLevel τ z B)
    (F' := fun B z => innerSL ℝ (P.blockGrad τ z B)) (bound := fun _ => M₀)
    Filter.univ_mem hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hgrad_int : Integrable (fun z => P.blockGrad τ z A) μ :=
    (P.continuous_blockGrad_center τ A).continuousOn.integrableOn_compact (isCompact_closedCube _ _)
  have hclm := (innerSL ℝ (E := RealFieldL2)).integral_comp_comm hgrad_int
  have hscaled := hint_deriv.const_mul ((2 * b + s) ^ 3)⁻¹
  have hfn : (fun B => P.localFieldLevel τ b Y B) =
      fun B => ((2 * b + s) ^ 3)⁻¹ * ∫ z, P.satLevel τ z B ∂μ := rfl
  rw [hfn]
  have hder : innerSL ℝ (P.localFieldGrad τ b Y A) =
      ((2 * b + s) ^ 3)⁻¹ • ∫ a, innerSL ℝ (P.blockGrad τ a A) ∂μ := by
    rw [hclm]
    ext B
    simp only [localFieldGrad, smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    rfl
  rw [hder]
  exact hscaled

/-- **Paper II, Lemma 10.1 (`lem:Mw`) & Proposition 7.3 (`prop:Mprime`) unprojected gradient bound**:
`‖v_Y(A)‖² ≤ 2 τ / (e b³)` uniformly in `Y` and `A` for all `b > 0`, `s > 0`, `τ > 0`. -/
theorem norm_sq_localFieldGrad_le {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b)
    (Y : Vec3) (A : RealFieldL2) :
    ‖P.localFieldGrad τ b Y A‖ ^ 2 ≤ 2 * τ / (Real.exp 1 * b ^ 3) := by
  have hL : 0 < 2 * b + s := by linarith [P.hs]
  let C := closedCube Y (2 * b + s)
  have hC_meas : MeasurableSet C := measurableSet_closedCube Y (2 * b + s)
  have hC_comp : IsCompact C := isCompact_closedCube Y (2 * b + s)
  set c_block : ℝ := 2 * τ / (Real.exp 1 * s ^ 3)
  have hc_nn : 0 ≤ c_block := by have := P.hs; positivity
  set M : ℝ := (2 * s) ^ 3 * c_block
  have hM_nn : 0 ≤ M := by have := P.hs; positivity
  have hrow_int : ∀ z ∈ C,
      IntegrableOn (fun z' => |⟪P.blockGrad τ z A, P.blockGrad τ z' A⟫_ℝ|) C volume := fun z _ =>
    ((continuous_const.inner (P.continuous_blockGrad_center τ A)).abs).continuousOn.integrableOn_compact
      hC_comp
  have hrow : ∀ z ∈ C, ∫ z' in C, |⟪P.blockGrad τ z A, P.blockGrad τ z' A⟫_ℝ| ≤ M := fun z _ => by
    let Qz := closedCube z (2 * s)
    have hQz_meas : MeasurableSet Qz := measurableSet_closedCube z (2 * s)
    have hpt : ∀ z' ∈ C, |⟪P.blockGrad τ z A, P.blockGrad τ z' A⟫_ℝ| ≤
        Qz.indicator (fun _ => c_block) z' := fun z' _ => by
      by_cases hmem : z' ∈ Qz
      · rw [Set.indicator_of_mem hmem]
        have hcs : |⟪P.blockGrad τ z A, P.blockGrad τ z' A⟫_ℝ| ≤
            ‖P.blockGrad τ z A‖ * ‖P.blockGrad τ z' A‖ := abs_real_inner_le_norm _ _
        have h1 : ‖P.blockGrad τ z A‖ ≤ Real.sqrt c_block :=
          Real.le_sqrt_of_sq_le (P.norm_sq_blockGrad_le hτ z A)
        have h2 : ‖P.blockGrad τ z' A‖ ≤ Real.sqrt c_block :=
          Real.le_sqrt_of_sq_le (P.norm_sq_blockGrad_le hτ z' A)
        calc |⟪P.blockGrad τ z A, P.blockGrad τ z' A⟫_ℝ|
            ≤ ‖P.blockGrad τ z A‖ * ‖P.blockGrad τ z' A‖ := hcs
          _ ≤ Real.sqrt c_block * Real.sqrt c_block :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = c_block := Real.mul_self_sqrt hc_nn
      · rw [Set.indicator_of_notMem hmem]
        simp only [Qz, mem_closedCube, not_forall, not_le] at hmem
        obtain ⟨i, hi⟩ := hmem
        have hsep : ∃ j : Fin 3, s ≤ |z j - z' j| := by
          refine ⟨i, ?_⟩
          rw [abs_sub_comm]
          linarith
        rw [P.inner_blockGrad_eq_zero_of_sep hsep A A, abs_zero]
    have hInt_ind : IntegrableOn (Qz.indicator (fun _ => c_block)) C volume :=
      (integrableOn_const (volume_closedCube_lt_top Y (2 * b + s)).ne).indicator hQz_meas
    calc
      ∫ z' in C, |⟪P.blockGrad τ z A, P.blockGrad τ z' A⟫_ℝ|
          ≤ ∫ z' in C, Qz.indicator (fun _ => c_block) z' :=
            setIntegral_mono_on (hrow_int z (by assumption)) hInt_ind hC_meas hpt
      _ = ∫ _z' in C ∩ Qz, c_block := by
            rw [setIntegral_indicator hQz_meas]
      _ = (volume (C ∩ Qz)).toReal * c_block := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (volume Qz).toReal * c_block := by
            refine mul_le_mul_of_nonneg_right ?_ hc_nn
            exact ENNReal.toReal_mono (volume_closedCube_lt_top z (2 * s)).ne
              (measure_mono inter_subset_right)
      _ = M := by
            rw [volume_closedCube z (by linarith [P.hs]),
              ENNReal.toReal_ofReal (by have := P.hs; positivity)]
  have hschur := hilbert_schur_test_setIntegral hC_meas hM_nn
    (P.continuous_blockGrad_center τ A).aestronglyMeasurable
    (a := fun _ => ((2 * b + s) ^ 3)⁻¹)
    ((continuous_const.smul (P.continuous_blockGrad_center τ A)).continuousOn.integrableOn_compact hC_comp)
    (integrableOn_const (volume_closedCube_lt_top Y (2 * b + s)).ne)
    hrow_int hrow
  have hgrad_eq : P.localFieldGrad τ b Y A = ∫ z in C, ((2 * b + s) ^ 3)⁻¹ • P.blockGrad τ z A := by
    unfold localFieldGrad
    rw [integral_smul]
  rw [hgrad_eq]
  have ha2_eval : ∫ _z in C, (((2 * b + s) ^ 3)⁻¹) ^ 2 = ((2 * b + s) ^ 3)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedCube Y hL.le,
      ENNReal.toReal_ofReal (pow_nonneg hL.le 3)]
    field_simp [(pow_pos hL 3).ne']
  rw [ha2_eval] at hschur
  have hM_eval : M = 16 * τ / Real.exp 1 := by
    dsimp only [M, c_block]
    have hsne : s ≠ 0 := P.hs.ne'
    have hexpne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hsne, hexpne]
    ring
  have hcube_le : ((2 * b + s) ^ 3)⁻¹ ≤ ((2 * b) ^ 3)⁻¹ := by
    refine inv_anti₀ (pow_pos (by linarith) 3) ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith [P.hs]) 3
  calc
    ‖∫ z in C, ((2 * b + s) ^ 3)⁻¹ • P.blockGrad τ z A‖ ^ 2
        ≤ M * ((2 * b + s) ^ 3)⁻¹ := hschur
    _ = (16 * τ / Real.exp 1) * ((2 * b + s) ^ 3)⁻¹ := by rw [hM_eval]
    _ ≤ (16 * τ / Real.exp 1) * ((2 * b) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left hcube_le (by positivity)
    _ = 2 * τ / (Real.exp 1 * b ^ 3) := by
          have hbne : b ≠ 0 := hb.ne'
          have hexpne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp [hbne, hexpne]
          ring

/-- `v_Y(A)` is orthogonal to every field supported outside `closedCube Y (2 * (b + s))`, hence
`⟪v_Y(A), v_{Y'}(B)⟫ = 0` whenever `|Y i - Y' i| ≥ 2 * (b + s)` for some coordinate `i`. -/
theorem inner_localFieldGrad_eq_zero_of_sep {τ b : ℝ} (_hb : 0 ≤ b) {Y Y' : Vec3}
    (hsep : ∃ i : Fin 3, 2 * (b + s) ≤ |Y i - Y' i|) (A B : RealFieldL2) :
    ⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' B⟫_ℝ = 0 := by
  obtain ⟨i, hi⟩ := hsep
  unfold localFieldGrad
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hInt1 : IntegrableOn (fun z => P.blockGrad τ z A) (closedCube Y (2 * b + s)) volume :=
    (P.continuous_blockGrad_center τ A).continuousOn.integrableOn_compact (isCompact_closedCube _ _)
  have hInt2 : IntegrableOn (fun z' => P.blockGrad τ z' B) (closedCube Y' (2 * b + s)) volume :=
    (P.continuous_blockGrad_center τ B).continuousOn.integrableOn_compact (isCompact_closedCube _ _)
  have hL : ⟪∫ z in closedCube Y (2 * b + s), P.blockGrad τ z A,
      ∫ z' in closedCube Y' (2 * b + s), P.blockGrad τ z' B⟫_ℝ = 0 := by
    have hclm1 := (innerSL ℝ (∫ z' in closedCube Y' (2 * b + s), P.blockGrad τ z' B)).integral_comp_comm hInt1
    have h1 : ⟪∫ z in closedCube Y (2 * b + s), P.blockGrad τ z A,
        ∫ z' in closedCube Y' (2 * b + s), P.blockGrad τ z' B⟫_ℝ =
        ∫ z in closedCube Y (2 * b + s),
          ⟪P.blockGrad τ z A, ∫ z' in closedCube Y' (2 * b + s), P.blockGrad τ z' B⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm] using hclm1.symm
    rw [h1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hclm2 := (innerSL ℝ (P.blockGrad τ z A)).integral_comp_comm hInt2
    change ((innerSL ℝ) (P.blockGrad τ z A))
      (∫ z' in closedCube Y' (2 * b + s), P.blockGrad τ z' B) = 0
    rw [← hclm2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z' hz' => ?_
    simp only [innerSL_apply_apply]
    refine P.inner_blockGrad_eq_zero_of_sep ⟨i, ?_⟩ A B
    have hz_i : |z i - Y i| ≤ (2 * b + s) / 2 := mem_closedCube.1 hz i
    have hz'_i : |z' i - Y' i| ≤ (2 * b + s) / 2 := mem_closedCube.1 hz' i
    have htri : |Y i - Y' i| ≤ |Y i - z i| + |z i - z' i| + |z' i - Y' i| := by
      have h1 : |Y i - Y' i| ≤ |Y i - z i| + |(z i - z' i) + (z' i - Y' i)| := by
        have heq : Y i - Y' i = (Y i - z i) + ((z i - z' i) + (z' i - Y' i)) := by ring
        rw [heq]; exact abs_add_le _ _
      linarith [abs_add_le (z i - z' i) (z' i - Y' i)]
    rw [abs_sub_comm (Y i) (z i)] at htri
    linarith
  rw [hL, mul_zero, mul_zero]

lemma continuous_localFieldGrad_center {τ : ℝ} (hτ : 0 < τ) (b : ℝ) (A : RealFieldL2) :
    Continuous (fun Y : Vec3 => P.localFieldGrad τ b Y A) := by
  let L := 2 * b + s
  let C0 := closedCube 0 L
  have hshift : ∀ Y : Vec3,
      ∫ z in closedCube Y L, P.blockGrad τ z A =
        ∫ u in C0, P.blockGrad τ (u + Y) A := fun Y => by
    have hpre : (fun u : Vec3 => u + Y) ⁻¹' closedCube Y L = C0 := by
      ext u
      simp only [C0, Set.mem_preimage, mem_closedCube, PiLp.add_apply, add_sub_cancel_right,
        PiLp.zero_apply, sub_zero]
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure Vec3) Y
    have hemb : MeasurableEmbedding (fun u : Vec3 => u + Y) :=
      (Homeomorph.addRight Y).measurableEmbedding
    have hset := hmp.setIntegral_preimage_emb hemb (fun z => P.blockGrad τ z A) (closedCube Y L)
    rw [hpre] at hset
    exact hset.symm
  have hfun : (fun Y : Vec3 => P.localFieldGrad τ b Y A) =
      fun Y => (L ^ 3)⁻¹ • ∫ u in C0, P.blockGrad τ (u + Y) A := by
    ext Y
    unfold localFieldGrad
    rw [hshift Y]
  rw [hfun]
  have hint_cont : Continuous (fun Y : Vec3 => ∫ u in C0, P.blockGrad τ (u + Y) A) := by
    refine continuous_iff_continuousAt.2 fun Y₀ => ?_
    set M₀ : ℝ := Real.sqrt (2 * τ / (Real.exp 1 * s ^ 3))
    refine continuousAt_of_dominated (μ := volume.restrict C0)
      (F := fun Y u => P.blockGrad τ (u + Y) A) (bound := fun _ => M₀) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun Y =>
        ((P.continuous_blockGrad_center τ A).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun Y => ae_of_all _ fun u =>
        Real.le_sqrt_of_sq_le (P.norm_sq_blockGrad_le hτ (u + Y) A)
    · exact integrableOn_const (volume_closedCube_lt_top 0 L).ne
    · exact ae_of_all _ fun u =>
        ((P.continuous_blockGrad_center τ A).comp (continuous_const.add continuous_id)).continuousAt
  exact hint_cont.const_smul ((L ^ 3)⁻¹)

/-- **Paper II, Section 10.1 & Appendix F overlap constant**:
`∫ Y', |⟪v_Y(A), v_{Y'}(A)⟫| ≤ 64 (b + s)³ C̄_g` whenever `‖v_Y(A)‖² ≤ C̄_g` for all `Y`.
Dividing by `b³ C̄_g` yields the Paper II overlap constant bound `K_S ≤ (4 (b + s))³ / b³`. -/
theorem localFieldGrad_overlap_integral_le {τ b C_bar_g : ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ b) (hCbg_nn : 0 ≤ C_bar_g) (A : RealFieldL2)
    (hCbg : ∀ Y : Vec3, ‖P.localFieldGrad τ b Y A‖ ^ 2 ≤ C_bar_g) (Y : Vec3) :
    Integrable (fun Y' : Vec3 => |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ|) volume ∧
    ∫ Y' : Vec3, |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ| ≤
      64 * (b + s) ^ 3 * C_bar_g := by
  let QY := closedCube Y (4 * (b + s))
  have hQY_meas : MeasurableSet QY := measurableSet_closedCube Y (4 * (b + s))
  have hbs : 0 < b + s := by linarith [P.hs]
  have hcont : Continuous (fun Y' : Vec3 => |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ|) :=
    (continuous_const.inner (P.continuous_localFieldGrad_center hτ b A)).abs
  have hpt : ∀ Y' : Vec3, |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ| ≤
      QY.indicator (fun _ => C_bar_g) Y' := fun Y' => by
    by_cases hmem : Y' ∈ QY
    · rw [Set.indicator_of_mem hmem]
      have hcs := abs_real_inner_le_norm (P.localFieldGrad τ b Y A) (P.localFieldGrad τ b Y' A)
      have h1 : ‖P.localFieldGrad τ b Y A‖ ≤ Real.sqrt C_bar_g := Real.le_sqrt_of_sq_le (hCbg Y)
      have h2 : ‖P.localFieldGrad τ b Y' A‖ ≤ Real.sqrt C_bar_g := Real.le_sqrt_of_sq_le (hCbg Y')
      calc |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ|
          ≤ ‖P.localFieldGrad τ b Y A‖ * ‖P.localFieldGrad τ b Y' A‖ := hcs
        _ ≤ Real.sqrt C_bar_g * Real.sqrt C_bar_g :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = C_bar_g := Real.mul_self_sqrt hCbg_nn
    · rw [Set.indicator_of_notMem hmem]
      simp only [QY, mem_closedCube, not_forall, not_le] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hsep : ∃ j : Fin 3, 2 * (b + s) ≤ |Y j - Y' j| := by
        refine ⟨i, ?_⟩
        rw [abs_sub_comm]
        linarith
      rw [P.inner_localFieldGrad_eq_zero_of_sep hb hsep A A, abs_zero]
  have hdom_int : Integrable (QY.indicator (fun _ => C_bar_g)) volume := by
    rw [integrable_indicator_iff hQY_meas]
    exact integrableOn_const (volume_closedCube_lt_top Y (4 * (b + s))).ne
  have hint : Integrable (fun Y' : Vec3 => |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ|) volume :=
    hdom_int.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun Y' => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt Y')
  refine ⟨hint, ?_⟩
  calc
    ∫ Y' : Vec3, |⟪P.localFieldGrad τ b Y A, P.localFieldGrad τ b Y' A⟫_ℝ|
        ≤ ∫ Y' : Vec3, QY.indicator (fun _ => C_bar_g) Y' := integral_mono hint hdom_int hpt
    _ = ∫ _Y' in QY, C_bar_g := integral_indicator hQY_meas
    _ = (volume QY).toReal * C_bar_g := by rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ = 64 * (b + s) ^ 3 * C_bar_g := by
          rw [volume_closedCube Y (by linarith), ENNReal.toReal_ofReal (by positivity)]
          ring

/-- **Paper II, Section 10.1 & Appendix F projected gradient Schur bound**:
for any contraction `P_T` (`‖P_T‖ ≤ 1`) on `RealFieldL2` and any vector-valued weight `a : Vec3 → Vec3`,
`∑ μ, ‖P_T (∫ Y, (a Y μ) • v_Y(A))‖² ≤ 64 (b + s)³ C̄_g ∫ ‖a(Y)‖² dY`.
This directly yields both the core-locator fluctuation bound (`appC_core`) and, upon scaling
by `b⁻³`, Lemma 10.1 (`lem:Mw`) with `K_S = (4 (b + s))³ / b³`. -/
theorem localFieldGrad_projected_schur {τ b C_bar_g : ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ b) (hCbg_nn : 0 ≤ C_bar_g)
    (P_T : RealFieldL2 →L[ℝ] RealFieldL2) (hPT : ‖P_T‖ ≤ 1)
    (A : RealFieldL2) (hCbg : ∀ Y : Vec3, ‖P.localFieldGrad τ b Y A‖ ^ 2 ≤ C_bar_g)
    {a : Vec3 → Vec3}
    (hav_int : ∀ μ : Fin 3, Integrable (fun Y => (a Y μ) • P.localFieldGrad τ b Y A) volume)
    (ha2_int : ∀ μ : Fin 3, Integrable (fun Y => (a Y μ) ^ 2) volume) :
    ∑ μ : Fin 3, ‖P_T (∫ Y : Vec3, (a Y μ) • P.localFieldGrad τ b Y A)‖ ^ 2 ≤
      64 * (b + s) ^ 3 * C_bar_g * ∫ Y : Vec3, ‖a Y‖ ^ 2 := by
  have hbs : 0 < b + s := by linarith [P.hs]
  have hM : 0 ≤ 64 * (b + s) ^ 3 * C_bar_g := by positivity
  have h := hilbert_schur_test_vec3 P_T hPT MeasurableSet.univ hM
    (v := fun Y => P.localFieldGrad τ b Y A) (a := a)
    (by rw [Measure.restrict_univ]; exact (P.continuous_localFieldGrad_center hτ b A).aestronglyMeasurable)
    (fun μ => by rw [IntegrableOn, Measure.restrict_univ]; exact hav_int μ)
    (fun μ => by rw [IntegrableOn, Measure.restrict_univ]; exact ha2_int μ)
    (fun Y _ => by
      rw [IntegrableOn, Measure.restrict_univ]
      exact (P.localFieldGrad_overlap_integral_le hτ hb hCbg_nn A hCbg Y).1)
    (fun Y _ => by
      rw [Measure.restrict_univ]
      exact (P.localFieldGrad_overlap_integral_le hτ hb hCbg_nn A hCbg Y).2)
  simpa only [Measure.restrict_univ] using h

/-! ### 7. Lemma F.2 (`lem:T1T2`, Appendix F): Properties (T1) and (T2) of Core Depressions -/

/-- Inverse of the saturation map `sat_τ(u) = τ (1 - e^{-u/τ})` on `[0, τ)`:
`satInv τ y = -τ log(1 - y / τ)`. -/
def satInv (τ y : ℝ) : ℝ :=
  -τ * Real.log (1 - y / τ)

lemma sat_satInv {τ y : ℝ} (hτ : 0 < τ) (hy : y < τ) :
    sat τ (satInv τ y) = y := by
  unfold sat satInv
  have hpos : 0 < 1 - y / τ := by
    have : y / τ < 1 := (div_lt_one hτ).2 hy
    linarith
  have harg : -(-τ * Real.log (1 - y / τ)) / τ = Real.log (1 - y / τ) := by
    field_simp [hτ.ne']
  rw [harg, Real.exp_log hpos]
  field_simp [hτ.ne']
  ring

lemma sat_strictMono {τ : ℝ} (hτ : 0 < τ) : StrictMono (sat τ) := by
  intro u v huv
  unfold sat
  have h1 : -v / τ < -u / τ := div_lt_div_of_pos_right (neg_lt_neg huv) hτ
  have h2 : Real.exp (-v / τ) < Real.exp (-u / τ) := Real.exp_strictMono h1
  nlinarith

/-- **Paper II, Appendix F Lemma F.2 (`lem:T1T2`), Property (T1)**:
if `g_b^{(τ)}(y; A) > (1 - ϑ) g_s`, then the fraction of `C(y) = closedCube y (2 b + s)`
on which `u'_{Q(z)}(A) > u'_s := s³ satInv τ ((1 - ϑ')(1 - ϑ) g_s)` is at least
`p_d := ϑ' (1 - ϑ) g_s / τ`. -/
theorem lem_T1 {τ b g_s ϑ ϑ' : ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ b) (hgs : 0 < g_s)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hϑ'0 : 0 < ϑ') (hϑ'1 : ϑ' < 1)
    (hgs_lt : g_s < τ) (y : Vec3) (A : RealFieldL2)
    (hg : (1 - ϑ) * g_s < P.localFieldLevel τ b y A) :
    let x' := (1 - ϑ') * (1 - ϑ) * g_s
    let u'_s := s ^ 3 * satInv τ x'
    let C := closedCube y (2 * b + s)
    ϑ' * (1 - ϑ) * g_s / τ ≤
      (volume {z ∈ C | u'_s < P.blockEnergy z A}).toReal / (2 * b + s) ^ 3 := by
  intro x' u'_s C
  have hL : 0 < 2 * b + s := by linarith [P.hs]
  have hL3 : 0 < (2 * b + s) ^ 3 := pow_pos hL 3
  have hs3 : 0 < s ^ 3 := pow_pos P.hs 3
  have hx'_lt : x' < τ := by
    dsimp only [x']
    have h1 : (1 - ϑ') * (1 - ϑ) < 1 := by nlinarith
    nlinarith
  let E_gt : Set Vec3 := {z ∈ C | u'_s < P.blockEnergy z A}
  let E_str : Set Vec3 := {z ∈ C | x' < P.satLevel τ z A}
  have hEstr_meas : MeasurableSet E_str :=
    (measurableSet_closedCube y (2 * b + s)).inter
      (isOpen_lt continuous_const (P.continuous_satLevel_center τ A)).measurableSet
  have hEstr_sub : E_str ⊆ E_gt := by
    intro z ⟨hzC, hzlt⟩
    refine ⟨hzC, ?_⟩
    have hsat_eq : sat τ (satInv τ x') = x' := sat_satInv hτ hx'_lt
    rw [← hsat_eq] at hzlt
    have hlt_div : satInv τ x' < P.blockEnergy z A / s ^ 3 :=
      (sat_strictMono hτ).lt_iff_lt.1 hzlt
    dsimp only [u'_s]
    have := (lt_div_iff₀ hs3).1 hlt_div
    linarith
  have hInt : IntegrableOn (fun z => P.satLevel τ z A) C volume :=
    (P.continuous_satLevel_center τ A).continuousOn.integrableOn_compact (isCompact_closedCube _ _)
  have hdom : ∀ z ∈ C, P.satLevel τ z A ≤ x' + E_str.indicator (fun _ => τ) z := fun z hzC => by
    by_cases hmem : z ∈ E_str
    · rw [Set.indicator_of_mem hmem]
      have hx'_nn : 0 ≤ x' :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hgs.le
      linarith [(P.satLevel_range hτ z A).2]
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have hnot : ¬ x' < P.satLevel τ z A := fun h => hmem ⟨hzC, h⟩
      linarith
  have hInt_rhs : IntegrableOn (fun z => x' + E_str.indicator (fun _ => τ) z) C volume :=
    (integrableOn_const (volume_closedCube_lt_top y (2 * b + s)).ne).add
      ((integrableOn_const (volume_closedCube_lt_top y (2 * b + s)).ne).indicator hEstr_meas)
  have hle_int := setIntegral_mono_on hInt hInt_rhs (measurableSet_closedCube y (2 * b + s)) hdom
  rw [integral_add (integrableOn_const (volume_closedCube_lt_top y (2 * b + s)).ne)
      ((integrableOn_const (volume_closedCube_lt_top y (2 * b + s)).ne).indicator hEstr_meas),
    setIntegral_indicator hEstr_meas,
    Set.inter_eq_right.2 (fun z hz => hz.1),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real,
    volume_closedCube y hL.le, ENNReal.toReal_ofReal hL3.le] at hle_int
  have hvol_le : (volume E_str).toReal ≤ (volume E_gt).toReal :=
    ENNReal.toReal_mono
      (lt_of_le_of_lt (measure_mono (fun z hz => hz.1)) (volume_closedCube_lt_top y (2 * b + s))).ne
      (measure_mono hEstr_sub)
  have hg_mul : (1 - ϑ) * g_s * (2 * b + s) ^ 3 < ∫ z in C, P.satLevel τ z A := by
    unfold localFieldLevel at hg
    have h1 := mul_lt_mul_of_pos_right hg hL3
    have hrhs : (((2 * b + s) ^ 3)⁻¹ * ∫ z in C, P.satLevel τ z A) * (2 * b + s) ^ 3 =
        ∫ z in C, P.satLevel τ z A := by
      field_simp [hL3.ne']
    linarith
  have hsub : ϑ' * (1 - ϑ) * g_s = (1 - ϑ) * g_s - x' := by dsimp only [x']; ring
  rw [hsub, div_le_div_iff₀ hτ hL3]
  nlinarith

/-- **Paper II, Appendix F Lemma F.2 (`lem:T1T2`), Property (T2)**:
if `g_b^{(τ)}(y; A) < g_s` and `g_s / (1 - f_+) < τ`, then the fraction of
`C(y) = closedCube y (2 b + s)` on which `u'_{Q(z)}(A) ≤ u_s := s³ satInv τ (g_s / (1 - f_+))`
is at least `q_d := f_+`. -/
theorem lem_T2 {τ b g_s f_plus : ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ b) (hgs : 0 < g_s)
    (_hf0 : 0 < f_plus) (hf1 : f_plus < 1)
    (hgs_lt : g_s / (1 - f_plus) < τ) (y : Vec3) (A : RealFieldL2)
    (hg : P.localFieldLevel τ b y A < g_s) :
    let u_s := s ^ 3 * satInv τ (g_s / (1 - f_plus))
    let C := closedCube y (2 * b + s)
    f_plus ≤ (volume {z ∈ C | P.blockEnergy z A ≤ u_s}).toReal / (2 * b + s) ^ 3 := by
  intro u_s C
  have hL : 0 < 2 * b + s := by linarith [P.hs]
  have hL3 : 0 < (2 * b + s) ^ 3 := pow_pos hL 3
  have hs3 : 0 < s ^ 3 := pow_pos P.hs 3
  set y' : ℝ := g_s / (1 - f_plus)
  have hy'_pos : 0 < y' := div_pos hgs (by linarith)
  let B : Set Vec3 := {z ∈ C | y' ≤ P.satLevel τ z A}
  let G : Set Vec3 := {z ∈ C | P.blockEnergy z A ≤ u_s}
  have hB_meas : MeasurableSet B :=
    (measurableSet_closedCube y (2 * b + s)).inter
      (isClosed_le continuous_const (P.continuous_satLevel_center τ A)).measurableSet
  have hC_sub : C \ B ⊆ G := by
    intro z ⟨hzC, hznotB⟩
    refine ⟨hzC, ?_⟩
    have hlt : P.satLevel τ z A < y' := by
      by_contra hge
      push Not at hge
      exact hznotB ⟨hzC, hge⟩
    have hsat_eq : sat τ (satInv τ y') = y' := sat_satInv hτ hgs_lt
    rw [← hsat_eq] at hlt
    have hdiv : P.blockEnergy z A / s ^ 3 < satInv τ y' :=
      (sat_strictMono hτ).lt_iff_lt.1 hlt
    dsimp only [u_s]
    have := (div_lt_iff₀ hs3).1 hdiv
    linarith
  have hInt : IntegrableOn (fun z => P.satLevel τ z A) C volume :=
    (P.continuous_satLevel_center τ A).continuousOn.integrableOn_compact (isCompact_closedCube _ _)
  have hmarkov : y' * (volume B).toReal ≤ ∫ z in C, P.satLevel τ z A := by
    have h1 : ∫ z in C, B.indicator (fun _ => y') z ≤ ∫ z in C, P.satLevel τ z A :=
      setIntegral_mono_on
        ((integrableOn_const (volume_closedCube_lt_top y (2 * b + s)).ne).indicator hB_meas)
        hInt (measurableSet_closedCube y (2 * b + s)) fun z hzC => by
          by_cases hmem : z ∈ B
          · rw [Set.indicator_of_mem hmem]; exact hmem.2
          · rw [Set.indicator_of_notMem hmem]; exact (P.satLevel_range hτ z A).1
    rw [setIntegral_indicator hB_meas, Set.inter_eq_right.2 (fun z hz => hz.1),
      setIntegral_const, smul_eq_mul, Measure.real] at h1
    linarith
  have hg_mul : ∫ z in C, P.satLevel τ z A < g_s * (2 * b + s) ^ 3 := by
    unfold localFieldLevel at hg
    have h1 := mul_lt_mul_of_pos_left hg hL3
    rw [← mul_assoc, mul_inv_cancel₀ hL3.ne', one_mul] at h1
    linarith
  have hB_le : (volume B).toReal ≤ (1 - f_plus) * (2 * b + s) ^ 3 := by
    have h1 : y' * (volume B).toReal ≤ g_s * (2 * b + s) ^ 3 := le_trans hmarkov hg_mul.le
    dsimp only [y'] at h1
    have h1mf : 0 < 1 - f_plus := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 h1mf.le
    have hlhs : (1 - f_plus) * (g_s / (1 - f_plus) * (volume B).toReal) = g_s * (volume B).toReal := by
      field_simp [h1mf.ne']
    rw [hlhs] at hmul
    nlinarith
  have hvol_split : (volume C).toReal = (volume B).toReal + (volume (C \ B)).toReal := by
    have hBsub : B ⊆ C := fun z hz => hz.1
    have hunion : volume C = volume B + volume (C \ B) := by
      have heq : C = B ∪ (C \ B) := (union_sdiff_cancel hBsub).symm
      conv_lhs => rw [heq]
      exact measure_union disjoint_sdiff_self_right ((measurableSet_closedCube y (2 * b + s)).diff hB_meas)
    rw [hunion, ENNReal.toReal_add
      (lt_of_le_of_lt (measure_mono hBsub) (volume_closedCube_lt_top y (2 * b + s))).ne
      (lt_of_le_of_lt (measure_mono sdiff_subset) (volume_closedCube_lt_top y (2 * b + s))).ne]
  have hvolC : (volume C).toReal = (2 * b + s) ^ 3 := by
    rw [volume_closedCube y hL.le, ENNReal.toReal_ofReal hL3.le]
  have hG_ge : (volume (C \ B)).toReal ≤ (volume G).toReal :=
    ENNReal.toReal_mono
      (lt_of_le_of_lt (measure_mono (fun z hz => hz.1)) (volume_closedCube_lt_top y (2 * b + s))).ne
      (measure_mono hC_sub)
  rw [le_div_iff₀ hL3]
  linarith

/-- **Paper II, Appendix F Lemma F.2 (`lem:T1T2`), threshold ratio limit**:
`satInv τ (g_s / (1 - f_+)) / satInv τ ((1 - ϑ')(1 - ϑ) g_s) → 1` as `(ϑ, ϑ', f_+) → (0, 0, 0)`. -/
theorem lem_T1T2_ratio_tendsto {τ g_s : ℝ} (hτ : 0 < τ) (hgs : 0 < g_s) (hgs_lt : g_s < τ) :
    Tendsto
      (fun p : ℝ × ℝ × ℝ =>
        satInv τ (g_s / (1 - p.2.2)) / satInv τ ((1 - p.2.1) * (1 - p.1) * g_s))
      (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (𝓝 1) := by
  have hden_pos : 0 < satInv τ g_s := by
    unfold satInv
    have hlt : 1 - g_s / τ < 1 := by
      have : 0 < g_s / τ := div_pos hgs hτ
      linarith
    have hpos : 0 < 1 - g_s / τ := by
      have : g_s / τ < 1 := (div_lt_one hτ).2 hgs_lt
      linarith
    have hlog : Real.log (1 - g_s / τ) < 0 := Real.log_neg hpos hlt
    nlinarith
  have hsatInv_cont : ContinuousAt (satInv τ) g_s := by
    unfold satInv
    have hne : 1 - g_s / τ ≠ 0 := by
      have : g_s / τ < 1 := (div_lt_one hτ).2 hgs_lt
      linarith
    have hlin : Continuous (fun y : ℝ => 1 - y / τ) :=
      continuous_const.sub (continuous_id.div_const τ)
    have hlog : ContinuousAt (fun y : ℝ => Real.log (1 - y / τ)) g_s :=
      (Real.continuousAt_log hne).comp (f := fun y : ℝ => 1 - y / τ) hlin.continuousAt
    exact continuousAt_const.mul hlog
  have hnum : Tendsto (fun p : ℝ × ℝ × ℝ => satInv τ (g_s / (1 - p.2.2)))
      (𝓝 (0, 0, 0)) (𝓝 (satInv τ g_s)) := by
    have harg : Tendsto (fun p : ℝ × ℝ × ℝ => g_s / (1 - p.2.2)) (𝓝 (0, 0, 0)) (𝓝 g_s) := by
      have h1 : Tendsto (fun p : ℝ × ℝ × ℝ => 1 - p.2.2) (𝓝 (0, 0, 0)) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (continuous_snd.comp continuous_snd).continuousAt
      have hdiv : Tendsto (fun p : ℝ × ℝ × ℝ => g_s / (1 - p.2.2))
          (𝓝 (0, 0, 0)) (𝓝 (g_s / (1 - 0))) :=
        tendsto_const_nhds.div h1 (by norm_num : (1 : ℝ) - 0 ≠ 0)
      simpa only [sub_zero, div_one] using hdiv
    exact hsatInv_cont.tendsto.comp harg
  have hden : Tendsto (fun p : ℝ × ℝ × ℝ => satInv τ ((1 - p.2.1) * (1 - p.1) * g_s))
      (𝓝 (0, 0, 0)) (𝓝 (satInv τ g_s)) := by
    have harg : Tendsto (fun p : ℝ × ℝ × ℝ => (1 - p.2.1) * (1 - p.1) * g_s)
        (𝓝 (0, 0, 0)) (𝓝 g_s) := by
      have hc : Continuous (fun p : ℝ × ℝ × ℝ => (1 - p.2.1) * (1 - p.1) * g_s) :=
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).mul
          (continuous_const.sub continuous_fst)).mul continuous_const
      simpa only [sub_zero, one_mul] using (hc.continuousAt (x := ((0 : ℝ), (0 : ℝ), (0 : ℝ)))).tendsto
    exact hsatInv_cont.tendsto.comp harg
  have hq := hnum.div hden hden_pos.ne'
  rw [div_self hden_pos.ne'] at hq
  exact hq.congr (fun _ => rfl)

end BlockProj

/-! ### 8. Remark 7.11 (`rem:cov`) and Core Locator Covariance (Proposition 7.3(b)) -/

/-- **Paper II, Definition 7.10 (`def:Xw`)**:
level-`κ` depression mass `M(x; A)` around center `x`. -/
def levelKappaMass (χ_ρ : ℝ → ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b : ℝ)
    (x : Vec3) (A : RealFieldL2) : ℝ :=
  (b ^ 3)⁻¹ * ∫ Y : Vec3, χ_ρ ‖Y - x‖ * d_w Y A

/-- Relative displacement `Y_rel(x; A) = (r_{a_w}(M))⁻¹ • b⁻³ ∫ χ_ρ(‖Y - x‖) (Y - x) d_w(Y; A) dY`. -/
def levelKappaRelDisp (χ_ρ : ℝ → ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b a_w : ℝ)
    (x : Vec3) (A : RealFieldL2) : Vec3 :=
  (liftedDenom a_w (levelKappaMass χ_ρ d_w b x A))⁻¹ •
    ((b ^ 3)⁻¹ • ∫ Y : Vec3, (χ_ρ ‖Y - x‖ * d_w Y A) • (Y - x))

/-- Level-`κ` estimator `X_w(A) = X_c(A) + Y_rel(X_c(A); A)` (`def:Xw`). -/
def levelKappaEstimator (χ_ρ : ℝ → ℝ) (d_w : Vec3 → RealFieldL2 → ℝ) (b a_w : ℝ)
    (X_c : RealFieldL2 → Vec3) (A : RealFieldL2) : Vec3 :=
  X_c A + levelKappaRelDisp χ_ρ d_w b a_w (X_c A) A

/-- Exact translation covariance of `levelKappaMass` and `levelKappaRelDisp` (`rem:cov`):
if `d_w(Y; τ_a A) = d_w(Y - a; A)`, then `M(x; τ_a A) = M(x - a; A)` and
`Y_rel(x; τ_a A) = Y_rel(x - a; A)`. -/
theorem levelKappaRelDisp_translate (χ_ρ : ℝ → ℝ) {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_cov : ∀ Y a A, d_w Y (fieldTranslate a A) = d_w (Y - a) A)
    (b a_w : ℝ) (x a : Vec3) (A : RealFieldL2) :
    levelKappaMass χ_ρ d_w b x (fieldTranslate a A) = levelKappaMass χ_ρ d_w b (x - a) A ∧
    levelKappaRelDisp χ_ρ d_w b a_w x (fieldTranslate a A) =
      levelKappaRelDisp χ_ρ d_w b a_w (x - a) A := by
  have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) a
  have hemb : MeasurableEmbedding (fun Y : Vec3 => Y - a) := (Homeomorph.subRight a).measurableEmbedding
  have hM : levelKappaMass χ_ρ d_w b x (fieldTranslate a A) = levelKappaMass χ_ρ d_w b (x - a) A := by
    unfold levelKappaMass
    congr 1
    simp_rw [hdw_cov _ a A]
    have hsub : ∀ Y : Vec3, Y - x = (Y - a) - (x - a) := fun Y => by abel
    simp_rw [hsub]
    exact hmp.integral_comp hemb (fun Z : Vec3 => χ_ρ ‖Z - (x - a)‖ * d_w Z A)
  refine ⟨hM, ?_⟩
  unfold levelKappaRelDisp
  rw [hM]
  congr 2
  simp_rw [hdw_cov _ a A]
  have hsub : ∀ Y : Vec3, Y - x = (Y - a) - (x - a) := fun Y => by abel
  simp_rw [hsub]
  exact hmp.integral_comp hemb
    (fun Z : Vec3 => (χ_ρ ‖Z - (x - a)‖ * d_w Z A) • (Z - (x - a)))

/-- **Paper II, Remark 7.11 (`rem:cov`), exact translation identity**:
`X_w(τ_a A) - a = y + Y_rel(y; A)` where `y = X_c(τ_a A) - a`. -/
theorem levelKappaEstimator_translate (χ_ρ : ℝ → ℝ) {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_cov : ∀ Y a A, d_w Y (fieldTranslate a A) = d_w (Y - a) A)
    (b a_w : ℝ) (X_c : RealFieldL2 → Vec3) (a : Vec3) (A : RealFieldL2) :
    levelKappaEstimator χ_ρ d_w b a_w X_c (fieldTranslate a A) - a =
      (X_c (fieldTranslate a A) - a) +
        levelKappaRelDisp χ_ρ d_w b a_w (X_c (fieldTranslate a A) - a) A := by
  unfold levelKappaEstimator
  rw [(levelKappaRelDisp_translate χ_ρ hdw_cov b a_w (X_c (fieldTranslate a A)) a A).2]
  abel

/-- **Paper II, Remark 7.11 (`rem:cov`), covariance-defect chain rule**:
if `a ↦ X_c(τ_a A)` has Fréchet derivative `D_c` at `a = 0` (so its covariance defect is
`R_m(X_c) = I - D_c`) and `x ↦ Y_rel(x; A)` has Fréchet derivative `D_Y` at `x = X_c(A)`,
then `a ↦ X_w(τ_a A)` has Fréchet derivative `I - (I + D_Y) ∘ (I - D_c)` at `a = 0`,
i.e., `R_m(X_w) = (I + D_Y) ∘ R_m(X_c)`. In particular, `R_m(X_c) = 0 → R_m(X_w) = 0`. -/
theorem rem_cov_fderiv (χ_ρ : ℝ → ℝ) {d_w : Vec3 → RealFieldL2 → ℝ}
    (hdw_cov : ∀ Y a A, d_w Y (fieldTranslate a A) = d_w (Y - a) A)
    (b a_w : ℝ) (X_c : RealFieldL2 → Vec3) (A : RealFieldL2)
    {D_c D_Y : Vec3 →L[ℝ] Vec3}
    (hXc : HasFDerivAt (fun a : Vec3 => X_c (fieldTranslate a A)) D_c 0)
    (hY : HasFDerivAt (fun x : Vec3 => levelKappaRelDisp χ_ρ d_w b a_w x A) D_Y (X_c A)) :
    HasFDerivAt (fun a : Vec3 => levelKappaEstimator χ_ρ d_w b a_w X_c (fieldTranslate a A))
      (ContinuousLinearMap.id ℝ Vec3 -
        (ContinuousLinearMap.id ℝ Vec3 + D_Y).comp (ContinuousLinearMap.id ℝ Vec3 - D_c)) 0 := by
  let g : Vec3 → Vec3 := fun a => X_c (fieldTranslate a A) - a
  have hg0 : g 0 = X_c A := by simp [g, fieldTranslate_zero]
  have hgd : HasFDerivAt g (D_c - ContinuousLinearMap.id ℝ Vec3) 0 := hXc.sub (hasFDerivAt_id 0)
  have hYcomp : HasFDerivAt (fun a => levelKappaRelDisp χ_ρ d_w b a_w (g a) A)
      (D_Y.comp (D_c - ContinuousLinearMap.id ℝ Vec3)) 0 := by
    rw [← hg0] at hY
    exact hY.comp 0 hgd
  have hsum : HasFDerivAt (fun a => a + (g a + levelKappaRelDisp χ_ρ d_w b a_w (g a) A))
      (ContinuousLinearMap.id ℝ Vec3 +
        ((D_c - ContinuousLinearMap.id ℝ Vec3) +
          D_Y.comp (D_c - ContinuousLinearMap.id ℝ Vec3))) 0 :=
    (hasFDerivAt_id 0).add (hgd.add hYcomp)
  have heq_fn : (fun a : Vec3 => levelKappaEstimator χ_ρ d_w b a_w X_c (fieldTranslate a A)) =
      fun a => a + (g a + levelKappaRelDisp χ_ρ d_w b a_w (g a) A) := by
    funext a
    have h := levelKappaEstimator_translate χ_ρ hdw_cov b a_w X_c a A
    dsimp only [g]
    have h2 := congrArg (fun v => a + v) h
    simpa [add_sub_cancel] using h2
  rw [heq_fn]
  convert hsum using 1
  ext v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_sub]
  abel_nf

/-- **Paper II, Definition 7.1 (`def:core`)**:
core locator mass `W_ms(A) = ∫ χ_W(Y) φ(M(Y; A)) dY`. -/
def coreLocatorMass (χ_W : Vec3 → ℝ) (φM : Vec3 → RealFieldL2 → ℝ) (A : RealFieldL2) : ℝ :=
  ∫ Y : Vec3, χ_W Y * φM Y A

/-- Core locator `X_c(A)` (`def:core`). -/
def coreLocator (χ_W : Vec3 → ℝ) (φM : Vec3 → RealFieldL2 → ℝ) (a_c : ℝ) (A : RealFieldL2) : Vec3 :=
  (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ •
    ∫ Y : Vec3, (χ_W Y * φM Y A) • Y

/-- **Paper II, Appendix F (`appC_core`), exact core-locator translation identity**:
if `φM(Y; τ_a A) = φM(Y - a; A)`, then
`W_ms(τ_a A) = ∫ χ_W(Y + a) φM(Y; A) dY` and
`X_c(τ_a A) = (r_{a_c}(W_ms(τ_a A)))⁻¹ • ∫ (Y + a) χ_W(Y + a) φM(Y; A) dY`. -/
theorem coreLocator_translate (χ_W : Vec3 → ℝ) {φM : Vec3 → RealFieldL2 → ℝ}
    (hφ_cov : ∀ Y a A, φM Y (fieldTranslate a A) = φM (Y - a) A)
    (a_c : ℝ) (a : Vec3) (A : RealFieldL2) :
    coreLocatorMass χ_W φM (fieldTranslate a A) = ∫ Z : Vec3, χ_W (Z + a) * φM Z A ∧
    coreLocator χ_W φM a_c (fieldTranslate a A) =
      (liftedDenom a_c (∫ Z : Vec3, χ_W (Z + a) * φM Z A))⁻¹ •
        ∫ Z : Vec3, (χ_W (Z + a) * φM Z A) • (Z + a) := by
  have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) a
  have hemb : MeasurableEmbedding (fun Y : Vec3 => Y - a) := (Homeomorph.subRight a).measurableEmbedding
  have hW : coreLocatorMass χ_W φM (fieldTranslate a A) =
      ∫ Z : Vec3, χ_W (Z + a) * φM Z A := by
    unfold coreLocatorMass
    simp_rw [hφ_cov _ a A]
    have hrew : (fun Y : Vec3 => χ_W Y * φM (Y - a) A) =
        fun Y => χ_W ((Y - a) + a) * φM (Y - a) A := by
      ext Y; rw [sub_add_cancel]
    rw [hrew]
    exact hmp.integral_comp hemb (fun Z : Vec3 => χ_W (Z + a) * φM Z A)
  refine ⟨hW, ?_⟩
  unfold coreLocator
  rw [hW]
  congr 1
  simp_rw [hφ_cov _ a A]
  have hrew : (fun Y : Vec3 => (χ_W Y * φM (Y - a) A) • Y) =
      fun Y => (χ_W ((Y - a) + a) * φM (Y - a) A) • ((Y - a) + a) := by
    ext Y; rw [sub_add_cancel]
  rw [hrew]
  exact hmp.integral_comp hemb (fun Z : Vec3 => (χ_W (Z + a) * φM Z A) • (Z + a))

/-- **Paper II, Proposition 7.3(b) & Proposition 7.6(a) (`prop:Mprime(b)`, `prop:events(a)`)**:
if `W_ms(A) ≥ 2 a_c` (outside `S_M`) and `χ_W` is locally constant near `supp(φM(·; A))`
(outside the edge event `Γ'_R`), then `X_c(τ_a A) = X_c(A) + a` for all `‖a‖ < δ`, so
`HasFDerivAt (fun a => X_c (τ_a A)) (ContinuousLinearMap.id ℝ Vec3) 0` (`R_m(X_c) = 0`). -/
theorem coreLocator_exact_covariant_outside_bad (χ_W : Vec3 → ℝ) {φM : Vec3 → RealFieldL2 → ℝ}
    (hφ_cov : ∀ Y a A, φM Y (fieldTranslate a A) = φM (Y - a) A)
    {a_c δ : ℝ} (hac : 0 < a_c) (hδ : 0 < δ) (A : RealFieldL2)
    (hW_ge : 2 * a_c ≤ coreLocatorMass χ_W φM A)
    (hInt_W : Integrable (fun Z : Vec3 => χ_W Z * φM Z A) volume)
    (hInt_N : Integrable (fun Z : Vec3 => (χ_W Z * φM Z A) • Z) volume)
    (hno_edge : ∀ a : Vec3, ‖a‖ < δ → ∀ Z : Vec3, φM Z A ≠ 0 → χ_W (Z + a) = χ_W Z) :
    (∀ a : Vec3, ‖a‖ < δ →
      coreLocator χ_W φM a_c (fieldTranslate a A) = coreLocator χ_W φM a_c A + a) ∧
    HasFDerivAt (fun a : Vec3 => coreLocator χ_W φM a_c (fieldTranslate a A))
      (ContinuousLinearMap.id ℝ Vec3) 0 := by
  have hW_pos : 0 < coreLocatorMass χ_W φM A := by linarith
  have hlift : liftedDenom a_c (coreLocatorMass χ_W φM A) = coreLocatorMass χ_W φM A :=
    liftedDenom_eq_self hac hW_ge
  have hloc : ∀ a : Vec3, ‖a‖ < δ →
      coreLocator χ_W φM a_c (fieldTranslate a A) = coreLocator χ_W φM a_c A + a := fun a ha => by
    have htr := coreLocator_translate χ_W hφ_cov a_c a A
    have hptW : (fun Z : Vec3 => χ_W (Z + a) * φM Z A) = fun Z => χ_W Z * φM Z A := by
      ext Z
      by_cases h0 : φM Z A = 0
      · simp [h0]
      · rw [hno_edge a ha Z h0]
    have hW_eq : ∫ Z : Vec3, χ_W (Z + a) * φM Z A = coreLocatorMass χ_W φM A := by
      rw [hptW]; rfl
    have hptN : (fun Z : Vec3 => (χ_W (Z + a) * φM Z A) • (Z + a)) =
        fun Z => (χ_W Z * φM Z A) • Z + (χ_W Z * φM Z A) • a := by
      ext Z
      by_cases h0 : φM Z A = 0
      · simp [h0]
      · rw [hno_edge a ha Z h0, smul_add]
    rw [htr.2, hW_eq, hptN, integral_add hInt_N (hInt_W.smul_const a), integral_smul_const,
      smul_add, hlift]
    have hcore_eq : coreLocator χ_W φM a_c A =
        (coreLocatorMass χ_W φM A)⁻¹ • ∫ Z : Vec3, (χ_W Z * φM Z A) • Z := by
      unfold coreLocator; rw [hlift]
    rw [← hcore_eq]
    congr 1
    change (coreLocatorMass χ_W φM A)⁻¹ • (coreLocatorMass χ_W φM A • a) = a
    rw [smul_smul, inv_mul_cancel₀ hW_pos.ne', one_smul]
  refine ⟨hloc, ?_⟩
  have hev : (fun a : Vec3 => coreLocator χ_W φM a_c (fieldTranslate a A)) =ᶠ[𝓝 (0 : Vec3)]
      fun a => coreLocator χ_W φM a_c A + a := by
    filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ] with a ha
    rw [Metric.mem_ball, dist_zero_right] at ha
    exact hloc a ha
  have hd : HasFDerivAt (fun a : Vec3 => coreLocator χ_W φM a_c A + a)
      (ContinuousLinearMap.id ℝ Vec3) 0 := by
    have h1 := (hasFDerivAt_const (coreLocator χ_W φM a_c A) (0 : Vec3)).add
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Vec3))
    rw [zero_add] at h1
    exact h1
  exact hd.congr_of_eventuallyEq hev

end PauliFierzUV.PaperII
