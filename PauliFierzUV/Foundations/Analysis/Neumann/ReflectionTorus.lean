import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Reflection Torus, Polar/Axial Extensions, and Weak `H(curl)` Green's Formula

This module develops the 3D reflection-torus calculus on `Q_s = (0, s)³` and its 8-fold reflected
torus fundamental domain `T_s = (-s, s)³`:

1. **Octant reflection group `SignTriple := Fin 3 → Bool`**:
   diagonal reflections `reflSignVec σ x = (σ₀ x₀, σ₁ x₁, σ₂ x₂)` (`measurePreserving_reflSignVec`),
   complex vector action `reflSignVecC σ`, determinant `signDet σ = σ₀ σ₁ σ₂`, and exact 8-fold
   octant integral decomposition on `(-s, s)³`.
2. **3D curl and weak curl (`curlC`, `curlSmooth`, `HasWeakCurlOn`)**:
   compatible with componentwise `H¹` (`HasWeakCurlOn.of_componentH1`).
3. **`2s`-periodic polar (`reflPolar`) and axial (`reflAxial`) folded extensions**:
   exact 8-fold `L²` norm scaling (`integral_reflPolar_norm_sq`, `integral_reflAxial_norm_sq`),
   and weak divergence-free property on `T_s` (`reflPolar_weakDivZero`) whenever `A ⊥ ∇H¹(Q_s)`.
4. **Weak `H(curl)` Green's formula without trace theorems** (`green_curl_cube_of_contDiff_periodicAxial`,
   `green_curl_cube_of_H1_and_contDiff_periodicAxial`):
   any `2s`-periodic axial field `G` (`G(J_σ x) = (det σ) J_σ G(x)`) automatically has vanishing
   tangential components on all six faces of `[0, s]³`, yielding
   `∫_{Q_s} (curl W) · G = ∫_{Q_s} W · (curl G)` for every componentwise `H¹(Q_s)` field `W`
   and every `2s`-periodic axial `G ∈ C¹(ℝ³; ℂ³)` (via smooth density in `H¹(Q_s)`).
5. **Vector-valued `L⁶` Sobolev bound on cubes (`L6_vec_openCube`)** from `L6_le_openCube`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Interval

namespace PauliFierzUV.Foundations.Analysis.Neumann

open PauliFierzUV.Foundations.Analysis

/-! ### Section 1: 3D Reflection Group `SignTriple` and 8-Fold Octant Decomposition -/

/-- Sign triple `σ ∈ {±1}³`, encoded as `Fin 3 → Bool` (`true ↦ 1`, `false ↦ -1`). -/
abbrev SignTriple := Fin 3 → Bool

/-- Real sign `{±1}` corresponding to a Boolean. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := rfl
@[simp] lemma signVal_false : signVal false = -1 := rfl

lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]

lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by cases b <;> norm_num [signVal]

lemma abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> norm_num [signVal]

/-- Group multiplication on `SignTriple` corresponding to componentwise sign product. -/
def signMul (σ τ : SignTriple) : SignTriple := fun i => (σ i == τ i)

lemma signVal_signMul (σ τ : SignTriple) (i : Fin 3) :
    signVal (signMul σ τ i) = signVal (σ i) * signVal (τ i) := by
  unfold signMul signVal
  cases σ i <;> cases τ i <;> norm_num

lemma signMul_self (σ : SignTriple) : signMul σ σ = fun _ => true := by
  ext i; simp [signMul]

lemma signMul_comm (σ τ : SignTriple) : signMul σ τ = signMul τ σ := by
  ext i; unfold signMul; cases σ i <;> cases τ i <;> rfl

lemma signMul_assoc (σ τ ρ : SignTriple) : signMul (signMul σ τ) ρ = signMul σ (signMul τ ρ) := by
  ext i; unfold signMul; cases σ i <;> cases τ i <;> cases ρ i <;> rfl

/-- Determinant `det(J_σ) = σ₀ σ₁ σ₂ ∈ {-1, 1}`. -/
def signDet (σ : SignTriple) : ℝ := signVal (σ 0) * signVal (σ 1) * signVal (σ 2)

lemma signDet_sq (σ : SignTriple) : signDet σ ^ 2 = 1 := by
  unfold signDet
  rw [mul_pow, mul_pow, signVal_sq, signVal_sq, signVal_sq]; ring

lemma signDet_mul_self (σ : SignTriple) : signDet σ * signDet σ = 1 := by
  rw [← sq]; exact signDet_sq σ

lemma signDet_signMul (σ τ : SignTriple) : signDet (signMul σ τ) = signDet σ * signDet τ := by
  unfold signDet
  simp only [signVal_signMul]
  ring

/-- Diagonal reflection `J_σ : ℝ³ → ℝ³`, `(J_σ x)_i = σ_i x_i`. -/
noncomputable def reflSignVec (σ : SignTriple) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i => signVal (σ i) * x i

/-- Complex diagonal reflection `J_σ : ℂ³ → ℂ³`, `(J_σ v)_i = σ_i v_i`. -/
noncomputable def reflSignVecC (σ : SignTriple) (v : Vec3C) : Vec3C :=
  WithLp.toLp 2 fun i => (signVal (σ i) : ℂ) * v i

@[simp] lemma reflSignVec_apply (σ : SignTriple) (x : Vec3) (i : Fin 3) :
    reflSignVec σ x i = signVal (σ i) * x i := rfl

@[simp] lemma reflSignVecC_apply (σ : SignTriple) (v : Vec3C) (i : Fin 3) :
    reflSignVecC σ v i = (signVal (σ i) : ℂ) * v i := rfl

lemma reflSignVec_involutive (σ : SignTriple) (x : Vec3) :
    reflSignVec σ (reflSignVec σ x) = x := by
  ext i
  simp only [reflSignVec_apply, ← mul_assoc, signVal_mul_self, one_mul]

lemma reflSignVecC_involutive (σ : SignTriple) (v : Vec3C) :
    reflSignVecC σ (reflSignVecC σ v) = v := by
  ext i
  simp only [reflSignVecC_apply, ← mul_assoc, ← Complex.ofReal_mul, signVal_mul_self,
    Complex.ofReal_one, one_mul]

lemma reflSignVec_comp (σ τ : SignTriple) (x : Vec3) :
    reflSignVec σ (reflSignVec τ x) = reflSignVec (signMul σ τ) x := by
  ext i
  simp only [reflSignVec_apply, signVal_signMul, mul_assoc]

lemma reflSignVecC_comp (σ τ : SignTriple) (v : Vec3C) :
    reflSignVecC σ (reflSignVecC τ v) = reflSignVecC (signMul σ τ) v := by
  ext i
  simp only [reflSignVecC_apply, signVal_signMul, Complex.ofReal_mul, mul_assoc]

lemma reflSignVecC_smul (σ : SignTriple) (c : ℂ) (v : Vec3C) :
    reflSignVecC σ (c • v) = c • reflSignVecC σ v := by
  ext i; simp only [reflSignVecC_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma reflSignVecC_add (σ : SignTriple) (u v : Vec3C) :
    reflSignVecC σ (u + v) = reflSignVecC σ u + reflSignVecC σ v := by
  ext i; simp only [reflSignVecC_apply, PiLp.add_apply]; ring

lemma norm_reflSignVec (σ : SignTriple) (x : Vec3) : ‖reflSignVec σ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec, norm_sq_vec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflSignVec_apply, mul_pow, signVal_sq, one_mul]

lemma norm_reflSignVecC (σ : SignTriple) (v : Vec3C) : ‖reflSignVecC σ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecC, norm_sq_vecC]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflSignVecC_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul]

/-- Continuous linear map version of `reflSignVec σ`. -/
noncomputable def reflSignCLM (σ : SignTriple) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := reflSignVec σ
      map_add' := fun x y => by ext i; simp only [reflSignVec_apply, PiLp.add_apply]; ring
      map_smul' := fun c x => by
        ext i; simp only [reflSignVec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp] lemma reflSignCLM_apply (σ : SignTriple) (x : Vec3) :
    reflSignCLM σ x = reflSignVec σ x := rfl

lemma contDiff_reflSignVec (σ : SignTriple) : ContDiff ℝ ∞ (reflSignVec σ) :=
  (reflSignCLM σ).contDiff

lemma hasFDerivAt_reflSignVec (σ : SignTriple) (x : Vec3) :
    HasFDerivAt (reflSignVec σ) (reflSignCLM σ) x :=
  (reflSignCLM σ).hasFDerivAt

lemma reflSignVec_stdBasis (σ : SignTriple) (k : Fin 3) :
    reflSignVec σ (stdBasis k) = signVal (σ k) • stdBasis k := by
  ext i
  simp only [reflSignVec_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
  split_ifs with hik
  · subst hik; ring
  · ring

/-- Every diagonal reflection `reflSignVec σ` preserves 3D Lebesgue measure. -/
lemma measurePreserving_reflSignVec (σ : SignTriple) :
    MeasurePreserving (reflSignVec σ) volume volume := by
  let f0 : Vec3 → Vec3 := if σ 0 then id else reflectCoord 0 0
  let f1 : Vec3 → Vec3 := if σ 1 then id else reflectCoord 1 0
  let f2 : Vec3 → Vec3 := if σ 2 then id else reflectCoord 2 0
  have hmp0 : MeasurePreserving f0 volume volume := by
    dsimp only [f0]; split_ifs
    · exact MeasurePreserving.id volume
    · exact measurePreserving_reflectCoord 0 0
  have hmp1 : MeasurePreserving f1 volume volume := by
    dsimp only [f1]; split_ifs
    · exact MeasurePreserving.id volume
    · exact measurePreserving_reflectCoord 1 0
  have hmp2 : MeasurePreserving f2 volume volume := by
    dsimp only [f2]; split_ifs
    · exact MeasurePreserving.id volume
    · exact measurePreserving_reflectCoord 2 0
  have hcomp : reflSignVec σ = f0 ∘ f1 ∘ f2 := by
    ext x i
    fin_cases i
    · dsimp only [Function.comp_def, f0, f1, f2]
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
        simp [h0, reflSignVec_apply, signVal, reflectCoord_apply_self, reflectCoord_apply_ne]
    · dsimp only [Function.comp_def, f0, f1, f2]
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
        simp [h1, reflSignVec_apply, signVal, reflectCoord_apply_self, reflectCoord_apply_ne]
    · dsimp only [Function.comp_def, f0, f1, f2]
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
        simp [h2, reflSignVec_apply, signVal, reflectCoord_apply_self, reflectCoord_apply_ne]
  rw [hcomp]
  exact hmp0.comp (hmp1.comp hmp2)

/-- Measurable involution equivalence for `reflSignVec σ`. -/
noncomputable def reflSignMeasEquiv (σ : SignTriple) : Vec3 ≃ᵐ Vec3 where
  toFun := reflSignVec σ
  invFun := reflSignVec σ
  left_inv := reflSignVec_involutive σ
  right_inv := reflSignVec_involutive σ
  measurable_toFun := (contDiff_reflSignVec σ).continuous.measurable
  measurable_invFun := (contDiff_reflSignVec σ).continuous.measurable

/-- Open reflection-torus fundamental box `T_s = (-s, s)³`. -/
def reflTorusBox (s : ℝ) : Set Vec3 :=
  openBox (fun _ : Fin 3 => -s) (fun _ : Fin 3 => s)

lemma measurableSet_reflTorusBox (s : ℝ) : MeasurableSet (reflTorusBox s) :=
  measurableSet_openBox _ _

lemma isOpen_reflTorusBox (s : ℝ) : IsOpen (reflTorusBox s) :=
  isOpen_openBox _ _

/-- The `σ`-octant of `(-s, s)³`: image of `(0, s)³` under `reflSignVec σ`. -/
def octantBox (s : ℝ) (σ : SignTriple) : Set Vec3 :=
  openBox (fun i => if σ i then 0 else -s) (fun i => if σ i then s else 0)

lemma measurableSet_octantBox (s : ℝ) (σ : SignTriple) : MeasurableSet (octantBox s σ) :=
  measurableSet_openBox _ _

lemma reflSignVec_preimage_octantBox {s : ℝ} (σ : SignTriple) :
    reflSignVec σ ⁻¹' octantBox s σ = openOriginCube s := by
  ext x
  simp only [mem_preimage, octantBox, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq,
    mem_Ioo, reflSignVec_apply]
  refine forall_congr' fun i => ?_
  cases σ i
  · simp only [Bool.false_eq_true, ↓reduceIte, signVal_false, neg_one_mul]
    constructor <;> intro h <;> constructor <;> linarith
  · simp only [↓reduceIte, signVal_true, one_mul]

lemma octantBox_subset_reflTorusBox {s : ℝ} (_hs : 0 < s) (σ : SignTriple) :
    octantBox s σ ⊆ reflTorusBox s := fun x hx i => by
  have hi := hx i
  cases h : σ i
  · simp only [h, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hi ⊢
    constructor <;> linarith
  · simp only [h, ↓reduceIte, mem_Ioo] at hi ⊢
    constructor <;> linarith

lemma pairwise_disjoint_octantBox (s : ℝ) :
    Pairwise fun σ τ : SignTriple => Disjoint (octantBox s σ) (octantBox s τ) := by
  intro σ τ hne
  rw [Set.disjoint_left]
  intro x hxσ hxτ
  have ⟨i, hi⟩ : ∃ i : Fin 3, σ i ≠ τ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have h1 := hxσ i
  have h2 := hxτ i
  cases hσ : σ i <;> cases hτ : τ i <;>
    simp only [hσ, hτ, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at h1 h2 hi
  · exact hi rfl
  · linarith
  · linarith
  · exact hi rfl

/-- Exact 8-fold octant decomposition of any integral over `T_s = (-s, s)³`. -/
theorem setIntegral_reflTorusBox_eq_sum_octants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) {F : Vec3 → E} (hF : IntegrableOn F (reflTorusBox s) volume) :
    ∫ x in reflTorusBox s, F x =
      ∑ σ : SignTriple, ∫ x in openOriginCube s, F (reflSignVec σ x) := by
  have hU_sub : (⋃ σ : SignTriple, octantBox s σ) ⊆ reflTorusBox s :=
    iUnion_subset fun σ => octantBox_subset_reflTorusBox hs σ
  have hdiff_null : volume (reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ) = 0 := by
    have hsub_hyp : (reflTorusBox s \ ⋃ σ : SignTriple, octantBox s σ) ⊆
        ⋃ k : Fin 3, {x : Vec3 | x k = 0} := by
      intro x ⟨hxT, hxNotU⟩
      by_contra hnone
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnone
      let σ : SignTriple := fun i => decide (0 < x i)
      have hxσ : x ∈ octantBox s σ := fun i => by
        have hTi := hxT i
        have hne0 := hnone i
        dsimp only [σ]
        by_cases hpos : 0 < x i
        · simp only [decide_eq_true hpos, ↓reduceIte, mem_Ioo]; exact ⟨hpos, hTi.2⟩
        · have hneg : x i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
          simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
          exact ⟨hTi.1, hneg⟩
      exact hxNotU (mem_iUnion.mpr ⟨σ, hxσ⟩)
    refine measure_mono_null hsub_hyp ?_
    rw [measure_iUnion_null_iff]
    intro k
    exact volume_hyperplane_eq_zero k 0
  have hae : reflTorusBox s =ᵐ[volume] ⋃ σ : SignTriple, octantBox s σ := by
    rw [ae_eq_set]
    exact ⟨hdiff_null, by rw [sdiff_eq_empty.mpr hU_sub]; exact measure_empty⟩
  have hU_eq : (⋃ σ : SignTriple, octantBox s σ) =
      ⋃ σ ∈ (Finset.univ : Finset SignTriple), octantBox s σ := by simp
  rw [setIntegral_congr_set hae, hU_eq]
  rw [integral_biUnion_finset Finset.univ (fun σ _ => measurableSet_octantBox s σ)
    (fun σ _ τ _ hne => pairwise_disjoint_octantBox s hne)
    (fun σ _ => hF.mono_set (octantBox_subset_reflTorusBox hs σ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hmp := measurePreserving_reflSignVec σ
  have heq_set : octantBox s σ = reflSignVec σ ⁻¹' openOriginCube s := by
    ext x
    have h1 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) σ) (reflSignVec σ x)
    simp only [mem_preimage, reflSignVec_involutive] at h1
    exact h1
  have hstep := hmp.setIntegral_preimage_emb (reflSignMeasEquiv σ).measurableEmbedding
    (fun y => F (reflSignVec σ y)) (openOriginCube s)
  change ∫ x in reflSignVec σ ⁻¹' openOriginCube s, F (reflSignVec σ (reflSignVec σ x)) =
    ∫ y in openOriginCube s, F (reflSignVec σ y) at hstep
  rw [← heq_set] at hstep
  simpa only [reflSignVec_involutive] using hstep

/-- For any octant-even integrable function `F` on `T_s = (-s, s)³`,
`∫_{(-s, s)³} F = 8 • ∫_{(0, s)³} F`. -/
theorem setIntegral_reflTorusBox_eq_eight_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) {F : Vec3 → E} (hF : IntegrableOn F (reflTorusBox s) volume)
    (heven : ∀ σ : SignTriple, ∀ x ∈ openOriginCube s, F (reflSignVec σ x) = F x) :
    ∫ x in reflTorusBox s, F x = (8 : ℝ) • ∫ x in openOriginCube s, F x := by
  rw [setIntegral_reflTorusBox_eq_sum_octants hs hF]
  have hterm : ∀ σ : SignTriple, ∫ x in openOriginCube s, F (reflSignVec σ x) =
      ∫ x in openOriginCube s, F x := fun σ =>
    setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => heven σ x hx
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card SignTriple = 8 := by decide
  rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ 8]
  norm_num

/-! ### Section 2: 3D Curl, Bilinear Dot Product, and Weak Curl -/

/-- Complex bilinear dot product `u · v = u₀ v₀ + u₁ v₁ + u₂ v₂` on `Vec3C`. -/
def dotVec3C (u v : Vec3C) : ℂ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma dotVec3C_comm (u v : Vec3C) : dotVec3C u v = dotVec3C v u := by
  unfold dotVec3C; ring

lemma dotVec3C_reflSignVecC (σ : SignTriple) (u v : Vec3C) :
    dotVec3C (reflSignVecC σ u) (reflSignVecC σ v) = dotVec3C u v := by
  unfold dotVec3C
  simp only [reflSignVecC_apply]
  have h0 : (signVal (σ 0) : ℂ) * (signVal (σ 0) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
  have h1 : (signVal (σ 1) : ℂ) * (signVal (σ 1) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
  have h2 : (signVal (σ 2) : ℂ) * (signVal (σ 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
  linear_combination u 0 * v 0 * h0 + u 1 * v 1 * h1 + u 2 * v 2 * h2

lemma norm_dotVec3C_le (u v : Vec3C) : ‖dotVec3C u v‖ ≤ ‖u‖ * ‖v‖ := by
  have heq : dotVec3C u v = ⟪WithLp.toLp 2 (fun i : Fin 3 => starRingEnd ℂ (u i)), v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, dotVec3C, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj]
    ring
  rw [heq]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecC, norm_sq_vecC]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma memLp_smul_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}
    {f : α → ℂ} (hf : MemLp f p μ) (v : Vec3C) :
    MemLp (fun x => f x • v) p μ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).comp_memLp' hf

/-- 3D curl built from component weak gradients `g i x = ∇(A_i)(x)`. -/
noncomputable def curlC (g : Fin 3 → Vec3 → Vec3C) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i =>
    match i with
    | ⟨0, _⟩ => g 2 x 1 - g 1 x 2
    | ⟨1, _⟩ => g 0 x 2 - g 2 x 0
    | ⟨2, _⟩ => g 1 x 0 - g 0 x 1

@[simp] lemma curlC_apply_0 (g : Fin 3 → Vec3 → Vec3C) (x : Vec3) : curlC g x 0 = g 2 x 1 - g 1 x 2 := rfl
@[simp] lemma curlC_apply_1 (g : Fin 3 → Vec3 → Vec3C) (x : Vec3) : curlC g x 1 = g 0 x 2 - g 2 x 0 := rfl
@[simp] lemma curlC_apply_2 (g : Fin 3 → Vec3 → Vec3C) (x : Vec3) : curlC g x 2 = g 1 x 0 - g 0 x 1 := rfl

/-- Classical 3D curl of a smooth complex vector field `W : Vec3 → Vec3C`. -/
noncomputable def curlSmooth (W : Vec3 → Vec3C) (x : Vec3) : Vec3C :=
  curlC (fun i => gradCComplex (fun y => W y i)) x

/-- Weak `H(curl)` predicate on `Ω ⊆ ℝ³`:
`A, B ∈ L²(Ω; ℂ³)` and `∫_Ω A · curl Φ = ∫_Ω B · Φ` for all `Φ ∈ C_c^∞(Ω; ℂ³)`. -/
def HasWeakCurlOn (Ω : Set Vec3) (A B : Vec3 → Vec3C) : Prop :=
  MemLp A 2 (volume.restrict Ω) ∧
  MemLp B 2 (volume.restrict Ω) ∧
  ∀ Φ : Vec3 → Vec3C, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Ω →
    ∫ x in Ω, dotVec3C (A x) (curlSmooth Φ x) = ∫ x in Ω, dotVec3C (B x) (Φ x)

lemma HasWeakCurlOn.of_componentH1 {Ω : Set Vec3} {A : Vec3 → Vec3C} {g : Fin 3 → Vec3 → Vec3C}
    (hA : ∀ i : Fin 3, HasWeakGradOn Ω (fun x => A x i) (g i)) :
    HasWeakCurlOn Ω A (curlC g) := by
  have hmemA : MemLp A 2 (volume.restrict Ω) := by
    have hsum : A = fun x => ∑ i : Fin 3, A x i • stdBasisC i := by
      ext x j; simp [Finset.sum_apply, stdBasisC_apply]
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun i _ => memLp_smul_const (hA i).1 (stdBasisC i)
  have hmemC : MemLp (curlC g) 2 (volume.restrict Ω) := by
    have hcomp : ∀ i j : Fin 3, MemLp (fun x => g i x j) 2 (volume.restrict Ω) := fun i j =>
      (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (hA i).2.1
    have hsum : curlC g = fun x =>
        (g 2 x 1 - g 1 x 2) • stdBasisC 0 +
        (g 0 x 2 - g 2 x 0) • stdBasisC 1 +
        (g 1 x 0 - g 0 x 1) • stdBasisC 2 := by
      ext x j; fin_cases j <;> simp [curlC_apply_0, curlC_apply_1, curlC_apply_2, stdBasisC_apply]
    rw [hsum]
    exact (memLp_smul_const ((hcomp 2 1).sub (hcomp 1 2)) _).add
      (memLp_smul_const ((hcomp 0 2).sub (hcomp 2 0)) _) |>.add
      (memLp_smul_const ((hcomp 1 0).sub (hcomp 0 1)) _)
  refine ⟨hmemA, hmemC, fun Φ hΦ hΦ_cs hΦ_supp => ?_⟩
  -- Apply `HasWeakGradOn` to real and imaginary parts of each component of `Φ`.
  have hibp : ∀ (a b k : Fin 3),
      ∫ x in Ω, fderiv ℝ (fun y => Φ y b) x (stdBasis k) * A x a =
        -∫ x in Ω, Φ x b * g a x k := fun a b k => by
    let φR : Vec3 → ℝ := fun y => (Φ y b).re
    let φI : Vec3 → ℝ := fun y => (Φ y b).im
    have hcomp_b : ContDiff ℝ ∞ (fun y => Φ y b) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ).contDiff.comp hΦ
    have hφR_cd : ContDiff ℝ ∞ φR := Complex.reCLM.contDiff.comp hcomp_b
    have hφI_cd : ContDiff ℝ ∞ φI := Complex.imCLM.contDiff.comp hcomp_b
    have hφR_supp : tsupport φR ⊆ Ω := by
      refine (closure_mono ?_).trans hΦ_supp
      exact (Function.support_comp_subset Complex.zero_re (fun y => Φ y b)).trans
        (Function.support_comp_subset (g := fun v : Vec3C => v b) rfl Φ)
    have hφI_supp : tsupport φI ⊆ Ω := by
      refine (closure_mono ?_).trans hΦ_supp
      exact (Function.support_comp_subset Complex.zero_im (fun y => Φ y b)).trans
        (Function.support_comp_subset (g := fun v : Vec3C => v b) rfl Φ)
    have hφR_cs : HasCompactSupport φR :=
      (hΦ_cs.comp_left (g := fun v : Vec3C => v b) rfl).comp_left Complex.zero_re
    have hφI_cs : HasCompactSupport φI :=
      (hΦ_cs.comp_left (g := fun v : Vec3C => v b) rfl).comp_left Complex.zero_im
    have hR := (hA a).2.2 φR hφR_cd hφR_cs hφR_supp k
    have hI := (hA a).2.2 φI hφI_cd hφI_cs hφI_supp k
    have hfd_split : ∀ x : Vec3, fderiv ℝ (fun y => Φ y b) x (stdBasis k) =
        (fderiv ℝ φR x (stdBasis k) : ℂ) + Complex.I * (fderiv ℝ φI x (stdBasis k) : ℂ) := fun x => by
      have hdiff := hcomp_b.differentiable (by simp) x
      have h1 : fderiv ℝ φR x (stdBasis k) = (fderiv ℝ (fun y => Φ y b) x (stdBasis k)).re := by
        have hc := Complex.reCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
        exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis k)) hc.fderiv
      have h2 : fderiv ℝ φI x (stdBasis k) = (fderiv ℝ (fun y => Φ y b) x (stdBasis k)).im := by
        have hc := Complex.imCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
        exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis k)) hc.fderiv
      rw [h1, h2, mul_comm Complex.I, Complex.re_add_im]
    have hval_split : ∀ x : Vec3, Φ x b = (φR x : ℂ) + Complex.I * (φI x : ℂ) := fun x => by
      dsimp only [φR, φI]; rw [mul_comm Complex.I, Complex.re_add_im]
    have hint_L1 : IntegrableOn (fun x => (fderiv ℝ φR x (stdBasis k) : ℂ) * A x a) Ω volume :=
      integrable_contDiff_mul_memLp (hA a).1
        ((hφR_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hφR_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis k)) (by simp))
    have hint_L2 : IntegrableOn (fun x => (fderiv ℝ φI x (stdBasis k) : ℂ) * A x a) Ω volume :=
      integrable_contDiff_mul_memLp (hA a).1
        ((hφI_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hφI_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis k)) (by simp))
    have hint_R1 : IntegrableOn (fun x => (φR x : ℂ) * g a x k) Ω volume :=
      integrable_contDiff_mul_memLp ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' (hA a).2.1)
        hφR_cd.continuous hφR_cs
    have hint_R2 : IntegrableOn (fun x => (φI x : ℂ) * g a x k) Ω volume :=
      integrable_contDiff_mul_memLp ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' (hA a).2.1)
        hφI_cd.continuous hφI_cs
    have hL : ∫ x in Ω, fderiv ℝ (fun y => Φ y b) x (stdBasis k) * A x a =
        (∫ x in Ω, (fderiv ℝ φR x (stdBasis k) : ℂ) * A x a) +
          Complex.I * ∫ x in Ω, (fderiv ℝ φI x (stdBasis k) : ℂ) * A x a := by
      have heq : (fun x => fderiv ℝ (fun y => Φ y b) x (stdBasis k) * A x a) =
          fun x => (fderiv ℝ φR x (stdBasis k) : ℂ) * A x a +
            Complex.I * ((fderiv ℝ φI x (stdBasis k) : ℂ) * A x a) := by
        ext x; rw [hfd_split x]; ring
      rw [heq, integral_add hint_L1 (hint_L2.const_mul Complex.I), integral_const_mul]
    have hR' : ∫ x in Ω, Φ x b * g a x k =
        (∫ x in Ω, (φR x : ℂ) * g a x k) + Complex.I * ∫ x in Ω, (φI x : ℂ) * g a x k := by
      have heq : (fun x => Φ x b * g a x k) =
          fun x => (φR x : ℂ) * g a x k + Complex.I * ((φI x : ℂ) * g a x k) := by
        ext x; rw [hval_split x]; ring
      rw [heq, integral_add hint_R1 (hint_R2.const_mul Complex.I), integral_const_mul]
    rw [hL, hR', hR, hI]; ring
  have hint_prod : ∀ (a b k : Fin 3),
      IntegrableOn (fun x => fderiv ℝ (fun y => Φ y b) x (stdBasis k) * A x a) Ω volume := fun a b k => by
    have hcomp_b : ContDiff ℝ ∞ (fun y => Φ y b) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ).contDiff.comp hΦ
    have hfd_cont : Continuous (fun x => fderiv ℝ (fun y => Φ y b) x (stdBasis k)) :=
      (hcomp_b.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfd_cs : HasCompactSupport (fun x => fderiv ℝ (fun y => Φ y b) x (stdBasis k)) :=
      ((hΦ_cs.comp_left (g := fun v : Vec3C => v b) rfl).fderiv ℝ).comp_left
        (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis k)) (by simp)
    have hfd_mem : MemLp (fun x => fderiv ℝ (fun y => Φ y b) x (stdBasis k)) 2 (volume.restrict Ω) :=
      (hfd_cont.memLp_of_hasCompactSupport hfd_cs).mono_measure Measure.restrict_le_self
    exact hfd_mem.integrable_mul (hA a).1
  have hint_rhs : ∀ (a b k : Fin 3),
      IntegrableOn (fun x => Φ x b * g a x k) Ω volume := fun a b k => by
    have hcomp_b : ContDiff ℝ ∞ (fun y => Φ y b) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ).contDiff.comp hΦ
    have hcs_b : HasCompactSupport (fun y => Φ y b) := hΦ_cs.comp_left (g := fun v : Vec3C => v b) rfl
    have hmem_b : MemLp (fun y => Φ y b) 2 (volume.restrict Ω) :=
      (hcomp_b.continuous.memLp_of_hasCompactSupport hcs_b).mono_measure Measure.restrict_le_self
    exact hmem_b.integrable_mul ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' (hA a).2.1)
  have hLHS_exp : (fun x => dotVec3C (A x) (curlSmooth Φ x)) =
      fun x =>
        (fderiv ℝ (fun y => Φ y 2) x (stdBasis 1) * A x 0 -
          fderiv ℝ (fun y => Φ y 1) x (stdBasis 2) * A x 0) +
        (fderiv ℝ (fun y => Φ y 0) x (stdBasis 2) * A x 1 -
          fderiv ℝ (fun y => Φ y 2) x (stdBasis 0) * A x 1) +
        (fderiv ℝ (fun y => Φ y 1) x (stdBasis 0) * A x 2 -
          fderiv ℝ (fun y => Φ y 0) x (stdBasis 1) * A x 2) := by
    ext x
    simp only [dotVec3C, curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
    ring
  have hRHS_exp : (fun x => dotVec3C (curlC g x) (Φ x)) =
      fun x =>
        (Φ x 0 * g 2 x 1 - Φ x 0 * g 1 x 2) +
        (Φ x 1 * g 0 x 2 - Φ x 1 * g 2 x 0) +
        (Φ x 2 * g 1 x 0 - Φ x 2 * g 0 x 1) := by
    ext x
    simp only [dotVec3C, curlC_apply_0, curlC_apply_1, curlC_apply_2]
    ring
  rw [hLHS_exp, hRHS_exp]
  rw [integral_add (((hint_prod 0 2 1).fun_sub (hint_prod 0 1 2)).fun_add
        ((hint_prod 1 0 2).fun_sub (hint_prod 1 2 0)))
        ((hint_prod 2 1 0).fun_sub (hint_prod 2 0 1)),
    integral_add ((hint_prod 0 2 1).fun_sub (hint_prod 0 1 2))
      ((hint_prod 1 0 2).fun_sub (hint_prod 1 2 0)),
    integral_sub (hint_prod 0 2 1) (hint_prod 0 1 2),
    integral_sub (hint_prod 1 0 2) (hint_prod 1 2 0),
    integral_sub (hint_prod 2 1 0) (hint_prod 2 0 1)]
  rw [integral_add (((hint_rhs 2 0 1).fun_sub (hint_rhs 1 0 2)).fun_add
        ((hint_rhs 0 1 2).fun_sub (hint_rhs 2 1 0)))
        ((hint_rhs 1 2 0).fun_sub (hint_rhs 0 2 1)),
    integral_add ((hint_rhs 2 0 1).fun_sub (hint_rhs 1 0 2))
      ((hint_rhs 0 1 2).fun_sub (hint_rhs 2 1 0)),
    integral_sub (hint_rhs 2 0 1) (hint_rhs 1 0 2),
    integral_sub (hint_rhs 0 1 2) (hint_rhs 2 1 0),
    integral_sub (hint_rhs 1 2 0) (hint_rhs 0 2 1)]
  rw [hibp 0 2 1, hibp 0 1 2, hibp 1 0 2, hibp 1 2 0, hibp 2 1 0, hibp 2 0 1]
  ring

/-! ### Section 3: Polar & Axial Folded Extensions and Reflection-Torus Weak Divergence-Free -/

/-- `2s`-periodic folded coordinate map sending `(-s, s)` to `(0, s)` via `r(u) = u - 2 ⌊(u+1)/2⌋`. -/
noncomputable def foldCube (s t : ℝ) : ℝ :=
  s * |t / s - 2 * ⌊(t / s + 1) / 2⌋|

/-- `2s`-periodic sign `+1` on `[0, s)`, `-1` on `[-s, 0)`. -/
noncomputable def foldCubeSign (s t : ℝ) : ℝ :=
  if 0 ≤ t / s - 2 * ⌊(t / s + 1) / 2⌋ then 1 else -1

private lemma foldCube_rem_periodic {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (t + 2 * s) / s - 2 * ⌊((t + 2 * s) / s + 1) / 2⌋ =
      t / s - 2 * ⌊(t / s + 1) / 2⌋ := by
  have h1 : (t + 2 * s) / s = t / s + 2 := by field_simp [hs.ne']
  have h2 : ((t + 2 * s) / s + 1) / 2 = (t / s + 1) / 2 + 1 := by rw [h1]; ring
  rw [h2, Int.floor_add_one, h1]
  push_cast; ring

lemma foldCube_periodic {s : ℝ} (hs : 0 < s) (t : ℝ) :
    foldCube s (t + 2 * s) = foldCube s t := by
  unfold foldCube; rw [foldCube_rem_periodic hs]

lemma foldCubeSign_periodic {s : ℝ} (hs : 0 < s) (t : ℝ) :
    foldCubeSign s (t + 2 * s) = foldCubeSign s t := by
  unfold foldCubeSign; rw [foldCube_rem_periodic hs]

lemma foldCube_of_pos {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht1 : t < s) :
    foldCube s t = t := by
  unfold foldCube
  have h1 : 0 < t / s := div_pos ht0 hs
  have h2 : t / s < 1 := (div_lt_one hs).mpr ht1
  have hfl : ⌊(t / s + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, abs_of_pos h1]
  exact mul_div_cancel₀ _ hs.ne'

lemma foldCubeSign_of_pos {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht1 : t < s) :
    foldCubeSign s t = 1 := by
  unfold foldCubeSign
  have h1 : 0 < t / s := div_pos ht0 hs
  have h2 : t / s < 1 := (div_lt_one hs).mpr ht1
  have hfl : ⌊(t / s + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, h1.le, ↓reduceIte]

lemma foldCube_of_neg {s t : ℝ} (hs : 0 < s) (ht0 : -s < t) (ht1 : t < 0) :
    foldCube s t = -t := by
  unfold foldCube
  have h1 : -1 < t / s := by rw [lt_div_iff₀ hs]; linarith
  have h2 : t / s < 0 := div_neg_of_neg_of_pos ht1 hs
  have hfl : ⌊(t / s + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, abs_of_neg h2]
  field_simp [hs.ne']

lemma foldCubeSign_of_neg {s t : ℝ} (hs : 0 < s) (ht0 : -s < t) (ht1 : t < 0) :
    foldCubeSign s t = -1 := by
  unfold foldCubeSign
  have h1 : -1 < t / s := by rw [lt_div_iff₀ hs]; linarith
  have h2 : t / s < 0 := div_neg_of_neg_of_pos ht1 hs
  have hfl : ⌊(t / s + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, ite_eq_right_iff]
  intro hle; linarith

lemma foldCubeSign_sq (s t : ℝ) : foldCubeSign s t ^ 2 = 1 := by
  unfold foldCubeSign; split_ifs <;> norm_num

/-- Coordinatewise `2s`-periodic folded vector `foldCubeVec s : ℝ³ → ℝ³`. -/
noncomputable def foldCubeVec (s : ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i => foldCube s (x i)

lemma foldCubeVec_reflSignVec {s : ℝ} (hs : 0 < s) (σ : SignTriple)
    {x : Vec3} (hx : x ∈ openOriginCube s) :
    foldCubeVec s (reflSignVec σ x) = x := by
  ext i
  have hi := hx i
  simp only [foldCubeVec, reflSignVec_apply, WithLp.ofLp_toLp]
  cases h : σ i
  · simp only [signVal_false, neg_one_mul]
    rw [foldCube_of_neg hs (by linarith [hi.2]) (by linarith [hi.1]), neg_neg]
  · simp only [signVal_true, one_mul]
    exact foldCube_of_pos hs hi.1 hi.2

lemma foldCubeSign_reflSignVec {s : ℝ} (hs : 0 < s) (σ : SignTriple)
    {x : Vec3} (hx : x ∈ openOriginCube s) (i : Fin 3) :
    foldCubeSign s (reflSignVec σ x i) = signVal (σ i) := by
  have hi := hx i
  simp only [reflSignVec_apply]
  cases h : σ i
  · simp only [signVal_false, neg_one_mul]
    exact foldCubeSign_of_neg hs (by linarith [hi.2]) (by linarith [hi.1])
  · simp only [signVal_true, one_mul]
    exact foldCubeSign_of_pos hs hi.1 hi.2

/-- Polar (`ℛ`) `2s`-periodic reflection of a vector field `A : (0, s)³ → ℂ³`:
`(ℛ A)(J_σ x) = J_σ A(x)` for `x ∈ (0, s)³`. -/
noncomputable def reflPolar (s : ℝ) (A : Vec3 → Vec3C) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i => (foldCubeSign s (x i) : ℂ) * A (foldCubeVec s x) i

/-- Axial (`ℛ*`) `2s`-periodic reflection of a pseudovector field `B : (0, s)³ → ℂ³`:
`(ℛ* B)(J_σ x) = (det σ) J_σ B(x)` for `x ∈ (0, s)³`. -/
noncomputable def reflAxial (s : ℝ) (B : Vec3 → Vec3C) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i =>
    ((foldCubeSign s (x 0) * foldCubeSign s (x 1) * foldCubeSign s (x 2) * foldCubeSign s (x i) : ℝ) : ℂ) *
      B (foldCubeVec s x) i

lemma reflPolar_reflSignVec {s : ℝ} (hs : 0 < s) (A : Vec3 → Vec3C) (σ : SignTriple)
    {x : Vec3} (hx : x ∈ openOriginCube s) :
    reflPolar s A (reflSignVec σ x) = reflSignVecC σ (A x) := by
  ext i
  simp only [reflPolar, reflSignVecC_apply, WithLp.ofLp_toLp,
    foldCubeSign_reflSignVec hs σ hx i, foldCubeVec_reflSignVec hs σ hx]

lemma reflAxial_reflSignVec {s : ℝ} (hs : 0 < s) (B : Vec3 → Vec3C) (σ : SignTriple)
    {x : Vec3} (hx : x ∈ openOriginCube s) :
    reflAxial s B (reflSignVec σ x) = (signDet σ : ℂ) • reflSignVecC σ (B x) := by
  ext i
  simp only [reflAxial, reflSignVecC_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    foldCubeSign_reflSignVec hs σ hx, foldCubeVec_reflSignVec hs σ hx, signDet]
  push_cast; ring

lemma reflPolar_periodic {s : ℝ} (hs : 0 < s) (A : Vec3 → Vec3C) (k : Fin 3) (x : Vec3) :
    reflPolar s A (x + (2 * s) • stdBasis k) = reflPolar s A x := by
  have hfold : foldCubeVec s (x + (2 * s) • stdBasis k) = foldCubeVec s x := by
    ext j
    simp only [foldCubeVec, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdBasis_apply]
    by_cases hjk : j = k
    · subst hjk; simp [foldCube_periodic hs]
    · simp [hjk]
  ext i
  simp only [reflPolar, WithLp.ofLp_toLp, hfold, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    stdBasis_apply]
  by_cases hik : i = k
  · subst hik; simp [foldCubeSign_periodic hs]
  · simp [hik]

lemma reflAxial_periodic {s : ℝ} (hs : 0 < s) (B : Vec3 → Vec3C) (k : Fin 3) (x : Vec3) :
    reflAxial s B (x + (2 * s) • stdBasis k) = reflAxial s B x := by
  have hfold : foldCubeVec s (x + (2 * s) • stdBasis k) = foldCubeVec s x := by
    ext j
    simp only [foldCubeVec, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdBasis_apply]
    by_cases hjk : j = k
    · subst hjk; simp [foldCube_periodic hs]
    · simp [hjk]
  have hsign : ∀ j : Fin 3, foldCubeSign s ((x + (2 * s) • stdBasis k) j) = foldCubeSign s (x j) := fun j => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
    by_cases hjk : j = k
    · subst hjk; simp [foldCubeSign_periodic hs]
    · simp [hjk]
  ext i
  simp only [reflAxial, WithLp.ofLp_toLp, hfold, hsign]

lemma norm_reflPolar_sq (s : ℝ) (A : Vec3 → Vec3C) (x : Vec3) :
    ‖reflPolar s A x‖ ^ 2 = ‖A (foldCubeVec s x)‖ ^ 2 := by
  rw [norm_sq_vecC, norm_sq_vecC]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [reflPolar, WithLp.ofLp_toLp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, foldCubeSign_sq, one_mul]

lemma norm_reflAxial_sq (s : ℝ) (B : Vec3 → Vec3C) (x : Vec3) :
    ‖reflAxial s B x‖ ^ 2 = ‖B (foldCubeVec s x)‖ ^ 2 := by
  rw [norm_sq_vecC, norm_sq_vecC]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [reflAxial, WithLp.ofLp_toLp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, foldCubeSign_sq, one_mul]

/-- Exact 8-fold `L²` norm identity for the polar reflection `reflPolar s A` on `T_s = (-s, s)³`. -/
theorem integral_reflPolar_norm_sq {s : ℝ} (hs : 0 < s) {A : Vec3 → Vec3C}
    (hA : IntegrableOn (fun x => ‖reflPolar s A x‖ ^ 2) (reflTorusBox s) volume) :
    ∫ x in reflTorusBox s, ‖reflPolar s A x‖ ^ 2 =
      8 * ∫ x in openOriginCube s, ‖A x‖ ^ 2 := by
  have heven : ∀ σ : SignTriple, ∀ x ∈ openOriginCube s,
      ‖reflPolar s A (reflSignVec σ x)‖ ^ 2 = ‖reflPolar s A x‖ ^ 2 := fun σ x hx => by
    rw [reflPolar_reflSignVec hs A σ hx, norm_reflSignVecC, norm_reflPolar_sq,
      show foldCubeVec s x = x from by
        have h1 := foldCubeVec_reflSignVec hs (fun _ => true) hx
        simpa [reflSignVec] using h1]
  have h8 := setIntegral_reflTorusBox_eq_eight_mul hs hA heven
  rw [smul_eq_mul] at h8
  rw [h8]
  congr 1
  refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => ?_
  rw [norm_reflPolar_sq]
  have h1 := foldCubeVec_reflSignVec hs (fun _ => true) hx
  have hx' : foldCubeVec s x = x := by simpa [reflSignVec] using h1
  rw [hx']

/-- Exact 8-fold `L²` norm identity for the axial reflection `reflAxial s B` on `T_s = (-s, s)³`. -/
theorem integral_reflAxial_norm_sq {s : ℝ} (hs : 0 < s) {B : Vec3 → Vec3C}
    (hB : IntegrableOn (fun x => ‖reflAxial s B x‖ ^ 2) (reflTorusBox s) volume) :
    ∫ x in reflTorusBox s, ‖reflAxial s B x‖ ^ 2 =
      8 * ∫ x in openOriginCube s, ‖B x‖ ^ 2 := by
  have heven : ∀ σ : SignTriple, ∀ x ∈ openOriginCube s,
      ‖reflAxial s B (reflSignVec σ x)‖ ^ 2 = ‖reflAxial s B x‖ ^ 2 := fun σ x hx => by
    rw [reflAxial_reflSignVec hs B σ hx, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, signDet_sq, one_mul, norm_reflSignVecC, norm_reflAxial_sq]
    have h1 := foldCubeVec_reflSignVec hs (fun _ => true) hx
    have hx' : foldCubeVec s x = x := by simpa [reflSignVec] using h1
    rw [hx']
  have h8 := setIntegral_reflTorusBox_eq_eight_mul hs hB heven
  rw [smul_eq_mul] at h8
  rw [h8]
  congr 1
  refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => ?_
  rw [norm_reflAxial_sq]
  have h1 := foldCubeVec_reflSignVec hs (fun _ => true) hx
  have hx' : foldCubeVec s x = x := by simpa [reflSignVec] using h1
  rw [hx']

private lemma continuous_memLp_openOriginCube {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) {f : Vec3 → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (openOriginCube s)) := by
  have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openOriginCube_lt_top s⟩
  have hcl : IsCompact (closure (openOriginCube s)) := by
    have hsub : openOriginCube s ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  obtain ⟨C, hC⟩ := hcl.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hC x (subset_closure hx))

/-- **Reflection-Torus Weak Divergence-Free Theorem (`lem:reflection (a)`)**:
if `A ∈ L²(Q_s; ℂ³)` is orthogonal to all `H¹(Q_s)` gradients (`∫_{Q_s} A · ∇u = 0`),
then its polar reflection `reflPolar s A` is weakly divergence-free against EVERY `C¹`
test function `φ : ℝ³ → ℂ` on `T_s = (-s, s)³` (including all `2s`-periodic `C¹` functions
and all `C_c^∞(T_s)` test functions). -/
theorem reflPolar_weakDivZero {s : ℝ} (hs : 0 < s) {A : Vec3 → Vec3C} {φ : Vec3 → ℂ}
    (hA_int : IntegrableOn (fun x => dotVec3C (reflPolar s A x) (gradCComplex φ x)) (reflTorusBox s) volume)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, dotVec3C (A x) (gu x) = 0)
    (hφ : ContDiff ℝ 1 φ) :
    ∫ x in reflTorusBox s, dotVec3C (reflPolar s A x) (gradCComplex φ x) = 0 := by
  -- Fold `φ` evenly over the 8 octants: `ψ(x) = ∑ σ, φ(J_σ x) ∈ C¹(ℝ³) ⊆ H¹(Q_s)`.
  let ψ : Vec3 → ℂ := fun x => ∑ σ : SignTriple, φ (reflSignVec σ x)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    ContDiff.sum fun σ _ => hφ.comp ((contDiff_reflSignVec σ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  have hgrad_ψ : ∀ x : Vec3, gradCComplex ψ x = ∑ σ : SignTriple, reflSignVecC σ (gradCComplex φ (reflSignVec σ x)) := by
    intro x
    have hfd : HasFDerivAt ψ (∑ σ : SignTriple, (fderiv ℝ φ (reflSignVec σ x)).comp (reflSignCLM σ)) x := by
      have hfun : ψ = ∑ σ : SignTriple, fun y => φ (reflSignVec σ y) := by ext y; simp [ψ]
      rw [hfun]
      exact HasFDerivAt.sum fun σ _ =>
        (hφ.differentiable (by norm_num) _).hasFDerivAt.comp x (hasFDerivAt_reflSignVec σ x)
    ext i
    have hsum_i : (∑ σ : SignTriple, reflSignVecC σ (gradCComplex φ (reflSignVec σ x))) i =
        ∑ σ : SignTriple, reflSignVecC σ (gradCComplex φ (reflSignVec σ x)) i := by
      simp
    rw [hsum_i]
    simp only [gradCComplex_apply, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, reflSignCLM_apply, reflSignVec_stdBasis, map_smul,
      Complex.real_smul, reflSignVecC_apply]
  have hψ_wg : HasWeakGradOn (openOriginCube s) ψ (gradCComplex ψ) := by
    have hgrad_c : Continuous (gradCComplex ψ) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp ?_
      refine continuous_pi fun i => ((hψ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    exact HasWeakGradOn.of_contDiff hψ_cd (continuous_memLp_openOriginCube s hψ_cd.continuous)
      (continuous_memLp_openOriginCube s hgrad_c)
  rw [setIntegral_reflTorusBox_eq_sum_octants hs hA_int]
  have hterm : ∀ σ : SignTriple,
      ∫ x in openOriginCube s, dotVec3C (reflPolar s A (reflSignVec σ x)) (gradCComplex φ (reflSignVec σ x)) =
      ∫ x in openOriginCube s, dotVec3C (A x) (reflSignVecC σ (gradCComplex φ (reflSignVec σ x))) := fun σ =>
    setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => by
      rw [reflPolar_reflSignVec hs A σ hx]
      have := dotVec3C_reflSignVecC σ (A x) (reflSignVecC σ (gradCComplex φ (reflSignVec σ x)))
      rwa [reflSignVecC_involutive] at this
  simp_rw [hterm]
  have hint_oct : ∀ σ : SignTriple,
      IntegrableOn (fun x => dotVec3C (A x) (reflSignVecC σ (gradCComplex φ (reflSignVec σ x))))
        (openOriginCube s) volume := fun σ => by
    have h1 := hA_int.mono_set (octantBox_subset_reflTorusBox hs σ)
    have hmp := measurePreserving_reflSignVec σ
    have hpre : octantBox s σ = reflSignVec σ ⁻¹' openOriginCube s := by
      ext x
      have h2 := Set.ext_iff.mp (reflSignVec_preimage_octantBox (s := s) σ) (reflSignVec σ x)
      simp only [mem_preimage, reflSignVec_involutive] at h2
      exact h2
    have hcomp_int : IntegrableOn (fun x => dotVec3C (reflPolar s A (reflSignVec σ x))
        (gradCComplex φ (reflSignVec σ x))) (openOriginCube s) volume := by
      have h2 := (hmp.integrableOn_comp_preimage (reflSignMeasEquiv σ).measurableEmbedding
        (f := fun y => dotVec3C (reflPolar s A y) (gradCComplex φ y)) (s := octantBox s σ)).mpr h1
      change IntegrableOn (fun x => dotVec3C (reflPolar s A (reflSignVec σ x)) (gradCComplex φ (reflSignVec σ x)))
        (reflSignVec σ ⁻¹' octantBox s σ) volume at h2
      rwa [reflSignVec_preimage_octantBox σ] at h2
    refine hcomp_int.congr_fun (fun x hx => ?_) (measurableSet_openBox _ _)
    dsimp only
    rw [reflPolar_reflSignVec hs A σ hx]
    have := dotVec3C_reflSignVecC σ (A x) (reflSignVecC σ (gradCComplex φ (reflSignVec σ x)))
    rwa [reflSignVecC_involutive] at this
  rw [← integral_finsetSum Finset.univ fun σ _ => hint_oct σ]
  have hsum_eq : (fun x => ∑ σ : SignTriple, dotVec3C (A x) (reflSignVecC σ (gradCComplex φ (reflSignVec σ x)))) =
      fun x => dotVec3C (A x) (gradCComplex ψ x) := by
    ext x
    rw [hgrad_ψ x]
    have hp : ∀ i : Fin 3, (∑ σ : SignTriple, reflSignVecC σ (gradCComplex φ (reflSignVec σ x))) i =
        ∑ σ : SignTriple, reflSignVecC σ (gradCComplex φ (reflSignVec σ x)) i := fun i => by
      simp
    simp only [dotVec3C, hp, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum_eq]
  exact hortho hψ_wg

/-! ### Section 4: Weak `H(curl)` Green's Formula via `2s`-Periodic Axial Symmetry (`lem:current`) -/

/-- A complex vector field `G : ℝ³ → ℂ³` is `2s`-periodic and axial (`ℛ*`-symmetric) if it is
`2s`-periodic in every coordinate and satisfies `G(J_σ x) = (det σ) J_σ G(x)` everywhere. -/
def IsPeriodicAxial (s : ℝ) (G : Vec3 → Vec3C) : Prop :=
  (∀ (k : Fin 3) (x : Vec3), G (x + (2 * s) • stdBasis k) = G x) ∧
  (∀ (σ : SignTriple) (x : Vec3), G (reflSignVec σ x) = (signDet σ : ℂ) • reflSignVecC σ (G x))

/-- Every `2s`-periodic axial field automatically has vanishing tangential components on all
six faces `x_k ∈ {0, s}` of the cube `[0, s]³`. -/
theorem periodicAxial_vanish_tan_face {s : ℝ} {G : Vec3 → Vec3C} (hG : IsPeriodicAxial s G)
    {k l : Fin 3} (hkl : k ≠ l) {x : Vec3} (hx : x k = 0 ∨ x k = s) :
    G x l = 0 := by
  let σ : SignTriple := fun i => decide (i ≠ k)
  have hσk : σ k = false := by simp [σ]
  have hσl : σ l = true := by simp [σ, Ne.symm hkl]
  have hdet : signDet σ = -1 := by
    unfold signDet
    fin_cases k <;> simp [σ, signVal]
  have hneg : G (reflSignVec σ x) l = -G x l := by
    have h := congrArg (fun v : Vec3C => v l) (hG.2 σ x)
    simp only [PiLp.smul_apply, smul_eq_mul, reflSignVecC_apply, hdet, hσl, signVal_true,
      Complex.ofReal_neg, Complex.ofReal_one, one_mul] at h
    rw [h]; ring
  have hsame : G (reflSignVec σ x) l = G x l := by
    rcases hx with hx0 | hxs
    · have heq : reflSignVec σ x = x := by
        ext i
        rw [reflSignVec_apply]
        by_cases hik : i = k
        · subst hik; rw [hσk, signVal_false, hx0]; ring
        · have hi : σ i = true := by simp [σ, hik]
          rw [hi, signVal_true, one_mul]
      rw [heq]
    · have heq : reflSignVec σ x + (2 * s) • stdBasis k = x := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, reflSignVec_apply, stdBasis_apply]
        by_cases hik : i = k
        · subst hik; rw [hσk, signVal_false, hxs]; simp; ring
        · have hi : σ i = true := by simp [σ, hik]
          rw [hi, signVal_true, ite_eq_right_iff.mpr (fun h => absurd h hik)]; ring
      have hper := hG.1 k (reflSignVec σ x)
      rw [heq] at hper
      exact congrArg (fun v : Vec3C => v l) hper.symm
  have h2 : (2 : ℂ) * G x l = 0 := by linear_combination hneg - hsame
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- 1D integration by parts on `openOriginCube s` along coordinate `k` when `g` vanishes on
both faces `x k = 0` and `x k = s`. -/
lemma setIntegral_openOriginCube_ibp_vanish {s : ℝ} (hs : 0 < s) (k : Fin 3)
    {f g : Vec3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ x : Vec3, x k = 0 → g x = 0) (hgs : ∀ x : Vec3, x k = s → g x = 0) :
    ∫ x in openOriginCube s,
        (fderiv ℝ f x (stdBasis k) * g x + f x * fderiv ℝ g x (stdBasis k)) = 0 := by
  let H : Vec3 → ℂ := fun x => fderiv ℝ f x (stdBasis k) * g x + f x * fderiv ℝ g x (stdBasis k)
  -- Peel off coordinate `k` via `volume_preserving_piFinSuccAbove`.
  let eL : Vec3 ≃ᵐ (Fin 3 → ℝ) := vecMeasurableEquivPi 3
  let eP : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  let e : Vec3 ≃ᵐ ℝ × (Fin 2 → ℝ) := eL.trans eP
  have hmp_L : MeasurePreserving eL volume volume := measurePreserving_vecMeasurableEquivPi 3
  have hmp_P : MeasurePreserving eP volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  have hmp : MeasurePreserving e volume volume := hmp_P.comp hmp_L
  let S : Set (ℝ × (Fin 2 → ℝ)) := Set.Ioo 0 s ×ˢ Set.univ.pi fun _ : Fin 2 => Set.Ioo 0 s
  have hpre : e ⁻¹' S = openOriginCube s := by
    ext x
    simp only [mem_preimage, S, e, eL, eP, vecMeasurableEquivPi, MeasurableEquiv.trans_apply,
      mem_prod, mem_univ_pi, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq]
    constructor
    · rintro ⟨hk, hrest⟩ i
      by_cases hik : i = k
      · subst hik; exact hk
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        exact hrest j
    · intro hx
      exact ⟨hx k, fun j => hx (k.succAbove j)⟩
  have hpull := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => H (e.symm p)) S
  rw [hpre] at hpull
  have hLHS : ∫ x in openOriginCube s, H x = ∫ p in S, H (e.symm p) := by
    rw [← hpull]
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => by simp
  rw [hLHS]
  -- Apply Fubini on `S = Ioo 0 s ×ˢ (0, s)²`.
  have hH_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => H (e.symm p)) := by
    have hH_c : Continuous H :=
      (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hg.continuous).add
        (hf.continuous.mul ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const))
    have he_c : Continuous e.symm := by
      have h1 : Continuous eP.symm := by
        change Continuous (fun p : ℝ × (Fin 2 → ℝ) => Fin.insertNth (α := fun _ : Fin 3 => ℝ) k p.1 p.2)
        refine continuous_pi fun i => ?_
        by_cases hik : i = k
        · subst hik; simpa using continuous_fst
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp_rw [Fin.insertNth_apply_succAbove]
          exact (continuous_apply j).comp continuous_snd
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1
    exact hH_c.comp he_c
  have hS_cl : IsCompact (closure S) := by
    have hsub : S ⊆ Set.Icc 0 s ×ˢ Set.univ.pi fun _ : Fin 2 => Set.Icc 0 s :=
      Set.prod_mono Set.Ioo_subset_Icc_self (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
    have hcomp : IsCompact (Set.Icc 0 s ×ˢ Set.univ.pi fun _ : Fin 2 => Set.Icc 0 s) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    exact hcomp.of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_Icc.prod (isClosed_set_pi fun _ _ => isClosed_Icc)))
  have hH_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) => H (e.symm p))
      ((volume.restrict (Set.Ioo 0 s)).prod (volume.restrict (Set.univ.pi fun _ : Fin 2 => Set.Ioo 0 s))) := by
    rw [Measure.prod_restrict]
    exact (hH_cont.continuousOn.integrableOn_compact hS_cl).mono_set subset_closure
  have hprod_meas : (volume : Measure (ℝ × (Fin 2 → ℝ))).restrict S =
      (volume.restrict (Set.Ioo 0 s)).prod (volume.restrict (Set.univ.pi fun _ : Fin 2 => Set.Ioo 0 s)) := by
    rw [Measure.prod_restrict]; rfl
  rw [hprod_meas, integral_prod_symm _ hH_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  -- For fixed `y : Fin 2 → ℝ`, evaluate the 1D integral over `t ∈ (0, s)` by FTC!
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  let γ : ℝ → Vec3 := fun t => e.symm (t, y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (stdBasis k) t := fun t => by
    have hγ_eq : γ = fun r : ℝ => e.symm (0, y) + r • stdBasis k := by
      ext r i
      change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k r y i =
        Fin.insertNth (α := fun _ : Fin 3 => ℝ) k (0 : ℝ) y i + r * stdBasis k i
      by_cases hik : i = k
      · subst hik; simp [stdBasis_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp [Fin.insertNth_apply_succAbove, stdBasis_apply]
    rw [hγ_eq]
    have h1 := ((hasDerivAt_id t).smul_const (stdBasis k)).const_add (e.symm (0, y))
    simpa only [one_smul, id_eq] using h1
  have hfg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun r => f (γ r) * g (γ r)) (H (γ t)) t := fun t _ => by
    have hdf : HasDerivAt (fun r => f (γ r)) (fderiv ℝ f (γ t) (stdBasis k)) t :=
      (hf.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hdg : HasDerivAt (fun r => g (γ r)) (fderiv ℝ g (γ t) (stdBasis k)) t :=
      (hg.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact hdf.mul hdg
  have hH_cont1 : Continuous (fun t : ℝ => H (γ t)) :=
    hH_cont.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfg_deriv (hH_cont1.intervalIntegrable 0 s)]
  have hγ0 : γ 0 k = 0 := by change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k (0 : ℝ) y k = 0; simp
  have hγs : γ s k = s := by change Fin.insertNth (α := fun _ : Fin 3 => ℝ) k s y k = s; simp
  rw [hg0 (γ 0) hγ0, hgs (γ s) hγs, mul_zero, mul_zero, sub_self]

/-- **Smooth `H(curl)` Green's Formula on `Q_s = (0, s)³` for `2s`-Periodic Axial `G`**:
`∫_{Q_s} (curl W) · G = ∫_{Q_s} W · (curl G)` for all `W ∈ C¹(ℝ³; ℂ³)` and `2s`-periodic axial
`G ∈ C¹(ℝ³; ℂ³)`. -/
theorem green_curl_cube_of_contDiff_periodicAxial {s : ℝ} (hs : 0 < s)
    {W G : Vec3 → Vec3C} (hW : ContDiff ℝ 1 W) (hG : ContDiff ℝ 1 G) (hGax : IsPeriodicAxial s G) :
    ∫ x in openOriginCube s, dotVec3C (curlSmooth W x) (G x) =
      ∫ x in openOriginCube s, dotVec3C (W x) (curlSmooth G x) := by
  have hWc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => W x i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hW
  have hGc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => G x i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hG
  have hcl : IsCompact (closure (openOriginCube s)) := by
    have hsub : openOriginCube s ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  have hint_pair : ∀ (k j l : Fin 3),
      IntegrableOn (fun x => fderiv ℝ (fun y => W y j) x (stdBasis k) * G x l +
          W x j * fderiv ℝ (fun y => G y l) x (stdBasis k)) (openOriginCube s) volume := fun k j l => by
    have hc : Continuous (fun x => fderiv ℝ (fun y => W y j) x (stdBasis k) * G x l +
        W x j * fderiv ℝ (fun y => G y l) x (stdBasis k)) :=
      ((((hWc j).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (hGc l).continuous).add
        ((hWc j).continuous.mul (((hGc l).continuous_fderiv (by norm_num)).clm_apply continuous_const))
    exact (hc.continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hibp : ∀ {k l : Fin 3}, k ≠ l → ∀ j : Fin 3,
      ∫ x in openOriginCube s,
        (fderiv ℝ (fun y => W y j) x (stdBasis k) * G x l +
          W x j * fderiv ℝ (fun y => G y l) x (stdBasis k)) = 0 := fun {k l} hkl j =>
    setIntegral_openOriginCube_ibp_vanish hs k (hWc j) (hGc l)
      (fun x hx0 => periodicAxial_vanish_tan_face hGax hkl (Or.inl hx0))
      (fun x hxs => periodicAxial_vanish_tan_face hGax hkl (Or.inr hxs))
  have hdiff_eq : (fun x => dotVec3C (curlSmooth W x) (G x) - dotVec3C (W x) (curlSmooth G x)) =
      fun x =>
        ((fderiv ℝ (fun y => W y 2) x (stdBasis 1) * G x 0 + W x 2 * fderiv ℝ (fun y => G y 0) x (stdBasis 1)) -
         (fderiv ℝ (fun y => W y 1) x (stdBasis 2) * G x 0 + W x 1 * fderiv ℝ (fun y => G y 0) x (stdBasis 2))) +
        ((fderiv ℝ (fun y => W y 0) x (stdBasis 2) * G x 1 + W x 0 * fderiv ℝ (fun y => G y 1) x (stdBasis 2)) -
         (fderiv ℝ (fun y => W y 2) x (stdBasis 0) * G x 1 + W x 2 * fderiv ℝ (fun y => G y 1) x (stdBasis 0))) +
        ((fderiv ℝ (fun y => W y 1) x (stdBasis 0) * G x 2 + W x 1 * fderiv ℝ (fun y => G y 2) x (stdBasis 0)) -
         (fderiv ℝ (fun y => W y 0) x (stdBasis 1) * G x 2 + W x 0 * fderiv ℝ (fun y => G y 2) x (stdBasis 1))) := by
    ext x
    simp only [dotVec3C, curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
    ring
  have hint_L : IntegrableOn (fun x => dotVec3C (curlSmooth W x) (G x)) (openOriginCube s) volume := by
    have hc : Continuous (fun x => dotVec3C (curlSmooth W x) (G x)) := by
      have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => W y i) x (stdBasis k)) := fun i k =>
        ((hWc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      unfold dotVec3C curlSmooth
      simp only [curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
      exact ((((hfd 2 1).sub (hfd 1 2)).mul (hGc 0).continuous).add
        (((hfd 0 2).sub (hfd 2 0)).mul (hGc 1).continuous)).add
        (((hfd 1 0).sub (hfd 0 1)).mul (hGc 2).continuous)
    exact (hc.continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hint_R : IntegrableOn (fun x => dotVec3C (W x) (curlSmooth G x)) (openOriginCube s) volume := by
    have hc : Continuous (fun x => dotVec3C (W x) (curlSmooth G x)) := by
      have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => G y i) x (stdBasis k)) := fun i k =>
        ((hGc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      unfold dotVec3C curlSmooth
      simp only [curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
      exact (((hWc 0).continuous.mul ((hfd 2 1).sub (hfd 1 2))).add
        ((hWc 1).continuous.mul ((hfd 0 2).sub (hfd 2 0)))).add
        ((hWc 2).continuous.mul ((hfd 1 0).sub (hfd 0 1)))
    exact (hc.continuousOn.integrableOn_compact hcl).mono_set subset_closure
  apply sub_eq_zero.mp
  rw [← integral_sub hint_L hint_R, hdiff_eq]
  rw [integral_add (((hint_pair 1 2 0).fun_sub (hint_pair 2 1 0)).fun_add
        ((hint_pair 2 0 1).fun_sub (hint_pair 0 2 1)))
        ((hint_pair 0 1 2).fun_sub (hint_pair 1 0 2)),
    integral_add ((hint_pair 1 2 0).fun_sub (hint_pair 2 1 0))
      ((hint_pair 2 0 1).fun_sub (hint_pair 0 2 1)),
    integral_sub (hint_pair 1 2 0) (hint_pair 2 1 0),
    integral_sub (hint_pair 2 0 1) (hint_pair 0 2 1),
    integral_sub (hint_pair 0 1 2) (hint_pair 1 0 2)]
  rw [hibp (by decide : (1 : Fin 3) ≠ 0) 2, hibp (by decide : (2 : Fin 3) ≠ 0) 1,
    hibp (by decide : (2 : Fin 3) ≠ 1) 0, hibp (by decide : (0 : Fin 3) ≠ 1) 2,
    hibp (by decide : (0 : Fin 3) ≠ 2) 1, hibp (by decide : (1 : Fin 3) ≠ 2) 0]
  ring

/-- **Weak `H(curl)` Green's Formula on `Q_s = (0, s)³` for `W ∈ H¹(Q_s; ℂ³)` and `C¹` `2s`-Periodic Axial `G`**
(`lem:current` for smooth/regularized dual test fields):
by smooth density `exists_contDiff_approx_H1_openCubeD`,
`∫_{Q_s} (curl W) · G = ∫_{Q_s} W · (curl G)` for EVERY componentwise `H¹(Q_s)` field `W`. -/
theorem green_curl_cube_of_H1_and_contDiff_periodicAxial {s : ℝ} (hs : 0 < s)
    {W : Vec3 → Vec3C} {gW : Fin 3 → Vec3 → Vec3C}
    (hW : ∀ i : Fin 3, HasWeakGradOn (openOriginCube s) (fun x => W x i) (gW i))
    {G : Vec3 → Vec3C} (hG : ContDiff ℝ 1 G) (hGax : IsPeriodicAxial s G) :
    ∫ x in openOriginCube s, dotVec3C (curlC gW x) (G x) =
      ∫ x in openOriginCube s, dotVec3C (W x) (curlSmooth G x) := by
  let Q := openOriginCube s
  let cQ : Vec3 := WithLp.toLp 2 fun _ => s / 2
  have hQ_eq : openCubeD cQ s = Q := by
    ext x
    simp only [Q, openCubeD, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq, mem_Ioo, cQ]
    refine forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  have hcl : IsCompact (closure Q) := by
    have hsub : Q ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  -- Bounds on `G` and `curlSmooth G` on `closure Q`
  have hG_c : Continuous G := hG.continuous
  have hcurlG_c : Continuous (curlSmooth G) := by
    have hGc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => G x i) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hG
    have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => G y i) x (stdBasis k)) := fun i k =>
      ((hGc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp ?_
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact (hfd 2 1).sub (hfd 1 2)
    · exact (hfd 0 2).sub (hfd 2 0)
    · exact (hfd 1 0).sub (hfd 0 1)
  have hG_mem : MemLp G 2 (volume.restrict Q) := continuous_memLp_openOriginCube s hG_c
  have hcurlG_mem : MemLp (curlSmooth G) 2 (volume.restrict Q) := continuous_memLp_openOriginCube s hcurlG_c
  obtain ⟨MG, hMG⟩ := hcl.exists_bound_of_continuousOn hG_c.continuousOn
  obtain ⟨MC, hMC⟩ := hcl.exists_bound_of_continuousOn hcurlG_c.continuousOn
  let M : ℝ := max (max MG MC) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_le : ∀ x ∈ Q, ‖G x‖ ≤ M := fun x hx =>
    (hMG x (subset_closure hx)).trans ((le_max_left MG MC).trans (le_max_left _ 1))
  have hcurlG_le : ∀ x ∈ Q, ‖curlSmooth G x‖ ≤ M := fun x hx =>
    (hMC x (subset_closure hx)).trans ((le_max_right MG MC).trans (le_max_left _ 1))
  have hW_mem : MemLp W 2 (volume.restrict Q) := by
    have hsum : W = fun x => ∑ i : Fin 3, W x i • stdBasisC i := by
      ext x j; simp [Finset.sum_apply, stdBasisC_apply]
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun i _ => memLp_smul_const (hW i).1 (stdBasisC i)
  have hcurlW_mem : MemLp (curlC gW) 2 (volume.restrict Q) := (HasWeakCurlOn.of_componentH1 hW).2.1
  have hL_int : IntegrableOn (fun x => dotVec3C (curlC gW x) (G x)) Q volume := by
    refine (hcurlW_mem.norm.integrable_mul hG_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
    have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => curlC gW x i * G x i) (volume.restrict Q) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcurlW_mem.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hG_mem.aestronglyMeasurable)
    exact ((hm 0).add (hm 1)).add (hm 2)
  have hR_int : IntegrableOn (fun x => dotVec3C (W x) (curlSmooth G x)) Q volume := by
    refine (hW_mem.norm.integrable_mul hcurlG_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
    have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => W x i * curlSmooth G x i) (volume.restrict Q) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hW_mem.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcurlG_mem.aestronglyMeasurable)
    exact ((hm 0).add (hm 1)).add (hm 2)
  -- Show `‖LHS - RHS‖ ≤ ε` for every `ε > 0` by approximating each component of `W` in `H¹(Q)`.
  suffices hzero : ∀ ε : ℝ, 0 < ε →
      ‖(∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x)‖ < ε by
    apply sub_eq_zero.mp
    by_contra hne
    have hpos : 0 < ‖(∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x)‖ :=
      norm_pos_iff.mpr hne
    linarith [hzero _ hpos]
  intro ε hε
  let V : ℝ := s ^ 3
  have hV_pos : 0 < V := pow_pos hs 3
  have hvolQ : volume.real Q = V := by
    have h2 : volume Q = ENNReal.ofReal V := volume_openOriginCube hs.le
    rw [Measure.real, h2, ENNReal.toReal_ofReal hV_pos.le]
  let δ : ℝ := (ε / (12 * M * Real.sqrt V)) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
  have happrox : ∀ i : Fin 3, ∃ φ : Vec3 → ℂ, ContDiff ℝ ∞ φ ∧
      ∫ x in Q, ‖φ x - W x i‖ ^ 2 < δ ∧
      ∫ x in Q, ‖gradCComplex φ x - gW i x‖ ^ 2 < δ := fun i => by
    have hWi : HasWeakGradOn (openCubeD cQ s) (fun x => W x i) (gW i) := by rw [hQ_eq]; exact hW i
    obtain ⟨φ, hφ_cd, _, h1, h2⟩ := exists_contDiff_approx_H1_openCubeD hs hWi hδ
    rw [hQ_eq] at h1 h2
    exact ⟨φ, hφ_cd, h1, h2⟩
  choose φ hφ_cd hφ_L2 hφ_G2 using happrox
  let Wn : Vec3 → Vec3C := fun x => WithLp.toLp 2 fun i => φ i x
  have hWn_cd : ContDiff ℝ 1 Wn := by
    have hsum : Wn = fun x => ∑ i : Fin 3, φ i x • stdBasisC i := by
      ext x j; simp [Wn, Finset.sum_apply, stdBasisC_apply]
    rw [hsum]
    exact ContDiff.sum fun i _ => ((hφ_cd i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).smul contDiff_const
  have hgreen_n := green_curl_cube_of_contDiff_periodicAxial hs hWn_cd hG hGax
  -- Estimate `‖∫_Q (curl gW - curl Wn) · G‖` and `‖∫_Q (W - Wn) · curl G‖` by Cauchy–Schwarz.
  have hCS_Q : ∀ {u : Vec3 → ℝ}, IntegrableOn u Q volume → IntegrableOn (fun x => u x ^ 2) Q volume →
      (∀ x ∈ Q, 0 ≤ u x) →
      ∫ x in Q, u x ≤ Real.sqrt V * Real.sqrt (∫ x in Q, u x ^ 2) := by
    intro u hu1 hu2 hu_nn
    have hq : 0 ≤ ∫ x in Q, (V * u x - ∫ y in Q, u y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    let I1 := ∫ x in Q, u x
    let I2 := ∫ x in Q, u x ^ 2
    have hfin : volume Q < ⊤ := volume_openOriginCube_lt_top s
    have hexp : ∫ x in Q, (V * u x - I1) ^ 2 = V ^ 2 * I2 - V * I1 ^ 2 := by
      have heq : (fun x => (V * u x - I1) ^ 2) = fun x => (V ^ 2 * u x ^ 2 - 2 * V * I1 * u x) + I1 ^ 2 := by
        ext x; ring
      have hsub_int : Integrable (fun x => V ^ 2 * u x ^ 2 - 2 * V * I1 * u x) (volume.restrict Q) :=
        (hu2.const_mul (V ^ 2)).sub (hu1.const_mul (2 * V * I1))
      have hconst_int : Integrable (fun _ : Vec3 => I1 ^ 2) (volume.restrict Q) :=
        integrableOn_const (C := I1 ^ 2) (hs := hfin.ne)
      rw [heq, integral_add hsub_int hconst_int,
        integral_sub (hu2.const_mul (V ^ 2)) (hu1.const_mul (2 * V * I1)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, hvolQ]
      dsimp only [I1, I2]; ring
    rw [hexp] at hq
    have hsq : I1 ^ 2 ≤ V * I2 := by nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    have hI1_nn : 0 ≤ I1 := setIntegral_nonneg (measurableSet_openBox _ _) hu_nn
    rw [Real.sqrt_sq hI1_nn, Real.sqrt_mul hV_pos.le] at hrt
    exact hrt
  have hWn_mem : MemLp Wn 2 (volume.restrict Q) := continuous_memLp_openOriginCube s hWn_cd.continuous
  have hcurlWn_c : Continuous (curlSmooth Wn) := by
    have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => Wn y i) x (stdBasis k)) := fun i k =>
      ((hφ_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp ?_
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact (hfd 2 1).sub (hfd 1 2)
    · exact (hfd 0 2).sub (hfd 2 0)
    · exact (hfd 1 0).sub (hfd 0 1)
  have hcurlWn_mem : MemLp (curlSmooth Wn) 2 (volume.restrict Q) := continuous_memLp_openOriginCube s hcurlWn_c
  have hLn_int : IntegrableOn (fun x => dotVec3C (curlSmooth Wn x) (G x)) Q volume := by
    refine (hcurlWn_mem.norm.integrable_mul hG_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
    have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => curlSmooth Wn x i * G x i) (volume.restrict Q) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcurlWn_mem.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hG_mem.aestronglyMeasurable)
    exact ((hm 0).add (hm 1)).add (hm 2)
  have hRn_int : IntegrableOn (fun x => dotVec3C (Wn x) (curlSmooth G x)) Q volume := by
    refine (hWn_mem.norm.integrable_mul hcurlG_mem.norm).mono' ?_ (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
    have hm : ∀ i : Fin 3, AEStronglyMeasurable (fun x => Wn x i * curlSmooth G x i) (volume.restrict Q) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hWn_mem.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcurlG_mem.aestronglyMeasurable)
    exact ((hm 0).add (hm 1)).add (hm 2)
  have hfinQ : volume Q < ⊤ := volume_openOriginCube_lt_top s
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfinQ⟩
  -- Bound `∫_Q ‖Wn - W‖² < 3 δ` and `∫_Q ‖curl Wn - curl gW‖² < 6 δ`
  have hdiffW_sq : ∫ x in Q, ‖Wn x - W x‖ ^ 2 < 3 * δ := by
    have hsum_eq : (fun x => ‖Wn x - W x‖ ^ 2) = fun x => ∑ i : Fin 3, ‖φ i x - W x i‖ ^ 2 := by
      ext x; rw [norm_sq_vecC]; refine Finset.sum_congr rfl fun i _ => rfl
    have hint_i : ∀ i : Fin 3, IntegrableOn (fun x => ‖φ i x - W x i‖ ^ 2) Q volume := fun i =>
      ((continuous_memLp_openOriginCube s (hφ_cd i).continuous).sub (hW i).1).norm.integrable_sq
    rw [hsum_eq, integral_finsetSum Finset.univ fun i _ => hint_i i, Fin.sum_univ_three]
    linarith [hφ_L2 0, hφ_L2 1, hφ_L2 2]
  have hdiffC_sq : ∫ x in Q, ‖curlSmooth Wn x - curlC gW x‖ ^ 2 < 6 * δ := by
    have hpt : ∀ x : Vec3, ‖curlSmooth Wn x - curlC gW x‖ ^ 2 ≤
        2 * ∑ i : Fin 3, ‖gradCComplex (φ i) x - gW i x‖ ^ 2 := fun x => by
      have h2sq : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
        have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]
      rw [norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 : ‖(curlSmooth Wn x - curlC gW x) 0‖ ^ 2 ≤
          2 * (‖gradCComplex (φ 2) x 1 - gW 2 x 1‖ ^ 2 + ‖gradCComplex (φ 1) x 2 - gW 1 x 2‖ ^ 2) := by
        have heq : (curlSmooth Wn x - curlC gW x) 0 =
            (gradCComplex (φ 2) x 1 - gW 2 x 1) - (gradCComplex (φ 1) x 2 - gW 1 x 2) := by
          simp only [PiLp.sub_apply, curlSmooth, curlC_apply_0, gradCComplex_apply, Wn]; ring
        rw [heq]; exact h2sq _ _
      have h1 : ‖(curlSmooth Wn x - curlC gW x) 1‖ ^ 2 ≤
          2 * (‖gradCComplex (φ 0) x 2 - gW 0 x 2‖ ^ 2 + ‖gradCComplex (φ 2) x 0 - gW 2 x 0‖ ^ 2) := by
        have heq : (curlSmooth Wn x - curlC gW x) 1 =
            (gradCComplex (φ 0) x 2 - gW 0 x 2) - (gradCComplex (φ 2) x 0 - gW 2 x 0) := by
          simp only [PiLp.sub_apply, curlSmooth, curlC_apply_1, gradCComplex_apply, Wn]; ring
        rw [heq]; exact h2sq _ _
      have h2 : ‖(curlSmooth Wn x - curlC gW x) 2‖ ^ 2 ≤
          2 * (‖gradCComplex (φ 1) x 0 - gW 1 x 0‖ ^ 2 + ‖gradCComplex (φ 0) x 1 - gW 0 x 1‖ ^ 2) := by
        have heq : (curlSmooth Wn x - curlC gW x) 2 =
            (gradCComplex (φ 1) x 0 - gW 1 x 0) - (gradCComplex (φ 0) x 1 - gW 0 x 1) := by
          simp only [PiLp.sub_apply, curlSmooth, curlC_apply_2, gradCComplex_apply, Wn]; ring
        rw [heq]; exact h2sq _ _
      have hsum0 : ‖gradCComplex (φ 0) x 1 - gW 0 x 1‖ ^ 2 + ‖gradCComplex (φ 0) x 2 - gW 0 x 2‖ ^ 2 ≤
          ‖gradCComplex (φ 0) x - gW 0 x‖ ^ 2 := by
        rw [norm_sq_vecC, Fin.sum_univ_three]
        simp only [PiLp.sub_apply]
        linarith [sq_nonneg ‖gradCComplex (φ 0) x 0 - gW 0 x 0‖]
      have hsum1 : ‖gradCComplex (φ 1) x 0 - gW 1 x 0‖ ^ 2 + ‖gradCComplex (φ 1) x 2 - gW 1 x 2‖ ^ 2 ≤
          ‖gradCComplex (φ 1) x - gW 1 x‖ ^ 2 := by
        rw [norm_sq_vecC, Fin.sum_univ_three]
        simp only [PiLp.sub_apply]
        linarith [sq_nonneg ‖gradCComplex (φ 1) x 1 - gW 1 x 1‖]
      have hsum2 : ‖gradCComplex (φ 2) x 0 - gW 2 x 0‖ ^ 2 + ‖gradCComplex (φ 2) x 1 - gW 2 x 1‖ ^ 2 ≤
          ‖gradCComplex (φ 2) x - gW 2 x‖ ^ 2 := by
        rw [norm_sq_vecC, Fin.sum_univ_three]
        simp only [PiLp.sub_apply]
        linarith [sq_nonneg ‖gradCComplex (φ 2) x 2 - gW 2 x 2‖]
      linarith
    have hint_gi : ∀ i : Fin 3, IntegrableOn (fun x => ‖gradCComplex (φ i) x - gW i x‖ ^ 2) Q volume := fun i => by
      have hgc : Continuous (gradCComplex (φ i)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp ?_
        refine continuous_pi fun k => ((hφ_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((continuous_memLp_openOriginCube s hgc).sub (hW i).2.1).norm.integrable_sq
    have hle := setIntegral_mono_on (hcurlWn_mem.sub hcurlW_mem).norm.integrable_sq
      ((integrable_finsetSum Finset.univ fun i _ => hint_gi i).const_mul 2)
      (measurableSet_openBox _ _) fun x _ => hpt x
    simp only [Pi.sub_apply] at hle
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint_gi i, Fin.sum_univ_three] at hle
    linarith [hφ_G2 0, hφ_G2 1, hφ_G2 2]
  have h1_err : ‖(∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (curlSmooth Wn x) (G x)‖ ≤
      M * Real.sqrt V * Real.sqrt (6 * δ) := by
    rw [← integral_sub hL_int hLn_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x in Q, ‖dotVec3C (curlC gW x) (G x) - dotVec3C (curlSmooth Wn x) (G x)‖ ≤
        M * ∫ x in Q, ‖curlSmooth Wn x - curlC gW x‖ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hL_int.sub hLn_int).norm
        ((memLp_one_iff_integrable.mp ((hcurlWn_mem.sub hcurlW_mem).mono_exponent one_le_two)).norm.const_mul M)
        (measurableSet_openBox _ _) fun x hx => ?_
      have hsub : dotVec3C (curlC gW x) (G x) - dotVec3C (curlSmooth Wn x) (G x) =
          -dotVec3C (curlSmooth Wn x - curlC gW x) (G x) := by
        unfold dotVec3C; simp only [PiLp.sub_apply]; ring
      rw [hsub, norm_neg]
      calc ‖dotVec3C (curlSmooth Wn x - curlC gW x) (G x)‖
          ≤ ‖curlSmooth Wn x - curlC gW x‖ * ‖G x‖ := norm_dotVec3C_le _ _
        _ ≤ ‖curlSmooth Wn x - curlC gW x‖ * M := mul_le_mul_of_nonneg_left (hG_le x hx) (norm_nonneg _)
        _ = M * ‖curlSmooth Wn x - curlC gW x‖ := mul_comm _ _
    have hcs := hCS_Q
      (memLp_one_iff_integrable.mp ((hcurlWn_mem.sub hcurlW_mem).mono_exponent one_le_two)).norm
      (hcurlWn_mem.sub hcurlW_mem).norm.integrable_sq (fun _ _ => norm_nonneg _)
    calc ∫ x in Q, ‖dotVec3C (curlC gW x) (G x) - dotVec3C (curlSmooth Wn x) (G x)‖
        ≤ M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖curlSmooth Wn x - curlC gW x‖ ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hcs hM_pos.le)
      _ ≤ M * (Real.sqrt V * Real.sqrt (6 * δ)) := by
          gcongr
      _ = M * Real.sqrt V * Real.sqrt (6 * δ) := by ring
  have h2_err : ‖(∫ x in Q, dotVec3C (Wn x) (curlSmooth G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x)‖ ≤
      M * Real.sqrt V * Real.sqrt (3 * δ) := by
    rw [← integral_sub hRn_int hR_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x in Q, ‖dotVec3C (Wn x) (curlSmooth G x) - dotVec3C (W x) (curlSmooth G x)‖ ≤
        M * ∫ x in Q, ‖Wn x - W x‖ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hRn_int.sub hR_int).norm
        ((memLp_one_iff_integrable.mp ((hWn_mem.sub hW_mem).mono_exponent one_le_two)).norm.const_mul M)
        (measurableSet_openBox _ _) fun x hx => ?_
      have hsub : dotVec3C (Wn x) (curlSmooth G x) - dotVec3C (W x) (curlSmooth G x) =
          dotVec3C (Wn x - W x) (curlSmooth G x) := by
        unfold dotVec3C; simp only [PiLp.sub_apply]; ring
      rw [hsub]
      calc ‖dotVec3C (Wn x - W x) (curlSmooth G x)‖
          ≤ ‖Wn x - W x‖ * ‖curlSmooth G x‖ := norm_dotVec3C_le _ _
        _ ≤ ‖Wn x - W x‖ * M := mul_le_mul_of_nonneg_left (hcurlG_le x hx) (norm_nonneg _)
        _ = M * ‖Wn x - W x‖ := mul_comm _ _
    have hcs := hCS_Q
      (memLp_one_iff_integrable.mp ((hWn_mem.sub hW_mem).mono_exponent one_le_two)).norm
      (hWn_mem.sub hW_mem).norm.integrable_sq (fun _ _ => norm_nonneg _)
    calc ∫ x in Q, ‖dotVec3C (Wn x) (curlSmooth G x) - dotVec3C (W x) (curlSmooth G x)‖
        ≤ M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖Wn x - W x‖ ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hcs hM_pos.le)
      _ ≤ M * (Real.sqrt V * Real.sqrt (3 * δ)) := by
          gcongr
      _ = M * Real.sqrt V * Real.sqrt (3 * δ) := by ring
  have hsplit : (∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x) =
      ((∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (curlSmooth Wn x) (G x)) +
      ((∫ x in Q, dotVec3C (Wn x) (curlSmooth G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x)) := by
    rw [hgreen_n]; ring
  have hrt_δ : Real.sqrt δ = ε / (12 * M * Real.sqrt V) :=
    Real.sqrt_sq (div_nonneg hε.le (by positivity))
  have hrt6 : Real.sqrt (6 * δ) ≤ 3 * Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num)]
    have hle : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg δ]
  have hrt3 : Real.sqrt (3 * δ) ≤ 3 * Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num)]
    have hle : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg δ]
  rw [hsplit]
  calc ‖((∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (curlSmooth Wn x) (G x)) +
          ((∫ x in Q, dotVec3C (Wn x) (curlSmooth G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x))‖
      ≤ ‖(∫ x in Q, dotVec3C (curlC gW x) (G x)) - ∫ x in Q, dotVec3C (curlSmooth Wn x) (G x)‖ +
          ‖(∫ x in Q, dotVec3C (Wn x) (curlSmooth G x)) - ∫ x in Q, dotVec3C (W x) (curlSmooth G x)‖ :=
        norm_add_le _ _
    _ ≤ M * Real.sqrt V * Real.sqrt (6 * δ) + M * Real.sqrt V * Real.sqrt (3 * δ) :=
        add_le_add h1_err h2_err
    _ ≤ M * Real.sqrt V * (3 * Real.sqrt δ) + M * Real.sqrt V * (3 * Real.sqrt δ) := by
        gcongr
    _ = ε / 2 := by
        rw [hrt_δ]
        have hrtV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
        field_simp [hM_pos.ne', hrtV]; ring
    _ < ε := by linarith

/-! ### Section 5: Vector-Valued `L⁶` Sobolev Bound on Open Cubes -/

/-- **Vector-Valued `L⁶` Sobolev Bound on an Open Cube `openCube c s`** (`lem:L6` foundation):
if each component `a_i` lies in `H¹(openCube c s)` with weak gradient `g i`, then `a ∈ L⁶(Q; ℂ³)`
and `(∫_Q ‖a‖⁶)^{1/6} ≤ 3^{1/2} * (cubeSobolevPoincareConst * (∑_i ∫_Q ‖g i‖²)^{1/2} + s⁻¹ * (∫_Q ‖a‖²)^{1/2})`. -/
theorem L6_vec_openCube {c : Vec3} {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3C} {g : Fin 3 → Vec3 → Vec3C}
    (ha : ∀ i : Fin 3, HasWeakGradOn (openCube c s) (fun x => a x i) (g i)) :
    MemLp a 6 (volume.restrict (openCube c s)) ∧
    (∫ x in openCube c s, ‖a x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
      Real.sqrt 3 * (cubeSobolevPoincareConst * Real.sqrt (∑ i : Fin 3, ∫ x in openCube c s, ‖g i x‖ ^ 2) +
        s⁻¹ * Real.sqrt (∫ x in openCube c s, ‖a x‖ ^ 2)) := by
  let Q := openCube c s
  have hcomp : ∀ i : Fin 3,
      MemLp (fun x => a x i) 6 (volume.restrict Q) ∧
      (∫ x in Q, ‖a x i‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
        cubeSobolevPoincareConst * Real.sqrt (∫ x in Q, ‖g i x‖ ^ 2) +
          s⁻¹ * Real.sqrt (∫ x in Q, ‖a x i‖ ^ 2) := fun i =>
    ⟨(sobolev_poincare_openCube hs (ha i)).1, L6_le_openCube hs (ha i)⟩
  have hmemA : MemLp a 6 (volume.restrict Q) := by
    have hsum : a = fun x => ∑ i : Fin 3, a x i • stdBasisC i := by
      ext x j; simp [Finset.sum_apply, stdBasisC_apply]
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun i _ => memLp_smul_const (hcomp i).1 (stdBasisC i)
  refine ⟨hmemA, ?_⟩
  -- Pointwise `(a₀² + a₁² + a₂²)³ ≤ 9 (a₀⁶ + a₁⁶ + a₂⁶)` (by Cauchy–Schwarz / Jensen on 3 terms).
  have hpt : ∀ x : Vec3, ‖a x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, ‖a x i‖ ^ 6 := fun x => by
    have hsq : ‖a x‖ ^ 6 = (∑ i : Fin 3, ‖a x i‖ ^ 2) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, norm_sq_vecC]
    rw [hsq, Fin.sum_univ_three, Fin.sum_univ_three]
    set u0 := ‖a x 0‖ ^ 2
    set u1 := ‖a x 1‖ ^ 2
    set u2 := ‖a x 2‖ ^ 2
    have hu0 : 0 ≤ u0 := sq_nonneg _
    have hu1 : 0 ≤ u1 := sq_nonneg _
    have hu2 : 0 ≤ u2 := sq_nonneg _
    have hid : 9 * (u0 ^ 3 + u1 ^ 3 + u2 ^ 3) - (u0 + u1 + u2) ^ 3 =
        (u0 - u1) ^ 2 * (4 * (u0 + u1) + u2) +
        (u1 - u2) ^ 2 * (4 * (u1 + u2) + u0) +
        (u2 - u0) ^ 2 * (4 * (u2 + u0) + u1) := by ring
    have hnn : 0 ≤ 9 * (u0 ^ 3 + u1 ^ 3 + u2 ^ 3) - (u0 + u1 + u2) ^ 3 := by
      rw [hid]
      have t1 : 0 ≤ (u0 - u1) ^ 2 * (4 * (u0 + u1) + u2) := by positivity
      have t2 : 0 ≤ (u1 - u2) ^ 2 * (4 * (u1 + u2) + u0) := by positivity
      have t3 : 0 ≤ (u2 - u0) ^ 2 * (4 * (u2 + u0) + u1) := by positivity
      linarith
    have hpow : ∀ i : Fin 3, (‖a x i‖ ^ 2) ^ 3 = ‖a x i‖ ^ 6 := fun _ => by ring
    linarith [hpow 0, hpow 1, hpow 2]
  have hint6 : ∀ i : Fin 3, IntegrableOn (fun x => ‖a x i‖ ^ 6) Q volume := fun i => by
    have h := (hcomp i).1.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hintA6 : IntegrableOn (fun x => ‖a x‖ ^ 6) Q volume := by
    have h := hmemA.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hle_int : ∫ x in Q, ‖a x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, ∫ x in Q, ‖a x i‖ ^ 6 := by
    have h1 := setIntegral_mono_on hintA6
      ((integrable_finsetSum Finset.univ fun i _ => hint6 i).const_mul 9)
      (measurableSet_openBox _ _) fun x _ => hpt x
    rwa [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint6 i] at h1
  let B : ℝ := cubeSobolevPoincareConst * Real.sqrt (∑ i : Fin 3, ∫ x in Q, ‖g i x‖ ^ 2) +
    s⁻¹ * Real.sqrt (∫ x in Q, ‖a x‖ ^ 2)
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg cubeSobolevPoincareConst_pos.le (Real.sqrt_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hs.le) (Real.sqrt_nonneg _))
  have hXi_le : ∀ i : Fin 3, ∫ x in Q, ‖a x i‖ ^ 6 ≤ B ^ 6 := fun i => by
    have hi_le : (∫ x in Q, ‖a x i‖ ^ 6) ^ ((1 : ℝ) / 6) ≤ B := by
      refine (hcomp i).2.trans ?_
      dsimp only [B]
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) cubeSobolevPoincareConst_pos.le
        exact Finset.single_le_sum (f := fun j => ∫ x in Q, ‖g j x‖ ^ 2)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (inv_nonneg.mpr hs.le)
        refine setIntegral_mono_on (ha i).1.norm.integrable_sq
          (by
            have hsum : a = fun x => ∑ j : Fin 3, a x j • stdBasisC j := by
              ext x l; simp [Finset.sum_apply, stdBasisC_apply]
            have ha2 : MemLp a 2 (volume.restrict Q) := by
              rw [hsum]; exact memLp_finsetSum Finset.univ fun j _ => memLp_smul_const (ha j).1 (stdBasisC j)
            exact ha2.norm.integrable_sq)
          (measurableSet_openBox _ _) fun x _ => ?_
        rw [norm_sq_vecC]
        exact Finset.single_le_sum (f := fun j => ‖a x j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hnn : 0 ≤ ∫ x in Q, ‖a x i‖ ^ 6 := integral_nonneg fun _ => by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hi_le (by norm_num : (0 : ℝ) ≤ 6)
    rw [← Real.rpow_mul hnn, one_div_mul_cancel (by norm_num), Real.rpow_one,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact hpow
  have htot : ∫ x in Q, ‖a x‖ ^ 6 ≤ 27 * B ^ 6 := by
    calc ∫ x in Q, ‖a x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, ∫ x in Q, ‖a x i‖ ^ 6 := hle_int
      _ ≤ 9 * ∑ _i : Fin 3, B ^ 6 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hXi_le i) (by norm_num)
      _ = 27 * B ^ 6 := by simp; ring
  have hrt := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) htot (by norm_num : (0 : ℝ) ≤ 1 / 6)
  refine hrt.trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 6,
    ← Real.rpow_mul hB_nn, show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one]
  congr 1
  have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h27, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
  norm_num

end PauliFierzUV.Foundations.Analysis.Neumann
