import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.Fourier.BandLimited
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.Foundations.Analysis.Neumann.MagneticNeumann
import PauliFierzUV.Foundations.Analysis.Neumann.ReflectionTorus
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.PaperI.CoherentBound
import PauliFierzUV.PaperI.FiniteModeModel
import PauliFierzUV.PaperI.NeumannBasis
import PauliFierzUV.PaperI.NeumannLower.NonConcentration
import PauliFierzUV.PaperI.NeumannLower.ReflectionSpectral
import PauliFierzUV.PaperI.TorusGeometry

/-!
# Paper I, Appendix C (`app:counterexample`): The Gradient Condition Cannot Be Dropped

Paper I is arXiv:2610.34122. This module formalizes Appendix C in full:

1. **Lemma C.1 (`lem:density`)**:
   - `paperI_lemma_C_1_density_L2`: `{P'_Q (1_Q Π' f) : f ∈ L²(ℝ³; ℂ³)}` is dense in
     `Ran P'_Q = (∇ H¹(Q))ᗮ` for every open cube `Q = openCube c s` (`s > 0`).
   - `paperI_lemma_C_1_density_schwartz`: for every real `g ∈ Ran P'_Q`, the same approximation
     holds using real Schwartz fields `B : 𝓢(ℝ³, ℝ³)` whose physics Fourier transform `B̂` lies in
     `C_c^∞({0 < |k| < π})` and is pointwise transverse (`P_⊥(k) B̂(k) = B̂(k)`).
2. **Target vorticity field, avoiding trial function, and Remark C.3**:
   - Compactly supported divergence-free vorticity field `v_* = curl(φ_r e_3)` inside `B_r(c) ⊂ Q`,
     smooth avoiding trial function `ψ = 1 - ζ` vanishing on `B_r(c)`, and the variational upper
     bound `E_0^N(Q; b) ≤ (2 / |Q|) (C_ψ r + ‖P'_Q b - v_*‖²)`.
   - `dirichlet_ball_poincare_3d` and `paperI_remark_C_3_vorticity_concentration`: sharp 3D
     Dirichlet ball Poincaré inequality via the smooth regularized spherical Bessel ground state
     `sin((π/r) √(|x-c|² + ε²)) / √(|x-c|² + ε²)`, yielding
     `‖curl v_*‖_{L²(Q)} = ‖∇ v_*‖_{L²(Q)} ≥ (π / r) ‖v_*‖_{L²(Q)}`.
3. **Proposition C.2(a) (`prop:counterexample`) & arbitrarily small ratio**:
   - `paperI_proposition_C_2_a`: for `s ≥ 4`, `ν ≥ 1`, `η ∈ [0, 1)`, `e, u_b > 0`, existence of
     a band-limited real Schwartz field `B` with
     `E_0^N(Q; ν e B) < ν² (1 - η) (e² min(u'_Q(B), u_b) / |Q|)`.
   - `paperI_proposition_C_2_ratio_small`: `E_0^N(Q; ν e B) / μ̂(ν e B) < δ` for any `δ > 0`.
4. **Proposition C.2(b) (`𝕋_L` physical-mode fields, independent of cube position `c`)**:
   - `paperI_proposition_C_2_b`: uniform Riemann-sum discretization of the origin-cube Schwartz
     counterexample yields `L_0` such that for every integer `L ≥ L_0` and every `c ∈ ℝ³`, a real
     transverse physical-mode field `B_L` (`0 < |k| < π`) satisfies the same strict inequality.
   - `paperI_proposition_C_2_b_torusPhysField`: concrete odd-`L` corollary producing explicit real
     sinc coordinates `q : SincIdx L → ℝ` with `B_L = torusPhysFieldReal L τ q`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff FourierTransform Matrix

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.PaperI.NeumannLower

/-! ### Section 1: Helper Definitions and Lemma C.1 (`lem:density`) -/

section DensityHelpers

/-- Real-to-complex `MemLp` lift for `Vec3 → Vec3`. -/
lemma memLp_vecToComplex_of_memLp {μ : Measure Vec3} {p : ℝ≥0∞} {b : Vec3 → Vec3}
    (hb : MemLp b p μ) :
    MemLp (fun x => vecToComplex 3 (b x)) p μ :=
  MemLp.of_le_mul hb
    ((vecToComplex 3).continuous.comp_aestronglyMeasurable hb.aestronglyMeasurable) (c := 1)
    (Eventually.of_forall fun x => by simp [(vecToComplex 3).norm_map])

/-- Complex `L²(Q; ℂ³)` representative of a real field `b ∈ L²(Q; ℝ³)`. -/
def realFieldToL2 {Ω : Set Vec3} {b : Vec3 → Vec3} (hb : MemLp b 2 (volume.restrict Ω)) :
    VecFieldL2 Ω :=
  (memLp_vecToComplex_of_memLp hb).toLp (fun x => vecToComplex 3 (b x))

/-- Divergence-free cube energy `u'_Q(b) := ‖P'_Q (1_Q b)‖²_{L²(Q)}` for a real field `b`. -/
def uPrimeCube (c : Vec3) {s : ℝ} (hs : 0 < s) (b : Vec3 → Vec3) : ℝ :=
  open Classical in
  if hb : MemLp b 2 (volume.restrict (openCubeD c s)) then
    ‖divFreeProjCube c hs (realFieldToL2 hb)‖ ^ 2
  else 0

/-- Averaged divergence-free cube energy `μ̂_Q(b) := ‖P'_Q (1_Q b)‖² / |Q|`. -/
def muHatCube (c : Vec3) {s : ℝ} (hs : 0 < s) (b : Vec3 → Vec3) : ℝ :=
  uPrimeCube c hs b / s ^ 3

lemma uPrimeCube_eq (c : Vec3) {s : ℝ} (hs : 0 < s) {b : Vec3 → Vec3}
    (hb : MemLp b 2 (volume.restrict (openCubeD c s))) :
    uPrimeCube c hs b = ‖divFreeProjCube c hs (realFieldToL2 hb)‖ ^ 2 := by
  simp only [uPrimeCube, hb, ↓reduceDIte]

lemma uPrimeCube_nonneg (c : Vec3) {s : ℝ} (hs : 0 < s) (b : Vec3 → Vec3) :
    0 ≤ uPrimeCube c hs b := by
  unfold uPrimeCube
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma muHatCube_nonneg (c : Vec3) {s : ℝ} (hs : 0 < s) (b : Vec3 → Vec3) :
    0 ≤ muHatCube c hs b :=
  div_nonneg (uPrimeCube_nonneg c hs b) (by positivity)

lemma uPrimeCube_smul (c : Vec3) {s : ℝ} (hs : 0 < s) (a : ℝ) {b : Vec3 → Vec3}
    (hb : MemLp b 2 (volume.restrict (openCubeD c s))) :
    uPrimeCube c hs (fun x => a • b x) = a ^ 2 * uPrimeCube c hs b := by
  have hab : MemLp (fun x => a • b x) 2 (volume.restrict (openCubeD c s)) := hb.const_smul a
  rw [uPrimeCube_eq c hs hab, uPrimeCube_eq c hs hb]
  have hLp : realFieldToL2 hab = (a : ℂ) • realFieldToL2 hb := by
    apply Lp.ext
    filter_upwards [(memLp_vecToComplex_of_memLp hab).coeFn_toLp,
      Lp.coeFn_smul (a : ℂ) (realFieldToL2 hb),
      (memLp_vecToComplex_of_memLp hb).coeFn_toLp] with x h1 h2 h3
    rw [h2, Pi.smul_apply]
    dsimp only [realFieldToL2]
    rw [h1, h3]
    ext i
    simp [vecToComplex_apply]
  rw [hLp, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `L²` norm squared as an integral of pointwise norm squared. -/
private lemma norm_sq_Lp_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure Vec3} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x : Vec3, ‖(f : Vec3 → E) x‖ ^ 2 ∂μ := by
  have h1 : (‖f‖ ^ 2 : ℝ) = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x => ⟪(f : Vec3 → E) x, (f : Vec3 → E) x⟫_ℂ) μ :=
    L2.integrable_inner f f
  have hre : (∫ x : Vec3, ⟪(f : Vec3 → E) x, (f : Vec3 → E) x⟫_ℂ ∂μ).re =
      ∫ x : Vec3, (⟪(f : Vec3 → E) x, (f : Vec3 → E) x⟫_ℂ).re ∂μ := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ((f : Vec3 → E) x)

/-- Coordinate norm bound in `Vec3C`. -/
private lemma norm_coord_le_vec3C (v : Vec3C) (i : Fin 3) : ‖v i‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecC]
  exact Finset.single_le_sum (f := fun j : Fin 3 => ‖v j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Coordinate absolute-value bound in `Vec3`. -/
private lemma abs_coord_le_vec3 (x : Vec3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_vec]
  exact Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma muHatCube_smul (c : Vec3) {s : ℝ} (hs : 0 < s) (a : ℝ) {b : Vec3 → Vec3}
    (hb : MemLp b 2 (volume.restrict (openCubeD c s))) :
    muHatCube c hs (fun x => a • b x) = a ^ 2 * muHatCube c hs b := by
  unfold muHatCube
  rw [uPrimeCube_smul c hs a hb, mul_div_assoc]

/-- Real-linear continuous map `Vec3C →L[ℝ] Vec3` taking the real part coordinatewise. -/
def reVecCCLM : Vec3C →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := reVecC
      map_add' := fun u v => by ext i; simp [reVecC]
      map_smul' := fun r u => by ext i; simp [reVecC] }
    1 (fun v => by simpa using norm_reVecC_le v)

@[simp] lemma reVecCCLM_apply (v : Vec3C) : reVecCCLM v = reVecC v := rfl

/-- Real-linear continuous map `Vec3C →L[ℝ] Vec3C` taking coordinatewise complex conjugation. -/
def conjVecCCLM : Vec3C →L[ℝ] Vec3C :=
  LinearMap.mkContinuous
    { toFun := conjVecC
      map_add' := fun u v => by ext i; simp [conjVecC]
      map_smul' := fun r u => by
        ext i; simp [conjVecC, Complex.real_smul, Complex.conj_ofReal] }
    1 (fun v => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecC, norm_sq_vecC]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      simp [conjVecC])

@[simp] lemma conjVecCCLM_apply (v : Vec3C) : conjVecCCLM v = conjVecC v := rfl

private lemma conjVecC_zero_vec3 : conjVecC (0 : Vec3C) = 0 := by
  ext i; simp [conjVecC]

private lemma continuous_conjVecC_vec3 : Continuous (conjVecC (d := 3)) :=
  conjVecCCLM.continuous

private lemma contDiff_conjVecC_vec3 : ContDiff ℝ ∞ (conjVecC (d := 3)) :=
  conjVecCCLM.contDiff

private lemma contDiff_const_smul_vec3C (c : ℂ) {f : Vec3 → Vec3C} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun k => c • f k) :=
  (((c • ContinuousLinearMap.id ℂ Vec3C).restrictScalars ℝ).contDiff).comp hf

/-- Vector-valued inverse physics Fourier integral on `ℝ³`:
`(2π)⁻³ ∫ e^{i ⟪k, x⟫} g(k) dk`. -/
def vec3PhysFourierInvInt (g : Vec3 → Vec3C) (x : Vec3) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => physFourierInvInt (fun k => g k i) x

@[simp] lemma vec3PhysFourierInvInt_apply (g : Vec3 → Vec3C) (x : Vec3) (i : Fin 3) :
    vec3PhysFourierInvInt g x i = physFourierInvInt (fun k => g k i) x := rfl

/-- A real Schwartz field `B : 𝓢(ℝ³, ℝ³)` is band-limited with smooth compactly supported
transverse Fourier transform inside `{0 < |k| < π}`. -/
def IsBandLimitedSchwartzField (B : SchwartzMap Vec3 Vec3) : Prop :=
  let Bhat : Vec3 → Vec3C := vec3PhysFourierInt (fun x => vecToComplex 3 (B x))
  ContDiff ℝ ∞ Bhat ∧
  HasCompactSupport Bhat ∧
  tsupport Bhat ⊆ {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ < Real.pi} ∧
  ∀ k : Vec3, transverseProjC k (Bhat k) = Bhat k

/-- Helper enumeration of `Fin 3` avoiding `⟨0, _⟩` vs `0` normalization mismatches. -/
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  omega

/-- Complex cross product on `ℂ³`. -/
private def crossVecC (u v : Vec3C) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
    | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
    | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

private lemma crossVecC_zero_left (v : Vec3C) : crossVecC 0 v = 0 := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [crossVecC]

private lemma crossVecC_eq_zero_of_transverseProjC_eq_zero {k : Vec3} {v : Vec3C}
    (hv : transverseProjC k v = 0) :
    crossVecC (vecToComplex 3 k) v = 0 := by
  by_cases hk : k = 0
  · subst hk
    have h0 : vecToComplex 3 (0 : Vec3) = 0 := map_zero (vecToComplex 3)
    rw [h0, crossVecC_zero_left]
  · unfold transverseProjC at hv
    simp only [hk, ↓reduceIte, sub_eq_zero] at hv
    set c : ℂ := ⟪vecToComplex 3 k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)
    have hvi : ∀ i : Fin 3, v i = c * (k i : ℂ) := fun i => by
      have := congrArg (fun w : Vec3C => w i) hv
      simpa [vecToComplex_apply] using this
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [crossVecC, vecToComplex_apply, hvi] <;> ring

private lemma crossVecC_mul_comm_of_eq_zero {k : Vec3} {v : Vec3C}
    (h : crossVecC (vecToComplex 3 k) v = 0) (m j : Fin 3) :
    (k m : ℂ) * v j = (k j : ℂ) * v m := by
  have h0 : (k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1 = 0 := by
    simpa [crossVecC, vecToComplex_apply] using congrArg (fun w : Vec3C => w 0) h
  have h1 : (k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2 = 0 := by
    simpa [crossVecC, vecToComplex_apply] using congrArg (fun w : Vec3C => w 1) h
  have h2 : (k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0 = 0 := by
    simpa [crossVecC, vecToComplex_apply] using congrArg (fun w : Vec3C => w 2) h
  rcases fin3_cases m with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · rfl
  · linear_combination h2
  · linear_combination -h1
  · linear_combination -h2
  · rfl
  · linear_combination h0
  · linear_combination h1
  · linear_combination -h0
  · rfl

/-- Self-adjointness of `divFreeProjCube c hs`. -/
lemma inner_divFreeProjCube_eq {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    (u v : VecFieldL2 (openCubeD c s)) :
    ⟪divFreeProjCube c hs u, v⟫_ℂ = ⟪u, divFreeProjCube c hs v⟫_ℂ := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  let P := divFreeProjCube c hs
  have h1 : ⟪P u, v - P v⟫_ℂ = 0 := by
    have hmem : P u ∈ (gradSubspaceOn (openCubeD c s))ᗮ := divFreeProjCube_mem_orthogonal c hs u
    exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero v (P u) hmem)
  have h2 : ⟪u - P u, P v⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero u (P v) (divFreeProjCube_mem_orthogonal c hs v)
  have hL : ⟪P u, v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
    have := inner_sub_right (𝕜 := ℂ) (P u) v (P v)
    rw [h1] at this; exact sub_eq_zero.mp this.symm
  have hR : ⟪u, P v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
    have := inner_sub_left (𝕜 := ℂ) u (P u) (P v)
    rw [h2] at this; exact sub_eq_zero.mp this.symm
  exact hL.trans hR.symm

lemma divFreeProjCube_eq_self_of_mem {d : ℕ} (c : Vec d) {s : ℝ} (hs : 0 < s)
    {g : VecFieldL2 (openCubeD c s)} (hg : g ∈ (gradSubspaceOn (openCubeD c s))ᗮ) :
    divFreeProjCube c hs g = g := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  unfold divFreeProjCube
  exact Submodule.starProjection_eq_self_iff.2 hg

/-- `‖exp(-i θ) - 1‖ ≤ |θ|` for every real `θ`. -/
private lemma norm_cexp_neg_I_mul_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (t : ℂ))
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ)) (-Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
    exact h1.cexp.congr_deriv (by ring)
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv f t‖ ≤ 1 := fun t _ => by
    rw [(hderiv t).deriv, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have heq : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ)
    (fun t _ => (hderiv t).differentiableAt) hbound convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
  simpa [f, Real.norm_eq_abs] using hmvt

/-- Physics Fourier transform of a partial derivative `∂_j φ` for `φ ∈ C_c^∞(ℝ³; ℝ)`:
`physFourierInt (∂_j φ) k = i k_j * physFourierInt φ k`. -/
private lemma physFourierInt_fderiv_real_cc {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (k : Vec3) (j : Fin 3) :
    physFourierInt (fun x => (fderiv ℝ φ x (stdBasis j) : ℂ)) k =
      (Complex.I * (k j : ℂ)) * physFourierInt (fun x => (φ x : ℂ)) k := by
  unfold physFourierInt
  let e : Vec3 → ℂ := fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))
  let φC : Vec3 → ℂ := fun x => (φ x : ℂ)
  have he_diff : ∀ x : Vec3, HasFDerivAt e
      ((-Complex.I * e x) • (Complex.ofRealCLM.comp (innerSL ℝ k))) x := fun x => by
    have hinner : HasFDerivAt (fun y : Vec3 => (⟪k, y⟫_ℝ : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ k)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt
    have hmul : HasFDerivAt (fun y : Vec3 => -Complex.I * (⟪k, y⟫_ℝ : ℂ))
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k))) x :=
      hinner.const_mul (-Complex.I)
    simpa [e, smul_smul, mul_comm] using hmul.cexp
  have hde_dir : ∀ x : Vec3, fderiv ℝ e x (stdBasis j) = (-Complex.I * (k j : ℂ)) * e x := fun x => by
    rw [(he_diff x).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    have hkj : ⟪k, stdBasis j⟫_ℝ = k j := by
      rw [real_inner_comm]
      simp [stdBasis, PiLp.inner_apply]
    rw [hkj]; ring
  have hφC_cd : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
  have hφC_cs : HasCompactSupport φC := hcs.comp_left Complex.ofReal_zero
  have hdφC_dir : ∀ x : Vec3, fderiv ℝ φC x (stdBasis j) = (fderiv ℝ φ x (stdBasis j) : ℂ) := fun x => by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ φ) x (stdBasis j) = _
    rw [hd.fderiv]; rfl
  -- Integrate by parts via `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` on `ℝ³`.
  have hint1 : Integrable (fun x : Vec3 => e x * fderiv ℝ φC x (stdBasis j)) volume := by
    have hcs_d : HasCompactSupport (fun x : Vec3 => fderiv ℝ φC x (stdBasis j)) := by
      refine hφC_cs.fderiv ℝ |>.mono ?_
      intro x hx h0
      exact hx (by simp [h0])
    have hcont : Continuous (fun x : Vec3 => e x * fderiv ℝ φC x (stdBasis j)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul
        (((hφC_cd.continuous_fderiv (by simp)).clm_apply continuous_const))
    exact hcont.integrable_of_hasCompactSupport (hcs_d.mul_left)
  have hint2 : Integrable (fun x : Vec3 => fderiv ℝ e x (stdBasis j) * φC x) volume := by
    have hcont : Continuous (fun x : Vec3 => fderiv ℝ e x (stdBasis j) * φC x) := by
      have heq : (fun x : Vec3 => fderiv ℝ e x (stdBasis j) * φC x) =
          fun x => (-Complex.I * (k j : ℂ)) * e x * φC x := by
        ext x; rw [hde_dir]
      rw [heq]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))).mul hφC_cd.continuous
    exact hcont.integrable_of_hasCompactSupport hφC_cs.mul_left
  have hint0 : Integrable (fun x : Vec3 => e x * φC x) volume := by
    have hcont : Continuous (fun x : Vec3 => e x * φC x) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul hφC_cd.continuous
    exact hcont.integrable_of_hasCompactSupport hφC_cs.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := e) (g := φC) (v := stdBasis j) hint2 hint1 hint0
    (fun x _ => (he_diff x).differentiableAt)
    (fun x _ => hφC_cd.differentiable (by simp) x)
  have hL : (∫ x : Vec3, e x * (fderiv ℝ φ x (stdBasis j) : ℂ)) =
      ∫ x : Vec3, e x * fderiv ℝ φC x (stdBasis j) :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hdφC_dir])
  rw [hL, hibp]
  have hR : (∫ x : Vec3, fderiv ℝ e x (stdBasis j) * φC x) =
      (-Complex.I * (k j : ℂ)) * ∫ x : Vec3, e x * φC x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hde_dir]; ring
  rw [hR]; ring

/-- Norm bound on points in `openCubeD c s`. -/
private lemma norm_le_of_mem_openCubeD {c : Vec3} {s : ℝ} (hs : 0 < s) {x : Vec3}
    (hx : x ∈ openCubeD c s) :
    ‖x‖ ≤ ‖c‖ + Real.sqrt 3 * s / 2 := by
  have hdiff_sq : ‖x - c‖ ^ 2 ≤ 3 * (s / 2) ^ 2 := by
    rw [norm_sq_vec]
    calc ∑ i : Fin 3, ((x - c) i) ^ 2
        ≤ ∑ _i : Fin 3, (s / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hx i
          have habs : |x i - c i| ≤ s / 2 := abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
          simpa [PiLp.sub_apply] using sq_le_sq.2 (by rwa [abs_of_nonneg (by positivity : 0 ≤ s / 2)])
      _ = 3 * (s / 2) ^ 2 := by simp
  have hdiff : ‖x - c‖ ≤ Real.sqrt 3 * s / 2 := by
    have hrt := Real.sqrt_le_sqrt hdiff_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)] at hrt
    linarith
  calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖c‖ + Real.sqrt 3 * s / 2 := by linarith

/-- **Step 1A–1B of Lemma C.1**: if `g ∈ L²(Q)` has `Π'(1_Q g) = 0`, then its Fourier transform
satisfies `k × (1_Q g)̂(k) = 0` for EVERY `k ∈ ℝ³` via 1D analytic continuation along rays. -/
private lemma crossVecC_physFourierInt_eq_zero_of_band_zero (c : Vec3) {s : ℝ} (hs : 0 < s)
    {g : VecFieldL2 (openCubeD c s)}
    (hg_band : bandProjR3 (extZeroLp Vec3C (openCubeD c s) (isOpen_openCube c s).measurableSet g) = 0)
    (k₀ : Vec3) :
    crossVecC (vecToComplex 3 k₀)
      (vec3PhysFourierInt ((openCubeD c s).indicator (g : Vec3 → Vec3C)) k₀) = 0 := by
  let Q : Set Vec3 := openCubeD c s
  have hQ_open : IsOpen Q := isOpen_openCube c s
  have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume (openCube c s) < ⊤
    rw [volume_openCube c hs.le]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  let RQ : ℝ := ‖c‖ + Real.sqrt 3 * s / 2
  have hRQ_nn : 0 ≤ RQ := by dsimp only [RQ]; positivity
  have hQ_norm : ∀ x ∈ Q, ‖x‖ ≤ RQ := fun x hx => norm_le_of_mem_openCubeD hs hx
  let G : Vec3 → Vec3C := Q.indicator (g : Vec3 → Vec3C)
  have hG_Lp : (extZeroLp Vec3C Q hQ_meas g : Vec3 → Vec3C) =ᵐ[volume] G :=
    extZeroLp_coeFn_ae hQ_meas g
  have hG_L2 : MemLp G 2 volume := (Lp.memLp (extZeroLp Vec3C Q hQ_meas g)).ae_eq hG_Lp
  have hg_L1 : IntegrableOn (g : Vec3 → Vec3C) Q volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent one_le_two)
  have hG_L1 : Integrable G volume := (integrable_indicator_iff hQ_meas).2 hg_L1
  have hG_coord_L1 : ∀ i : Fin 3, Integrable (fun x => G x i) volume := fun i =>
    (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp hG_L1
  have hG_ext_eq : extZeroLp Vec3C Q hQ_meas g = hG_L2.toLp G := by
    apply Lp.ext
    filter_upwards [hG_Lp, hG_L2.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  let Ghat : Vec3 → Vec3C := vec3PhysFourierInt G
  have hGhat_cont : Continuous Ghat := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
    exact continuous_physFourierInt (hG_coord_L1 i)
  have hmom0 : momBandProjR3 (vec3PhysFourierₗᵢ (extZeroLp Vec3C Q hQ_meas g)) = 0 := by
    have h1 : vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ (extZeroLp Vec3C Q hQ_meas g))) = 0 :=
      hg_band
    exact vec3PhysFourierₗᵢ.symm.injective (h1.trans (map_zero _).symm)
  have htr_ae : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < Real.pi → transverseProjC k (Ghat k) = 0 := by
    have hf_ae := vec3PhysFourierₗᵢ_eq_int_ae hG_L1 hG_L2
    rw [← hG_ext_eq] at hf_ae
    have hm_ae := momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ (extZeroLp Vec3C Q hQ_meas g))
    rw [hmom0] at hm_ae
    filter_upwards [hf_ae, hm_ae, Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k hfk hmk hz
    intro hklt
    rw [hz, Pi.zero_apply] at hmk
    have h0 : transverseProjC k ((vec3PhysFourierₗᵢ (extZeroLp Vec3C Q hQ_meas g) : Vec3 → Vec3C) k) = 0 := by
      have := hmk.symm
      simpa [hklt] using this
    rw [hfk, transverseProjC_smul] at h0
    have hsc : ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
    exact (smul_eq_zero.mp h0).resolve_left hsc
  have hcross_cont : Continuous (fun k : Vec3 => crossVecC (vecToComplex 3 k) (Ghat k)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
    have hcoord : ∀ j : Fin 3, Continuous (fun k : Vec3 => Ghat k j) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hGhat_cont
    have hkcoord : ∀ j : Fin 3, Continuous (fun k : Vec3 => (k j : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    rcases fin3_cases i with rfl | rfl | rfl <;> dsimp [crossVecC, vecToComplex_apply] <;> fun_prop
  have hcross_ball : ∀ k : Vec3, ‖k‖ < Real.pi → crossVecC (vecToComplex 3 k) (Ghat k) = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < ‖crossVecC (vecToComplex 3 k) (Ghat k)‖ := norm_pos_iff.mpr hne
    have hopen : IsOpen {q : Vec3 | ‖q‖ < Real.pi ∧ 0 < ‖crossVecC (vecToComplex 3 q) (Ghat q)‖} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const hcross_cont.norm)
    have hvol_pos : 0 < volume {q : Vec3 | ‖q‖ < Real.pi ∧ 0 < ‖crossVecC (vecToComplex 3 q) (Ghat q)‖} :=
      hopen.measure_pos volume ⟨k, hk, hpos⟩
    have hsub : {q : Vec3 | ‖q‖ < Real.pi ∧ 0 < ‖crossVecC (vecToComplex 3 q) (Ghat q)‖} ⊆
        {q : Vec3 | ¬(‖q‖ < Real.pi → transverseProjC q (Ghat q) = 0)} := by
      intro q ⟨hqlt, hqpos⟩ htr
      have hcz := crossVecC_eq_zero_of_transverseProjC_eq_zero (htr hqlt)
      rw [hcz, norm_zero] at hqpos
      exact lt_irrefl 0 hqpos
    have hnull : volume {q : Vec3 | ¬(‖q‖ < Real.pi → transverseProjC q (Ghat q) = 0)} = 0 :=
      ae_iff.mp htr_ae
    exact hvol_pos.ne' (measure_mono_null hsub hnull)
  by_cases hk0 : k₀ = 0
  · subst hk0; rw [map_zero (vecToComplex 3), crossVecC_zero_left]
  have hk0_pos : 0 < ‖k₀‖ := norm_pos_iff.mpr hk0
  let H : Fin 3 → ℂ → ℂ := fun j z =>
    ∫ x in Q, Complex.exp (-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j
  have hH_eq_real : ∀ (j : Fin 3) (t : ℝ), H j (t : ℂ) = Ghat (t • k₀) j := fun j t => by
    dsimp only [H, Ghat, vec3PhysFourierInt, physFourierInt, G]
    rw [← integral_indicator hQ_meas]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Q
    · simp only [Set.indicator_of_mem hx, inner_smul_left, RCLike.conj_to_real, Complex.ofReal_mul]
      congr 2; ring
    · simp [Set.indicator_of_notMem hx]
  have hH_diff : ∀ j : Fin 3, Differentiable ℂ (H j) := fun j z₀ => by
    let M : ℝ := ‖k₀‖ * RQ
    have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg _) hRQ_nn
    let bound : Vec3 → ℝ := fun x =>
      M * Real.exp ((‖z₀‖ + 1) * M) * ‖(g : Vec3 → Vec3C) x j‖
    have hg_j_L1 : Integrable (fun x => (g : Vec3 → Vec3C) x j) (volume.restrict Q) :=
      (EuclideanSpace.proj (𝕜 := ℂ) j).integrable_comp hg_L1
    have hbound_int : Integrable bound (volume.restrict Q) :=
      hg_j_L1.norm.const_mul (M * Real.exp ((‖z₀‖ + 1) * M))
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
        (fun x => Complex.exp (-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j)
        (volume.restrict Q) :=
      Eventually.of_forall fun z =>
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          hg_j_L1.aestronglyMeasurable
    have hF_int : Integrable
        (fun x => Complex.exp (-Complex.I * z₀ * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j)
        (volume.restrict Q) := by
      refine (hg_j_L1.norm.const_mul (Real.exp (‖z₀‖ * M))).mono'
        (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem hQ_meas] with x hx
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * z₀ * (⟪k₀, x⟫_ℝ : ℂ)).re ≤ ‖z₀‖ * M := by
        have habs : |⟪k₀, x⟫_ℝ| ≤ M := (abs_real_inner_le_norm k₀ x).trans
          (mul_le_mul_of_nonneg_left (hQ_norm x hx) (norm_nonneg _))
        calc (-Complex.I * z₀ * (⟪k₀, x⟫_ℝ : ℂ)).re
            ≤ ‖-Complex.I * z₀ * (⟪k₀, x⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
          _ = ‖z₀‖ * |⟪k₀, x⟫_ℝ| := by
              simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖z₀‖ * M := mul_le_mul_of_nonneg_left habs (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)
    have hF'_meas : AEStronglyMeasurable
        (fun x => (-Complex.I * (⟪k₀, x⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * z₀ * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j)
        (volume.restrict Q) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))).aestronglyMeasurable.mul
        hg_j_L1.aestronglyMeasurable
    have hF'_bound : ∀ᵐ x ∂(volume.restrict Q), ∀ z ∈ Metric.ball z₀ 1,
        ‖(-Complex.I * (⟪k₀, x⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem hQ_meas] with x hx z hz
      have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      have habs : |⟪k₀, x⟫_ℝ| ≤ M := (abs_real_inner_le_norm k₀ x).trans
        (mul_le_mul_of_nonneg_left (hQ_norm x hx) (norm_nonneg _))
      have hre : (-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)).re ≤ (‖z₀‖ + 1) * M := by
        calc (-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)).re
            ≤ ‖-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
          _ = ‖z‖ * |⟪k₀, x⟫_ℝ| := by
              simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (‖z₀‖ + 1) * M := mul_le_mul hz_le habs (abs_nonneg _) (by positivity)
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      dsimp only [bound]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul habs (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hM_nn) (norm_nonneg _)
    have hF_hasDeriv : ∀ᵐ x ∂(volume.restrict Q), ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w : ℂ => Complex.exp (-Complex.I * w * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j)
          ((-Complex.I * (⟪k₀, x⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * z * (⟪k₀, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j) z :=
      Eventually.of_forall fun x z _ => by
        have hlin : HasDerivAt (fun w : ℂ => -Complex.I * w * (⟪k₀, x⟫_ℝ : ℂ))
            (-Complex.I * (⟪k₀, x⟫_ℝ : ℂ)) z := by
          have := ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (⟪k₀, x⟫_ℝ : ℂ)
          simpa using this
        have hexp := hlin.cexp
        have hmul := hexp.mul_const ((g : Vec3 → Vec3C) x j)
        exact hmul.congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hF_hasDeriv).2.differentiableAt
  let F : Fin 3 → ℂ → ℂ := fun i z =>
    match i with
    | ⟨0, _⟩ => z * (k₀ 1 : ℂ) * H 2 z - z * (k₀ 2 : ℂ) * H 1 z
    | ⟨1, _⟩ => z * (k₀ 2 : ℂ) * H 0 z - z * (k₀ 0 : ℂ) * H 2 z
    | ⟨2, _⟩ => z * (k₀ 0 : ℂ) * H 1 z - z * (k₀ 1 : ℂ) * H 0 z
  have hF_eq_zero : ∀ i : Fin 3, F i 1 = 0 := fun i => by
    have hF_diff : Differentiable ℂ (F i) := by
      fin_cases i <;> dsimp only [F] <;>
        exact (((differentiable_id.mul_const _).mul (hH_diff _)).sub
          ((differentiable_id.mul_const _).mul (hH_diff _)))
    have hF_ana : AnalyticOnNhd ℂ (F i) Set.univ :=
      hF_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hF_real_zero : ∀ t : ℝ, |t| < Real.pi / ‖k₀‖ → F i (t : ℂ) = 0 := fun t ht => by
      have htnorm : ‖t • k₀‖ < Real.pi := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (lt_div_iff₀ hk0_pos).mp ht
      have hcz := congrArg (fun w : Vec3C => w i) (hcross_ball (t • k₀) htnorm)
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simpa [F, crossVecC, vecToComplex_apply, hH_eq_real, mul_assoc] using hcz
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F i z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      rcases hU with ⟨V, hVopen, h0V, hVU⟩
      rcases Metric.isOpen_iff.mp hVopen 0 h0V with ⟨δ, hδ_pos, hball⟩
      let t : ℝ := min (δ / 2) (Real.pi / (2 * ‖k₀‖))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have ht_in_V : (t : ℂ) ∈ V := hball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      have ht_abs : |t| < Real.pi / ‖k₀‖ := by
        rw [abs_of_pos ht_pos]
        calc t ≤ Real.pi / (2 * ‖k₀‖) := min_le_right _ _
          _ < Real.pi / ‖k₀‖ := by
              have hpi := Real.pi_pos
              rw [div_lt_div_iff₀ (by positivity) hk0_pos]; nlinarith
      exact ⟨(t : ℂ), hVU ⟨ht_in_V, ht_ne⟩, hF_real_zero t ht_abs⟩
    exact hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ 1)
  ext i
  have hFi := hF_eq_zero i
  have hH1 : ∀ j : Fin 3, H j 1 = Ghat k₀ j := fun j => by
    simpa using hH_eq_real j 1
  rcases fin3_cases i with rfl | rfl | rfl <;> simpa [F, crossVecC, vecToComplex_apply, hH1] using hFi

/-- **Core Nullspace Lemma for Lemma C.1**: if `g ∈ (∇H¹(Q))ᗮ` satisfies `Π'(1_Q g) = 0`, then `g = 0`. -/
private lemma eq_zero_of_bandProjR3_extZeroLp_eq_zero (c : Vec3) {s : ℝ} (hs : 0 < s)
    {g : VecFieldL2 (openCubeD c s)}
    (hg_orth : g ∈ (gradSubspaceOn (openCubeD c s))ᗮ)
    (hg_band : bandProjR3 (extZeroLp Vec3C (openCubeD c s) (isOpen_openCube c s).measurableSet g) = 0) :
    g = 0 := by
  let Q : Set Vec3 := openCubeD c s
  have hQ_open : IsOpen Q := isOpen_openCube c s
  have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
  have hQ_fin : volume Q < ⊤ := by
    change volume (openCube c s) < ⊤
    rw [volume_openCube c hs.le]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  let RQ : ℝ := ‖c‖ + Real.sqrt 3 * s / 2
  have hRQ_nn : 0 ≤ RQ := by dsimp only [RQ]; positivity
  have hQ_norm : ∀ x ∈ Q, ‖x‖ ≤ RQ := fun x hx => norm_le_of_mem_openCubeD hs hx
  let G : Vec3 → Vec3C := Q.indicator (g : Vec3 → Vec3C)
  have hG_Lp : (extZeroLp Vec3C Q hQ_meas g : Vec3 → Vec3C) =ᵐ[volume] G :=
    extZeroLp_coeFn_ae hQ_meas g
  have hG_L2 : MemLp G 2 volume := (Lp.memLp (extZeroLp Vec3C Q hQ_meas g)).ae_eq hG_Lp
  have hg_L1 : IntegrableOn (g : Vec3 → Vec3C) Q volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent one_le_two)
  have hG_L1 : Integrable G volume := (integrable_indicator_iff hQ_meas).2 hg_L1
  have hG_coord_L1 : ∀ i : Fin 3, Integrable (fun x => G x i) volume := fun i =>
    (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp hG_L1
  have hG_coord_L2 : ∀ i : Fin 3, MemLp (fun x => G x i) 2 volume := fun i =>
    MemLp.of_le_mul hG_L2
      ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hG_L2.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simpa using norm_coord_le_vec3C (G x) i)
  let Ghat : Vec3 → Vec3C := vec3PhysFourierInt G
  have hGhat_cont : Continuous Ghat := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
    exact continuous_physFourierInt (hG_coord_L1 i)
  have hcross_all : ∀ k₀ : Vec3, crossVecC (vecToComplex 3 k₀) (Ghat k₀) = 0 :=
    crossVecC_physFourierInt_eq_zero_of_band_zero c hs hg_band
  -- Step 1C: Coordinate test functions give `Ghat 0 = 0`, yielding `‖Ghat k‖ ≤ C₀ ‖k‖` and an explicit `φ ∈ H¹(ℝ³)` with `∇φ = G`.
  have hGhat_zero : Ghat 0 = 0 := by
    ext j
    let u : Vec3 → ℂ := fun x => (x j : ℂ)
    have hu_cd : ContDiff ℝ 1 u :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have hu_L2 : MemLp u 2 (volume.restrict Q) :=
      MemLp.of_bound (hu_cd.continuous.aestronglyMeasurable) RQ
        (by
          filter_upwards [ae_restrict_mem hQ_meas] with x hx
          dsimp only [u]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_coord_le_vec3 x j).trans (hQ_norm x hx))
    have hdu_eq : (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm
        (fun i => fderiv ℝ u x (stdBasis i))) = fun _ => stdBasisC j := by
      ext x i
      have hfd : HasFDerivAt u (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
      rw [hfd.fderiv]
      change ((stdBasis i j : ℝ) : ℂ) = stdBasisC j i
      by_cases hij : i = j
      · subst hij; simp [stdBasis, stdBasisC]
      · simp [stdBasis, stdBasisC, EuclideanSpace.single, hij, Ne.symm hij]
    have hwg : HasWeakGradOn Q u (fun _ => stdBasisC j) := by
      have h := HasWeakGradOn.of_contDiff hu_cd hu_L2 (by rw [hdu_eq]; exact memLp_const _)
      rwa [hdu_eq] at h
    let uH : H1Space Q := H1Space.ofHasWeakGradOn hwg
    have horth : ⟪uH.grad, g⟫_ℂ = 0 := hg_orth uH.grad ⟨uH, rfl⟩
    have hgrad_ae : (uH.grad : Vec3 → Vec3C) =ᵐ[volume.restrict Q] fun _ => stdBasisC j :=
      hwg.2.1.coeFn_toLp
    have hint0 : ∫ x in Q, (g : Vec3 → Vec3C) x j = 0 := by
      rw [L2.inner_def] at horth
      rw [← horth]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct]
      rw [Finset.sum_eq_single j]
      · simp [stdBasisC]
      · intro i _ hij; simp [stdBasisC, hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    change physFourierInt (fun x => G x j) 0 = 0
    unfold physFourierInt
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, G]
    have hcomp : (fun x : Vec3 => Q.indicator (g : Vec3 → Vec3C) x j) =
        Q.indicator (fun x => (g : Vec3 → Vec3C) x j) := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx]
    rw [hcomp, integral_indicator hQ_meas, hint0]
  -- Lipschitz bound at the origin: `‖Ghat k‖ ≤ C₀ ‖k‖`.
  let C0 : ℝ := RQ * (3 * ∫ x in Q, ‖(g : Vec3 → Vec3C) x‖)
  have hC0_nn : 0 ≤ C0 := mul_nonneg hRQ_nn (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))
  have hGhat_lip : ∀ k : Vec3, ‖Ghat k‖ ≤ C0 * ‖k‖ := fun k => by
    have hcoord : ∀ j : Fin 3, ‖Ghat k j‖ ≤ (RQ * ∫ x in Q, ‖(g : Vec3 → Vec3C) x‖) * ‖k‖ := fun j => by
      have h0j : Ghat 0 j = 0 := by rw [hGhat_zero]; rfl
      have hsub : Ghat k j =
          ∫ x in Q, (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - 1) * (g : Vec3 → Vec3C) x j := by
        have hdiff : Ghat k j = Ghat k j - Ghat 0 j := by rw [h0j, sub_zero]
        rw [hdiff]
        change (∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * G x j) -
            (∫ x : Vec3, Complex.exp (-Complex.I * (⟪0, x⟫_ℝ : ℂ)) * G x j) = _
        have h1 : (∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * G x j) =
            ∫ x in Q, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j := by
          rw [← integral_indicator hQ_meas]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Q <;> simp [G, hx]
        have h2 : (∫ x : Vec3, Complex.exp (-Complex.I * (⟪0, x⟫_ℝ : ℂ)) * G x j) =
            ∫ x in Q, (g : Vec3 → Vec3C) x j := by
          rw [← integral_indicator hQ_meas]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Q <;> simp [G, hx]
        have hg_j_L1 : Integrable (fun x => (g : Vec3 → Vec3C) x j) (volume.restrict Q) :=
          (EuclideanSpace.proj (𝕜 := ℂ) j).integrable_comp hg_L1
        have he_int : Integrable (fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (g : Vec3 → Vec3C) x j)
            (volume.restrict Q) := by
          refine hg_j_L1.norm.mono'
            ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
              hg_j_L1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
          rw [norm_mul]
          have h1e : ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
            have heq : -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          rw [h1e, one_mul]
        rw [h1, h2, ← integral_sub he_int hg_j_L1]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
      rw [hsub]
      calc ‖∫ x in Q, (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - 1) * (g : Vec3 → Vec3C) x j‖
          ≤ ∫ x in Q, ‖(Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - 1) * (g : Vec3 → Vec3C) x j‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Q, (RQ * ‖k‖) * ‖(g : Vec3 → Vec3C) x‖ := by
            refine integral_mono_ae ?_ (hg_L1.norm.const_mul _) ?_
            · have hg_j_L1 : Integrable (fun x => (g : Vec3 → Vec3C) x j) (volume.restrict Q) :=
                (EuclideanSpace.proj (𝕜 := ℂ) j).integrable_comp hg_L1
              refine (hg_j_L1.norm.const_mul 2).mono'
                (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.inner continuous_id)))).sub continuous_const).aestronglyMeasurable.mul
                  hg_j_L1.aestronglyMeasurable).norm (Eventually.of_forall fun x => ?_)
              rw [norm_norm, norm_mul]
              have hle2 : ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - 1‖ ≤ 2 := by
                have h1e : ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
                  have heq : -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
                    push_cast; ring
                  rw [heq, Complex.norm_exp_ofReal_mul_I]
                calc ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) - 1‖
                    ≤ ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = 2 := by rw [h1e, norm_one]; norm_num
              exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
            · filter_upwards [ae_restrict_mem hQ_meas] with x hx
              rw [norm_mul]
              have h1 := (norm_cexp_neg_I_mul_ofReal_sub_one_le ⟪k, x⟫_ℝ).trans
                ((abs_real_inner_le_norm k x).trans (by
                  calc ‖k‖ * ‖x‖ ≤ ‖k‖ * RQ := mul_le_mul_of_nonneg_left (hQ_norm x hx) (norm_nonneg _)
                    _ = RQ * ‖k‖ := mul_comm _ _))
              have h2 : ‖(g : Vec3 → Vec3C) x j‖ ≤ ‖(g : Vec3 → Vec3C) x‖ :=
                norm_coord_le_vec3C ((g : Vec3 → Vec3C) x) j
              exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hRQ_nn (norm_nonneg _))
        _ = (RQ * ∫ x in Q, ‖(g : Vec3 → Vec3C) x‖) * ‖k‖ := by
            rw [integral_const_mul]; ring
    calc ‖Ghat k‖ ≤ ∑ j : Fin 3, ‖Ghat k j‖ := by
          have hsq : ‖Ghat k‖ ^ 2 ≤ (∑ j : Fin 3, ‖Ghat k j‖) ^ 2 := by
            rw [norm_sq_vecC]
            have hnn : ∀ j : Fin 3, 0 ≤ ‖Ghat k j‖ := fun _ => norm_nonneg _
            have hsum_sq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              (f := fun j : Fin 3 => ‖Ghat k j‖) (fun j _ => hnn j)
            exact hsum_sq
          exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ ∑ _j : Fin 3, (RQ * ∫ x in Q, ‖(g : Vec3 → Vec3C) x‖) * ‖k‖ :=
          Finset.sum_le_sum fun j _ => hcoord j
      _ = C0 * ‖k‖ := by simp [C0]; ring
  -- Unitary Fourier transform `Gu k := (2π)^{-3/2} • Ghat k` and explicit `L²` potential `φhat`.
  let sc : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hsc_pos : 0 < sc := Real.rpow_pos_of_pos Real.two_pi_pos _
  let Gu : Vec3 → Vec3C := fun k => (sc : ℂ) • Ghat k
  have hGu_L2 : MemLp Gu 2 volume := by
    have hf_ae := vec3PhysFourierₗᵢ_eq_int_ae hG_L1 hG_L2
    exact (Lp.memLp (vec3PhysFourierₗᵢ (hG_L2.toLp G))).ae_eq hf_ae
  let φhat : Vec3 → ℂ := fun k =>
    if k = 0 then 0 else -Complex.I * (∑ m : Fin 3, (k m : ℂ) * Gu k m) / ((‖k‖ ^ 2 : ℝ) : ℂ)
  have hφhat_bound : ∀ k : Vec3, ‖φhat k‖ ≤ sc * C0 ∧ (1 ≤ ‖k‖ → ‖φhat k‖ ≤ ‖Gu k‖) := fun k => by
    have hcs : ‖∑ m : Fin 3, (k m : ℂ) * Gu k m‖ ≤ ‖k‖ * ‖Gu k‖ := by
      have hin : ⟪vecToComplex 3 k, Gu k⟫_ℂ = ∑ m : Fin 3, (k m : ℂ) * Gu k m := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun m _ => ?_
        change (Gu k m) * star ((vecToComplex 3 k) m) = (k m : ℂ) * Gu k m
        rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [← hin]
      calc ‖⟪vecToComplex 3 k, Gu k⟫_ℂ‖ ≤ ‖vecToComplex 3 k‖ * ‖Gu k‖ := norm_inner_le_norm _ _
        _ = ‖k‖ * ‖Gu k‖ := by rw [(vecToComplex 3).norm_map]
    by_cases hk : k = 0
    · subst hk
      refine ⟨by simp [φhat]; positivity, fun h1 => by rw [norm_zero] at h1; linarith⟩
    · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hdiv : ‖φhat k‖ ≤ ‖Gu k‖ / ‖k‖ := by
        simp only [φhat, hk, ↓reduceIte, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖k‖)]
        calc ‖∑ m : Fin 3, (k m : ℂ) * Gu k m‖ / ‖k‖ ^ 2
            ≤ (‖k‖ * ‖Gu k‖) / ‖k‖ ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
          _ = ‖Gu k‖ / ‖k‖ := by field_simp [hk_pos.ne']
      refine ⟨?_, fun h1 => hdiv.trans (div_le_self (norm_nonneg _) h1)⟩
      calc ‖φhat k‖ ≤ ‖Gu k‖ / ‖k‖ := hdiv
        _ = (sc * ‖Ghat k‖) / ‖k‖ := by
            simp [Gu, norm_smul, Real.norm_of_nonneg hsc_pos.le]
        _ ≤ (sc * (C0 * ‖k‖)) / ‖k‖ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hGhat_lip k) hsc_pos.le) hk_pos.le
        _ = sc * C0 := by field_simp [hk_pos.ne']
  have hφhat_L2 : MemLp φhat 2 volume := by
    have hmeas : AEStronglyMeasurable φhat volume := by
      have hGu_cont : Continuous Gu := hGhat_cont.const_smul (sc : ℂ)
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite (measurableSet_singleton (0 : Vec3)) measurable_const ?_
      refine ((measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ =>
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) m).continuous).measurable.mul
        ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.comp hGu_cont).measurable)).div
        (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable)
    have hdom_mem : MemLp (fun k : Vec3 =>
        (Metric.ball (0 : Vec3) 1).indicator (fun _ => sc * C0) k + ‖Gu k‖) 2 volume := by
      have h1 : MemLp ((Metric.ball (0 : Vec3) 1).indicator (fun _ : Vec3 => sc * C0)) 2 volume := by
        have hball_fin : volume (Metric.ball (0 : Vec3) 1) < ⊤ := by
          rw [volume_ball_vec3 zero_le_one]; exact ENNReal.ofReal_lt_top
        rw [memLp_two_iff_integrable_sq_norm
          (aestronglyMeasurable_const.indicator Metric.isOpen_ball.measurableSet)]
        have hsq : (fun k : Vec3 => ‖(Metric.ball (0 : Vec3) 1).indicator (fun _ : Vec3 => sc * C0) k‖ ^ 2) =
            (Metric.ball (0 : Vec3) 1).indicator (fun _ : Vec3 => (sc * C0) ^ 2) := by
          ext k
          by_cases hk : k ∈ Metric.ball (0 : Vec3) 1
          · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk,
              Real.norm_of_nonneg (mul_nonneg hsc_pos.le hC0_nn)]
          · simp [Set.indicator_of_notMem hk]
        rw [hsq, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact integrableOn_const hball_fin.ne
      exact h1.add hGu_L2.norm
    refine hdom_mem.mono' hmeas (Eventually.of_forall fun k => ?_)
    by_cases hk : ‖k‖ < 1
    · have hmem : k ∈ Metric.ball (0 : Vec3) 1 := by simpa [Metric.mem_ball] using hk
      rw [Set.indicator_of_mem hmem]
      linarith [(hφhat_bound k).1, norm_nonneg (Gu k)]
    · have hge : 1 ≤ ‖k‖ := not_lt.mp hk
      have hnot : k ∉ Metric.ball (0 : Vec3) 1 := by simpa [Metric.mem_ball] using hk
      rw [Set.indicator_of_notMem hnot, zero_add]
      exact (hφhat_bound k).2 hge
  -- Exact algebraic identity: `i * k_j * φhat k = Gu k j` for ALL `k : Vec3` and `j : Fin 3`.
  have hmul_φhat : ∀ (k : Vec3) (j : Fin 3), (Complex.I * (k j : ℂ)) * φhat k = Gu k j := by
    intro k j
    by_cases hk : k = 0
    · subst hk; simp [φhat, Gu, hGhat_zero]
    · have hk2 : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
      have hsum_eq : (k j : ℂ) * (∑ m : Fin 3, (k m : ℂ) * Gu k m) =
          ((‖k‖ ^ 2 : ℝ) : ℂ) * Gu k j := by
        rw [Finset.mul_sum]
        have hterm : ∀ m : Fin 3, (k j : ℂ) * ((k m : ℂ) * Gu k m) =
            ((k m : ℂ) ^ 2) * Gu k j := fun m => by
          have hcm : (k m : ℂ) * Ghat k j = (k j : ℂ) * Ghat k m :=
            crossVecC_mul_comm_of_eq_zero (hcross_all k) m j
          have hcm' : (k m : ℂ) * Gu k j = (k j : ℂ) * Gu k m := by
            simp only [Gu, PiLp.smul_apply, smul_eq_mul]
            calc (k m : ℂ) * ((sc : ℂ) * Ghat k j)
                = (sc : ℂ) * ((k m : ℂ) * Ghat k j) := by ring
              _ = (sc : ℂ) * ((k j : ℂ) * Ghat k m) := by rw [hcm]
              _ = (k j : ℂ) * ((sc : ℂ) * Ghat k m) := by ring
          calc (k j : ℂ) * ((k m : ℂ) * Gu k m)
              = (k m : ℂ) * ((k j : ℂ) * Gu k m) := by ring
            _ = (k m : ℂ) * ((k m : ℂ) * Gu k j) := by rw [← hcm']
            _ = (k m : ℂ) ^ 2 * Gu k j := by ring
        simp_rw [hterm, ← Finset.sum_mul]
        congr 1
        rw [norm_sq_vec]; push_cast; rfl
      simp only [φhat, hk, ↓reduceIte]
      have hI : Complex.I * (-Complex.I) = 1 := by simp
      calc (Complex.I * (k j : ℂ)) * (-Complex.I * (∑ m : Fin 3, (k m : ℂ) * Gu k m) / ((‖k‖ ^ 2 : ℝ) : ℂ))
          = (Complex.I * (-Complex.I)) * ((k j : ℂ) * (∑ m : Fin 3, (k m : ℂ) * Gu k m)) / ((‖k‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ((‖k‖ ^ 2 : ℝ) : ℂ) * Gu k j / ((‖k‖ ^ 2 : ℝ) : ℂ) := by rw [hI, one_mul, hsum_eq]
        _ = Gu k j := mul_div_cancel_left₀ _ hk2
  -- Inverse unitary Fourier transform `φ_Lp := (physFourierₗᵢ 3).symm φhat_Lp` satisfies `HasWeakGradOn Set.univ φ_Lp G`!
  let φ_Lp : Lp ℂ 2 (volume : Measure Vec3) := (physFourierₗᵢ 3).symm (hφhat_L2.toLp φhat)
  have hwg_univ : HasWeakGradOn Set.univ (φ_Lp : Vec3 → ℂ) G := by
    refine ⟨by simpa using Lp.memLp φ_Lp, by simpa using hG_L2, ?_⟩
    intro ψ hψ hψ_cs _ j
    simp only [Measure.restrict_univ]
    let dψ : Vec3 → ℂ := fun x => (fderiv ℝ ψ x (stdBasis j) : ℂ)
    let ψC : Vec3 → ℂ := fun x => (ψ x : ℂ)
    have hψC_cont : Continuous ψC := Complex.continuous_ofReal.comp hψ.continuous
    have hψC_cs : HasCompactSupport ψC := hψ_cs.comp_left Complex.ofReal_zero
    have hψC_L1 : Integrable ψC volume := hψC_cont.integrable_of_hasCompactSupport hψC_cs
    have hψC_L2 : MemLp ψC 2 volume := hψC_cont.memLp_of_hasCompactSupport hψC_cs
    have hdψ_cont : Continuous dψ :=
      Complex.continuous_ofReal.comp ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hdψ_cs : HasCompactSupport dψ := by
      refine (hψ_cs.fderiv ℝ).mono fun x hx h0 => hx (by simp [dψ, h0])
    have hdψ_L1 : Integrable dψ volume := hdψ_cont.integrable_of_hasCompactSupport hdψ_cs
    have hdψ_L2 : MemLp dψ 2 volume := hdψ_cont.memLp_of_hasCompactSupport hdψ_cs
    have hL : ∫ x : Vec3, dψ x * (φ_Lp : Vec3 → ℂ) x = ⟪hdψ_L2.toLp dψ, φ_Lp⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdψ_L2.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, hx]
      dsimp only [dψ]
      rw [Complex.conj_ofReal, mul_comm]
    have hR : ∫ x : Vec3, ψC x * G x j = ⟪hψC_L2.toLp ψC, (hG_coord_L2 j).toLp (fun x => G x j)⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψC_L2.coeFn_toLp, (hG_coord_L2 j).coeFn_toLp] with x h1 h2
      rw [RCLike.inner_apply, h1, h2]
      dsimp only [ψC]
      rw [Complex.conj_ofReal, mul_comm]
    rw [hL, hR, ← inner_physFourierₗᵢ (hdψ_L2.toLp dψ) φ_Lp,
      ← inner_physFourierₗᵢ (hψC_L2.toLp ψC) ((hG_coord_L2 j).toLp (fun x => G x j))]
    have hφ_inv : physFourierₗᵢ 3 φ_Lp = hφhat_L2.toLp φhat :=
      (physFourierₗᵢ 3).apply_symm_apply _
    rw [hφ_inv, L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [physFourierₗᵢ_eq_physFourierInt_ae hdψ_L1 hdψ_L2,
      hφhat_L2.coeFn_toLp,
      physFourierₗᵢ_eq_physFourierInt_ae hψC_L1 hψC_L2,
      physFourierₗᵢ_eq_physFourierInt_ae (hG_coord_L1 j) (hG_coord_L2 j)] with k h1 h2 h3 h4
    rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, h3, h4]
    have hfd := physFourierInt_fderiv_real_cc hψ hψ_cs k j
    have hGu_j : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (fun x => G x j) k = Gu k j := rfl
    have hsc_eq : (((2 * Real.pi) ^ (-(3 : ℕ) / 2 : ℝ) : ℝ) : ℂ) = (sc : ℂ) := by
      simp [sc]
    change φhat k * starRingEnd ℂ ((sc : ℂ) * physFourierInt dψ k) =
      -((sc : ℂ) * physFourierInt (fun x => G x j) k * starRingEnd ℂ ((sc : ℂ) * physFourierInt ψC k))
    rw [hfd, hGu_j, ← hmul_φhat k j, map_mul, map_mul, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  -- Restrict to `Q`: `g ∈ gradSubspaceOn Q ∩ (gradSubspaceOn Q)ᗮ`, hence `g = 0`.
  have hwg_Q : HasWeakGradOn Q (φ_Lp : Vec3 → ℂ) (g : Vec3 → Vec3C) := by
    have hmono := hwg_univ.mono_open (Set.subset_univ Q)
    refine hmono.congr_ae EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem hQ_meas] with x hx
    exact Set.indicator_of_mem hx (g : Vec3 → Vec3C)
  have hg_mem_grad : g ∈ gradSubspaceOn Q := by
    refine ⟨H1Space.ofHasWeakGradOn hwg_Q, ?_⟩
    apply Lp.ext
    exact hwg_Q.2.1.coeFn_toLp
  have hinner0 : ⟪g, g⟫_ℂ = 0 := hg_orth g hg_mem_grad
  exact inner_self_eq_zero.mp hinner0

/-- **Paper I, Lemma C.1 (`lem:density`, `L²` form)**:
For every open cube `Q = openCubeD c s` (`s > 0`), `{P'_Q (1_Q Π' f) : f ∈ L²(ℝ³; ℂ³)}` is dense
in `Ran P'_Q = (∇ H¹(Q))ᗮ`. -/
theorem paperI_lemma_C_1_density_L2 (c : Vec3) {s : ℝ} (hs : 0 < s)
    {g : VecFieldL2 (openCubeD c s)} (hg : g ∈ (gradSubspaceOn (openCubeD c s))ᗮ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Lp Vec3C 2 (volume : Measure Vec3),
      ‖divFreeProjCube c hs (restrictLp Vec3C (openCubeD c s) (isOpen_openCube c s).measurableSet
        (bandProjR3 f)) - g‖ < ε := by
  let Q : Set Vec3 := openCubeD c s
  have hQ_meas : MeasurableSet Q := (isOpen_openCube c s).measurableSet
  let T : Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] VecFieldL2 Q :=
    (divFreeProjCube c hs).comp ((restrictLp Vec3C Q hQ_meas).comp bandProjR3)
  let K : Submodule ℂ (VecFieldL2 Q) := (LinearMap.range T.toLinearMap).topologicalClosure
  have hK_closed : IsClosed (K : Set (VecFieldL2 Q)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_orth_proj : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  -- Decompose `g = g_K + g_⊥` with `g_K ∈ K` and `g_⊥ ∈ Kᗮ`.
  let gK : VecFieldL2 Q := K.starProjection g
  let gPerp : VecFieldL2 Q := g - gK
  have hgK_mem_orth : gK ∈ (gradSubspaceOn Q)ᗮ := by
    have hsub : (K : Set (VecFieldL2 Q)) ⊆ ((gradSubspaceOn Q)ᗮ : Set (VecFieldL2 Q)) := by
      refine closure_minimal ?_ (Submodule.isClosed_orthogonal _)
      rintro _ ⟨f, rfl⟩
      exact divFreeProjCube_mem_orthogonal c hs _
    exact hsub (Submodule.starProjection_apply_mem K g)
  have hgPerp_orth_grad : gPerp ∈ (gradSubspaceOn Q)ᗮ :=
    Submodule.sub_mem _ hg hgK_mem_orth
  have hgPerp_orth_K : ∀ f : Lp Vec3C 2 (volume : Measure Vec3), ⟪T f, gPerp⟫_ℂ = 0 := fun f => by
    have hTfK : T f ∈ K := Submodule.le_topologicalClosure _ ⟨f, rfl⟩
    exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero g (T f) hTfK)
  have hband0 : bandProjR3 (extZeroLp Vec3C Q hQ_meas gPerp) = 0 := by
    have hzero_all : ∀ f : Lp Vec3C 2 (volume : Measure Vec3),
        ⟪f, bandProjR3 (extZeroLp Vec3C Q hQ_meas gPerp)⟫_ℂ = 0 := fun f => by
      have h1 : ⟪T f, gPerp⟫_ℂ = 0 := hgPerp_orth_K f
      have h2 : ⟪T f, gPerp⟫_ℂ =
          ⟪restrictLp Vec3C Q hQ_meas (bandProjR3 f), gPerp⟫_ℂ := by
        change ⟪divFreeProjCube c hs (restrictLp Vec3C Q hQ_meas (bandProjR3 f)), gPerp⟫_ℂ = _
        rw [inner_divFreeProjCube_eq, divFreeProjCube_eq_self_of_mem c hs hgPerp_orth_grad]
      have h3 : ⟪restrictLp Vec3C Q hQ_meas (bandProjR3 f), gPerp⟫_ℂ =
          ⟪bandProjR3 f, extZeroLp Vec3C Q hQ_meas gPerp⟫_ℂ := by
        have hadj := ContinuousLinearMap.adjoint_inner_right (restrictLp Vec3C Q hQ_meas)
          (bandProjR3 f) gPerp
        rw [restrictLp_adjoint hQ_meas] at hadj
        exact hadj.symm
      have h4 : ⟪bandProjR3 f, extZeroLp Vec3C Q hQ_meas gPerp⟫_ℂ =
          ⟪f, bandProjR3 (extZeroLp Vec3C Q hQ_meas gPerp)⟫_ℂ := by
        have hadj := ContinuousLinearMap.adjoint_inner_right bandProjR3 f
          (extZeroLp Vec3C Q hQ_meas gPerp)
        rw [bandProjR3_adjoint] at hadj
        exact hadj.symm
      rw [← h4, ← h3, ← h2, h1]
    exact inner_self_eq_zero.mp (hzero_all (bandProjR3 (extZeroLp Vec3C Q hQ_meas gPerp)))
  have hgPerp0 : gPerp = 0 := eq_zero_of_bandProjR3_extZeroLp_eq_zero c hs hgPerp_orth_grad hband0
  have hg_in_K : g ∈ K := by
    have : g = gK := sub_eq_zero.mp hgPerp0
    rw [this]
    exact Submodule.starProjection_apply_mem K g
  have hmem_cl : g ∈ closure (LinearMap.range T.toLinearMap : Set (VecFieldL2 Q)) := hg_in_K
  rcases Metric.mem_closure_iff.mp hmem_cl ε hε with ⟨y, ⟨f, rfl⟩, hdist⟩
  rw [dist_eq_norm, norm_sub_rev] at hdist
  exact ⟨f, hdist⟩

/-- Helper: `transverseProjC` commutes with negation of `k` and coordinatewise complex conjugation. -/
private lemma transverseProjC_neg (k : Vec3) (v : Vec3C) :
    transverseProjC (-k) v = transverseProjC k v := by
  by_cases hk : k = 0
  · subst hk; simp [transverseProjC]
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
    unfold transverseProjC
    simp only [hk, hnk, ↓reduceIte, map_neg, inner_neg_left, norm_neg, neg_div, smul_neg, neg_smul, neg_neg]

private lemma transverseProjC_conjVecC (k : Vec3) (v : Vec3C) :
    transverseProjC k (conjVecC v) = conjVecC (transverseProjC k v) := by
  by_cases hk : k = 0
  · subst hk; ext i; simp [transverseProjC, conjVecC]
  · unfold transverseProjC
    simp only [hk, ↓reduceIte]
    have hinner : ⟪vecToComplex 3 k, conjVecC v⟫_ℂ = starRingEnd ℂ ⟪vecToComplex 3 k, v⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, conjVecC_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (starRingEnd ℂ) (v i) * star ((vecToComplex 3 k) i) =
        (starRingEnd ℂ) (v i) * (starRingEnd ℂ) (star ((vecToComplex 3 k) i))
      rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, conjVecC_apply, smul_eq_mul,
      vecToComplex_apply, map_sub, map_mul, map_div₀, Complex.conj_ofReal, hinner]

/-- Helper: complex conjugation of a physics inverse Fourier integral flips the sign of `k`. -/
private lemma conjVecC_vec3PhysFourierInvInt (h : Vec3 → Vec3C) (x : Vec3) :
    conjVecC (vec3PhysFourierInvInt h x) =
      vec3PhysFourierInvInt (fun k => conjVecC (h (-k))) x := by
  ext i
  rw [conjVecC_apply, vec3PhysFourierInvInt_apply, vec3PhysFourierInvInt_apply,
    physFourierInvInt, physFourierInvInt, map_mul, ← integral_conj]
  congr 1
  · simp [map_inv₀, map_pow, map_mul, map_ofNat, Complex.conj_ofReal]
  · have hmp : MeasurePreserving (fun k : Vec3 => -k) volume volume :=
      Measure.measurePreserving_neg volume
    have hch := hmp.integral_comp (Homeomorph.neg Vec3).measurableEmbedding
      (fun k : Vec3 => starRingEnd ℂ (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * h k i))
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [map_mul, ← Complex.exp_conj, inner_neg_left, Complex.ofReal_neg, mul_neg,
      map_neg, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg, conjVecC_apply]

/-- Helper: build the Schwartz inverse physics Fourier transform of any `C_c^∞(ℝ³; ℂ³)` profile. -/
private lemma exists_schwartz_fourierInv_of_compact {H : Vec3 → Vec3C}
    (hH_cd : ContDiff ℝ ∞ H) (hH_cs : HasCompactSupport H) :
    ∃ FS : SchwartzMap Vec3 Vec3C,
      (∀ x : Vec3, FS x = vec3PhysFourierInvInt H x) ∧
      (∀ k : Vec3, vec3PhysFourierInt (FS : Vec3 → Vec3C) k = H k) := by
  let H_scaled : Vec3 → Vec3C := fun ξ => H ((2 * Real.pi) • ξ)
  have hHs_cd : ContDiff ℝ ∞ H_scaled :=
    hH_cd.comp ((contDiff_const (c := (2 * Real.pi : ℝ))).smul contDiff_id)
  have hHs_cs : HasCompactSupport H_scaled := by
    let hsm : Vec3 ≃ₜ Vec3 := Homeomorph.smulOfNeZero (2 * Real.pi) Real.two_pi_pos.ne'
    simpa [H_scaled, Function.comp_def, hsm] using hH_cs.comp_homeomorph hsm
  let HS : SchwartzMap Vec3 Vec3C := hHs_cs.toSchwartzMap hHs_cd
  let FS : SchwartzMap Vec3 Vec3C := 𝓕⁻ HS
  have hFS_eq : ∀ x : Vec3, FS x = vec3PhysFourierInvInt H x := fun x => by
    have hcoe : (FS : Vec3 → Vec3C) x = 𝓕⁻ (HS : Vec3 → Vec3C) x :=
      congrFun (SchwartzMap.fourierInv_coe HS) x
    rw [hcoe]
    ext i
    rw [vec3PhysFourierInvInt_apply, physFourierInvInt_eq_fourierIntegralInv]
    change (𝓕⁻ (HS : Vec3 → Vec3C) x) i = 𝓕⁻ (fun ξ : Vec3 => H ((2 * Real.pi) • ξ) i) x
    rw [Real.fourierInv_eq', Real.fourierInv_eq']
    have hint : Integrable (fun ξ : Vec3 =>
        Complex.exp (2 * Real.pi * (⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • (HS : Vec3 → Vec3C) ξ) volume := by
      refine HS.integrable.norm.mono'
        ((Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.smul
          HS.continuous.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
      rw [norm_smul]
      have h1 : ‖Complex.exp (2 * Real.pi * (⟪ξ, x⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
        have heq : 2 * Real.pi * (⟪ξ, x⟫_ℝ : ℂ) * Complex.I =
            ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    have hcomm := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hint
    simpa [HS, H_scaled, smul_eq_mul] using hcomm.symm
  have hFhat_eq : ∀ k : Vec3, vec3PhysFourierInt (FS : Vec3 → Vec3C) k = H k := fun k => by
    ext i
    rw [vec3PhysFourierInt_apply]
    have hfun : (fun x : Vec3 => (FS : Vec3 → Vec3C) x i) =
        physFourierInvInt (fun q => H q i) := by
      ext x; rw [hFS_eq x, vec3PhysFourierInvInt_apply]
    rw [hfun]
    have hcont_i : Continuous (fun q : Vec3 => H q i) :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hH_cd.continuous
    have hcs_i : HasCompactSupport (fun q : Vec3 => H q i) :=
      hH_cs.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℂ) i))
    have hint_i : Integrable (fun q : Vec3 => H q i) volume :=
      hcont_i.integrable_of_hasCompactSupport hcs_i
    have hinv_int : Integrable (physFourierInvInt (fun q : Vec3 => H q i)) volume := by
      rw [← hfun]
      exact (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp FS.integrable
    exact congrFun (physFourierInt_physFourierInvInt hcont_i hint_i hinv_int) k
  exact ⟨FS, hFS_eq, hFhat_eq⟩

/-- Helper: construct a real band-limited Schwartz field from any `C_c^∞({0 < |k| < π})`
transverse Hermitian-symmetric frequency profile `H_phys : Vec3 → Vec3C`. -/
private lemma exists_schwartz_of_freq_profile {H_phys : Vec3 → Vec3C}
    (hH_cd : ContDiff ℝ ∞ H_phys) (hH_cs : HasCompactSupport H_phys)
    (hH_supp : tsupport H_phys ⊆ {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ < Real.pi})
    (hH_tr : ∀ k : Vec3, transverseProjC k (H_phys k) = H_phys k)
    (hH_herm : ∀ k : Vec3, conjVecC (H_phys (-k)) = H_phys k) :
    ∃ B : SchwartzMap Vec3 Vec3,
      IsBandLimitedSchwartzField B ∧
      (∀ x : Vec3, vecToComplex 3 (B x) = vec3PhysFourierInvInt H_phys x) ∧
      (∀ k : Vec3, vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) k = H_phys k) := by
  obtain ⟨BCS, hBCS_eq, hBChat⟩ := exists_schwartz_fourierInv_of_compact hH_cd hH_cs
  let BS : SchwartzMap Vec3 Vec3 := BCS.postcompCLM reVecCCLM
  have hBCS_real : ∀ x : Vec3, conjVecC (BCS x) = BCS x := fun x => by
    rw [hBCS_eq x, conjVecC_vec3PhysFourierInvInt]
    congr 1; funext k; exact hH_herm k
  have hBS_eq : ∀ x : Vec3, vecToComplex 3 (BS x) = vec3PhysFourierInvInt H_phys x := fun x => by
    have h1 : BS x = reVecC (BCS x) := SchwartzMap.postcompCLM_apply reVecCCLM BCS x
    rw [h1, vecToComplex_reVecC_of_conj_eq (hBCS_real x), hBCS_eq x]
  have hBhat_eq : ∀ k : Vec3, vec3PhysFourierInt (fun x => vecToComplex 3 (BS x)) k = H_phys k := fun k => by
    have hfun : (fun x : Vec3 => vecToComplex 3 (BS x)) = (BCS : Vec3 → Vec3C) := by
      ext x i; rw [hBS_eq x, hBCS_eq x]
    rw [hfun]; exact hBChat k
  have hBhat_fun : vec3PhysFourierInt (fun x => vecToComplex 3 (BS x)) = H_phys :=
    funext hBhat_eq
  refine ⟨BS, ?_, hBS_eq, hBhat_eq⟩
  dsimp only [IsBandLimitedSchwartzField]
  rw [hBhat_fun]
  exact ⟨hH_cd, hH_cs, hH_supp, hH_tr⟩

/-- A band-limited Schwartz field `B` is fixed by the full-space band projection `Π' = bandProjR3`. -/
lemma IsBandLimitedSchwartzField.bandProjR3_eq {B : SchwartzMap Vec3 Vec3}
    (hB : IsBandLimitedSchwartzField B) :
    let BC : Vec3 → Vec3C := fun x => vecToComplex 3 (B x)
    have hBC_L2 : MemLp BC 2 volume := memLp_vecToComplex_of_memLp (B.memLp 2 volume)
    bandProjR3 (hBC_L2.toLp BC) = hBC_L2.toLp BC := by
  intro BC hBC_L2
  have hBC_L1 : Integrable BC volume :=
    (vecToComplex 3).toContinuousLinearMap.integrable_comp (B.integrable)
  have hf_ae := vec3PhysFourierₗᵢ_eq_int_ae hBC_L1 hBC_L2
  have hmom : momBandProjR3 (vec3PhysFourierₗᵢ (hBC_L2.toLp BC)) =
      vec3PhysFourierₗᵢ (hBC_L2.toLp BC) := by
    apply Lp.ext
    filter_upwards [momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ (hBC_L2.toLp BC)), hf_ae] with k hm hf
    rw [hm, hf]
    by_cases hk : ‖k‖ < Real.pi
    · have htr : transverseProjC k (vec3PhysFourierInt BC k) = vec3PhysFourierInt BC k := hB.2.2.2 k
      simp only [hk, ↓reduceIte, transverseProjC_smul, htr]
    · simp only [hk, ↓reduceIte]
      have h0 : vec3PhysFourierInt BC k = 0 := by
        by_contra hne
        have hmem := hB.2.2.1 (subset_tsupport _ hne)
        exact hk hmem.2
      rw [h0, smul_zero]
  change vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ (hBC_L2.toLp BC))) = hBC_L2.toLp BC
  rw [hmom, vec3PhysFourierₗᵢ.symm_apply_apply]

/-- Helper for Lemma C.1: approximate any `h₀ = momBandProjR3 f` in `L²(ℝ³; ℂ³)` by a smooth,
compactly supported transverse profile `hTr ∈ C_c^∞({δ ≤ ‖k‖ ≤ π - δ})`. -/
private lemma exists_smooth_transverse_annulus_approx
    (f0 : Lp Vec3C 2 (volume : Measure Vec3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hTr : Vec3 → Vec3C) (δ : ℝ) (hTr_L2 : MemLp hTr 2 volume),
      0 < δ ∧
      ContDiff ℝ ∞ hTr ∧
      HasCompactSupport hTr ∧
      (∀ k : Vec3, hTr k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ) ∧
      (∀ k : Vec3, transverseProjC k (hTr k) = hTr k) ∧
      ‖hTr_L2.toLp hTr - momBandProjR3 (vec3PhysFourierₗᵢ f0)‖ < ε / 2 := by
  let h0 : Lp Vec3C 2 (volume : Measure Vec3) := momBandProjR3 (vec3PhysFourierₗᵢ f0)
  have h0_ae : ∀ᵐ k ∂(volume : Measure Vec3),
      (‖k‖ < Real.pi → transverseProjC k ((h0 : Vec3 → Vec3C) k) = (h0 : Vec3 → Vec3C) k) ∧
      (Real.pi ≤ ‖k‖ → (h0 : Vec3 → Vec3C) k = 0) := by
    filter_upwards [momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ f0)] with k hk
    rw [hk]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · simp only [hlt, ↓reduceIte, transverseProjC_idempotent]
    · simp only [not_lt.mpr hge, ↓reduceIte]
  let A : ℕ → Set Vec3 := fun n =>
    {k : Vec3 | 1 / ((n : ℝ) + 2) < ‖k‖ ∧ ‖k‖ < Real.pi - 1 / ((n : ℝ) + 2)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  let hAnn : ℕ → Vec3 → Vec3C := fun n => (A n).indicator (h0 : Vec3 → Vec3C)
  have hAnn_lim : Tendsto (fun n : ℕ => ∫ k : Vec3, ‖hAnn n k - (h0 : Vec3 → Vec3C) k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0_int : Integrable (fun k : Vec3 => ‖(h0 : Vec3 → Vec3C) k‖ ^ 2) volume :=
      (Lp.memLp h0).norm.integrable_sq
    have hbound : ∀ n : ℕ, ∀ᵐ k ∂(volume : Measure Vec3),
        ‖‖hAnn n k - (h0 : Vec3 → Vec3C) k‖ ^ 2‖ ≤ ‖(h0 : Vec3 → Vec3C) k‖ ^ 2 := fun n =>
      Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hk : k ∈ A n
        · simp [hAnn, Set.indicator_of_mem hk]; positivity
        · simp [hAnn, Set.indicator_of_notMem hk]
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun k : Vec3 => ‖hAnn n k - (h0 : Vec3 → Vec3C) k‖ ^ 2)
        volume := fun n =>
      (((Lp.aestronglyMeasurable h0).indicator (hA_meas n)).sub
        (Lp.aestronglyMeasurable h0)).norm.pow 2
    have hpt : ∀ᵐ k ∂(volume : Measure Vec3),
        Tendsto (fun n : ℕ => ‖hAnn n k - (h0 : Vec3 → Vec3C) k‖ ^ 2) atTop (𝓝 0) := by
      have hne0 : ∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [h0_ae, hne0] with k ⟨_, hge0⟩ hkne
      by_cases hlt : ‖k‖ < Real.pi
      · have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hkne
        have hgap : 0 < min ‖k‖ (Real.pi - ‖k‖) := lt_min hkpos (sub_pos.mpr hlt)
        have hev : ∀ᶠ n : ℕ in atTop, k ∈ A n := by
          have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
            dsimp only [Function.comp_apply]; push_cast; ring
          filter_upwards [ht.eventually (gt_mem_nhds hgap)] with n hn
          exact ⟨lt_of_lt_of_le hn (min_le_left _ _),
            by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        simp [hAnn, Set.indicator_of_mem hn]
      · have hz : (h0 : Vec3 → Vec3C) k = 0 := hge0 (not_lt.mp hlt)
        refine tendsto_const_nhds.congr fun n => ?_
        by_cases hk : k ∈ A n <;> simp [hAnn, hk, hz]
    simpa using tendsto_integral_of_dominated_convergence (fun k => ‖(h0 : Vec3 → Vec3C) k‖ ^ 2)
      hmeas h0_int hbound hpt
  have hε4_pos : 0 < (ε / 4) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hAnn_lim ((ε / 4) ^ 2) hε4_pos)
  let δ0 : ℝ := 1 / ((N : ℝ) + 2)
  have hδ0_pos : 0 < δ0 := by dsimp only [δ0]; positivity
  have hAnn_err : ∫ k : Vec3, ‖hAnn N k - (h0 : Vec3 → Vec3C) k‖ ^ 2 < (ε / 4) ^ 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  have hAnn_L2 : MemLp (hAnn N) 2 volume := (Lp.memLp h0).indicator (hA_meas N).nullMeasurableSet
  have htrans := tendsto_integral_norm_sub_translate_sq hAnn_L2
  rcases Metric.tendsto_nhds_nhds.mp htrans ((ε / 4) ^ 2) hε4_pos with ⟨ηm, hηm_pos, hηm⟩
  let rm : ℝ := min (δ0 / 4) (ηm / 2)
  have hrm_pos : 0 < rm := lt_min (by positivity) (half_pos hηm_pos)
  have hrm_lt_δ : rm < δ0 / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hrm_trans : ∀ y : Vec3, ‖y‖ ≤ rm →
      ∫ k : Vec3, ‖hAnn N (k - y) - hAnn N k‖ ^ 2 ≤ (ε / 4) ^ 2 := fun y hy => by
    have hyη : dist y 0 < ηm := by
      rw [dist_zero_right]
      exact hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hηm_pos))
    have hlt := hηm hyη
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
    exact hlt.le
  let hMol : Vec3 → Vec3C := mollify rm hrm_pos (hAnn N)
  have hMol_cd : ContDiff ℝ ∞ hMol := mollify_contDiff hrm_pos (hAnn_L2.locallyIntegrable one_le_two)
  obtain ⟨hMol_L2, hMol_err⟩ := mollify_memLp_and_error_bound hrm_pos hAnn_L2 (le_of_lt hε4_pos) hrm_trans
  have hMol_supp : ∀ k : Vec3, hMol k ≠ 0 → δ0 / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ0 / 2 := by
    intro k hne
    by_contra hnot
    apply hne
    dsimp only [hMol]
    rw [mollify_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : (stdBump 3 hrm_pos).normed volume y = 0
    · simp [hy]
    · have hy_le : ‖y‖ ≤ rm := by
        have hmem := subset_tsupport _ hy
        rw [(stdBump 3 hrm_pos).tsupport_normed_eq] at hmem
        simpa [Metric.mem_closedBall, dist_zero_right, stdBump] using hmem
      have hky_not : k - y ∉ A N := by
        intro hmem
        have h1 : δ0 < ‖k - y‖ := hmem.1
        have h2 : ‖k - y‖ < Real.pi - δ0 := hmem.2
        have hlo : δ0 / 2 ≤ ‖k‖ := by
          have := norm_sub_le k y; linarith
        have hhi : ‖k‖ ≤ Real.pi - δ0 / 2 := by
          have := norm_sub_le (k - y) (-y)
          simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
          linarith
        exact hnot ⟨hlo, hhi⟩
      simp [hAnn, Set.indicator_of_notMem hky_not]
  let hTr : Vec3 → Vec3C := fun k => transverseProjC k (hMol k)
  have hTr_supp : ∀ k : Vec3, hTr k ≠ 0 → δ0 / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ0 / 2 := fun k hne =>
    hMol_supp k (fun h0 => hne (by simp [hTr, h0, transverseProjC]))
  have hTr_cd : ContDiff ℝ ∞ hTr := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k = 0
    · subst hk
      have hev : hTr =ᶠ[𝓝 (0 : Vec3)] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : Vec3) (half_pos hδ0_pos)] with q hq
        rw [Metric.mem_ball, dist_zero_right] at hq
        by_contra hne
        exact not_le.mpr hq (hTr_supp q hne).1
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hopen : IsOpen ({q : Vec3 | q ≠ 0}) := isOpen_ne
      have hev : hTr =ᶠ[𝓝 k] fun q : Vec3 =>
          hMol q - ((⟪vecToComplex 3 q, hMol q⟫_ℂ * (((‖q‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) • vecToComplex 3 q) := by
        filter_upwards [hopen.mem_nhds hk] with q hq
        simp [hTr, transverseProjC, hq, div_eq_mul_inv, Complex.ofReal_inv]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hcd_v : ContDiff ℝ ∞ (fun q : Vec3 => vecToComplex 3 q) :=
        (vecToComplex 3).toContinuousLinearMap.contDiff
      have hcd_in : ContDiff ℝ ∞ (fun q : Vec3 => ⟪vecToComplex 3 q, hMol q⟫_ℂ) :=
        hcd_v.inner ℂ hMol_cd
      have hcd_sq : ContDiff ℝ ∞ (fun q : Vec3 => ‖q‖ ^ 2) := by
        have h : ContDiff ℝ ∞ (fun q : Vec3 => ⟪q, q⟫_ℝ) :=
          contDiff_id.inner ℝ (contDiff_id : ContDiff ℝ ∞ fun q : Vec3 => q)
        convert h using 1
        ext q; exact (real_inner_self_eq_norm_sq q).symm
      have hcd_inv_real : ContDiffAt ℝ ∞ (fun q : Vec3 => (‖q‖ ^ 2)⁻¹) k :=
        hcd_sq.contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
      have hcd_inv_C : ContDiffAt ℝ ∞ (fun q : Vec3 => (((‖q‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) k :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp k hcd_inv_real
      have hcd_coeff : ContDiffAt ℝ ∞
          (fun q : Vec3 => ⟪vecToComplex 3 q, hMol q⟫_ℂ * (((‖q‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) k :=
        hcd_in.contDiffAt.mul hcd_inv_C
      have hcd_sm : ContDiffAt ℝ ∞
          (fun q : Vec3 => (⟪vecToComplex 3 q, hMol q⟫_ℂ * (((‖q‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) • vecToComplex 3 q) k :=
        hcd_coeff.smul hcd_v.contDiffAt
      exact hMol_cd.contDiffAt.sub hcd_sm
  have hTr_cs : HasCompactSupport hTr := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) Real.pi) ?_
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [(hTr_supp k (Function.mem_support.mp hk)).2]
  have hTr_L2 : MemLp hTr 2 volume := hTr_cd.continuous.memLp_of_hasCompactSupport hTr_cs
  have hTr_err_norm : ‖hTr_L2.toLp hTr - h0‖ < ε / 2 := by
    have htr_le : ∫ k : Vec3, ‖hTr k - (h0 : Vec3 → Vec3C) k‖ ^ 2 ≤
        ∫ k : Vec3, ‖hMol k - (h0 : Vec3 → Vec3C) k‖ ^ 2 := by
      refine integral_mono_ae ((hTr_L2.sub (Lp.memLp h0)).norm.integrable_sq)
        ((hMol_L2.sub (Lp.memLp h0)).norm.integrable_sq) ?_
      filter_upwards [h0_ae] with k ⟨hfix, hge0⟩
      by_cases hlt : ‖k‖ < Real.pi
      · have heq : hTr k - (h0 : Vec3 → Vec3C) k = transverseProjC k (hMol k - (h0 : Vec3 → Vec3C) k) := by
          dsimp only [hTr]
          conv_lhs => rw [← hfix hlt]
          have h1 := transverseProjC_add k (hMol k) (-(h0 : Vec3 → Vec3C) k)
          have h2 : transverseProjC k (-(h0 : Vec3 → Vec3C) k) = -transverseProjC k ((h0 : Vec3 → Vec3C) k) := by
            rw [show -(h0 : Vec3 → Vec3C) k = (-1 : ℂ) • (h0 : Vec3 → Vec3C) k by simp,
              transverseProjC_smul]; simp
          rw [sub_eq_add_neg, sub_eq_add_neg, h1, h2]
        rw [heq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
      · have hz : (h0 : Vec3 → Vec3C) k = 0 := hge0 (not_lt.mp hlt)
        rw [hz, sub_zero, sub_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
    have hnorm_tri : ‖hMol_L2.toLp hMol - h0‖ < ε / 2 := by
      have h1 : ‖hMol_L2.toLp hMol - hAnn_L2.toLp (hAnn N)‖ ≤ ε / 4 := by
        have hsq : ‖hMol_L2.toLp hMol - hAnn_L2.toLp (hAnn N)‖ ^ 2 =
            ∫ k : Vec3, ‖hMol k - hAnn N k‖ ^ 2 := by
          rw [norm_sq_Lp_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hMol_L2.toLp hMol) (hAnn_L2.toLp (hAnn N)),
            hMol_L2.coeFn_toLp, hAnn_L2.coeFn_toLp] with k ha hb hc
          rw [ha, Pi.sub_apply, hb, hc]
        have := hsq.le.trans hMol_err
        nlinarith [norm_nonneg (hMol_L2.toLp hMol - hAnn_L2.toLp (hAnn N))]
      have h2 : ‖hAnn_L2.toLp (hAnn N) - h0‖ < ε / 4 := by
        have hsq : ‖hAnn_L2.toLp (hAnn N) - h0‖ ^ 2 =
            ∫ k : Vec3, ‖hAnn N k - (h0 : Vec3 → Vec3C) k‖ ^ 2 := by
          rw [norm_sq_Lp_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hAnn_L2.toLp (hAnn N)) h0,
            hAnn_L2.coeFn_toLp] with k ha hb
          rw [ha, Pi.sub_apply, hb]
        rw [← hsq] at hAnn_err
        nlinarith [norm_nonneg (hAnn_L2.toLp (hAnn N) - h0)]
      calc ‖hMol_L2.toLp hMol - h0‖
          ≤ ‖hMol_L2.toLp hMol - hAnn_L2.toLp (hAnn N)‖ + ‖hAnn_L2.toLp (hAnn N) - h0‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt h1 h2
        _ = ε / 2 := by ring
    have hsq_tr : ‖hTr_L2.toLp hTr - h0‖ ^ 2 ≤ ‖hMol_L2.toLp hMol - h0‖ ^ 2 := by
      have h1 : ‖hTr_L2.toLp hTr - h0‖ ^ 2 = ∫ k : Vec3, ‖hTr k - (h0 : Vec3 → Vec3C) k‖ ^ 2 := by
        rw [norm_sq_Lp_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hTr_L2.toLp hTr) h0, hTr_L2.coeFn_toLp] with k ha hb
        rw [ha, Pi.sub_apply, hb]
      have h2 : ‖hMol_L2.toLp hMol - h0‖ ^ 2 = ∫ k : Vec3, ‖hMol k - (h0 : Vec3 → Vec3C) k‖ ^ 2 := by
        rw [norm_sq_Lp_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hMol_L2.toLp hMol) h0, hMol_L2.coeFn_toLp] with k ha hb
        rw [ha, Pi.sub_apply, hb]
      rw [h1, h2]; exact htr_le
    exact lt_of_le_of_lt (le_of_sq_le_sq hsq_tr (norm_nonneg _)) hnorm_tri
  exact ⟨hTr, δ0 / 2, hTr_L2, half_pos hδ0_pos, hTr_cd, hTr_cs, hTr_supp,
    fun k => transverseProjC_idempotent k (hMol k), hTr_err_norm⟩

/-- Helper: Hermitian averaging commutes with `vec3PhysFourierInvInt` for `C_c^∞` profiles. -/
private lemma vec3PhysFourierInvInt_hermitian_avg {H : Vec3 → Vec3C}
    (hH_cd : ContDiff ℝ ∞ H) (hH_cs : HasCompactSupport H) (x : Vec3) :
    vec3PhysFourierInvInt (fun k => ((2 : ℂ)⁻¹) • (H k + conjVecC (H (-k)))) x =
      ((2 : ℂ)⁻¹) • (vec3PhysFourierInvInt H x + conjVecC (vec3PhysFourierInvInt H x)) := by
  rw [conjVecC_vec3PhysFourierInvInt]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vec3PhysFourierInvInt_apply,
    physFourierInvInt]
  have hint1 : Integrable (fun k : Vec3 =>
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * H k i) volume := by
    have hcont : Continuous (fun k : Vec3 =>
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * H k i) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hH_cd.continuous)
    have hcs1 : HasCompactSupport (fun k : Vec3 => H k i) :=
      hH_cs.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℂ) i))
    exact hcont.integrable_of_hasCompactSupport hcs1.mul_left
  have hint2 : Integrable (fun k : Vec3 =>
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * conjVecC (H (-k)) i) volume := by
    have hcont : Continuous (fun k : Vec3 =>
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * conjVecC (H (-k)) i) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
          (continuous_conjVecC_vec3.comp (hH_cd.continuous.comp continuous_neg)))
    have hcs2 : HasCompactSupport (fun k : Vec3 => conjVecC (H (-k)) i) := by
      have hneg : HasCompactSupport (fun k : Vec3 => H (-k)) := by
        simpa [Function.comp_def] using hH_cs.comp_homeomorph (Homeomorph.neg Vec3)
      refine hneg.mono fun k hk => ?_
      rw [Function.mem_support] at hk ⊢
      intro h0
      exact hk (by rw [h0, conjVecC_zero_vec3]; rfl)
    exact hcont.integrable_of_hasCompactSupport hcs2.mul_left
  have hpt : (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 : ℂ)⁻¹ * (H k i + conjVecC (H (-k)) i))) =
      fun k : Vec3 => ((2 : ℂ)⁻¹) * (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * H k i +
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * conjVecC (H (-k)) i) := by
    ext k; ring
  rw [hpt, integral_const_mul, integral_add hint1 hint2]
  ring

/-- Helper: `conjVecFieldL2` is an isometric involution on `VecFieldL2 Ω`. -/
private lemma norm_conjVecFieldL2 {Ω : Set Vec3} (d : VecFieldL2 Ω) :
    ‖conjVecFieldL2 d‖ = ‖d‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [conjVecFieldL2_coeFn d] with x hx
  rw [hx, norm_sq_vecC, norm_sq_vecC]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [conjVecC]

private lemma half_smul_add_sub {E : Type*} [AddCommGroup E] [Module ℂ E] (a b g : E) :
    ((2 : ℂ)⁻¹) • (a + b) - g = ((2 : ℂ)⁻¹) • ((a - g) + (b - g)) := by
  rw [smul_add, smul_add, smul_sub, smul_sub]
  have h2 : ((2 : ℂ)⁻¹) • g + ((2 : ℂ)⁻¹) • g = g := by
    rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  calc ((2 : ℂ)⁻¹) • a + ((2 : ℂ)⁻¹) • b - g
      = ((2 : ℂ)⁻¹) • a + ((2 : ℂ)⁻¹) • b - (((2 : ℂ)⁻¹) • g + ((2 : ℂ)⁻¹) • g) := by rw [h2]
    _ = ((2 : ℂ)⁻¹) • a - ((2 : ℂ)⁻¹) • g + (((2 : ℂ)⁻¹) • b - ((2 : ℂ)⁻¹) • g) := by abel

private lemma vec3PhysFourierₗᵢ_schwartz_eq {FtrS : SchwartzMap Vec3 Vec3C} {hTr : Vec3 → Vec3C}
    (hTr_L2 : MemLp hTr 2 volume)
    (hhat : ∀ k : Vec3, vec3PhysFourierInt (FtrS : Vec3 → Vec3C) k =
      ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) • hTr k) :
    vec3PhysFourierₗᵢ (FtrS.toLp 2 volume) = hTr_L2.toLp hTr := by
  have hEqLp : FtrS.toLp 2 volume = (FtrS.memLp 2 volume).toLp FtrS := by
    apply Lp.ext
    filter_upwards [FtrS.coeFn_toLp 2 volume, (FtrS.memLp 2 volume).coeFn_toLp] with x ha hb
    rw [ha, hb]
  rw [hEqLp]
  apply Lp.ext
  have h1 := vec3PhysFourierₗᵢ_eq_int_ae FtrS.integrable (FtrS.memLp 2 volume)
  filter_upwards [h1, hTr_L2.coeFn_toLp] with k hk1 hk2
  rw [hk1, hhat k, hk2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos]
  have h0 : -(3 : ℝ) / 2 + (3 : ℝ) / 2 = 0 := by ring
  rw [h0, Real.rpow_zero, Complex.ofReal_one, one_smul]

private def hermAvg (H : Vec3 → Vec3C) (k : Vec3) : Vec3C :=
  ((2 : ℂ)⁻¹) • (H k + conjVecC (H (-k)))

private lemma hermitian_symm_profile_props {Htr : Vec3 → Vec3C} {δ : ℝ}
    (hδ_pos : 0 < δ) (hHtr_cd : ContDiff ℝ ∞ Htr)
    (hHtr_supp : ∀ k : Vec3, Htr k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ)
    (hHtr_idem : ∀ k : Vec3, transverseProjC k (Htr k) = Htr k) :
    ContDiff ℝ ∞ (hermAvg Htr) ∧
    HasCompactSupport (hermAvg Htr) ∧
    tsupport (hermAvg Htr) ⊆ {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ < Real.pi} ∧
    (∀ k : Vec3, hermAvg Htr k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ) ∧
    (∀ k : Vec3, transverseProjC k (hermAvg Htr k) = hermAvg Htr k) ∧
    (∀ k : Vec3, conjVecC (hermAvg Htr (-k)) = hermAvg Htr k) := by
  have hH_cd : ContDiff ℝ ∞ (hermAvg Htr) :=
    contDiff_const_smul_vec3C ((2 : ℂ)⁻¹)
      (hHtr_cd.add (contDiff_conjVecC_vec3.comp (hHtr_cd.comp contDiff_neg)))
  have hH_supp_strict : ∀ k : Vec3, hermAvg Htr k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ := by
    intro k hne
    have hne' : Htr k + conjVecC (Htr (-k)) ≠ 0 := fun h0 => by
      dsimp only [hermAvg] at hne; exact hne (by rw [h0, smul_zero])
    by_cases h1 : Htr k ≠ 0
    · exact hHtr_supp k h1
    · push Not at h1
      have h2 : Htr (-k) ≠ 0 := fun h0 => by
        apply hne'; rw [h1, h0, zero_add]; exact conjVecC_zero_vec3
      simpa [norm_neg] using hHtr_supp (-k) h2
  have hH_cs : HasCompactSupport (hermAvg Htr) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) Real.pi) ?_
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [(hH_supp_strict k (Function.mem_support.mp hk)).2]
  have hH_supp : tsupport (hermAvg Htr) ⊆ {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ < Real.pi} := by
    have hcl : IsClosed {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hsub : tsupport (hermAvg Htr) ⊆ {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ} :=
      closure_minimal (fun k hk => hH_supp_strict k (Function.mem_support.mp hk)) hcl
    intro k hk; have h := hsub hk; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hH_tr : ∀ k : Vec3, transverseProjC k (hermAvg Htr k) = hermAvg Htr k := fun k => by
    dsimp only [hermAvg]
    rw [transverseProjC_smul, transverseProjC_add, transverseProjC_conjVecC,
      ← transverseProjC_neg k (Htr (-k)), hHtr_idem k, hHtr_idem (-k)]
  have hH_herm : ∀ k : Vec3, conjVecC (hermAvg Htr (-k)) = hermAvg Htr k := fun k => by
    ext i
    dsimp only [hermAvg]
    simp only [PiLp.smul_apply, PiLp.add_apply, conjVecC_apply, smul_eq_mul,
      map_mul, map_add, map_inv₀, map_ofNat, neg_neg, starRingEnd_self_apply]
    ring
  exact ⟨hH_cd, hH_cs, hH_supp, hH_supp_strict, hH_tr, hH_herm⟩

/-- Helper for Lemma C.1: given a smooth transverse compactly supported profile `hTr` on
`{δ ≤ ‖k‖ ≤ π - δ}`, produce the real band-limited Schwartz field `BS` and its un-symmetrized
complex Schwartz lift `FtrS` with `vecToComplex 3 (BS x) = (1/2) • (FtrS x + conj (FtrS x))`
and `vec3PhysFourierₗᵢ FtrS = hTr`. -/
private lemma schwartz_hermitian_approx_of_profile {hTr : Vec3 → Vec3C} {δ : ℝ}
    (hTr_L2 : MemLp hTr 2 volume) (hδ_pos : 0 < δ)
    (hTr_cd : ContDiff ℝ ∞ hTr) (hTr_cs : HasCompactSupport hTr)
    (hTr_supp : ∀ k : Vec3, hTr k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ)
    (hTr_idem : ∀ k : Vec3, transverseProjC k (hTr k) = hTr k) :
    ∃ (BS : SchwartzMap Vec3 Vec3) (FtrS : SchwartzMap Vec3 Vec3C),
      IsBandLimitedSchwartzField BS ∧
      (∀ k : Vec3, vec3PhysFourierInt (fun x => vecToComplex 3 (BS x)) k ≠ 0 →
        δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ) ∧
      (∀ x : Vec3, vecToComplex 3 (BS x) =
        vec3PhysFourierInvInt (vec3PhysFourierInt (fun y => vecToComplex 3 (BS y))) x) ∧
      (∀ x : Vec3, vecToComplex 3 (BS x) = ((2 : ℂ)⁻¹) • (FtrS x + conjVecC (FtrS x))) ∧
      vec3PhysFourierₗᵢ (FtrS.toLp 2 volume) = hTr_L2.toLp hTr := by
  let Htr : Vec3 → Vec3C := fun k => ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) • hTr k
  have hHtr_cd : ContDiff ℝ ∞ Htr :=
    contDiff_const_smul_vec3C ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) hTr_cd
  have hHtr_cs : HasCompactSupport Htr := by
    refine hTr_cs.mono fun k hk => ?_
    rw [Function.mem_support] at hk ⊢
    exact fun h0 => hk (by dsimp only [Htr]; rw [h0, smul_zero])
  have hHtr_supp : ∀ k : Vec3, Htr k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ := fun k hne =>
    hTr_supp k (fun h => hne (by dsimp only [Htr]; rw [h, smul_zero]))
  have hHtr_idem : ∀ k : Vec3, transverseProjC k (Htr k) = Htr k := fun k => by
    dsimp only [Htr]; rw [transverseProjC_smul, hTr_idem k]
  obtain ⟨hH_cd, hH_cs, hH_supp, hH_supp_strict, hH_tr, hH_herm⟩ :=
    hermitian_symm_profile_props hδ_pos hHtr_cd hHtr_supp hHtr_idem
  obtain ⟨BS, hBS_bl, hBS_inv, hBS_hat⟩ :=
    exists_schwartz_of_freq_profile hH_cd hH_cs hH_supp hH_tr hH_herm
  obtain ⟨FtrS, hFtr_eq, hFtr_hat⟩ := exists_schwartz_fourierInv_of_compact hHtr_cd hHtr_cs
  have hBS_avg : ∀ x : Vec3,
      vecToComplex 3 (BS x) = ((2 : ℂ)⁻¹) • (FtrS x + conjVecC (FtrS x)) := fun x => by
    rw [hBS_inv x, hFtr_eq x]
    exact vec3PhysFourierInvInt_hermitian_avg hHtr_cd hHtr_cs x
  have hFtr_fourier : vec3PhysFourierₗᵢ (FtrS.toLp 2 volume) = hTr_L2.toLp hTr :=
    vec3PhysFourierₗᵢ_schwartz_eq hTr_L2 hFtr_hat
  refine ⟨BS, FtrS, hBS_bl, fun k hk => ?_, fun x => ?_, hBS_avg, hFtr_fourier⟩
  · rw [hBS_hat k] at hk; exact hH_supp_strict k hk
  · rw [hBS_inv x]; congr 1; funext k; exact (hBS_hat k).symm

/-- **Paper I, Lemma C.1 (`lem:density`, real Schwartz `C_c^∞({0 < |k| < π})` form)**:
For every open cube `Q = openCubeD c s` (`s > 0`), real `g ∈ Ran P'_Q` (`conjVecFieldL2 g = g`),
and `ε > 0`, there exists a real band-limited Schwartz field `B : 𝓢(ℝ³, ℝ³)` with
`B̂ ∈ C_c^∞({0 < |k| < π})` transverse (and `∃ δ > 0`, supported in `{δ ≤ ‖k‖ ≤ π - δ}`)
such that `‖P'_Q (1_Q B) - g‖_{L²(Q)} < ε`. -/
theorem paperI_lemma_C_1_density_schwartz (c : Vec3) {s : ℝ} (hs : 0 < s)
    {g : VecFieldL2 (openCubeD c s)}
    (hg : g ∈ (gradSubspaceOn (openCubeD c s))ᗮ)
    (hg_real : conjVecFieldL2 g = g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : SchwartzMap Vec3 Vec3,
      IsBandLimitedSchwartzField B ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ k : Vec3,
        vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) k ≠ 0 →
          δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ) ∧
      (∀ x : Vec3, vecToComplex 3 (B x) =
        vec3PhysFourierInvInt (vec3PhysFourierInt (fun y => vecToComplex 3 (B y))) x) ∧
      ‖divFreeProjCube c hs (realFieldToL2 ((B.memLp 2 volume).restrict (openCubeD c s))) - g‖ < ε := by
  let Q : Set Vec3 := openCubeD c s
  have hQ_meas : MeasurableSet Q := (isOpen_openCube c s).measurableSet
  obtain ⟨f0, hf0⟩ := paperI_lemma_C_1_density_L2 c hs hg (show 0 < ε / 4 by linarith)
  let h0 : Lp Vec3C 2 (volume : Measure Vec3) := momBandProjR3 (vec3PhysFourierₗᵢ f0)
  obtain ⟨hTr, δ, hTr_L2, hδ_pos, hTr_cd, hTr_cs, hTr_supp, hTr_idem, hTr_err_norm⟩ :=
    exists_smooth_transverse_annulus_approx f0 hε
  obtain ⟨BS, FtrS, hBS_bl, hBS_supp, hBS_inv, hBS_avg, hFtr_fourier⟩ :=
    schwartz_hermitian_approx_of_profile hTr_L2 hδ_pos hTr_cd hTr_cs hTr_supp hTr_idem
  let FtrQ : VecFieldL2 Q := restrictLp Vec3C Q hQ_meas (FtrS.toLp 2 volume)
  have hFtrQ_err : ‖divFreeProjCube c hs FtrQ - g‖ < ε := by
    have h1 : ‖divFreeProjCube c hs FtrQ -
        divFreeProjCube c hs (restrictLp Vec3C Q hQ_meas (bandProjR3 f0))‖ ≤
        ‖FtrS.toLp 2 volume - bandProjR3 f0‖ := by
      rw [← map_sub]
      calc ‖divFreeProjCube c hs (FtrQ - restrictLp Vec3C Q hQ_meas (bandProjR3 f0))‖
          ≤ ‖FtrQ - restrictLp Vec3C Q hQ_meas (bandProjR3 f0)‖ := norm_divFreeProjCube_le c hs _
        _ = ‖restrictLp Vec3C Q hQ_meas (FtrS.toLp 2 volume - bandProjR3 f0)‖ := by rw [map_sub]
        _ ≤ ‖FtrS.toLp 2 volume - bandProjR3 f0‖ := by
            have := ContinuousLinearMap.le_opNorm (restrictLp Vec3C Q hQ_meas)
              (FtrS.toLp 2 volume - bandProjR3 f0)
            have hop : ‖restrictLp Vec3C Q hQ_meas‖ ≤ 1 :=
              LinearMap.mkContinuous_norm_le _ zero_le_one _
            exact this.trans (by simpa using mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have h2 : ‖FtrS.toLp 2 volume - bandProjR3 f0‖ = ‖hTr_L2.toLp hTr - h0‖ := by
      have hbp : vec3PhysFourierₗᵢ (bandProjR3 f0) = h0 :=
        vec3PhysFourierₗᵢ.apply_symm_apply h0
      rw [← vec3PhysFourierₗᵢ.norm_map, map_sub, hFtr_fourier, hbp]
    calc ‖divFreeProjCube c hs FtrQ - g‖
        ≤ ‖divFreeProjCube c hs FtrQ -
            divFreeProjCube c hs (restrictLp Vec3C Q hQ_meas (bandProjR3 f0))‖ +
          ‖divFreeProjCube c hs (restrictLp Vec3C Q hQ_meas (bandProjR3 f0)) - g‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 4 := add_lt_add (lt_of_le_of_lt (h1.trans_eq h2) hTr_err_norm) hf0
      _ < ε := by linarith
  have hBS_Q_eq : realFieldToL2 ((BS.memLp 2 volume).restrict Q) =
      ((2 : ℂ)⁻¹) • (FtrQ + conjVecFieldL2 FtrQ) := by
    apply Lp.ext
    filter_upwards [(memLp_vecToComplex_of_memLp ((BS.memLp 2 volume).restrict Q)).coeFn_toLp,
      Lp.coeFn_smul ((2 : ℂ)⁻¹) (FtrQ + conjVecFieldL2 FtrQ),
      Lp.coeFn_add FtrQ (conjVecFieldL2 FtrQ),
      conjVecFieldL2_coeFn FtrQ,
      restrictLp_coeFn_ae hQ_meas (FtrS.toLp 2 volume),
      ae_restrict_of_ae (FtrS.coeFn_toLp 2 volume)] with x h1 h2 h3 h4 h5 h6
    rw [h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, h6]
    dsimp only [realFieldToL2]
    rw [h1]
    exact hBS_avg x
  have hBS_err : ‖divFreeProjCube c hs (realFieldToL2 ((BS.memLp 2 volume).restrict Q)) - g‖ < ε := by
    let d : VecFieldL2 Q := divFreeProjCube c hs FtrQ - g
    have hdiff_eq : divFreeProjCube c hs (realFieldToL2 ((BS.memLp 2 volume).restrict Q)) - g =
        ((2 : ℂ)⁻¹) • (d + conjVecFieldL2 d) := by
      rw [hBS_Q_eq, map_smul, map_add, divFreeProjCube_conj]
      have hconj_d : conjVecFieldL2 d = conjVecFieldL2 (divFreeProjCube c hs FtrQ) - g := by
        dsimp only [d]; rw [conjVecFieldL2_sub, hg_real]
      rw [hconj_d]
      exact half_smul_add_sub (divFreeProjCube c hs FtrQ) (conjVecFieldL2 (divFreeProjCube c hs FtrQ)) g
    rw [hdiff_eq, norm_smul]
    have hhalf : ‖((2 : ℂ)⁻¹)‖ = 2⁻¹ := by norm_num
    rw [hhalf]
    calc (2 : ℝ)⁻¹ * ‖d + conjVecFieldL2 d‖
        ≤ (2 : ℝ)⁻¹ * (‖d‖ + ‖conjVecFieldL2 d‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖d‖ := by rw [norm_conjVecFieldL2]; ring
      _ < ε := hFtrQ_err
  exact ⟨BS, hBS_bl, ⟨δ, hδ_pos, hBS_supp⟩, hBS_inv, hBS_err⟩

end DensityHelpers

/-! ### Section 2: Target Vorticity Field, Avoiding Trial Function, Variational Upper Bound, and Remark C.3 -/

section TargetAndTrial

/-- Explicit constant `C_ψ = (524288 / 3) π` in the avoiding trial function gradient bound. -/
def avoidingGradConst : ℝ := (524288 / 3 : ℝ) * Real.pi

lemma avoidingGradConst_pos : 0 < avoidingGradConst := by
  unfold avoidingGradConst; positivity

/-- Smooth radial bump `φ_r(x) = smoothTransition (2 - 4 ‖x - c‖² / r²)` supported in
`closedBall c (r / √2) ⊂ ball c r`. -/
def targetRadialBump (c : Vec3) (r : ℝ) (x : Vec3) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖x - c‖ ^ 2 / r ^ 2)

/-- Unnormalized divergence-free target field `w_r = curl(φ_r e_3) = (∂_1 φ_r, -∂_0 φ_r, 0)`. -/
def targetVorticityRaw (c : Vec3) (r : ℝ) (x : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => fderiv ℝ (targetRadialBump c r) x (stdBasis 1)
    | ⟨1, _⟩ => -fderiv ℝ (targetRadialBump c r) x (stdBasis 0)
    | ⟨2, _⟩ => 0

/-- Smooth avoiding trial function `ψ_{c,r}(x) = 1 - smoothTransition (2 - ‖x - c‖² / r²)`:
vanishes on `closedBall c r`, equals `1` outside `ball c (√2 r) ⊂ ball c (2r)`. -/
def avoidingTrialFn (c : Vec3) (r : ℝ) (x : Vec3) : ℝ :=
  1 - Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)

/-- Helper: `ContDiff ℝ ∞ (fun x : Vec3 => ‖x - c‖ ^ 2)` and its directional derivative `2 (x i - c i)`. -/
private lemma contDiff_norm_sub_sq (c : Vec3) :
    ContDiff ℝ ∞ (fun x : Vec3 => ‖x - c‖ ^ 2) := by
  have h1 : ContDiff ℝ ∞ (fun x : Vec3 => ⟪x - c, x - c⟫_ℝ) :=
    (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  convert h1 using 1
  ext x; exact (real_inner_self_eq_norm_sq (x - c)).symm

private lemma hasCompactSupport_sq_real {f : Vec3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x) ^ 2) :=
  hf.mono fun x hx h0 => hx (by dsimp only; rw [h0]; norm_num)

private lemma hasFDerivAt_norm_sub_sq (c x : Vec3) :
    HasFDerivAt (fun y : Vec3 => ‖y - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
  have hsub : HasFDerivAt (fun y : Vec3 => y - c) (ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).sub_const c
  have hinner := hsub.inner ℝ hsub
  have heq : (fun y : Vec3 => ‖y - c‖ ^ 2) = fun y => ⟪y - c, y - c⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq (y - c)).symm
  rw [heq]
  refine hinner.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
  rw [real_inner_comm v (x - c)]; ring

private lemma fderiv_norm_sub_sq_stdBasis (c x : Vec3) (i : Fin 3) :
    fderiv ℝ (fun y : Vec3 => ‖y - c‖ ^ 2) x (stdBasis i) = 2 * (x i - c i) := by
  rw [(hasFDerivAt_norm_sub_sq c x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have h : ⟪x - c, stdBasis i⟫_ℝ = x i - c i := by
    rw [real_inner_comm]
    simp [stdBasis, PiLp.inner_apply, PiLp.sub_apply]
  rw [h]

/-- Helper: symmetry of mixed partial derivatives along standard basis vectors for `C^∞` functions. -/
private lemma fderiv_stdBasis_comm {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y => fderiv ℝ f y (stdBasis j)) x (stdBasis i) =
      fderiv ℝ (fun y => fderiv ℝ f y (stdBasis i)) x (stdBasis j) := by
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hfd_eval : ∀ k : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ f y (stdBasis k)) x =
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis k)).comp (fderiv ℝ (fderiv ℝ f) x) := fun k => by
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (stdBasis k)).hasFDerivAt.comp x hdf.hasFDerivAt
    exact hcomp.fderiv
  rw [hfd_eval j, hfd_eval i]
  exact hsym.eq (stdBasis i) (stdBasis j)

/-- Helper: `volume (Metric.ball c R) = ENNReal.ofReal ((4/3) π R³)` and `volume.real`. -/
private lemma volume_ball_center_vec3 (c : Vec3) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball c R) = ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * R ^ 3) := by
  have hpre : (fun x : Vec3 => x - c) ⁻¹' Metric.ball (0 : Vec3) R = Metric.ball c R := by
    ext x; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre, (measurePreserving_sub_right volume c).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  rw [volume_ball_vec3 hR]
  congr 1; ring

private lemma volume_real_ball_center_vec3 (c : Vec3) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure Vec3).real (Metric.ball c R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  rw [Measure.real_def, volume_ball_center_vec3 c hR, ENNReal.toReal_ofReal (by positivity)]

/-- `ball c R ⊆ openCubeD c s` whenever `R ≤ s / 2`. -/
private lemma ball_subset_openCubeD {c : Vec3} {R s : ℝ} (hR : R ≤ s / 2) :
    Metric.ball c R ⊆ openCubeD c s := by
  intro x hx i
  have hnorm : ‖x - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have habs : |x i - c i| < s / 2 :=
    ((abs_coord_le_vec3 (x - c) i).trans_lt hnorm).trans_le hR
  exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩

private lemma closedBall_subset_openCubeD {c : Vec3} {R s : ℝ} (hR : R < s / 2) :
    Metric.closedBall c R ⊆ openCubeD c s := by
  intro x hx i
  have hnorm : ‖x - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have habs : |x i - c i| < s / 2 :=
    ((abs_coord_le_vec3 (x - c) i).trans hnorm).trans_lt hR
  exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩

/-! #### Properties of `targetRadialBump` and `targetVorticityRaw` -/

lemma contDiff_targetRadialBump (c : Vec3) (r : ℝ) :
    ContDiff ℝ ∞ (targetRadialBump c r) := by
  unfold targetRadialBump
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sub_sq c)).div_const _))

lemma targetRadialBump_eq_zero_of_le_norm (c : Vec3) {r : ℝ} (hr : 0 < r) {x : Vec3}
    (hx : r / Real.sqrt 2 ≤ ‖x - c‖) :
    targetRadialBump c r x = 0 := by
  unfold targetRadialBump
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : r ^ 2 / 2 ≤ ‖x - c‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ r / Real.sqrt 2) hx 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h4 : 2 ≤ 4 * ‖x - c‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ hr2]; linarith
  linarith

lemma tsupport_targetRadialBump_subset (c : Vec3) {r : ℝ} (hr : 0 < r) :
    tsupport (targetRadialBump c r) ⊆ Metric.closedBall c (r / Real.sqrt 2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  push Not at hlt
  exact hx (targetRadialBump_eq_zero_of_le_norm c hr hlt.le)

lemma contDiff_targetVorticityRaw (c : Vec3) (r : ℝ) :
    ContDiff ℝ ∞ (targetVorticityRaw c r) := by
  have hφ := contDiff_targetRadialBump c r
  have hdf : ContDiff ℝ ∞ (fderiv ℝ (targetRadialBump c r)) :=
    hφ.fderiv_right (m := ∞) (by simp)
  have h0 : ContDiff ℝ ∞ (fun x : Vec3 => fderiv ℝ (targetRadialBump c r) x (stdBasis 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis 0)).contDiff.comp hdf
  have h1 : ContDiff ℝ ∞ (fun x : Vec3 => fderiv ℝ (targetRadialBump c r) x (stdBasis 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis 1)).contDiff.comp hdf
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact h1
  · exact h0.neg
  · exact contDiff_const

lemma tsupport_targetVorticityRaw_subset (c : Vec3) {r : ℝ} (hr : 0 < r) :
    tsupport (targetVorticityRaw c r) ⊆ Metric.closedBall c (r / Real.sqrt 2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  have hopen : IsOpen (Metric.closedBall c (r / Real.sqrt 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have hev : targetRadialBump c r =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    have hgt : r / Real.sqrt 2 < ‖y - c‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    exact targetRadialBump_eq_zero_of_le_norm c hr hgt.le
  have hfd0 : fderiv ℝ (targetRadialBump c r) x = 0 := by
    rw [hev.fderiv_eq]; simp
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [targetVorticityRaw, hfd0]

lemma hasCompactSupport_targetVorticityRaw (c : Vec3) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (targetVorticityRaw c r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2))
    ((subset_tsupport _).trans (tsupport_targetVorticityRaw_subset c hr))

/-- The raw target vorticity field has strictly positive `L²(Q)` energy whenever `0 < r ≤ s / 2`. -/
lemma integral_targetVorticityRaw_sq_pos (c : Vec3) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s / 2) :
    0 < ∫ x in openCubeD c s, ‖targetVorticityRaw c r x‖ ^ 2 := by
  -- First show `targetVorticityRaw c r` is nonzero at some point `x₀ ∈ openCubeD c s` by FTC along `e₀`.
  let g : ℝ → ℝ := fun t => targetRadialBump c r (c + t • stdBasis 0)
  have hφ := contDiff_targetRadialBump c r
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (fderiv ℝ (targetRadialBump c r) (c + t • stdBasis 0) (stdBasis 0)) t := fun t => by
    have hline : HasDerivAt (fun τ : ℝ => c + τ • stdBasis 0) (stdBasis 0) t := by
      simpa using ((hasDerivAt_id t).smul_const (stdBasis 0)).const_add c
    exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
  have hg_int : IntervalIntegrable
      (fun t => fderiv ℝ (targetRadialBump c r) (c + t • stdBasis 0) (stdBasis 0)) volume 0 r := by
    have hcont : Continuous (fun t : ℝ => fderiv ℝ (targetRadialBump c r) (c + t • stdBasis 0) (stdBasis 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasis 0)).continuous.comp
        ((hφ.continuous_fderiv (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))))
    exact hcont.intervalIntegrable 0 r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t) hg_int
  have hg0 : g 0 = 1 := by
    dsimp only [g, targetRadialBump]
    simp only [zero_smul, add_zero, sub_self, norm_zero, sq, mul_zero, zero_div, sub_zero]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hgr : g r = 0 := by
    dsimp only [g]
    apply targetRadialBump_eq_zero_of_le_norm c hr
    have hnorm : ‖(c + r • stdBasis 0) - c‖ = r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hstd : ‖stdBasis (d := 3) 0‖ = 1 := by simp [stdBasis]
      rw [hstd, mul_one]
    rw [hnorm]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact div_le_self hr.le hsq2
  rw [hgr, hg0, zero_sub] at hftc
  have hex : ∃ t₀ ∈ Set.Icc (0 : ℝ) r,
      fderiv ℝ (targetRadialBump c r) (c + t₀ • stdBasis 0) (stdBasis 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ t in (0 : ℝ)..r,
        fderiv ℝ (targetRadialBump c r) (c + t • stdBasis 0) (stdBasis 0) = 0 := by
      rw [intervalIntegral.integral_of_le hr.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hall t ⟨ht.1.le, ht.2⟩
    linarith
  rcases hex with ⟨t₀, _, ht0_ne⟩
  let x₀ : Vec3 := c + t₀ • stdBasis 0
  have hx0_ne : targetVorticityRaw c r x₀ ≠ 0 := fun h0 => by
    have h1 : targetVorticityRaw c r x₀ 1 = 0 := by rw [h0]; rfl
    simp [targetVorticityRaw] at h1
    exact ht0_ne h1
  have hx0_supp : x₀ ∈ Metric.closedBall c (r / Real.sqrt 2) :=
    tsupport_targetVorticityRaw_subset c hr (subset_tsupport _ hx0_ne)
  have hr_lt : r / Real.sqrt 2 < s / 2 := by
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact (div_lt_self hr hsq2).trans_le hrs
  have hx0_Q : x₀ ∈ openCubeD c s := closedBall_subset_openCubeD hr_lt hx0_supp
  -- Open neighborhood where `‖targetVorticityRaw c r x‖² > ‖targetVorticityRaw c r x₀‖² / 2 > 0`.
  have hcont_sq : Continuous (fun x : Vec3 => ‖targetVorticityRaw c r x‖ ^ 2) :=
    (contDiff_targetVorticityRaw c r).continuous.norm.pow 2
  have hpos0 : 0 < ‖targetVorticityRaw c r x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0_ne)
  let U : Set Vec3 := openCubeD c s ∩ {x : Vec3 | ‖targetVorticityRaw c r x₀‖ ^ 2 / 2 < ‖targetVorticityRaw c r x‖ ^ 2}
  have hU_open : IsOpen U :=
    (isOpen_openCube c s).inter (isOpen_lt continuous_const hcont_sq)
  have hx0_U : x₀ ∈ U := ⟨hx0_Q, show ‖targetVorticityRaw c r x₀‖ ^ 2 / 2 < ‖targetVorticityRaw c r x₀‖ ^ 2 by linarith⟩
  have hU_pos : 0 < (volume : Measure Vec3).real U := by
    have hfinU : volume U < ⊤ := by
      have hsub : U ⊆ openCubeD c s := Set.inter_subset_left
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      change volume (openCube c s) < ⊤
      rw [volume_openCube c (by linarith)]; exact ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos (hU_open.measure_pos volume ⟨x₀, hx0_U⟩).ne' hfinU.ne
  have hint_Q : IntegrableOn (fun x : Vec3 => ‖targetVorticityRaw c r x‖ ^ 2) (openCubeD c s) volume :=
    (hcont_sq.integrable_of_hasCompactSupport
      (hasCompactSupport_sq_real (hasCompactSupport_targetVorticityRaw c hr).norm)).integrableOn
  calc 0 < (‖targetVorticityRaw c r x₀‖ ^ 2 / 2) * (volume : Measure Vec3).real U := by positivity
    _ = ∫ _ in U, (‖targetVorticityRaw c r x₀‖ ^ 2 / 2) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in U, ‖targetVorticityRaw c r x‖ ^ 2 := by
        have hfinU : volume U < ⊤ := by
          refine lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_
          change volume (openCube c s) < ⊤
          rw [volume_openCube c (by linarith)]; exact ENNReal.ofReal_lt_top
        refine setIntegral_mono_on (integrableOn_const hfinU.ne)
          (hint_Q.mono_set Set.inter_subset_left) hU_open.measurableSet ?_
        intro x hx; exact hx.2.le
    _ ≤ ∫ x in openCubeD c s, ‖targetVorticityRaw c r x‖ ^ 2 :=
        setIntegral_mono_set hint_Q (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall Set.inter_subset_left)

/-- The raw target vorticity field `w_r = curl(φ_r e_3)` is orthogonal to `∇ H¹(Q)` whenever `r ≤ s / 2`. -/
lemma targetVorticityRaw_mem_orthogonal (c : Vec3) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s / 2)
    (hw_mem : MemLp (targetVorticityRaw c r) 2 (volume.restrict (openCubeD c s))) :
    realFieldToL2 hw_mem ∈ (gradSubspaceOn (openCubeD c s))ᗮ := by
  let Q : Set Vec3 := openCubeD c s
  have hφ := contDiff_targetRadialBump c r
  have hr_lt : r / Real.sqrt 2 < s / 2 := by
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact (div_lt_self hr hsq2).trans_le hrs
  have hsupp_Q : Metric.closedBall c (r / Real.sqrt 2) ⊆ Q := closedBall_subset_openCubeD hr_lt
  have hd_props : ∀ j : Fin 3,
      let f := fun x : Vec3 => fderiv ℝ (targetRadialBump c r) x (stdBasis j)
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Q := fun j => by
    have hcd : ContDiff ℝ ∞ (fun x : Vec3 => fderiv ℝ (targetRadialBump c r) x (stdBasis j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis j)).contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))
    have hts : tsupport (fun x : Vec3 => fderiv ℝ (targetRadialBump c r) x (stdBasis j)) ⊆
        Metric.closedBall c (r / Real.sqrt 2) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hopen : IsOpen (Metric.closedBall c (r / Real.sqrt 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : targetRadialBump c r =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with y hy
        have hgt : r / Real.sqrt 2 < ‖y - c‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        exact targetRadialBump_eq_zero_of_le_norm c hr hgt.le
      have hfd0 : fderiv ℝ (targetRadialBump c r) x = 0 := by rw [hev.fderiv_eq]; simp
      exact hx (by simp [hfd0])
    have hcs : HasCompactSupport (fun x : Vec3 => fderiv ℝ (targetRadialBump c r) x (stdBasis j)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2))
        ((subset_tsupport _).trans hts)
    exact ⟨hcd, hcs, hts.trans hsupp_Q⟩
  intro g hg
  rcases hg with ⟨u, rfl⟩
  rw [inner_eq_zero_symm, L2.inner_def]
  have hinner_eq : ∫ x in Q, ⟪(realFieldToL2 hw_mem : Vec3 → Vec3C) x, (u.grad : Vec3 → Vec3C) x⟫_ℂ =
      ∫ x in Q, ((fderiv ℝ (targetRadialBump c r) x (stdBasis 1) : ℂ) * (u.grad : Vec3 → Vec3C) x 0 -
        (fderiv ℝ (targetRadialBump c r) x (stdBasis 0) : ℂ) * (u.grad : Vec3 → Vec3C) x 1) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_vecToComplex_of_memLp hw_mem).coeFn_toLp] with x hx
    dsimp only [realFieldToL2]
    rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three]
    have h0 : star ((vecToComplex 3 (targetVorticityRaw c r x)) 0) =
        (fderiv ℝ (targetRadialBump c r) x (stdBasis 1) : ℂ) := by
      rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal]; rfl
    have h1 : star ((vecToComplex 3 (targetVorticityRaw c r x)) 1) =
        -(fderiv ℝ (targetRadialBump c r) x (stdBasis 0) : ℂ) := by
      rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal]
      change ((-fderiv ℝ (targetRadialBump c r) x (stdBasis 0) : ℝ) : ℂ) = _; push_cast; rfl
    have h2 : star ((vecToComplex 3 (targetVorticityRaw c r x)) 2) = 0 := by
      rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal]
      change ((0 : ℝ) : ℂ) = 0; simp
    change (u.grad : Vec3 → Vec3C) x 0 * star ((vecToComplex 3 (targetVorticityRaw c r x)) 0) +
      (u.grad : Vec3 → Vec3C) x 1 * star ((vecToComplex 3 (targetVorticityRaw c r x)) 1) +
      (u.grad : Vec3 → Vec3C) x 2 * star ((vecToComplex 3 (targetVorticityRaw c r x)) 2) = _
    rw [h0, h1, h2]; ring
  change ∫ x in Q, ⟪(realFieldToL2 hw_mem : Vec3 → Vec3C) x, (u.grad : Vec3 → Vec3C) x⟫_ℂ = 0
  rw [hinner_eq]
  have ⟨h0_cd, h0_cs, h0_ts⟩ := hd_props 0
  have ⟨h1_cd, h1_cs, h1_ts⟩ := hd_props 1
  have hint0 : Integrable (fun x : Vec3 =>
      (fderiv ℝ (targetRadialBump c r) x (stdBasis 1) : ℂ) * (u.grad : Vec3 → Vec3C) x 0)
      (volume.restrict Q) :=
    integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp u.hasWeakGrad.2.1 0) h1_cd.continuous h1_cs
  have hint1 : Integrable (fun x : Vec3 =>
      (fderiv ℝ (targetRadialBump c r) x (stdBasis 0) : ℂ) * (u.grad : Vec3 → Vec3C) x 1)
      (volume.restrict Q) :=
    integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp u.hasWeakGrad.2.1 1) h0_cd.continuous h0_cs
  rw [integral_sub hint0 hint1]
  have hwg0 := u.hasWeakGrad.2.2 _ h1_cd h1_cs h1_ts 0
  have hwg1 := u.hasWeakGrad.2.2 _ h0_cd h0_cs h0_ts 1
  have hsym_int : ∫ x in Q, (fderiv ℝ (fun y => fderiv ℝ (targetRadialBump c r) y (stdBasis 1)) x (stdBasis 0) : ℂ) *
        (u.toLp : Vec3 → ℂ) x =
      ∫ x in Q, (fderiv ℝ (fun y => fderiv ℝ (targetRadialBump c r) y (stdBasis 0)) x (stdBasis 1) : ℂ) *
        (u.toLp : Vec3 → ℂ) x :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [fderiv_stdBasis_comm hφ 0 1 x])
  -- `hwg0 : ∫ ∂_0(∂_1 φ) u = -∫ (∂_1 φ) (∇u)_0` and `hwg1 : ∫ ∂_1(∂_0 φ) u = -∫ (∂_0 φ) (∇u)_1`.
  have heq_neg : -∫ x in Q, (fderiv ℝ (targetRadialBump c r) x (stdBasis 1) : ℂ) * (u.grad : Vec3 → Vec3C) x 0 =
      -∫ x in Q, (fderiv ℝ (targetRadialBump c r) x (stdBasis 0) : ℂ) * (u.grad : Vec3 → Vec3C) x 1 := by
    rw [← hwg0, ← hwg1, hsym_int]
  have heq := neg_inj.mp heq_neg
  rw [heq, sub_self]

/-- Normalized target vorticity field `v_* = √(Y s³ / I_w) • w_r` on `openCube c s`. -/
def targetVorticityField (c : Vec3) (s r Y : ℝ) (x : Vec3) : Vec3 :=
  (Real.sqrt (Y * s ^ 3 / ∫ y in openCubeD c s, ‖targetVorticityRaw c r y‖ ^ 2)) •
    targetVorticityRaw c r x

lemma targetVorticityField_properties (c : Vec3) {s r Y : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hrs : r ≤ s / 2) (hY : 0 < Y) :
    let vStar := targetVorticityField c s r Y
    ContDiff ℝ ∞ vStar ∧
    tsupport vStar ⊆ Metric.closedBall c (r / Real.sqrt 2) ∧
    (∀ x : Vec3, r / Real.sqrt 2 ≤ ‖x - c‖ → vStar x = 0) ∧
    (∫ x in openCubeD c s, ‖vStar x‖ ^ 2 = Y * s ^ 3) ∧
    ∀ (hv_mem : MemLp vStar 2 (volume.restrict (openCubeD c s))),
      realFieldToL2 hv_mem ∈ (gradSubspaceOn (openCubeD c s))ᗮ ∧
      conjVecFieldL2 (realFieldToL2 hv_mem) = realFieldToL2 hv_mem ∧
      ‖realFieldToL2 hv_mem‖ ^ 2 = Y * s ^ 3 := by
  intro vStar
  have hIw_pos : 0 < ∫ y in openCubeD c s, ‖targetVorticityRaw c r y‖ ^ 2 :=
    integral_targetVorticityRaw_sq_pos c hr hrs
  set α : ℝ := Real.sqrt (Y * s ^ 3 / ∫ y in openCubeD c s, ‖targetVorticityRaw c r y‖ ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (by positivity) hIw_pos)
  have hcd : ContDiff ℝ ∞ vStar :=
    (contDiff_const (c := α)).smul (contDiff_targetVorticityRaw c r)
  have hts : tsupport vStar ⊆ Metric.closedBall c (r / Real.sqrt 2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    rw [Function.mem_support] at hx
    exact tsupport_targetVorticityRaw_subset c hr (subset_tsupport _ (fun h0 => hx (by simp [vStar, targetVorticityField, h0])))
  have hzero_out : ∀ x : Vec3, r / Real.sqrt 2 ≤ ‖x - c‖ → vStar x = 0 := fun x hx => by
    by_cases heq : r / Real.sqrt 2 = ‖x - c‖
    · -- On the boundary sphere, by continuity `vStar` vanishes since it vanishes outside the closedBall.
      by_contra hne
      have hpos : 0 < ‖vStar x‖ := norm_pos_iff.mpr hne
      have hopen : IsOpen {y : Vec3 | 0 < ‖vStar y‖} := isOpen_lt continuous_const hcd.continuous.norm
      rcases Metric.isOpen_iff.mp hopen x hpos with ⟨δ, hδ_pos, hball⟩
      -- Pick a point slightly further from `c` along the radial ray `x - c` (note `‖x - c‖ = r / √2 > 0`).
      have hxc_pos : 0 < ‖x - c‖ := by rw [← heq]; positivity
      let y : Vec3 := x + ((δ / (2 * ‖x - c‖)) : ℝ) • (x - c)
      have hy_ball : y ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y - x = (δ / (2 * ‖x - c‖)) • (x - c) := by dsimp only [y]; abel
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : δ / (2 * ‖x - c‖) * ‖x - c‖ = δ / 2 := by field_simp [hxc_pos.ne']
        linarith
      have hy_pos : 0 < ‖vStar y‖ := hball hy_ball
      have hy_not : y ∉ Metric.closedBall c (r / Real.sqrt 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le]
        have hyc : y - c = (1 + δ / (2 * ‖x - c‖)) • (x - c) := by
          dsimp only [y]; module
        rw [hyc, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hgt : 1 < 1 + δ / (2 * ‖x - c‖) := by linarith [show 0 < δ / (2 * ‖x - c‖) by positivity]
        calc r / Real.sqrt 2 = 1 * ‖x - c‖ := by rw [one_mul, heq]
          _ < (1 + δ / (2 * ‖x - c‖)) * ‖x - c‖ := mul_lt_mul_of_pos_right hgt hxc_pos
      exact hy_not (hts (subset_tsupport _ (norm_pos_iff.mp hy_pos)))
    · have hgt : r / Real.sqrt 2 < ‖x - c‖ := lt_of_le_of_ne hx heq
      by_contra hne
      have hmem := hts (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      linarith
  have hnorm_int : ∫ x in openCubeD c s, ‖vStar x‖ ^ 2 = Y * s ^ 3 := by
    have hpt : (fun x : Vec3 => ‖vStar x‖ ^ 2) =
        fun x => α ^ 2 * ‖targetVorticityRaw c r x‖ ^ 2 := by
      ext x
      dsimp only [vStar, targetVorticityField]
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
    rw [hpt, integral_const_mul]
    have hα2 : α ^ 2 = Y * s ^ 3 / ∫ y in openCubeD c s, ‖targetVorticityRaw c r y‖ ^ 2 :=
      Real.sq_sqrt (div_nonneg (by positivity) hIw_pos.le)
    rw [hα2, div_mul_cancel₀ _ hIw_pos.ne']
  refine ⟨hcd, hts, hzero_out, hnorm_int, fun hv_mem => ?_⟩
  have hw_mem : MemLp (targetVorticityRaw c r) 2 (volume.restrict (openCubeD c s)) :=
    ((contDiff_targetVorticityRaw c r).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_targetVorticityRaw c hr)).restrict _
  have hv_eq_smul : realFieldToL2 hv_mem = (α : ℂ) • realFieldToL2 hw_mem := by
    apply Lp.ext
    filter_upwards [(memLp_vecToComplex_of_memLp hv_mem).coeFn_toLp,
      Lp.coeFn_smul (α : ℂ) (realFieldToL2 hw_mem),
      (memLp_vecToComplex_of_memLp hw_mem).coeFn_toLp] with x h1 h2 h3
    rw [h2, Pi.smul_apply]
    dsimp only [realFieldToL2]
    rw [h1, h3]
    ext i
    simp [vStar, targetVorticityField, vecToComplex_apply, α]
  have horth : realFieldToL2 hv_mem ∈ (gradSubspaceOn (openCubeD c s))ᗮ := by
    rw [hv_eq_smul]
    exact Submodule.smul_mem _ _ (targetVorticityRaw_mem_orthogonal c hr hrs hw_mem)
  have hreal : conjVecFieldL2 (realFieldToL2 hv_mem) = realFieldToL2 hv_mem := by
    apply Lp.ext
    filter_upwards [conjVecFieldL2_coeFn (realFieldToL2 hv_mem),
      (memLp_vecToComplex_of_memLp hv_mem).coeFn_toLp] with x h1 h2
    rw [h1]; dsimp only [realFieldToL2]; rw [h2]; ext i; simp
  have hnorm_sq : ‖realFieldToL2 hv_mem‖ ^ 2 = Y * s ^ 3 := by
    rw [norm_sq_Lp_eq_integral, ← hnorm_int]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_vecToComplex_of_memLp hv_mem).coeFn_toLp] with x hx
    dsimp only [realFieldToL2]
    rw [hx, (vecToComplex 3).norm_map]
  exact ⟨horth, hreal, hnorm_sq⟩

/-! #### Properties of `avoidingTrialFn` and Variational Upper Bound -/

lemma contDiff_avoidingTrialFn (c : Vec3) (r : ℝ) :
    ContDiff ℝ ∞ (avoidingTrialFn c r) := by
  unfold avoidingTrialFn
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sub_sq c).div_const _)))

lemma avoidingTrialFn_bounds (c : Vec3) (r : ℝ) (x : Vec3) :
    0 ≤ avoidingTrialFn c r x ∧ avoidingTrialFn c r x ≤ 1 := by
  unfold avoidingTrialFn
  exact ⟨by linarith [Real.smoothTransition.le_one (2 - ‖x - c‖ ^ 2 / r ^ 2)],
    by linarith [Real.smoothTransition.nonneg (2 - ‖x - c‖ ^ 2 / r ^ 2)]⟩

lemma avoidingTrialFn_eq_zero_of_norm_le (c : Vec3) {r : ℝ} (hr : 0 < r) {x : Vec3}
    (hx : ‖x - c‖ ≤ r) :
    avoidingTrialFn c r x = 0 := by
  unfold avoidingTrialFn
  have hsq : ‖x - c‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hr)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma avoidingTrialFn_eq_one_of_le_norm (c : Vec3) {r : ℝ} (hr : 0 < r) {x : Vec3}
    (hx : 2 * r ≤ ‖x - c‖) :
    avoidingTrialFn c r x = 1 := by
  unfold avoidingTrialFn
  have hsq : 2 ≤ ‖x - c‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r) hx 2
    nlinarith [sq_nonneg r]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma avoidingTrialFn_L2_lower (c : Vec3) {s r : ℝ} (hs : 4 ≤ s) (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    s ^ 3 / 2 ≤ ∫ x in openCubeD c s, (avoidingTrialFn c r x) ^ 2 := by
  let Q : Set Vec3 := openCubeD c s
  let B : Set Vec3 := Metric.ball c (2 * r)
  have hQ_meas : MeasurableSet Q := (isOpen_openCube c s).measurableSet
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_sub : B ⊆ Q := ball_subset_openCubeD (by linarith)
  have hQ_fin : volume Q < ⊤ := by
    change volume (openCube c s) < ⊤; rw [volume_openCube c (by linarith)]; exact ENNReal.ofReal_lt_top
  have hB_fin : volume B < ⊤ := lt_of_le_of_lt (measure_mono hB_sub) hQ_fin
  have hQ_real : (volume : Measure Vec3).real Q = s ^ 3 := by
    rw [Measure.real_def]; change (volume (openCube c s)).toReal = s ^ 3
    rw [volume_openCube c (by linarith), ENNReal.toReal_ofReal (by positivity)]
  have hB_real : (volume : Measure Vec3).real B = (4 / 3 : ℝ) * Real.pi * (2 * r) ^ 3 :=
    volume_real_ball_center_vec3 c (by positivity)
  have hdiff_real : (volume : Measure Vec3).real (Q \ B) = s ^ 3 - (4 / 3 : ℝ) * Real.pi * (2 * r) ^ 3 := by
    rw [Measure.real_def, measure_sdiff hB_sub hB_meas.nullMeasurableSet hB_fin.ne,
      ENNReal.toReal_sub_of_le (measure_mono hB_sub) hQ_fin.ne]
    exact congrArg₂ (· - ·) hQ_real hB_real
  have hint_Q : IntegrableOn (fun x : Vec3 => (avoidingTrialFn c r x) ^ 2) Q volume := by
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
    exact (MemLp.of_bound ((contDiff_avoidingTrialFn c r).continuous.pow 2).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        have hb := avoidingTrialFn_bounds c r x
        change ‖(avoidingTrialFn c r x) ^ 2‖ ≤ 1
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith)).integrable one_le_two
  have hvol_le : s ^ 3 / 2 ≤ (volume : Measure Vec3).real (Q \ B) := by
    rw [hdiff_real]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hr3 : (2 * r) ^ 3 ≤ 1 := by
      have h1 : 2 * r ≤ 1 := by linarith
      nlinarith [sq_nonneg (2 * r), show 0 ≤ 2 * r by positivity]
    have hB_le : (4 / 3 : ℝ) * Real.pi * (2 * r) ^ 3 ≤ 16 / 3 := by
      have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
      have hr3_nn : 0 ≤ (2 * r) ^ 3 := by positivity
      nlinarith
    have hs3 : 64 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
    linarith
  calc s ^ 3 / 2 ≤ (volume : Measure Vec3).real (Q \ B) := hvol_le
    _ = ∫ _ in Q \ B, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in Q \ B, (avoidingTrialFn c r x) ^ 2 := by
        refine setIntegral_congr_fun (hQ_meas.diff hB_meas) fun x hx => ?_
        have hge : 2 * r ≤ ‖x - c‖ := by
          have := hx.2; simpa [B, Metric.mem_ball, dist_eq_norm] using this
        rw [avoidingTrialFn_eq_one_of_le_norm c hr hge]; norm_num
    _ ≤ ∫ x in Q, (avoidingTrialFn c r x) ^ 2 :=
        setIntegral_mono_set hint_Q (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall Set.sdiff_subset)

lemma avoidingTrialFn_grad_sq_bound (c : Vec3) {s r : ℝ} (_hs : 0 < s) (hr : 0 < r) :
    ∫ x in openCubeD c s, ∑ i : Fin 3, (fderiv ℝ (avoidingTrialFn c r) x (stdBasis i)) ^ 2 ≤
      avoidingGradConst * r := by
  let Q : Set Vec3 := openCubeD c s
  let B : Set Vec3 := Metric.ball c (2 * r)
  have hQ_meas : MeasurableSet Q := (isOpen_openCube c s).measurableSet
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hfd_formula : ∀ (x : Vec3) (i : Fin 3),
      fderiv ℝ (avoidingTrialFn c r) x (stdBasis i) =
        (2 / r ^ 2) * deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2) * (x i - c i) := by
    intro x i
    have harg : HasFDerivAt (fun y : Vec3 => 2 - ‖y - c‖ ^ 2 / r ^ 2)
        (-(1 / r ^ 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (x - c))) x := by
      have h1 := ((hasFDerivAt_norm_sub_sq c x).mul_const (r ^ 2)⁻¹).const_sub 2
      have hfun : (fun y : Vec3 => 2 - ‖y - c‖ ^ 2 * (r ^ 2)⁻¹) = fun y => 2 - ‖y - c‖ ^ 2 / r ^ 2 := by
        ext y; rw [div_eq_mul_inv]
      rw [hfun] at h1
      refine h1.congr_fderiv ?_
      ext v; simp [div_eq_mul_inv]
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)) (2 - ‖x - c‖ ^ 2 / r ^ 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hcomp := (hst.comp_hasFDerivAt x harg).const_sub 1
    change fderiv ℝ (fun y : Vec3 => 1 - (Real.smoothTransition ∘ fun z : Vec3 => 2 - ‖z - c‖ ^ 2 / r ^ 2) y) x (stdBasis i) = _
    rw [hcomp.fderiv]
    simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hxi : ⟪x - c, stdBasis i⟫_ℝ = x i - c i := by
      rw [real_inner_comm]; simp [stdBasis, PiLp.inner_apply, PiLp.sub_apply]
    rw [hxi]; ring
  have hpt_bound : ∀ x : Vec3,
      ∑ i : Fin 3, (fderiv ℝ (avoidingTrialFn c r) x (stdBasis i)) ^ 2 ≤
        B.indicator (fun _ => (16384 : ℝ) / r ^ 2) x := fun x => by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hxlt : ‖x - c‖ < 2 * r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
      have hd_le : |deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)| ≤ 32 :=
        abs_deriv_smoothTransition_le _
      have hd_sq : (deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)) ^ 2 ≤ 1024 := by
        calc (deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)) ^ 2
            = |deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)| ^ 2 := (sq_abs _).symm
          _ ≤ 32 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd_le 2
          _ = 1024 := by norm_num
      have hsum_eq : ∑ i : Fin 3, (fderiv ℝ (avoidingTrialFn c r) x (stdBasis i)) ^ 2 =
          ((2 / r ^ 2) * deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)) ^ 2 * ‖x - c‖ ^ 2 := by
        simp_rw [hfd_formula, mul_pow, ← Finset.mul_sum]
        congr 1
        rw [norm_sq_vec]
        refine Finset.sum_congr rfl fun i _ => by simp [PiLp.sub_apply]
      rw [hsum_eq]
      have hnorm_sq : ‖x - c‖ ^ 2 ≤ 4 * r ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hxlt.le 2; linarith
      have hr4 : 0 < r ^ 4 := pow_pos hr 4
      calc ((2 / r ^ 2) * deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)) ^ 2 * ‖x - c‖ ^ 2
          = (4 / r ^ 4) * (deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2)) ^ 2 * ‖x - c‖ ^ 2 := by ring
        _ ≤ (4 / r ^ 4) * 1024 * (4 * r ^ 2) := by
            gcongr
        _ = 16384 / r ^ 2 := by field_simp [hr.ne']; ring
    · rw [Set.indicator_of_notMem hx]
      have hxge : 2 * r ≤ ‖x - c‖ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
      have harg_le : 2 - ‖x - c‖ ^ 2 / r ^ 2 ≤ 0 := by
        have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r) hxge 2
        have h2 : 2 ≤ ‖x - c‖ ^ 2 / r ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [sq_nonneg r]
        linarith
      have hd0 : deriv Real.smoothTransition (2 - ‖x - c‖ ^ 2 / r ^ 2) = 0 :=
        deriv_smoothTransition_eq_zero_of_nonpos harg_le
      simp_rw [hfd_formula, hd0]
      simp
  have hint_ind : Integrable (B.indicator (fun _ : Vec3 => (16384 : ℝ) / r ^ 2)) volume := by
    rw [integrable_indicator_iff hB_meas]
    refine integrableOn_const ?_
    rw [volume_ball_center_vec3 c (by positivity)]; exact ENNReal.ofReal_lt_top.ne
  have hint_lhs : Integrable (fun x : Vec3 => ∑ i : Fin 3, (fderiv ℝ (avoidingTrialFn c r) x (stdBasis i)) ^ 2)
      (volume.restrict Q) := by
    have hcont : Continuous (fun x : Vec3 => ∑ i : Fin 3, (fderiv ℝ (avoidingTrialFn c r) x (stdBasis i)) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ =>
        (((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp
          ((contDiff_avoidingTrialFn c r).continuous_fderiv (by simp)))).pow 2
    refine hint_ind.restrict.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hpt_bound x
  calc ∫ x in Q, ∑ i : Fin 3, (fderiv ℝ (avoidingTrialFn c r) x (stdBasis i)) ^ 2
      ≤ ∫ x in Q, B.indicator (fun _ => (16384 : ℝ) / r ^ 2) x :=
        integral_mono_ae hint_lhs hint_ind.restrict (Eventually.of_forall hpt_bound)
    _ ≤ ∫ x : Vec3, B.indicator (fun _ => (16384 : ℝ) / r ^ 2) x :=
        setIntegral_le_integral hint_ind (Eventually.of_forall fun x =>
          Set.indicator_nonneg (fun _ _ => by positivity) x)
    _ = ((16384 : ℝ) / r ^ 2) * (volume : Measure Vec3).real B := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
    _ = avoidingGradConst * r := by
        rw [volume_real_ball_center_vec3 c (by positivity)]
        unfold avoidingGradConst
        field_simp [hr.ne']; ring

/-- **Variational Upper Bound (Step 3 of Proposition C.2)**:
for any `C¹` real vector field `b : Vec3 → Vec3`, cube `Q = openCube c s` (`s ≥ 4`),
radius `0 < r ≤ 1/2`, and target amplitude `Y > 0`:
`E_0^N(Q; b) ≤ (2 / s³) * (C_ψ * r + ‖P'_Q (1_Q b) - v_*‖²_{L²(Q)})`. -/
theorem E0Neumann_le_avoiding_bound (c : Vec3) {s r Y : ℝ} (hs4 : 4 ≤ s)
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hY : 0 < Y)
    {b : Vec3 → Vec3} (hb_cd : ContDiff ℝ 1 b)
    (hb_mem : MemLp b 2 (volume.restrict (openCubeD c s)))
    (hv_mem : MemLp (targetVorticityField c s r Y) 2 (volume.restrict (openCubeD c s))) :
    E0Neumann (openCube c s) b ≤
      (2 / s ^ 3) * (avoidingGradConst * r +
        ‖divFreeProjCube c (by linarith : 0 < s) (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2) := by
  have hs : 0 < s := by linarith
  have hrs : r ≤ s / 2 := by linarith
  let Q : Set Vec3 := openCubeD c s
  have hQ_open : IsOpen Q := isOpen_openCube c s
  have hQ_fin : volume Q < ⊤ := by
    change volume (openCube c s) < ⊤; rw [volume_openCube c hs.le]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  -- Step 3a: Apply `paperI_reflection_and_L6_cube` to get `b =ᵐ b' + ∇χ` with `b' ∈ L⁶ ⊂ L³`.
  obtain ⟨χ, gχ, b', hb'_L2_c, hb'_L6_c, hχ_wg_c, hgauge_c, hortho, _, _, _, _, _⟩ :=
    paperI_reflection_and_L6_cube c hs hb_cd
  have hb'_L2 : MemLp b' 2 (volume.restrict Q) := hb'_L2_c
  have hb'_L6 : MemLp b' 6 (volume.restrict Q) := hb'_L6_c
  have hχ_wg : HasWeakGradOn Q (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)) := hχ_wg_c
  have hgauge : b =ᵐ[volume.restrict Q] fun x => b' x + gχ x := hgauge_c
  have hclQ : IsCompact (closure Q) := by
    have hsub : Q ⊆ closedBox (fun i => c i - s / 2) (fun i => c i + s / 2) :=
      openBox_subset_closedBox _ _
    exact (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBox _ _))
  obtain ⟨Mb, hMb⟩ := hclQ.exists_bound_of_continuousOn hb_cd.continuous.continuousOn
  have hb_L3 : MemLp b 3 (volume.restrict Q) :=
    MemLp.of_bound hb_cd.continuous.aestronglyMeasurable Mb
      (by filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx; exact hMb x (subset_closure hx))
  have hb'_L3 : MemLp b' 3 (volume.restrict Q) := hb'_L6.mono_exponent (by norm_num)
  have hgχ_L3 : MemLp gχ 3 (volume.restrict Q) := by
    have hdiff : gχ =ᵐ[volume.restrict Q] fun x => b x - b' x := by
      filter_upwards [hgauge] with x hx; rw [hx]; abel
    exact (hb_L3.sub hb'_L3).ae_eq hdiff.symm
  have hE_eq : E0Neumann (openCube c s) b = E0Neumann (openCube c s) b' :=
    E0Neumann_gauge_invariant hs hb_L3 hb'_L3 hgχ_L3 hχ_wg hgauge
  -- Identify `realFieldToL2 hb'_L2 = divFreeProjCube c hs (realFieldToL2 hb_mem)`.
  have hb'_eq_proj : realFieldToL2 hb'_L2 = divFreeProjCube c hs (realFieldToL2 hb_mem) := by
    let χH : H1Space Q := H1Space.ofHasWeakGradOn hχ_wg
    have hsplit : realFieldToL2 hb_mem - χH.grad = realFieldToL2 hb'_L2 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (realFieldToL2 hb_mem) χH.grad,
        (memLp_vecToComplex_of_memLp hb_mem).coeFn_toLp,
        hχ_wg.2.1.coeFn_toLp,
        (memLp_vecToComplex_of_memLp hb'_L2).coeFn_toLp, hgauge] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply]
      dsimp only [realFieldToL2, χH, H1Space.ofHasWeakGradOn]
      rw [h2, h3, h4, h5, map_add, add_sub_cancel_right]
    have hb'_orth : realFieldToL2 hb'_L2 ∈ (gradSubspaceOn Q)ᗮ := by
      intro g hg
      rcases hg with ⟨u, rfl⟩
      rw [inner_eq_zero_symm, L2.inner_def]
      have h0 := hortho u.hasWeakGrad
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_vecToComplex_of_memLp hb'_L2).coeFn_toLp] with x hx
      dsimp only [realFieldToL2]
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (u.grad : Vec3 → Vec3C) x i * star ((vecToComplex 3 (b' x)) i) = (b' x i : ℂ) * (u.grad : Vec3 → Vec3C) x i
      rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [← divFreeProjCube_gauge_invariant c hs (realFieldToL2 hb_mem) χH, hsplit,
      divFreeProjCube_eq_self_of_mem c hs hb'_orth]
  -- Step 3b: Test `E0Neumann Q b'` with real smooth `ψ = avoidingTrialFn c r`.
  let ψ : Vec3 → ℝ := avoidingTrialFn c r
  let ψC : Vec3 → ℂ := fun x => (ψ x : ℂ)
  let gψ : Vec3 → Vec3C := fun x => gradC ψ x
  have hψ_cd : ContDiff ℝ 1 ψC := Complex.ofRealCLM.contDiff.comp ((contDiff_avoidingTrialFn c r).of_le (by simp))
  have hψ_L2 : MemLp ψC 2 (volume.restrict Q) :=
    MemLp.of_bound hψ_cd.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      have hb := avoidingTrialFn_bounds c r x
      simp [ψC, ψ, Real.norm_of_nonneg hb.1, hb.2])
  have hgψ_eq : (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => fderiv ℝ ψC x (stdBasis i))) = gψ := by
    ext x i
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      ((contDiff_avoidingTrialFn c r).differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ ψ) x (stdBasis i) = (fderiv ℝ ψ x (stdBasis i) : ℂ)
    rw [hd.fderiv]; rfl
  have hgψ_L2 : MemLp gψ 2 (volume.restrict Q) := by
    have hcont : Continuous gψ := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
      exact Complex.continuous_ofReal.comp
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp
          ((contDiff_avoidingTrialFn c r).continuous_fderiv (by simp)))
    obtain ⟨Mg, hMg⟩ := hclQ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable Mg
      (by filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx; exact hMg x (subset_closure hx))
  have hψ_wg : HasWeakGradOn Q ψC gψ := by
    have h := HasWeakGradOn.of_contDiff hψ_cd hψ_L2 (by rw [hgψ_eq]; exact hgψ_L2)
    rwa [hgψ_eq] at h
  have hint_mag : Integrable (magGradSq b' ψC gψ) (volume.restrict Q) :=
    integrable_magGradSq_of_memLp_three hs hb'_L3 hψ_wg
  have hray := E0Neumann_mul_le hQ_open b' hψ_wg hint_mag
  -- Exact cross-term cancellation + pointwise bound `‖b' x‖² ψ² ≤ ‖b' x - v_* x‖²`!
  let vStar := targetVorticityField c s r Y
  have hvs_props := targetVorticityField_properties c hs hr hrs hY
  have hmag_le : ∀ x : Vec3,
      magGradSq b' ψC gψ x ≤
        (∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2) + ‖b' x - vStar x‖ ^ 2 := fun x => by
    have hexp : magGradSq b' ψC gψ x =
        (∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2) + ‖b' x‖ ^ 2 * (ψ x) ^ 2 := by
      unfold magGradSq
      have hterm : ∀ i : Fin 3,
          ‖gψ x i + Complex.I * (b' x i : ℂ) * ψC x‖ ^ 2 =
            (fderiv ℝ ψ x (stdBasis i)) ^ 2 + (b' x i) ^ 2 * (ψ x) ^ 2 := fun i => by
        have hre : (gψ x i + Complex.I * (b' x i : ℂ) * ψC x).re = fderiv ℝ ψ x (stdBasis i) := by
          simp [gψ, gradC, ψC]
        have him : (gψ x i + Complex.I * (b' x i : ℂ) * ψC x).im = b' x i * ψ x := by
          simp [gψ, gradC, ψC]
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← norm_sq_vec]
    rw [hexp]
    have hvp : ‖b' x‖ ^ 2 * (ψ x) ^ 2 ≤ ‖b' x - vStar x‖ ^ 2 := by
      by_cases hx : ‖x - c‖ ≤ r
      · dsimp only [ψ]; rw [avoidingTrialFn_eq_zero_of_norm_le c hr hx, zero_pow two_ne_zero, mul_zero]
        exact sq_nonneg _
      · push Not at hx
        have hsq2 : r / Real.sqrt 2 ≤ ‖x - c‖ := by
          have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          exact (div_le_self hr.le h1).trans hx.le
        have hv0 : vStar x = 0 := hvs_props.2.2.1 x hsq2
        rw [hv0, sub_zero]
        have hb := avoidingTrialFn_bounds c r x
        have hψ2 : (ψ x) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
        nlinarith [sq_nonneg ‖b' x‖]
    linarith
  have hint_grad : Integrable (fun x : Vec3 => ∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2) (volume.restrict Q) := by
    have hpt : (fun x : Vec3 => ∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2) = fun x => ‖gψ x‖ ^ 2 := by
      ext x; rw [norm_sq_vecC]; refine Finset.sum_congr rfl fun i _ => by simp [gψ, gradC]
    rw [hpt]; exact hgψ_L2.norm.integrable_sq
  have hint_diff : Integrable (fun x : Vec3 => ‖b' x - vStar x‖ ^ 2) (volume.restrict Q) :=
    (hb'_L2.sub hv_mem).norm.integrable_sq
  have hdiff_eq : ∫ x in Q, ‖b' x - vStar x‖ ^ 2 =
      ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2 := by
    rw [← hb'_eq_proj, norm_sq_Lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (realFieldToL2 hb'_L2) (realFieldToL2 hv_mem),
      (memLp_vecToComplex_of_memLp hb'_L2).coeFn_toLp,
      (memLp_vecToComplex_of_memLp hv_mem).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply]; dsimp only [realFieldToL2]; rw [h2, h3, ← map_sub, (vecToComplex 3).norm_map]
  have hψC_sq : ∫ x in Q, ‖ψC x‖ ^ 2 = ∫ x in Q, (ψ x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by simp [ψC])
  have hψ_lo : s ^ 3 / 2 ≤ ∫ x in Q, (ψ x) ^ 2 := avoidingTrialFn_L2_lower c hs4 hr hr2
  have hgrad_hi : ∫ x in Q, ∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2 ≤ avoidingGradConst * r :=
    avoidingTrialFn_grad_sq_bound c hs hr
  have hprod_le : E0Neumann (openCube c s) b * (s ^ 3 / 2) ≤
      avoidingGradConst * r + ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2 := by
    calc E0Neumann (openCube c s) b * (s ^ 3 / 2)
        = E0Neumann (openCube c s) b' * (s ^ 3 / 2) := by rw [hE_eq]
      _ ≤ E0Neumann (openCube c s) b' * ∫ x in Q, ‖ψC x‖ ^ 2 := by
          rw [hψC_sq]; exact mul_le_mul_of_nonneg_left hψ_lo (E0Neumann_nonneg _ _)
      _ ≤ ∫ x in Q, magGradSq b' ψC gψ x := hray
      _ ≤ ∫ x in Q, ((∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2) + ‖b' x - vStar x‖ ^ 2) :=
          integral_mono_ae hint_mag (hint_grad.add hint_diff) (Eventually.of_forall hmag_le)
      _ = (∫ x in Q, ∑ i : Fin 3, (fderiv ℝ ψ x (stdBasis i)) ^ 2) + ∫ x in Q, ‖b' x - vStar x‖ ^ 2 :=
          integral_add hint_grad hint_diff
      _ ≤ avoidingGradConst * r +
            ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2 := by
          rw [hdiff_eq]; linarith
  have hs3_pos : 0 < s ^ 3 := by positivity
  calc E0Neumann (openCube c s) b
      = (2 / s ^ 3) * (E0Neumann (openCube c s) b * (s ^ 3 / 2)) := by field_simp [hs3_pos.ne']
    _ ≤ (2 / s ^ 3) * (avoidingGradConst * r +
          ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

/-! #### Remark C.3: Sharp 3D Dirichlet Ball Poincaré Inequality & Vorticity Concentration -/

/-- Auxiliary 1D calculus inequality: `(s² - 3) sin s + 3 s cos s ≤ 0` for all `s ∈ [0, π]`. -/
private lemma bessel_correction_nonpos {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    (s ^ 2 - 3) * Real.sin s + 3 * s * Real.cos s ≤ 0 := by
  let p : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (t * Real.sin t) t := fun t => by
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hp_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ p t := fun t ht => by
    have hmono : MonotoneOn p (Set.Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (fun x _ => (hp_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hp_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hp_deriv x).deriv]
          have hmem : x ∈ Set.Icc (0 : ℝ) Real.pi := interior_subset hx
          exact mul_nonneg hmem.1 (Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2))
    have h0 := hmono ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
    simpa [p] using h0
  let h : ℝ → ℝ := fun t => (t ^ 2 - 3) * Real.sin t + 3 * t * Real.cos t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (-(t * p t)) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - 3) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 3)
    have h2 := h1.mul (Real.hasDerivAt_sin t)
    have h3 : HasDerivAt (fun r : ℝ => 3 * r) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    have h4 := h3.mul (Real.hasDerivAt_cos t)
    exact (h2.add h4).congr_deriv (by dsimp only [p]; ring)
  have hanti : AntitoneOn h (Set.Icc (0 : ℝ) Real.pi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hh_deriv x).deriv]
        have hmem : x ∈ Set.Icc (0 : ℝ) Real.pi := interior_subset hx
        exact neg_nonpos.mpr (mul_nonneg hmem.1 (hp_nonneg x hmem)))
  have hle := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs0, hspi⟩ hs0
  simpa [h] using hle

/-- Helper: exact Laplacian of the smooth regularized spherical Bessel ground state
`w(x) = sin(α ρ(x)) / ρ(x)` with `ρ(x) = √(‖x - c‖² + ε²)` (`ε > 0`):
`∑ i, ∂_i (∂_i w) x = -α² w x + (ε² / ρ(x)⁵) * ((α ρ(x))² - 3) sin(α ρ(x)) + 3 α ρ(x) cos(α ρ(x))`. -/
private lemma regularized_bessel_laplacian (c : Vec3) {α ε : ℝ} (hε : 0 < ε) (x : Vec3) :
    let ρ : Vec3 → ℝ := fun y => Real.sqrt (‖y - c‖ ^ 2 + ε ^ 2)
    let w : Vec3 → ℝ := fun y => Real.sin (α * ρ y) / ρ y
    ContDiff ℝ ∞ w ∧
    ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) =
      -α ^ 2 * w x + (ε ^ 2 / (ρ x) ^ 5) *
        (((α * ρ x) ^ 2 - 3) * Real.sin (α * ρ x) + 3 * (α * ρ x) * Real.cos (α * ρ x)) := by
  intro ρ w
  have hρ_pos : ∀ y : Vec3, 0 < ρ y := fun y => Real.sqrt_pos.mpr (by positivity)
  have hρ_cd : ContDiff ℝ ∞ ρ := by
    have hsq : ContDiff ℝ ∞ (fun y : Vec3 => ‖y - c‖ ^ 2 + ε ^ 2) :=
      (contDiff_norm_sub_sq c).add contDiff_const
    exact hsq.sqrt fun y => by positivity
  have hw_cd : ContDiff ℝ ∞ w :=
    (Real.contDiff_sin.comp (contDiff_const.mul hρ_cd)).div hρ_cd fun y => (hρ_pos y).ne'
  refine ⟨hw_cd, ?_⟩
  let g : ℝ → ℝ := fun t => Real.sin (α * t) / t
  let g' : ℝ → ℝ := fun t => (α * t * Real.cos (α * t) - Real.sin (α * t)) / t ^ 2
  let g'' : ℝ → ℝ := fun t =>
    (-(α ^ 2) * t ^ 2 * Real.sin (α * t) - 2 * α * t * Real.cos (α * t) + 2 * Real.sin (α * t)) / t ^ 3
  have hg1 : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (g' t) t := fun t ht => by
    have hsin : HasDerivAt (fun r => Real.sin (α * r)) (α * Real.cos (α * t)) t := by
      have h := ((hasDerivAt_id t).const_mul α).sin
      exact h.congr_deriv (by simp only [id_eq]; ring)
    exact (hsin.div (hasDerivAt_id t) ht).congr_deriv (by dsimp only [g']; simp only [id_eq]; ring)
  have hg2 : ∀ t : ℝ, t ≠ 0 → HasDerivAt g' (g'' t) t := fun t ht => by
    have hcos : HasDerivAt (fun r => Real.cos (α * r)) (-(α * Real.sin (α * t))) t := by
      have h := ((hasDerivAt_id t).const_mul α).cos
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hsin : HasDerivAt (fun r => Real.sin (α * r)) (α * Real.cos (α * t)) t := by
      have h := ((hasDerivAt_id t).const_mul α).sin
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hnum : HasDerivAt (fun r => α * r * Real.cos (α * r) - Real.sin (α * r))
        (-(α ^ 2) * t * Real.sin (α * t)) t := by
      have h1 : HasDerivAt (fun r => α * r) α t := by simpa using (hasDerivAt_id t).const_mul α
      exact ((h1.mul hcos).sub hsin).congr_deriv (by ring)
    have hden : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hq := hnum.div hden (pow_ne_zero 2 ht)
    refine hq.congr_deriv ?_
    dsimp only [g'']; field_simp [ht]; ring
  have hdρ : ∀ (y : Vec3) (i : Fin 3),
      fderiv ℝ ρ y (stdBasis i) = (y i - c i) / ρ y := fun y i => by
    have hsq : HasFDerivAt (fun z : Vec3 => ‖z - c‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ (y - c)) y :=
      (hasFDerivAt_norm_sub_sq c y).add_const (ε ^ 2)
    have hrt := (Real.hasDerivAt_sqrt (by positivity : ‖y - c‖ ^ 2 + ε ^ 2 ≠ 0)).comp_hasFDerivAt y hsq
    change fderiv ℝ ((fun t => Real.sqrt t) ∘ fun z : Vec3 => ‖z - c‖ ^ 2 + ε ^ 2) y (stdBasis i) = _
    rw [hrt.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hyi : ⟪y - c, stdBasis i⟫_ℝ = y i - c i := by
      rw [real_inner_comm]; simp [stdBasis, PiLp.inner_apply, PiLp.sub_apply]
    rw [hyi]; dsimp only [ρ]; field_simp [(hρ_pos y).ne']
  have hdw : ∀ (y : Vec3) (i : Fin 3),
      fderiv ℝ w y (stdBasis i) = g' (ρ y) * ((y i - c i) / ρ y) := fun y i => by
    have hcomp := (hg1 (ρ y) (hρ_pos y).ne').comp_hasFDerivAt y (hρ_cd.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (g ∘ ρ) y (stdBasis i) = _
    rw [hcomp.fderiv, smul_apply, smul_eq_mul, hdρ y i, mul_comm]
  have hd2w : ∀ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) =
        g'' (ρ x) * ((x i - c i) / ρ x) ^ 2 + g' (ρ x) * (1 / ρ x - (x i - c i) ^ 2 / (ρ x) ^ 3) := fun i => by
    have hfun : (fun y : Vec3 => fderiv ℝ w y (stdBasis i)) = fun y => g' (ρ y) * ((y i - c i) / ρ y) :=
      funext fun y => hdw y i
    rw [hfun]
    have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
    have hline : HasDerivAt (fun t : ℝ => x + t • stdBasis i) (stdBasis i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis i)).const_add x
    have hρ_line : HasDerivAt (fun t : ℝ => ρ (x + t • stdBasis i)) ((x i - c i) / ρ x) 0 := by
      have hsq_line : HasDerivAt (fun t : ℝ => ‖(x + t • stdBasis i) - c‖ ^ 2 + ε ^ 2)
          (2 * (x i - c i)) 0 := by
        have heq : (fun t : ℝ => ‖(x + t • stdBasis i) - c‖ ^ 2 + ε ^ 2) =
            fun t => (‖x - c‖ ^ 2 + ε ^ 2) + 2 * (x i - c i) * t + t ^ 2 := by
          ext t
          rw [norm_sq_vec, norm_sq_vec]
          have hsub : ∀ j : Fin 3, ((x + t • stdBasis i - c) j) ^ 2 =
              ((x - c) j) ^ 2 + if j = i then 2 * (x i - c i) * t + t ^ 2 else 0 := fun j => by
            by_cases hji : j = i
            · subst hji; simp [stdBasis, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
            · simp [stdBasis, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hji]
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp only [↓reduceIte]
          ring
        rw [heq]
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (x i - c i))).const_add (‖x - c‖ ^ 2 + ε ^ 2)
        have h2 := h1.add (hasDerivAt_pow 2 (0 : ℝ))
        exact h2.congr_deriv (by simp)
      have hrt := hsq_line.sqrt (by simp; positivity)
      exact hrt.congr_deriv (by simp only [zero_smul, add_zero]; dsimp only [ρ]; field_simp [(hρ_pos x).ne'])
    have hg'_line : HasDerivAt (fun t : ℝ => g' (ρ (x + t • stdBasis i)))
        (g'' (ρ x) * ((x i - c i) / ρ x)) 0 := by
      have hc := (hg2 (ρ x) (hρ_pos x).ne').comp_of_eq (0 : ℝ) hρ_line (by simp)
      exact hc
    have hcoord_line : HasDerivAt (fun t : ℝ => (x + t • stdBasis i) i - c i) 1 0 := by
      have heq : (fun t : ℝ => (x + t • stdBasis i) i - c i) = fun t => (x i - c i) + t := by
        ext t; simp [stdBasis, PiLp.add_apply, PiLp.smul_apply]; ring
      rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i - c i)
    have hfrac_line : HasDerivAt (fun t : ℝ => ((x + t • stdBasis i) i - c i) / ρ (x + t • stdBasis i))
        (1 / ρ x - (x i - c i) ^ 2 / (ρ x) ^ 3) 0 := by
      have hq := hcoord_line.div hρ_line (by rw [h0]; exact (hρ_pos x).ne')
      refine hq.congr_deriv ?_
      have hne := (hρ_pos x).ne'
      simp only [zero_smul, add_zero]
      field_simp [hne]
    have hprod_line := hg'_line.mul hfrac_line
    have hfd_line : HasDerivAt (fun t : ℝ => g' (ρ (x + t • stdBasis i)) *
          (((x + t • stdBasis i) i - c i) / ρ (x + t • stdBasis i)))
        (fderiv ℝ (fun y => g' (ρ y) * ((y i - c i) / ρ y)) x (stdBasis i)) 0 := by
      have hcd_p : ContDiff ℝ ∞ (fun y : Vec3 => g' (ρ y) * ((y i - c i) / ρ y)) := by
        rw [← hfun]
        exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hw_cd.fderiv_right (m := ∞) (by simp))
      have hcd_at : HasFDerivAt (fun y : Vec3 => g' (ρ y) * ((y i - c i) / ρ y))
          (fderiv ℝ (fun y : Vec3 => g' (ρ y) * ((y i - c i) / ρ y)) x) (x + (0 : ℝ) • stdBasis i) := by
        rw [h0]; exact (hcd_p.differentiable (by simp) x).hasFDerivAt
      exact hcd_at.comp_hasDerivAt 0 hline
    rw [hfd_line.unique hprod_line]
    simp only [zero_smul, add_zero]; ring
  simp_rw [hd2w, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_sq : ∑ i : Fin 3, (x i - c i) ^ 2 = (ρ x) ^ 2 - ε ^ 2 := by
    have h1 : ∑ i : Fin 3, (x i - c i) ^ 2 = ‖x - c‖ ^ 2 := by
      rw [norm_sq_vec]; refine Finset.sum_congr rfl fun i _ => by simp [PiLp.sub_apply]
    have h2 : (ρ x) ^ 2 = ‖x - c‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    linarith
  have hsum1 : ∑ i : Fin 3, ((x i - c i) / ρ x) ^ 2 = ((ρ x) ^ 2 - ε ^ 2) / (ρ x) ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div, hsum_sq]
  have hsum2 : ∑ i : Fin 3, (1 / ρ x - (x i - c i) ^ 2 / (ρ x) ^ 3) =
      3 / ρ x - ((ρ x) ^ 2 - ε ^ 2) / (ρ x) ^ 3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hsum_sq]; ring
  rw [hsum1, hsum2]
  have hne := (hρ_pos x).ne'
  dsimp only [w, g', g'']
  field_simp [hne]; ring

/-- **Sharp 3D Dirichlet Ball Poincaré Inequality (`λ₁(B_r) = (π / r)²`)**:
for every `u ∈ C_c^∞(B_r(c); ℝ)` supported inside `closedBall c R` (`0 < R < r`),
`(π / r)² ∫_{ℝ³} u² ≤ ∫_{ℝ³} |∇ u|²`. -/
theorem dirichlet_ball_poincare_3d (c : Vec3) {R r : ℝ} (hR : 0 < R) (hRr : R < r)
    {u : Vec3 → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_supp : tsupport u ⊆ Metric.closedBall c R) :
    (Real.pi / r) ^ 2 * ∫ x : Vec3, (u x) ^ 2 ≤
      ∫ x : Vec3, ∑ i : Fin 3, (fderiv ℝ u x (stdBasis i)) ^ 2 := by
  classical
  have hr : 0 < r := hR.trans hRr
  let α : ℝ := Real.pi / r
  let ε : ℝ := Real.sqrt ((r ^ 2 - R ^ 2) / 2)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by nlinarith)
  have hε_sq : ε ^ 2 = (r ^ 2 - R ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
  let ρ : Vec3 → ℝ := fun y => Real.sqrt (‖y - c‖ ^ 2 + ε ^ 2)
  let w : Vec3 → ℝ := fun y => Real.sin (α * ρ y) / ρ y
  have hρ_pos : ∀ y : Vec3, 0 < ρ y := fun y => Real.sqrt_pos.mpr (by positivity)
  have hw_cd : ContDiff ℝ ∞ w := (regularized_bessel_laplacian c hε_pos c).1
  have hρ_lt_r : ∀ y ∈ Metric.closedBall c R, ρ y < r := fun y hy => by
    have hnorm : ‖y - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hsq : ‖y - c‖ ^ 2 + ε ^ 2 < r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; nlinarith
    exact (Real.sqrt_lt' hr).mpr hsq
  have hw_pos : ∀ y ∈ Metric.closedBall c R, 0 < w y := fun y hy => by
    have h1 : 0 < α * ρ y := mul_pos (div_pos Real.pi_pos hr) (hρ_pos y)
    have h2 : α * ρ y < Real.pi := by
      dsimp only [α]; rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
      exact mul_lt_mul_of_pos_left (hρ_lt_r y hy) Real.pi_pos
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2) (hρ_pos y)
  -- Smooth quotient `f(x) = u(x) / w(x)` on `closedBall c R` (`0` outside) with `u = f * w` everywhere!
  let f : Vec3 → ℝ := fun x => if x ∈ Metric.ball c r then u x / w x else 0
  have hu_zero_out : ∀ x : Vec3, x ∉ Metric.closedBall c R → u x = 0 := fun x hx => by
    by_contra hne; exact hx (hu_supp (subset_tsupport _ hne))
  have hf_eq : ∀ x : Vec3, u x = f x * w x := fun x => by
    by_cases hx : x ∈ Metric.closedBall c R
    · have hxb : x ∈ Metric.ball c r :=
        Metric.closedBall_subset_ball hRr hx
      simp only [f, hxb, ↓reduceIte]
      exact (div_mul_cancel₀ _ (hw_pos x hx).ne').symm
    · rw [hu_zero_out x hx]
      dsimp only [f]
      split_ifs
      · rw [hu_zero_out x hx, zero_div, zero_mul]
      · rw [zero_mul]
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.closedBall c R
    · have hopen_pos : IsOpen {y : Vec3 | y ∈ Metric.ball c r ∧ 0 < w y} :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const hw_cd.continuous)
      have hx_in : x ∈ {y : Vec3 | y ∈ Metric.ball c r ∧ 0 < w y} :=
        ⟨Metric.closedBall_subset_ball hRr hx, hw_pos x hx⟩
      have hev : f =ᶠ[𝓝 x] fun y => u y / w y := by
        filter_upwards [hopen_pos.mem_nhds hx_in] with y hy
        dsimp only [f]
        split_ifs with h1
        · rfl
        · exact (h1 hy.1).elim
      exact (hu_cd.contDiffAt.div hw_cd.contDiffAt (hw_pos x hx).ne').congr_of_eventuallyEq hev
    · have hopen : IsOpen (Metric.closedBall c R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        dsimp only [f, Pi.zero_apply]
        split_ifs
        · rw [hu_zero_out y hy, zero_div]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    dsimp only [f]
    split_ifs
    · rw [hu_zero_out x hnot, zero_div]
    · rfl
  -- Pointwise identity: `(∂_i u)² = w² (∂_i f)² + ∂_i (f² w ∂_i w) - f² w (∂_i² w)`.
  have hpt_id : ∀ (i : Fin 3) (x : Vec3),
      (fderiv ℝ u x (stdBasis i)) ^ 2 =
        (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2 +
        fderiv ℝ (fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)) x (stdBasis i) -
        (f x) ^ 2 * w x * fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) := fun i x => by
    have hdu : fderiv ℝ u x (stdBasis i) =
        fderiv ℝ f x (stdBasis i) * w x + f x * fderiv ℝ w x (stdBasis i) := by
      have h1 : u = f * w := funext hf_eq
      rw [h1]
      have hd := (hf_cd.differentiable (by simp) x).hasFDerivAt.mul (hw_cd.differentiable (by simp) x).hasFDerivAt
      rw [hd.fderiv]; simp [smul_eq_mul]; ring
    have hdw_cd : ContDiff ℝ ∞ (fun y => fderiv ℝ w y (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hw_cd.fderiv_right (m := ∞) (by simp))
    have hdiv_term : fderiv ℝ (fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)) x (stdBasis i) =
        2 * f x * fderiv ℝ f x (stdBasis i) * w x * fderiv ℝ w x (stdBasis i) +
        (f x) ^ 2 * (fderiv ℝ w x (stdBasis i)) ^ 2 +
        (f x) ^ 2 * w x * fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) := by
      have hf2 : HasFDerivAt (fun y => (f y) ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
        have h := (hf_cd.differentiable (by simp) x).hasFDerivAt.pow 2
        exact h.congr_fderiv (by ext v; simp)
      have hfw := hf2.mul (hw_cd.differentiable (by simp) x).hasFDerivAt
      have hall := hfw.mul (hdw_cd.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ ((fun y => (f y) ^ 2) * w * fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) = _
      rw [hall.fderiv]; simp [smul_eq_mul]; ring
    rw [hdu, hdiv_term]; ring
  -- Integral of the total derivative `∂_i (f² w ∂_i w)` vanishes by `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` with `1`.
  have hdiv_zero : ∀ i : Fin 3,
      ∫ x : Vec3, fderiv ℝ (fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)) x (stdBasis i) = 0 := fun i => by
    let G : Vec3 → ℝ := fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)
    have hG_cd : ContDiff ℝ ∞ G :=
      ((hf_cd.pow 2).mul hw_cd).mul
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hw_cd.fderiv_right (m := ∞) (by simp)))
    have hG_cs : HasCompactSupport G := ((hasCompactSupport_sq_real hf_cs).mul_right).mul_right
    have h1 : Integrable (fun x : Vec3 => fderiv ℝ (fun _ : Vec3 => (1 : ℝ)) x (stdBasis i) * G x) volume := by
      simp
    have h2 : Integrable (fun x : Vec3 => (1 : ℝ) * fderiv ℝ G x (stdBasis i)) volume := by
      have hcont : Continuous (fun x : Vec3 => (1 : ℝ) * fderiv ℝ G x (stdBasis i)) :=
        continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp
          (hG_cd.continuous_fderiv (by simp)))
      have hcs : HasCompactSupport (fun x : Vec3 => fderiv ℝ G x (stdBasis i)) :=
        (hG_cs.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])
      exact hcont.integrable_of_hasCompactSupport hcs.mul_left
    have h0 : Integrable (fun x : Vec3 => (1 : ℝ) * G x) volume := by
      simpa using hG_cd.continuous.integrable_of_hasCompactSupport hG_cs
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => (1 : ℝ))
      (g := G) (v := stdBasis i) h1 h2 h0 (fun _ _ => differentiableAt_const 1)
      (fun x _ => hG_cd.differentiable (by simp) x)
    simpa [G] using hibp
  -- Ground-state pointwise lower bound: `-w(x) Δw(x) ≥ α² w(x)²` on `closedBall c R`.
  have hgs_bound : ∀ x : Vec3,
      α ^ 2 * (u x) ^ 2 ≤
        (∑ i : Fin 3, (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2) -
        (f x) ^ 2 * w x * ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) := fun x => by
    by_cases hx : x ∈ Metric.closedBall c R
    · have hlap := (regularized_bessel_laplacian c (α := α) hε_pos x).2
      have hcorr : ((α * ρ x) ^ 2 - 3) * Real.sin (α * ρ x) + 3 * (α * ρ x) * Real.cos (α * ρ x) ≤ 0 := by
        refine bessel_correction_nonpos (mul_nonneg (div_nonneg Real.pi_pos.le hr.le) (hρ_pos x).le) ?_
        dsimp only [α]; rw [div_mul_eq_mul_div, div_le_iff₀ hr]
        exact mul_le_mul_of_nonneg_left (hρ_lt_r x hx).le Real.pi_pos.le
      have hlap_le : ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) ≤ -α ^ 2 * w x := by
        rw [hlap]
        have hterm : (ε ^ 2 / (ρ x) ^ 5) *
            (((α * ρ x) ^ 2 - 3) * Real.sin (α * ρ x) + 3 * (α * ρ x) * Real.cos (α * ρ x)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) (pow_nonneg (hρ_pos x).le 5)) hcorr
        linarith
      have hfw_nn : 0 ≤ (f x) ^ 2 * w x := mul_nonneg (sq_nonneg _) (hw_pos x hx).le
      have hgrad_nn : 0 ≤ ∑ i : Fin 3, (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hlap_le hfw_nn
      have hu2 : (u x) ^ 2 = (f x) ^ 2 * (w x) ^ 2 := by rw [hf_eq x, mul_pow]
      rw [hu2]; nlinarith
    · have hf0 : f x = 0 := by
        dsimp only [f]
        split_ifs
        · rw [hu_zero_out x hx, zero_div]
        · rfl
      rw [hu_zero_out x hx, hf0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Integrate over `ℝ³`!
  have hu_cs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) ((subset_tsupport _).trans hu_supp)
  have hint_u2 : Integrable (fun x : Vec3 => α ^ 2 * (u x) ^ 2) volume :=
    ((hu_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_real hu_cs)).const_mul _
  have hint_rhs1 : ∀ i : Fin 3, Integrable (fun x : Vec3 => (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2) volume := fun i => by
    have hcont : Continuous (fun x : Vec3 => (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2) :=
      (hw_cd.continuous.pow 2).mul (((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp
        (hf_cd.continuous_fderiv (by simp))).pow 2)
    have hcs_df : HasCompactSupport (fun x : Vec3 => fderiv ℝ f x (stdBasis i)) :=
      (hf_cs.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])
    have hcs : HasCompactSupport (fun x : Vec3 => (fderiv ℝ f x (stdBasis i)) ^ 2) :=
      hasCompactSupport_sq_real hcs_df
    exact hcont.integrable_of_hasCompactSupport hcs.mul_left
  have hint_rhs2 : ∀ i : Fin 3, Integrable (fun x : Vec3 =>
      (f x) ^ 2 * w x * fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i)) volume := fun i => by
    have hcont : Continuous (fun x : Vec3 =>
        (f x) ^ 2 * w x * fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i)) :=
      ((hf_cd.continuous.pow 2).mul hw_cd.continuous).mul
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp
          (((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp
            (hw_cd.fderiv_right (m := ∞) (by simp))).continuous_fderiv (by simp)))
    exact hcont.integrable_of_hasCompactSupport (((hasCompactSupport_sq_real hf_cs).mul_right).mul_right)
  have hint_div : ∀ i : Fin 3, Integrable (fun x : Vec3 =>
      fderiv ℝ (fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)) x (stdBasis i)) volume := fun i => by
    let G : Vec3 → ℝ := fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)
    have hG_cd : ContDiff ℝ ∞ G :=
      ((hf_cd.pow 2).mul hw_cd).mul
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hw_cd.fderiv_right (m := ∞) (by simp)))
    have hG_cs : HasCompactSupport G := ((hasCompactSupport_sq_real hf_cs).mul_right).mul_right
    have hcont : Continuous (fun x : Vec3 => fderiv ℝ G x (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp (hG_cd.continuous_fderiv (by simp))
    exact hcont.integrable_of_hasCompactSupport ((hG_cs.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0]))
  have hint_sum_gs : Integrable (fun x : Vec3 =>
      (∑ i : Fin 3, (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2) -
      (f x) ^ 2 * w x * ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i)) volume := by
    have h2 : Integrable (fun x : Vec3 =>
        ∑ i : Fin 3, (f x) ^ 2 * w x * fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i)) volume :=
      integrable_finsetSum Finset.univ fun i _ => hint_rhs2 i
    exact ((integrable_finsetSum Finset.univ fun i _ => hint_rhs1 i).sub h2).congr
      (Eventually.of_forall fun x => by simp [Finset.mul_sum])
  have hsum_eq : ∫ x : Vec3, ∑ i : Fin 3, (fderiv ℝ u x (stdBasis i)) ^ 2 =
      ∫ x : Vec3, ((∑ i : Fin 3, (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2) -
        (f x) ^ 2 * w x * ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i)) := by
    have hpt_sum : (fun x : Vec3 => ∑ i : Fin 3, (fderiv ℝ u x (stdBasis i)) ^ 2) =
        fun x => ((∑ i : Fin 3, (w x) ^ 2 * (fderiv ℝ f x (stdBasis i)) ^ 2) -
          (f x) ^ 2 * w x * ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i)) +
          ∑ i : Fin 3, fderiv ℝ (fun y => (f y) ^ 2 * w y * fderiv ℝ w y (stdBasis i)) x (stdBasis i) := by
      ext x
      simp_rw [hpt_id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hpt_sum, integral_add hint_sum_gs (integrable_finsetSum Finset.univ fun i _ => hint_div i),
      integral_finsetSum Finset.univ fun i _ => hint_div i]
    simp_rw [hdiv_zero, Finset.sum_const_zero, add_zero]
  rw [← integral_const_mul, hsum_eq]
  exact integral_mono hint_u2 hint_sum_gs hgs_bound

/-- **Paper I, Remark C.3 (`‖curl v_*‖ = ‖∇ v_*‖ ≥ (π / r) ‖v_*‖`)**:
For the compactly supported divergence-free target field `v_* = targetVorticityField c s r Y`
supported in `B_r(c) ⊂ openCubeD c s`, its `L²(Q)` curl norm equals its `L²(Q)` gradient norm
and is bounded below by `(π / r) ‖v_*‖_{L²(Q)}`. -/
theorem paperI_remark_C_3_vorticity_concentration (c : Vec3) {s r Y : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s / 2) (hY : 0 < Y) :
    let vStar := targetVorticityField c s r Y
    Real.sqrt (∫ x in openCubeD c s, ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) =
      Real.sqrt (∫ x in openCubeD c s, ∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2) ∧
    (Real.pi / r) * Real.sqrt (∫ x in openCubeD c s, ‖vStar x‖ ^ 2) ≤
      Real.sqrt (∫ x in openCubeD c s, ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) := by
  intro vStar
  let Q : Set Vec3 := openCubeD c s
  have hvs := targetVorticityField_properties c hs hr hrs hY
  have hR_lt : r / Real.sqrt 2 < r :=
    div_lt_self hr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hsupp_Q : Metric.closedBall c (r / Real.sqrt 2) ⊆ Q :=
    closedBall_subset_openCubeD (hR_lt.trans_le hrs)
  have hv_coord_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => vStar y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hvs.1
  have hv_coord_supp : ∀ i : Fin 3, tsupport (fun y => vStar y i) ⊆ Metric.closedBall c (r / Real.sqrt 2) := fun i =>
    (closure_mono fun y hy => by
      rw [Function.mem_support] at hy ⊢
      exact fun h0 => hy (by dsimp only [vStar]; rw [h0]; rfl)).trans hvs.2.1
  have hv_coord_cs : ∀ i : Fin 3, HasCompactSupport (fun y => vStar y i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2))
      ((subset_tsupport _).trans (hv_coord_supp i))
  -- Exact divergence-free property of `vStar`: `∂_0 v_0 + ∂_1 v_1 + ∂_2 v_2 = 0` everywhere!
  have hv_div0 : ∀ x : Vec3, ∑ i : Fin 3, fderiv ℝ (fun y => vStar y i) x (stdBasis i) = 0 := fun x => by
    let α : ℝ := Real.sqrt (Y * s ^ 3 / ∫ y in openCubeD c s, ‖targetVorticityRaw c r y‖ ^ 2)
    have h0 : (fun y => vStar y 0) = fun y => α * fderiv ℝ (targetRadialBump c r) y (stdBasis 1) := by
      ext y; rfl
    have h1 : (fun y => vStar y 1) = fun y => -(α * fderiv ℝ (targetRadialBump c r) y (stdBasis 0)) := by
      ext y; change α * (-fderiv ℝ (targetRadialBump c r) y (stdBasis 0)) = _; ring
    have h2 : (fun y => vStar y 2) = fun _ => 0 := by ext y; simp [vStar, targetVorticityField, targetVorticityRaw]
    rw [Fin.sum_univ_three, h0, h1, h2]
    have hφ := contDiff_targetRadialBump c r
    have hd0 : fderiv ℝ (fun y => α * fderiv ℝ (targetRadialBump c r) y (stdBasis 1)) x (stdBasis 0) =
        α * fderiv ℝ (fun y => fderiv ℝ (targetRadialBump c r) y (stdBasis 1)) x (stdBasis 0) := by
      have h := (((ContinuousLinearMap.apply ℝ ℝ (stdBasis 1)).contDiff.comp
        (hφ.fderiv_right (m := ∞) (by simp))).differentiable (by simp) x).hasFDerivAt.const_mul α
      change fderiv ℝ (fun y => α * (⇑(ContinuousLinearMap.apply ℝ ℝ (stdBasis 1)) ∘ fderiv ℝ (targetRadialBump c r)) y) x (stdBasis 0) = _
      rw [h.fderiv]; rfl
    have hd1 : fderiv ℝ (fun y => -(α * fderiv ℝ (targetRadialBump c r) y (stdBasis 0))) x (stdBasis 1) =
        -(α * fderiv ℝ (fun y => fderiv ℝ (targetRadialBump c r) y (stdBasis 0)) x (stdBasis 1)) := by
      have h := ((((ContinuousLinearMap.apply ℝ ℝ (stdBasis 0)).contDiff.comp
        (hφ.fderiv_right (m := ∞) (by simp))).differentiable (by simp) x).hasFDerivAt.const_mul α).neg
      change fderiv ℝ (-fun y => α * (⇑(ContinuousLinearMap.apply ℝ ℝ (stdBasis 0)) ∘ fderiv ℝ (targetRadialBump c r)) y) x (stdBasis 1) = _
      rw [h.fderiv]; rfl
    rw [hd0, hd1, fderiv_stdBasis_comm hφ 0 1 x]; simp
  -- Integrate by parts twice: `∫ (∂_i v_j)(∂_j v_i) = ∫ (∂_i v_i)(∂_j v_j)`.
  have hibp_cross : ∀ i j : Fin 3,
      ∫ x : Vec3, fderiv ℝ (fun y => vStar y j) x (stdBasis i) *
          fderiv ℝ (fun y => vStar y i) x (stdBasis j) =
        ∫ x : Vec3, fderiv ℝ (fun y => vStar y i) x (stdBasis i) *
          fderiv ℝ (fun y => vStar y j) x (stdBasis j) := fun i j => by
    let vi := fun y : Vec3 => vStar y i
    let vj := fun y : Vec3 => vStar y j
    have hd_cd : ∀ k l : Fin 3, ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => vStar z k) y (stdBasis l)) := fun k l =>
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis l)).contDiff.comp
        ((hv_coord_cd k).fderiv_right (m := ∞) (by simp))
    have hd_cs : ∀ k l : Fin 3, HasCompactSupport (fun y => fderiv ℝ (fun z => vStar z k) y (stdBasis l)) := fun k l =>
      ((hv_coord_cs k).fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])
    have hint_prod : ∀ {f g : Vec3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → HasCompactSupport f →
        Integrable (fun x : Vec3 => f x * g x) volume := fun hf hg hcs =>
      (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcs.mul_right
    have hstep1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => fderiv ℝ vj y (stdBasis i)) (g := vi) (v := stdBasis j)
      (hint_prod ((ContinuousLinearMap.apply ℝ ℝ (stdBasis j)).contDiff.comp
        ((hd_cd j i).fderiv_right (m := ∞) (by simp))) (hv_coord_cd i)
        (((hd_cs j i).fderiv ℝ).mono fun x hx h0 => hx (by dsimp only [vj]; rw [h0]; rfl)))
      (hint_prod (hd_cd j i) (hd_cd i j) (hd_cs j i))
      (hint_prod (hd_cd j i) (hv_coord_cd i) (hd_cs j i))
      (fun x _ => (hd_cd j i).differentiable (by simp) x)
      (fun x _ => (hv_coord_cd i).differentiable (by simp) x)
    have hstep2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => fderiv ℝ vj y (stdBasis j)) (g := vi) (v := stdBasis i)
      (hint_prod ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp
        ((hd_cd j j).fderiv_right (m := ∞) (by simp))) (hv_coord_cd i)
        (((hd_cs j j).fderiv ℝ).mono fun x hx h0 => hx (by dsimp only [vj]; rw [h0]; rfl)))
      (hint_prod (hd_cd j j) (hd_cd i i) (hd_cs j j))
      (hint_prod (hd_cd j j) (hv_coord_cd i) (hd_cs j j))
      (fun x _ => (hd_cd j j).differentiable (by simp) x)
      (fun x _ => (hv_coord_cd i).differentiable (by simp) x)
    have hsym_eq : ∫ x : Vec3, fderiv ℝ (fun y => fderiv ℝ vj y (stdBasis i)) x (stdBasis j) * vi x =
        ∫ x : Vec3, fderiv ℝ (fun y => fderiv ℝ vj y (stdBasis j)) x (stdBasis i) * vi x :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only [vi, vj]; rw [fderiv_stdBasis_comm (hv_coord_cd j) j i x])
    calc ∫ x : Vec3, fderiv ℝ vj x (stdBasis i) * fderiv ℝ vi x (stdBasis j)
        = -∫ x : Vec3, fderiv ℝ (fun y => fderiv ℝ vj y (stdBasis i)) x (stdBasis j) * vi x := hstep1
      _ = -∫ x : Vec3, fderiv ℝ (fun y => fderiv ℝ vj y (stdBasis j)) x (stdBasis i) * vi x := by rw [hsym_eq]
      _ = ∫ x : Vec3, fderiv ℝ vj x (stdBasis j) * fderiv ℝ vi x (stdBasis i) := hstep2.symm
      _ = ∫ x : Vec3, fderiv ℝ vi x (stdBasis i) * fderiv ℝ vj x (stdBasis j) :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  -- Exact pointwise formula for `‖curlSmooth (vecToComplex 3 ∘ vStar) x‖²`.
  have hcurl_pt : ∀ x : Vec3,
      ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2 =
        (fderiv ℝ (fun y => vStar y 2) x (stdBasis 1) - fderiv ℝ (fun y => vStar y 1) x (stdBasis 2)) ^ 2 +
        (fderiv ℝ (fun y => vStar y 0) x (stdBasis 2) - fderiv ℝ (fun y => vStar y 2) x (stdBasis 0)) ^ 2 +
        (fderiv ℝ (fun y => vStar y 1) x (stdBasis 0) - fderiv ℝ (fun y => vStar y 0) x (stdBasis 1)) ^ 2 := fun x => by
    have hg_eq : ∀ (k l : Fin 3),
        gradCComplex (fun y => vecToComplex 3 (vStar y) k) x l =
          (fderiv ℝ (fun y => vStar y k) x (stdBasis l) : ℂ) := fun k l => by
      have h := gradCComplex_ofReal ((hv_coord_cd k).of_le (by simp)) x
      have h' := congrArg (fun v : Vec3C => v l) h
      simpa [gradC_apply] using h'
    rw [norm_sq_vecC, Fin.sum_univ_three]
    simp only [curlSmooth, curlC, hg_eq]
    have hn : ∀ a b : ℝ, ‖(a : ℂ) - (b : ℂ)‖ ^ 2 = (a - b) ^ 2 := fun a b => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [hn]
  -- Compare `∫_{ℝ³} ‖curl vStar‖²` and `∫_{ℝ³} ‖∇ vStar‖²` (supported inside `Q`!).
  have hset_eq : ∀ {F : Vec3 → ℝ}, (∀ x : Vec3, x ∉ Metric.closedBall c (r / Real.sqrt 2) → F x = 0) →
      ∫ x in Q, F x = ∫ x : Vec3, F x := fun hF =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x (fun hm => hx (hsupp_Q hm))
  have hd_zero_out : ∀ (k l : Fin 3) (x : Vec3), x ∉ Metric.closedBall c (r / Real.sqrt 2) →
      fderiv ℝ (fun y => vStar y k) x (stdBasis l) = 0 := fun k l x hx => by
    have hopen : IsOpen (Metric.closedBall c (r / Real.sqrt 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hev : (fun y => vStar y k) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      by_contra hne; exact hy (hv_coord_supp k (subset_tsupport _ hne))
    rw [hev.fderiv_eq]; simp
  have hcurl_eq_grad :
      ∫ x in Q, ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2 =
        ∫ x in Q, ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2 := by
    rw [hset_eq (fun x hx => by rw [hcurl_pt x]; simp [hd_zero_out _ _ x hx]),
      hset_eq (fun x hx => by simp [hd_zero_out _ _ x hx])]
    have hd_int : ∀ a b c' d' : Fin 3, Integrable (fun x : Vec3 =>
        fderiv ℝ (fun y => vStar y a) x (stdBasis b) *
        fderiv ℝ (fun y => vStar y c') x (stdBasis d')) volume := fun a b c' d' => by
      have hcd1 := (ContinuousLinearMap.apply ℝ ℝ (stdBasis b)).contDiff.comp
        ((hv_coord_cd a).fderiv_right (m := ∞) (by simp))
      have hcd2 := (ContinuousLinearMap.apply ℝ ℝ (stdBasis d')).contDiff.comp
        ((hv_coord_cd c').fderiv_right (m := ∞) (by simp))
      have hcs1 : HasCompactSupport (fun x : Vec3 => fderiv ℝ (fun y => vStar y a) x (stdBasis b)) :=
        ((hv_coord_cs a).fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])
      exact (hcd1.continuous.mul hcd2.continuous).integrable_of_hasCompactSupport hcs1.mul_right
    have hdiff_int : ∫ x : Vec3,
        ((∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2) -
          ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) = 0 := by
      have hpt_diff : ∀ x : Vec3,
          (∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2) -
            ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2 =
            ∑ i : Fin 3, ∑ j : Fin 3,
              fderiv ℝ (fun y => vStar y j) x (stdBasis i) *
              fderiv ℝ (fun y => vStar y i) x (stdBasis j) := fun x => by
        rw [hcurl_pt x]
        simp only [Fin.sum_univ_three]
        ring
      simp_rw [hpt_diff]
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hd_int j i i j]
      have hswap : ∀ i : Fin 3,
          ∫ x : Vec3, ∑ j : Fin 3, fderiv ℝ (fun y => vStar y j) x (stdBasis i) *
              fderiv ℝ (fun y => vStar y i) x (stdBasis j) =
          ∫ x : Vec3, ∑ j : Fin 3, fderiv ℝ (fun y => vStar y i) x (stdBasis i) *
              fderiv ℝ (fun y => vStar y j) x (stdBasis j) := fun i => by
        rw [integral_finsetSum Finset.univ fun j _ => hd_int j i i j,
          integral_finsetSum Finset.univ fun j _ => hd_int i i j j]
        exact Finset.sum_congr rfl fun j _ => hibp_cross i j
      simp_rw [hswap]
      rw [← integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hd_int i i j j]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      have hfac : ∑ i : Fin 3, ∑ j : Fin 3,
            fderiv ℝ (fun y => vStar y i) x (stdBasis i) * fderiv ℝ (fun y => vStar y j) x (stdBasis j) =
          (∑ i : Fin 3, fderiv ℝ (fun y => vStar y i) x (stdBasis i)) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      dsimp only; rw [hfac, hv_div0 x]; norm_num
    have hint_g : Integrable (fun x : Vec3 =>
        ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2) volume :=
      integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => by
        simpa [sq] using hd_int i j i j
    have hint_c : Integrable (fun x : Vec3 => ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) volume := by
      have hcont : Continuous (fun x : Vec3 => ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) := by
        have hrew : (fun x : Vec3 => ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) = fun x =>
            (fderiv ℝ (fun y => vStar y 2) x (stdBasis 1) - fderiv ℝ (fun y => vStar y 1) x (stdBasis 2)) ^ 2 +
            (fderiv ℝ (fun y => vStar y 0) x (stdBasis 2) - fderiv ℝ (fun y => vStar y 2) x (stdBasis 0)) ^ 2 +
            (fderiv ℝ (fun y => vStar y 1) x (stdBasis 0) - fderiv ℝ (fun y => vStar y 0) x (stdBasis 1)) ^ 2 :=
          funext hcurl_pt
        rw [hrew]
        have hdc : ∀ k l : Fin 3, Continuous (fun x : Vec3 => fderiv ℝ (fun y => vStar y k) x (stdBasis l)) := fun k l =>
          (ContinuousLinearMap.apply ℝ ℝ (stdBasis l)).continuous.comp ((hv_coord_cd k).continuous_fderiv (by simp))
        fun_prop
      have hcs : HasCompactSupport (fun x : Vec3 => ‖curlSmooth (fun y => vecToComplex 3 (vStar y)) x‖ ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2)) ?_
        intro x hx; rw [Function.mem_support] at hx
        by_contra hnot; exact hx (by rw [hcurl_pt x]; simp [hd_zero_out _ _ x hnot])
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [integral_sub hint_g hint_c] at hdiff_int
    linarith
  refine ⟨congrArg Real.sqrt hcurl_eq_grad, ?_⟩
  rw [hcurl_eq_grad]
  -- Apply `dirichlet_ball_poincare_3d` coordinatewise to `vStar · i` (`i = 0, 1, 2`)!
  have hpoinc_sum : (Real.pi / r) ^ 2 * ∫ x in Q, ‖vStar x‖ ^ 2 ≤
      ∫ x in Q, ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2 := by
    rw [hset_eq (fun x hx => by
          have : vStar x = 0 := by by_contra hne; exact hx (hvs.2.1 (subset_tsupport _ hne))
          simp [this]),
      hset_eq (fun x hx => by simp [hd_zero_out _ _ x hx])]
    have hcoord_poinc : ∀ i : Fin 3,
        (Real.pi / r) ^ 2 * ∫ x : Vec3, (vStar x i) ^ 2 ≤
          ∫ x : Vec3, ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2 := fun i =>
      dirichlet_ball_poincare_3d c (by positivity) hR_lt (hv_coord_cd i) (hv_coord_supp i)
    have hint_v : ∀ i : Fin 3, Integrable (fun x : Vec3 => (vStar x i) ^ 2) volume := fun i =>
      ((hv_coord_cd i).continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_real (hv_coord_cs i))
    have hint_dv : ∀ i : Fin 3, Integrable (fun x : Vec3 =>
        ∑ j : Fin 3, (fderiv ℝ (fun y => vStar y i) x (stdBasis j)) ^ 2) volume := fun i =>
      integrable_finsetSum Finset.univ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℝ (stdBasis j)).continuous.comp
          ((hv_coord_cd i).continuous_fderiv (by simp))).pow 2).integrable_of_hasCompactSupport
            (hasCompactSupport_sq_real (((hv_coord_cs i).fderiv ℝ).mono (fun x hx h0 => hx (by simp [h0]))))
    have hnorm_sum : (fun x : Vec3 => ‖vStar x‖ ^ 2) = fun x => ∑ i : Fin 3, (vStar x i) ^ 2 :=
      funext fun x => norm_sq_vec (vStar x)
    rw [hnorm_sum, integral_finsetSum Finset.univ fun i _ => hint_v i, Finset.mul_sum,
      integral_finsetSum Finset.univ fun i _ => hint_dv i]
    exact Finset.sum_le_sum fun i _ => hcoord_poinc i
  have hrt := Real.sqrt_le_sqrt hpoinc_sum
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg Real.pi_pos.le hr.le)] at hrt

end TargetAndTrial

/-! ### Section 3: Proposition C.2(a) (`prop:counterexample`) & Arbitrarily Small Ratio -/

section CounterexampleR3

/-- Master construction for Proposition C.2(a) and the ratio bound:
given any cube `Q = openCube c s` (`s ≥ 4`), target energy density `Y > 0`, and error thresholds
`η_err > 0`, `eps > 0` (`eps < Y`), produces a real band-limited Schwartz field `B` (scaled by `1`)
with `B̂ ∈ C_c^∞({δ ≤ ‖k‖ ≤ π - δ})` transverse, satisfying both
`E_0^N(Q; B) ≤ η_err + 2 * eps` and `‖P'_Q(1_Q B) - v_*‖ < √(eps * s³) / 2` (hence `μ̂(B) ≥ (√Y - √eps)²`). -/
private lemma exists_schwartz_target_approx (c : Vec3) {s Y η_err eps : ℝ}
    (hs4 : 4 ≤ s) (hY : 0 < Y) (hη_err : 0 < η_err) (heps : 0 < eps) :
    ∃ (B : SchwartzMap Vec3 Vec3) (r : ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsBandLimitedSchwartzField B ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ k : Vec3,
        vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) k ≠ 0 →
          δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ) ∧
      (∀ x : Vec3, vecToComplex 3 (B x) =
        vec3PhysFourierInvInt (vec3PhysFourierInt (fun y => vecToComplex 3 (B y))) x) ∧
      (2 / s ^ 3) * (avoidingGradConst * r) ≤ η_err ∧
      ∀ (hB_mem : MemLp (B : Vec3 → Vec3) 2 (volume.restrict (openCubeD c s)))
        (hv_mem : MemLp (targetVorticityField c s r Y) 2 (volume.restrict (openCubeD c s))),
        ‖divFreeProjCube c (by linarith : 0 < s) (realFieldToL2 hB_mem) - realFieldToL2 hv_mem‖ <
          Real.sqrt (eps * s ^ 3) / 2 := by
  have hs : 0 < s := by linarith
  have hCψ := avoidingGradConst_pos
  let r : ℝ := min (1 / 2) (η_err * s ^ 3 / (2 * avoidingGradConst))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  have hrs : r ≤ s / 2 := by linarith
  have hr_bound : (2 / s ^ 3) * (avoidingGradConst * r) ≤ η_err := by
    have h1 : r ≤ η_err * s ^ 3 / (2 * avoidingGradConst) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 / s ^ 3) * avoidingGradConst by positivity)
    calc (2 / s ^ 3) * (avoidingGradConst * r)
        = (2 / s ^ 3) * avoidingGradConst * r := by ring
      _ ≤ (2 / s ^ 3) * avoidingGradConst * (η_err * s ^ 3 / (2 * avoidingGradConst)) := h2
      _ = η_err := by field_simp [hs.ne', hCψ.ne']
  have hv_props := targetVorticityField_properties c hs hr_pos hrs hY
  have hv_mem : MemLp (targetVorticityField c s r Y) 2 (volume.restrict (openCubeD c s)) :=
    (hv_props.1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2))
        ((subset_tsupport _).trans hv_props.2.1))).restrict _
  have hv_orth := (hv_props.2.2.2.2 hv_mem).1
  have hv_real := (hv_props.2.2.2.2 hv_mem).2.1
  have htol_pos : 0 < Real.sqrt (eps * s ^ 3) / 2 := by positivity
  obtain ⟨B, hB_bl, hB_supp, hB_inv, hB_err⟩ :=
    paperI_lemma_C_1_density_schwartz c hs hv_orth hv_real htol_pos
  refine ⟨B, r, hr_pos, hr_le, hB_bl, hB_supp, hB_inv, hr_bound, fun _ _ => hB_err⟩

/-- Helper: algebraic strict inequality closing Proposition C.2 from the avoiding bound and `L²` proximity to `v_*`. -/
private lemma prop_C_2_strict_of_approx (c : Vec3) {s r Y η : ℝ} {ν : ℕ} {e u_b : ℝ}
    (hs4 : 4 ≤ s) (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (hν : 1 ≤ ν) (hη1 : η < 1) (he : 0 < e) (hub : 0 < u_b)
    (hY_eq : Y = (ν : ℝ) ^ 2 * e ^ 2 * u_b / s ^ 3)
    {eps : ℝ} (heps_pos : 0 < eps)
    (heps_Y : eps ≤ Y / 16) (heps_η : eps ≤ (1 - η) * Y / 16)
    (hr_bound : (2 / s ^ 3) * (avoidingGradConst * r) ≤ (1 - η) * Y / 8)
    {B : Vec3 → Vec3} (hB_cd : ContDiff ℝ 1 B)
    (hB_mem : MemLp B 2 (volume.restrict (openCubeD c s)))
    (hv_mem : MemLp (targetVorticityField c s r Y) 2 (volume.restrict (openCubeD c s)))
    (happrox : ‖divFreeProjCube c (by linarith : 0 < s)
        (realFieldToL2 (hB_mem.const_smul ((ν : ℝ) * e))) - realFieldToL2 hv_mem‖ <
      Real.sqrt (eps * s ^ 3)) :
    E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • B x) <
      (ν : ℝ) ^ 2 * (1 - η) * (e ^ 2 * min (uPrimeCube c (by linarith : 0 < s) B) u_b / s ^ 3) := by
  have hs : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hν)
  have hY_pos : 0 < Y := by rw [hY_eq]; positivity
  have h1mη : 0 < 1 - η := by linarith
  let b : Vec3 → Vec3 := fun x => ((ν : ℝ) * e) • B x
  have hb_cd : ContDiff ℝ 1 b := (contDiff_const (c := (ν : ℝ) * e)).smul hB_cd
  have hb_mem : MemLp b 2 (volume.restrict (openCubeD c s)) := hB_mem.const_smul ((ν : ℝ) * e)
  have hup := E0Neumann_le_avoiding_bound c hs4 hr hr2 hY_pos hb_cd hb_mem hv_mem
  have hdiff_sq : ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2 ≤ eps * s ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) happrox.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hE_le : E0Neumann (openCube c s) b ≤ (1 - η) * Y / 4 := by
    have h2 : (2 / s ^ 3) * ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2 ≤ 2 * eps := by
      calc (2 / s ^ 3) * ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2
          ≤ (2 / s ^ 3) * (eps * s ^ 3) := mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
        _ = 2 * eps := by field_simp [hs.ne']
    calc E0Neumann (openCube c s) b
        ≤ (2 / s ^ 3) * (avoidingGradConst * r) +
            (2 / s ^ 3) * ‖divFreeProjCube c hs (realFieldToL2 hb_mem) - realFieldToL2 hv_mem‖ ^ 2 := by
          linarith
      _ ≤ (1 - η) * Y / 8 + 2 * eps := add_le_add hr_bound h2
      _ ≤ (1 - η) * Y / 4 := by linarith
  -- Lower bound `μ̂(b) ≥ (9 / 16) Y`.
  have hv_norm : ‖realFieldToL2 hv_mem‖ = Real.sqrt (Y * s ^ 3) := by
    have hsq := (targetVorticityField_properties c hs hr (by linarith) hY_pos).2.2.2.2 hv_mem |>.2.2
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hrev_tri : Real.sqrt (Y * s ^ 3) - Real.sqrt (eps * s ^ 3) ≤
      ‖divFreeProjCube c hs (realFieldToL2 hb_mem)‖ := by
    have h1 := norm_sub_norm_le (realFieldToL2 hv_mem) (divFreeProjCube c hs (realFieldToL2 hb_mem))
    rw [hv_norm, norm_sub_rev] at h1
    linarith
  have hrt_eps : Real.sqrt (eps * s ^ 3) ≤ Real.sqrt (Y * s ^ 3) / 4 := by
    have h1 : eps * s ^ 3 ≤ (Y * s ^ 3) / 16 := by nlinarith [pow_pos hs 3]
    calc Real.sqrt (eps * s ^ 3) ≤ Real.sqrt ((Y * s ^ 3) / 16) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Y * s ^ 3) / Real.sqrt 16 := Real.sqrt_div (by positivity) 16
      _ = Real.sqrt (Y * s ^ 3) / 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_lo : (3 / 4 : ℝ) * Real.sqrt (Y * s ^ 3) ≤ ‖divFreeProjCube c hs (realFieldToL2 hb_mem)‖ := by
    linarith
  have hmu_lo : (9 / 16 : ℝ) * Y ≤ muHatCube c hs b := by
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_lo 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← uPrimeCube_eq c hs hb_mem] at hsq
    unfold muHatCube
    rw [le_div_iff₀ (pow_pos hs 3)]
    nlinarith
  have hmu_scale : muHatCube c hs b = (ν : ℝ) ^ 2 * e ^ 2 * uPrimeCube c hs B / s ^ 3 := by
    unfold muHatCube
    rw [uPrimeCube_smul c hs ((ν : ℝ) * e) hB_mem]; ring
  have hrhs_eq : (ν : ℝ) ^ 2 * (1 - η) * (e ^ 2 * min (uPrimeCube c hs B) u_b / s ^ 3) =
      (1 - η) * min (muHatCube c hs b) Y := by
    rw [hmu_scale, hY_eq]
    have hmul : (ν : ℝ) ^ 2 * e ^ 2 / s ^ 3 * min (uPrimeCube c hs B) u_b =
        min ((ν : ℝ) ^ 2 * e ^ 2 * uPrimeCube c hs B / s ^ 3) ((ν : ℝ) ^ 2 * e ^ 2 * u_b / s ^ 3) := by
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (ν : ℝ) ^ 2 * e ^ 2 / s ^ 3)]
      congr 1 <;> ring
    calc (ν : ℝ) ^ 2 * (1 - η) * (e ^ 2 * min (uPrimeCube c hs B) u_b / s ^ 3)
        = (1 - η) * ((ν : ℝ) ^ 2 * e ^ 2 / s ^ 3 * min (uPrimeCube c hs B) u_b) := by ring
      _ = (1 - η) * min ((ν : ℝ) ^ 2 * e ^ 2 * uPrimeCube c hs B / s ^ 3) ((ν : ℝ) ^ 2 * e ^ 2 * u_b / s ^ 3) := by
          rw [hmul]
  rw [hrhs_eq]
  have hmin_lo : (9 / 16 : ℝ) * Y ≤ min (muHatCube c hs b) Y :=
    le_min hmu_lo (by linarith)
  have hstrict : (1 - η) * Y / 4 < (1 - η) * ((9 / 16 : ℝ) * Y) := by nlinarith
  exact hE_le.trans_lt (hstrict.trans_le (mul_le_mul_of_nonneg_left hmin_lo h1mη.le))

/-- **Paper I, Proposition C.2(a) (`prop:counterexample`)**:
For any cube `Q = openCube c s` (`s ≥ 4`), `ν ≥ 1`, `η ∈ [0, 1)`, `e > 0`, `u_b > 0`,
there exists a band-limited real Schwartz field `B : 𝓢(ℝ³, ℝ³)` with transverse Fourier
transform in `C_c^∞({0 < |k| < π})` such that
`E_0^N(Q; ν e B) < ν² (1 - η) (e² min(u'_Q(B), u_b) / s³)`. -/
theorem paperI_proposition_C_2_a (c : Vec3) {s : ℝ} (hs4 : 4 ≤ s)
    {ν : ℕ} (hν : 1 ≤ ν) {η e u_b : ℝ} (_hη0 : 0 ≤ η) (hη1 : η < 1) (he : 0 < e) (hub : 0 < u_b) :
    ∃ B : SchwartzMap Vec3 Vec3,
      IsBandLimitedSchwartzField B ∧
      E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • B x) <
        (ν : ℝ) ^ 2 * (1 - η) *
          (e ^ 2 * min (uPrimeCube c (by linarith : 0 < s) B) u_b / s ^ 3) := by
  have hs : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hν)
  let Y : ℝ := (ν : ℝ) ^ 2 * e ^ 2 * u_b / s ^ 3
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have h1mη : 0 < 1 - η := by linarith
  let eps : ℝ := min (Y / 16) ((1 - η) * Y / 16)
  have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
  obtain ⟨B0, r, hr_pos, hr_le, hB0_bl, _, _, hr_bound, hB0_approx⟩ :=
    exists_schwartz_target_approx c hs4 hY_pos (show 0 < (1 - η) * Y / 8 by positivity) heps_pos
  -- Rescale `B := ((ν : ℝ) * e)⁻¹ • B0` so `((ν : ℝ) * e) • B = B0`!
  let a : ℝ := ((ν : ℝ) * e)⁻¹
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let B : SchwartzMap Vec3 Vec3 := a • B0
  have hB_eq : (fun x : Vec3 => ((ν : ℝ) * e) • B x) = (B0 : Vec3 → Vec3) := by
    funext x
    change ((ν : ℝ) * e) • (a • B0 x) = B0 x
    rw [smul_smul, show (ν : ℝ) * e * a = 1 by dsimp only [a]; exact mul_inv_cancel₀ (by positivity), one_smul]
  have hB_bl : IsBandLimitedSchwartzField B := by
    have hhat : vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) =
        fun k => (a : ℂ) • vec3PhysFourierInt (fun x => vecToComplex 3 (B0 x)) k := by
      ext k i
      simp only [vec3PhysFourierInt_apply, physFourierInt, PiLp.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [B, smul_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply,
        Complex.ofReal_mul]
      ring
    dsimp only [IsBandLimitedSchwartzField]
    rw [hhat]
    refine ⟨contDiff_const_smul_vec3C (a : ℂ) hB0_bl.1, ?_, ?_, fun k => ?_⟩
    · exact hB0_bl.2.1.mono fun k hk h0 => hk (by dsimp only; rw [h0, smul_zero])
    · refine (closure_minimal ?_ isClosed_closure).trans hB0_bl.2.2.1
      intro k hk
      rw [Function.mem_support] at hk
      exact subset_tsupport _ (fun h0 => hk (by rw [h0, smul_zero]))
    · rw [transverseProjC_smul, hB0_bl.2.2.2 k]
  have hv_props := targetVorticityField_properties c hs hr_pos (by linarith) hY_pos
  have hv_mem : MemLp (targetVorticityField c s r Y) 2 (volume.restrict (openCubeD c s)) :=
    (hv_props.1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2))
        ((subset_tsupport _).trans hv_props.2.1))).restrict _
  have hB_mem : MemLp (B : Vec3 → Vec3) 2 (volume.restrict (openCubeD c s)) :=
    (B.memLp 2 volume).restrict _
  have happrox : ‖divFreeProjCube c hs (realFieldToL2 (hB_mem.const_smul ((ν : ℝ) * e))) -
      realFieldToL2 hv_mem‖ < Real.sqrt (eps * s ^ 3) := by
    have hB0_mem : MemLp (B0 : Vec3 → Vec3) 2 (volume.restrict (openCubeD c s)) :=
      (B0.memLp 2 volume).restrict _
    have hEqLp : realFieldToL2 (hB_mem.const_smul ((ν : ℝ) * e)) = realFieldToL2 hB0_mem := by
      apply Lp.ext
      filter_upwards [(memLp_vecToComplex_of_memLp (hB_mem.const_smul ((ν : ℝ) * e))).coeFn_toLp,
        (memLp_vecToComplex_of_memLp hB0_mem).coeFn_toLp] with x h1 h2
      dsimp only [realFieldToL2]; rw [h1, h2]
      exact congrArg (vecToComplex 3) (congrFun hB_eq x)
    rw [hEqLp]
    exact (hB0_approx hB0_mem hv_mem).trans (half_lt_self (by positivity))
  exact ⟨B, hB_bl, prop_C_2_strict_of_approx c hs4 hr_pos hr_le hν hη1 he hub rfl heps_pos
    (min_le_left _ _) (min_le_right _ _) hr_bound (B.smooth 1) hB_mem hv_mem happrox⟩

/-- **Paper I, Proposition C.2 "Moreover" (arbitrarily small ratio `E_0^N / μ̂ < δ`)**:
For any cube `Q = openCube c s` (`s ≥ 4`), `ν ≥ 1`, `e > 0`, and `δ > 0`, there exists a
band-limited real Schwartz field `B` with `0 < μ̂_Q(ν e B)` and
`E_0^N(Q; ν e B) / μ̂_Q(ν e B) < δ`. -/
theorem paperI_proposition_C_2_ratio_small (c : Vec3) {s : ℝ} (hs4 : 4 ≤ s)
    {ν : ℕ} (hν : 1 ≤ ν) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    ∃ B : SchwartzMap Vec3 Vec3,
      IsBandLimitedSchwartzField B ∧
      0 < muHatCube c (by linarith : 0 < s) (fun x => ((ν : ℝ) * e) • B x) ∧
      E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • B x) /
        muHatCube c (by linarith : 0 < s) (fun x => ((ν : ℝ) * e) • B x) < δ := by
  have hs : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hν)
  let eps : ℝ := min (1 / 16 : ℝ) (δ / 16)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  obtain ⟨B0, r, hr_pos, hr_le, hB0_bl, _, _, hr_bound, hB0_approx⟩ :=
    exists_schwartz_target_approx c hs4 zero_lt_one (show 0 < δ / 8 by positivity) heps_pos
  let a : ℝ := ((ν : ℝ) * e)⁻¹
  let B : SchwartzMap Vec3 Vec3 := a • B0
  have hB_eq : (fun x : Vec3 => ((ν : ℝ) * e) • B x) = (B0 : Vec3 → Vec3) := by
    funext x
    change ((ν : ℝ) * e) • (a • B0 x) = B0 x
    rw [smul_smul, show (ν : ℝ) * e * a = 1 by dsimp only [a]; exact mul_inv_cancel₀ (by positivity), one_smul]
  have hB_bl : IsBandLimitedSchwartzField B := by
    have hhat : vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) =
        fun k => (a : ℂ) • vec3PhysFourierInt (fun x => vecToComplex 3 (B0 x)) k := by
      ext k i
      simp only [vec3PhysFourierInt_apply, physFourierInt, PiLp.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [B, smul_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply,
        Complex.ofReal_mul]
      ring
    dsimp only [IsBandLimitedSchwartzField]
    rw [hhat]
    refine ⟨contDiff_const_smul_vec3C (a : ℂ) hB0_bl.1, ?_, ?_, fun k => ?_⟩
    · exact hB0_bl.2.1.mono fun k hk h0 => hk (by dsimp only; rw [h0, smul_zero])
    · refine (closure_minimal ?_ isClosed_closure).trans hB0_bl.2.2.1
      intro k hk; rw [Function.mem_support] at hk
      exact subset_tsupport _ (fun h0 => hk (by rw [h0, smul_zero]))
    · rw [transverseProjC_smul, hB0_bl.2.2.2 k]
  have hv_props := targetVorticityField_properties c hs hr_pos (by linarith) zero_lt_one
  have hv_mem : MemLp (targetVorticityField c s r 1) 2 (volume.restrict (openCubeD c s)) :=
    (hv_props.1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / Real.sqrt 2))
        ((subset_tsupport _).trans hv_props.2.1))).restrict _
  have hB0_mem : MemLp (B0 : Vec3 → Vec3) 2 (volume.restrict (openCubeD c s)) :=
    (B0.memLp 2 volume).restrict _
  have happrox : ‖divFreeProjCube c hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem‖ <
      Real.sqrt (eps * s ^ 3) := (hB0_approx hB0_mem hv_mem).trans (half_lt_self (by positivity))
  have hup := E0Neumann_le_avoiding_bound c hs4 hr_pos hr_le zero_lt_one (B0.smooth 1) hB0_mem hv_mem
  have hdiff_sq : ‖divFreeProjCube c hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem‖ ^ 2 ≤ eps * s ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) happrox.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hE_le : E0Neumann (openCube c s) B0 ≤ δ / 4 := by
    have h2 : (2 / s ^ 3) * ‖divFreeProjCube c hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem‖ ^ 2 ≤ 2 * eps := by
      calc (2 / s ^ 3) * ‖divFreeProjCube c hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem‖ ^ 2
          ≤ (2 / s ^ 3) * (eps * s ^ 3) := mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
        _ = 2 * eps := by field_simp [hs.ne']
    have heps_δ : eps ≤ δ / 16 := min_le_right _ _
    linarith
  have hv_norm : ‖realFieldToL2 hv_mem‖ = Real.sqrt (s ^ 3) := by
    have hsq := (hv_props.2.2.2.2 hv_mem).2.2
    rw [one_mul] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hrt_eps : Real.sqrt (eps * s ^ 3) ≤ Real.sqrt (s ^ 3) / 4 := by
    have h1 : eps * s ^ 3 ≤ s ^ 3 / 16 := by nlinarith [min_le_left (1 / 16 : ℝ) (δ / 16), pow_pos hs 3]
    calc Real.sqrt (eps * s ^ 3) ≤ Real.sqrt (s ^ 3 / 16) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (s ^ 3) / 4 := by
          rw [Real.sqrt_div (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_lo : (3 / 4 : ℝ) * Real.sqrt (s ^ 3) ≤ ‖divFreeProjCube c hs (realFieldToL2 hB0_mem)‖ := by
    have h1 := norm_sub_norm_le (realFieldToL2 hv_mem) (divFreeProjCube c hs (realFieldToL2 hB0_mem))
    rw [hv_norm, norm_sub_rev] at h1; linarith
  have hmu_lo : (9 / 16 : ℝ) ≤ muHatCube c hs B0 := by
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_lo 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← uPrimeCube_eq c hs hB0_mem] at hsq
    unfold muHatCube; rw [le_div_iff₀ (pow_pos hs 3)]; nlinarith
  have hmu_pos : 0 < muHatCube c hs B0 := by linarith
  refine ⟨B, hB_bl, ?_, ?_⟩
  · rw [hB_eq]; exact hmu_pos
  · rw [hB_eq, div_lt_iff₀ hmu_pos]
    calc E0Neumann (openCube c s) B0 ≤ δ / 4 := hE_le
      _ < δ * (9 / 16 : ℝ) := by linarith
      _ ≤ δ * muHatCube c hs B0 := mul_le_mul_of_nonneg_left hmu_lo hδ.le

end CounterexampleR3

/-! ### Section 4: Proposition C.2(b) on `𝕋_L` (Uniform Over All Cube Positions `c`) -/

section CounterexampleTorus

/-! #### 4.1 Translation Invariance of `E_0^N`, `u'_Q`, and `μ̂_Q` -/

private lemma image_add_openCubeD (c : Vec3) (s : ℝ) :
    (fun y : Vec3 => y + c) '' openCubeD 0 s = openCubeD c s := by
  ext x
  simp only [Set.mem_image, openCubeD, openBox, Set.mem_ofPred_eq, Set.mem_Ioo, PiLp.zero_apply,
    zero_sub, zero_add]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [PiLp.add_apply]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · intro hx
    refine ⟨x - c, fun i => ?_, sub_add_cancel x c⟩
    simp only [PiLp.sub_apply]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma image_add_neg_openCubeD (c : Vec3) (s : ℝ) :
    (fun y : Vec3 => y + (-c)) '' openCubeD c s = openCubeD 0 s := by
  ext x
  simp only [Set.mem_image, openCubeD, openBox, Set.mem_ofPred_eq, Set.mem_Ioo, PiLp.zero_apply,
    zero_sub, zero_add]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [PiLp.add_apply, PiLp.neg_apply]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · intro hx
    refine ⟨x + c, fun i => ?_, by abel⟩
    simp only [PiLp.add_apply]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma measurePreserving_sub_openCubeD (c : Vec3) (s : ℝ) :
    MeasurePreserving (fun x : Vec3 => x - c)
      (volume.restrict (openCubeD c s)) (volume.restrict (openCubeD 0 s)) := by
  have hpre : (fun x : Vec3 => x - c) ⁻¹' openCubeD 0 s = openCubeD c s := by
    ext x
    simp only [Set.mem_preimage, openCubeD, openBox, Set.mem_ofPred_eq, Set.mem_Ioo,
      PiLp.zero_apply, zero_sub, zero_add, PiLp.sub_apply]
    refine forall_congr' fun i => ?_
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact (measurePreserving_sub_right volume c).restrict_preimage (isOpen_openCube 0 s).measurableSet

private lemma measurePreserving_add_openCubeD (c : Vec3) (s : ℝ) :
    MeasurePreserving (fun y : Vec3 => y + c)
      (volume.restrict (openCubeD 0 s)) (volume.restrict (openCubeD c s)) := by
  have hpre : (fun y : Vec3 => y + c) ⁻¹' openCubeD c s = openCubeD 0 s := by
    ext y
    simp only [Set.mem_preimage, openCubeD, openBox, Set.mem_ofPred_eq, Set.mem_Ioo,
      PiLp.zero_apply, zero_sub, zero_add, PiLp.add_apply]
    refine forall_congr' fun i => ?_
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume c).restrict_preimage (isOpen_openCube c s).measurableSet

/-- Translation invariance of the magnetic Neumann ground-state energy on cubes:
`E_0^N(Q(c, s); x ↦ b(x - c)) = E_0^N(Q(0, s); b)`. -/
theorem E0Neumann_translate_openCube (c : Vec3) (s : ℝ) (b : Vec3 → Vec3) :
    E0Neumann (openCube c s) (fun x => b (x - c)) = E0Neumann (openCube 0 s) b := by
  rw [E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openCube c s),
    E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openCube 0 s)]
  congr 1
  ext E
  have hmp_sub := measurePreserving_sub_openCubeD c s
  have hmp_add := measurePreserving_add_openCubeD c s
  have hemb_sub := (Homeomorph.subRight c).measurableEmbedding
  have hemb_add := (Homeomorph.addRight c).measurableEmbedding
  constructor
  · rintro ⟨v, gv, hwg, hnorm, hint, rfl⟩
    let v0 : Vec3 → ℂ := fun y => v (y + c)
    let gv0 : Vec3 → Vec3C := fun y => gv (y + c)
    have hwg0 : HasWeakGradOn (openCube 0 s) v0 gv0 := by
      have h := HasWeakGradOn.comp_sub_const (isOpen_openCube c s).measurableSet hwg (-c)
      have him : (fun y : Vec3 => y + -c) '' openCube c s = openCube 0 s :=
        image_add_neg_openCubeD c s
      rw [him] at h
      refine h.congr_ae (Eventually.of_forall fun y => by simp [v0, sub_neg_eq_add])
        (Eventually.of_forall fun y => by simp [gv0, sub_neg_eq_add])
    have hnorm0 : ∫ y in openCube 0 s, ‖v0 y‖ ^ 2 = 1 := by
      have h := hmp_add.integral_comp hemb_add (fun x : Vec3 => ‖v x‖ ^ 2)
      change ∫ y in openCubeD 0 s, ‖v (y + c)‖ ^ 2 = ∫ x in openCubeD c s, ‖v x‖ ^ 2 at h
      exact h.trans hnorm
    have hmag_eq : magGradSq b v0 gv0 =
        (magGradSq (fun z => b (z - c)) v gv) ∘ (fun y => y + c) := by
      ext y; simp [magGradSq, v0, gv0]
    have hint0 : Integrable (magGradSq b v0 gv0) (volume.restrict (openCube 0 s)) := by
      rw [hmag_eq]
      exact (hmp_add.integrable_comp_emb hemb_add).mpr hint
    have hval : ∫ x in openCube c s, magGradSq (fun z => b (z - c)) v gv x =
        ∫ y in openCube 0 s, magGradSq b v0 gv0 y := by
      rw [hmag_eq]
      exact (hmp_add.integral_comp hemb_add (magGradSq (fun z => b (z - c)) v gv)).symm
    exact ⟨v0, gv0, hwg0, hnorm0, hint0, hval⟩
  · rintro ⟨v0, gv0, hwg0, hnorm0, hint0, rfl⟩
    let v : Vec3 → ℂ := fun x => v0 (x - c)
    let gv : Vec3 → Vec3C := fun x => gv0 (x - c)
    have hwg : HasWeakGradOn (openCube c s) v gv := by
      have h := HasWeakGradOn.comp_sub_const (isOpen_openCube 0 s).measurableSet hwg0 c
      have him : (fun y : Vec3 => y + c) '' openCube 0 s = openCube c s :=
        image_add_openCubeD c s
      rwa [him] at h
    have hnorm : ∫ x in openCube c s, ‖v x‖ ^ 2 = 1 := by
      have h := hmp_sub.integral_comp hemb_sub (fun y : Vec3 => ‖v0 y‖ ^ 2)
      exact h.trans hnorm0
    have hmag_eq : magGradSq (fun z => b (z - c)) v gv =
        (magGradSq b v0 gv0) ∘ (fun x => x - c) := by
      ext x; simp [magGradSq, v, gv]
    have hint : Integrable (magGradSq (fun z => b (z - c)) v gv) (volume.restrict (openCube c s)) := by
      rw [hmag_eq]
      exact (hmp_sub.integrable_comp_emb hemb_sub).mpr hint0
    have hval : ∫ y in openCube 0 s, magGradSq b v0 gv0 y =
        ∫ x in openCube c s, magGradSq (fun z => b (z - c)) v gv x := by
      rw [hmag_eq]
      exact (hmp_sub.integral_comp hemb_sub (magGradSq b v0 gv0)).symm
    exact ⟨v, gv, hwg, hnorm, hint, hval⟩

/-- Translation invariance of the Helmholtz-projected field energy `u'_Q`:
`uPrimeCube c hs (fun x => b (x - c)) = uPrimeCube 0 hs b`. -/
theorem uPrimeCube_translate (c : Vec3) {s : ℝ} (hs : 0 < s) {b : Vec3 → Vec3}
    (hb0 : MemLp b 2 (volume.restrict (openCubeD 0 s))) :
    uPrimeCube c hs (fun x => b (x - c)) = uPrimeCube 0 hs b := by
  have hmp_sub := measurePreserving_sub_openCubeD c s
  have hmp_add := measurePreserving_add_openCubeD c s
  have hemb_sub := (Homeomorph.subRight c).measurableEmbedding
  have hemb_add := (Homeomorph.addRight c).measurableEmbedding
  have hbc : MemLp (fun x => b (x - c)) 2 (volume.restrict (openCubeD c s)) :=
    hb0.comp_measurePreserving hmp_sub
  rw [uPrimeCube_eq c hs hbc, uPrimeCube_eq 0 hs hb0]
  let a0 : VecFieldL2 (openCubeD 0 s) := realFieldToL2 hb0
  let ac : VecFieldL2 (openCubeD c s) := realFieldToL2 hbc
  let p0 : VecFieldL2 (openCubeD 0 s) := divFreeProjCube 0 hs a0
  have hgm := gradProjCube_mem 0 hs a0
  rcases hgm with ⟨u0, hu0⟩
  have hsum0 : u0.grad + p0 = a0 := by
    change (gradMapOn (openCubeD 0 s)) u0 + p0 = a0
    rw [hu0]; exact gradProjCube_add_divFreeProjCube 0 hs a0
  -- Shift `u0` to `openCubeD c s` via `HasWeakGradOn.comp_sub_const`.
  have hwg_c : HasWeakGradOn (openCubeD c s) (fun x => (u0.toLp : Vec3 → ℂ) (x - c))
      (fun x => (u0.grad : Vec3 → Vec3C) (x - c)) := by
    have h := HasWeakGradOn.comp_sub_const (isOpen_openCubeD 0 s).measurableSet u0.hasWeakGrad c
    rwa [image_add_openCubeD c s] at h
  let uc : H1Space (openCubeD c s) := H1Space.ofHasWeakGradOn hwg_c
  -- Shift `p0` to `openCubeD c s`.
  have hp0_mem : MemLp (fun x => (p0 : Vec3 → Vec3C) (x - c)) 2 (volume.restrict (openCubeD c s)) :=
    (Lp.memLp p0).comp_measurePreserving hmp_sub
  let pc : VecFieldL2 (openCubeD c s) := hp0_mem.toLp _
  have hsplit : ac - uc.grad = pc := by
    have hae0 : (fun y : Vec3 => (a0 : Vec3 → Vec3C) y - (u0.grad : Vec3 → Vec3C) y) =ᵐ[volume.restrict (openCubeD 0 s)]
        (p0 : Vec3 → Vec3C) := by
      have h1 : a0 - u0.grad = p0 := by rw [← hsum0, add_sub_cancel_left]
      filter_upwards [Lp.coeFn_sub a0 u0.grad] with y hy1
      rw [← h1, hy1, Pi.sub_apply]
    have hae_sub := hmp_sub.quasiMeasurePreserving.ae_eq_comp hae0
    have ha0_comp : (fun x : Vec3 => (a0 : Vec3 → Vec3C) (x - c)) =ᵐ[volume.restrict (openCubeD c s)]
        fun x => vecToComplex 3 (b (x - c)) :=
      hmp_sub.quasiMeasurePreserving.ae_eq_comp (memLp_vecToComplex_of_memLp hb0).coeFn_toLp
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ac uc.grad, (memLp_vecToComplex_of_memLp hbc).coeFn_toLp,
      hwg_c.2.1.coeFn_toLp, hp0_mem.coeFn_toLp, hae_sub, ha0_comp] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply]
    dsimp only [ac, realFieldToL2, uc, H1Space.ofHasWeakGradOn, pc]
    dsimp only [Function.comp_def] at h5
    rw [h2, h3, h4, ← h5, h6]
  have hpc_orth : pc ∈ (gradSubspaceOn (openCubeD c s))ᗮ := by
    intro g hg
    rcases hg with ⟨v, rfl⟩
    have hwg_v0 : HasWeakGradOn (openCubeD 0 s) (fun y => (v.toLp : Vec3 → ℂ) (y + c))
        (fun y => (v.grad : Vec3 → Vec3C) (y + c)) := by
      have h := HasWeakGradOn.comp_sub_const (isOpen_openCubeD c s).measurableSet v.hasWeakGrad (-c)
      rw [image_add_neg_openCubeD c s] at h
      refine h.congr_ae (Eventually.of_forall fun y => by simp [sub_neg_eq_add])
        (Eventually.of_forall fun y => by simp [sub_neg_eq_add])
    let v0 : H1Space (openCubeD 0 s) := H1Space.ofHasWeakGradOn hwg_v0
    have h0 : ⟪v0.grad, p0⟫_ℂ = 0 :=
      divFreeProjCube_mem_orthogonal 0 hs a0 v0.grad ⟨v0, rfl⟩
    rw [L2.inner_def] at h0 ⊢
    rw [← h0]
    have hch := hmp_add.integral_comp hemb_add
      (fun x : Vec3 => ⟪(v.grad : Vec3 → Vec3C) x, (pc : Vec3 → Vec3C) x⟫_ℂ)
    change ∫ x in openCubeD c s, ⟪(v.grad : Vec3 → Vec3C) x, (pc : Vec3 → Vec3C) x⟫_ℂ = _
    rw [← hch]
    refine integral_congr_ae ?_
    have hpc_comp : (fun y : Vec3 => (pc : Vec3 → Vec3C) (y + c)) =ᵐ[volume.restrict (openCubeD 0 s)]
        (p0 : Vec3 → Vec3C) := by
      have h := hmp_add.quasiMeasurePreserving.ae_eq_comp hp0_mem.coeFn_toLp
      filter_upwards [h] with y hy
      simpa using hy
    filter_upwards [hpc_comp, hwg_v0.2.1.coeFn_toLp] with y hy1 hy2
    dsimp only [v0, H1Space.ofHasWeakGradOn]
    rw [hy1, hy2]
  have hproj_eq : divFreeProjCube c hs ac = pc := by
    rw [← divFreeProjCube_gauge_invariant c hs ac uc, hsplit,
      divFreeProjCube_eq_self_of_mem c hs hpc_orth]
  rw [hproj_eq, norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral]
  have h1 : ∫ x in openCubeD c s, ‖(pc : Vec3 → Vec3C) x‖ ^ 2 =
      ∫ x in openCubeD c s, ‖(p0 : Vec3 → Vec3C) (x - c)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hp0_mem.coeFn_toLp] with x hx; rw [hx]
  rw [h1]
  exact hmp_sub.integral_comp hemb_sub (fun y : Vec3 => ‖(p0 : Vec3 → Vec3C) y‖ ^ 2)

theorem muHatCube_translate (c : Vec3) {s : ℝ} (hs : 0 < s) {b : Vec3 → Vec3}
    (hb0 : MemLp b 2 (volume.restrict (openCubeD 0 s))) :
    muHatCube c hs (fun x => b (x - c)) = muHatCube 0 hs b := by
  unfold muHatCube
  rw [uPrimeCube_translate c hs hb0]

/-! #### 4.2 Torus Physical-Mode Fields (`IsTorusPhysModeField`) and Riemann Discretization -/

/-- Predicate for a real-valued physical-mode magnetic field on the torus `𝕋_L = (ℝ / L ℤ)³`:
`B(x) = ∑_{0 < |κ_m| < π} e^{i κ_m · x} c_m` with transverse (`P_⊥(κ_m) c_m = c_m`) and
Hermitian (`c_{-m} = conj(c_m)`) mode amplitudes (`κ_m = (2π / L) m`, `m ∈ torusBallModes L`). -/
def IsTorusPhysModeField (L : ℕ) (B : Vec3 → Vec3) : Prop :=
  ∃ coeff : (Fin 3 → ℤ) → Vec3C,
    (∀ m ∈ torusBallModes L, transverseProjC (torusLatticeWaveVec L m) (coeff m) = coeff m) ∧
    (∀ m ∈ torusBallModes L, coeff (-m) = conjVecC (coeff m)) ∧
    ∀ x : Vec3, vecToComplex 3 (B x) =
      ∑ m ∈ torusBallModes L,
        Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, x⟫_ℝ : ℂ)) • coeff m

lemma IsTorusPhysModeField.contDiff {L : ℕ} (hL : 0 < L) {B : Vec3 → Vec3}
    (hB : IsTorusPhysModeField L B) : ContDiff ℝ ∞ B := by
  rcases hB with ⟨coeff, _, _, hrepr⟩
  have hbt : BandLimitedTorusField (L : ℝ) B :=
    { freqs := torusBallModes L
      coeff := coeff
      freq_lt_pi := fun m hm => norm_torusLatticeWaveVec_lt_pi_of_ball hL hm
      repr := hrepr }
  exact hbt.contDiff_real

lemma IsTorusPhysModeField.periodic {L : ℕ} (hL : 0 < L) {B : Vec3 → Vec3}
    (hB : IsTorusPhysModeField L B) (x : Vec3) (j : Fin 3) :
    B (x + (L : ℝ) • stdBasis j) = B x := by
  rcases hB with ⟨coeff, _, _, hrepr⟩
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hC : vecToComplex 3 (B (x + (L : ℝ) • stdBasis j)) = vecToComplex 3 (B x) := by
    rw [hrepr, hrepr]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hinner : ⟪torusLatticeWaveVec L m, x + (L : ℝ) • stdBasis j⟫_ℝ =
        ⟪torusLatticeWaveVec L m, x⟫_ℝ + (m j : ℝ) * (2 * Real.pi) := by
      rw [inner_add_right, inner_smul_right]
      congr 1
      have hstd : ⟪torusLatticeWaveVec L m, stdBasis j⟫_ℝ = (2 * Real.pi / (L : ℝ)) * (m j : ℝ) := by
        rw [real_inner_comm]
        simp [stdBasis, torusLatticeWaveVec, PiLp.inner_apply, PiLp.smul_apply, intVec_apply]
      rw [hstd]; field_simp [hLr]
    rw [hinner, Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.I * (((m j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (m j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact (vecToComplex 3).injective hC

lemma IsTorusPhysModeField.smul {L : ℕ} {B : Vec3 → Vec3} (hB : IsTorusPhysModeField L B) (a : ℝ) :
    IsTorusPhysModeField L (fun x => a • B x) := by
  rcases hB with ⟨coeff, htr, hherm, hrepr⟩
  refine ⟨fun m => (a : ℂ) • coeff m, fun m hm => ?_, fun m hm => ?_, fun x => ?_⟩
  · rw [transverseProjC_smul, htr m hm]
  · dsimp only; rw [hherm m hm]; ext i; simp [conjVecC]
  · have h1 : vecToComplex 3 (a • B x) = (a : ℂ) • vecToComplex 3 (B x) := by
      ext i; simp [vecToComplex_apply]
    rw [h1, hrepr x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_comm]

/-- Complex Riemann-sum discretization of `B̂` on `torusBallModes L` centered at `c`. -/
def riemannTorusFieldC (Bhat : Vec3 → Vec3C) (L : ℕ) (c x : Vec3) : Vec3C :=
  ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) •
    ∑ m ∈ torusBallModes L,
      Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, x - c⟫_ℝ : ℂ)) •
        Bhat (torusLatticeWaveVec L m)

/-- Real Riemann-sum discretization of `B̂` on `torusBallModes L` centered at `c`. -/
def riemannTorusField (Bhat : Vec3 → Vec3C) (L : ℕ) (c x : Vec3) : Vec3 :=
  reVecC (riemannTorusFieldC Bhat L c x)

lemma riemannTorusField_translate (Bhat : Vec3 → Vec3C) (L : ℕ) (c x : Vec3) :
    riemannTorusField Bhat L c x = riemannTorusField Bhat L 0 (x - c) := by
  simp [riemannTorusField, riemannTorusFieldC]

/-- Hermitian symmetry of the physics Fourier transform of a real Schwartz field:
`B̂(-k) = conj(B̂(k))`. -/
private lemma vec3PhysFourierInt_real_hermitian (B : SchwartzMap Vec3 Vec3) (k : Vec3) :
    vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) (-k) =
      conjVecC (vec3PhysFourierInt (fun x => vecToComplex 3 (B x)) k) := by
  ext i
  simp only [vec3PhysFourierInt_apply, physFourierInt, conjVecC_apply]
  have hcomm := Complex.conjCLE.integral_comp_comm (μ := volume)
    (φ := fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * vecToComplex 3 (B x) i)
  change _ = Complex.conjCLE _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.conjCLE_apply, map_mul, ← Complex.exp_conj, inner_neg_left, Complex.ofReal_neg,
    vecToComplex_apply, Complex.conj_ofReal]
  congr 2
  simp only [map_neg, Complex.conj_I]
  ring

/-- For Hermitian, transverse `Bhat`, `riemannTorusFieldC` is purely real and `riemannTorusField`
is an `IsTorusPhysModeField L`. -/
private lemma riemannTorusFieldC_eq_vecToComplex {Bhat : Vec3 → Vec3C}
    (hherm : ∀ k : Vec3, Bhat (-k) = conjVecC (Bhat k)) (L : ℕ) (c x : Vec3) :
    vecToComplex 3 (riemannTorusField Bhat L c x) = riemannTorusFieldC Bhat L c x := by
  have hconj : conjVecC (riemannTorusFieldC Bhat L c x) = riemannTorusFieldC Bhat L c x := by
    ext i
    simp only [riemannTorusFieldC, conjVecC_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply, map_mul, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_bij (fun m _ => -m) (fun m hm => neg_mem_torusBallModes hm)
      (fun a _ b _ h => neg_inj.mp h)
      (fun m hm => ⟨-m, neg_mem_torusBallModes hm, neg_neg m⟩) fun m _ => ?_
    simp only [map_mul, ← Complex.exp_conj,
      torusLatticeWaveVec_neg, hherm, conjVecC_apply, inner_neg_left, Complex.ofReal_neg]
    congr 2
    simp only [Complex.conj_I, Complex.conj_ofReal]
    ring
  ext i
  have hi : starRingEnd ℂ (riemannTorusFieldC Bhat L c x i) = riemannTorusFieldC Bhat L c x i :=
    congrArg (fun v : Vec3C => v i) hconj
  have him : (riemannTorusFieldC Bhat L c x i).im = 0 := Complex.conj_eq_iff_im.mp hi
  rw [vecToComplex_apply]
  change ((riemannTorusFieldC Bhat L c x i).re : ℂ) = riemannTorusFieldC Bhat L c x i
  exact (Complex.re_add_im _).symm.trans (by rw [him]; simp) |>.symm

private lemma riemannTorusField_isTorusPhysModeField {Bhat : Vec3 → Vec3C}
    (htr : ∀ k : Vec3, transverseProjC k (Bhat k) = Bhat k)
    (hherm : ∀ k : Vec3, Bhat (-k) = conjVecC (Bhat k)) (L : ℕ) (c : Vec3) :
    IsTorusPhysModeField L (riemannTorusField Bhat L c) := by
  let coeff : (Fin 3 → ℤ) → Vec3C := fun m =>
    (((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L m, c⟫_ℝ : ℂ))) •
        Bhat (torusLatticeWaveVec L m)
  refine ⟨coeff, fun m _ => ?_, fun m _ => ?_, fun x => ?_⟩
  · dsimp only [coeff]
    rw [transverseProjC_smul, htr]
  · ext i
    simp only [coeff, conjVecC_apply, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, torusLatticeWaveVec_neg, hherm, inner_neg_left, Complex.ofReal_neg]
    congr 1; congr 1; congr 1
    simp only [map_neg, Complex.conj_I]
    ring
  · rw [riemannTorusFieldC_eq_vecToComplex hherm L c x]
    unfold riemannTorusFieldC
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [coeff]
    rw [smul_smul, smul_smul]
    congr 1
    rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have hdiv : Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, x⟫_ℝ : ℂ)) /
        Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, c⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, x⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L m, c⟫_ℝ : ℂ)) := by
      rw [div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
    rw [hdiv]; ring

/-! #### 4.3 Exact Half-Open Frequency Partition and Uniform `O(1 / L)` Riemann-Sum Bound -/

/-- Half-open frequency cell centered at `κ_m = (2π / L) m` with side length `2π / L`. -/
private def freqCell (L : ℕ) (m : Fin 3 → ℤ) : Set Vec3 :=
  {k : Vec3 | ∀ i : Fin 3,
    (2 * Real.pi / (L : ℝ)) * ((m i : ℝ) - 1 / 2) < k i ∧
    k i ≤ (2 * Real.pi / (L : ℝ)) * ((m i : ℝ) + 1 / 2)}

private lemma freqCell_eq_preimage (L : ℕ) (m : Fin 3 → ℤ) :
    freqCell L m = (vecMeasurableEquivPi 3) ⁻¹'
      Set.univ.pi (fun i : Fin 3 =>
        Set.Ioc ((2 * Real.pi / (L : ℝ)) * ((m i : ℝ) - 1 / 2))
                ((2 * Real.pi / (L : ℝ)) * ((m i : ℝ) + 1 / 2))) := by
  ext k
  simp only [freqCell, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioc, Set.mem_ofPred_eq]
  rfl

private lemma measurableSet_freqCell (L : ℕ) (m : Fin 3 → ℤ) :
    MeasurableSet (freqCell L m) := by
  rw [freqCell_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage
    (vecMeasurableEquivPi 3).measurable

private lemma volume_freqCell {L : ℕ} (hL : 0 < L) (m : Fin 3 → ℤ) :
    (volume : Measure Vec3) (freqCell L m) = ENNReal.ofReal ((2 * Real.pi / (L : ℝ)) ^ 3) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hstep : 0 ≤ 2 * Real.pi / (L : ℝ) := by positivity
  rw [freqCell_eq_preimage,
    (measurePreserving_vecMeasurableEquivPi 3).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet,
    volume_pi_pi]
  have hside : ∀ i : Fin 3,
      (volume : Measure ℝ) (Set.Ioc ((2 * Real.pi / (L : ℝ)) * ((m i : ℝ) - 1 / 2))
        ((2 * Real.pi / (L : ℝ)) * ((m i : ℝ) + 1 / 2))) =
      ENNReal.ofReal (2 * Real.pi / (L : ℝ)) := fun i => by
    rw [Real.volume_Ioc]
    congr 1; ring
  simp_rw [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hstep]

private lemma pairwiseDisjoint_freqCell {L : ℕ} (hL : 0 < L) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3 → ℤ)) (freqCell L) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hh : 0 < 2 * Real.pi / (L : ℝ) := by positivity
  intro m _ n _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro k hkm hkn
  apply hne
  funext i
  have hm := hkm i
  have hn := hkn i
  have h1 : (m i : ℝ) - 1 / 2 < (n i : ℝ) + 1 / 2 :=
    (mul_lt_mul_iff_right₀ hh).mp (hm.1.trans_le hn.2)
  have h2 : (n i : ℝ) - 1 / 2 < (m i : ℝ) + 1 / 2 :=
    (mul_lt_mul_iff_right₀ hh).mp (hn.1.trans_le hm.2)
  have h1Z : m i < n i + 1 := by exact_mod_cast (show (m i : ℝ) < (n i : ℝ) + 1 by linarith)
  have h2Z : n i < m i + 1 := by exact_mod_cast (show (n i : ℝ) < (m i : ℝ) + 1 by linarith)
  omega

private lemma exists_mem_freqCell {L : ℕ} (hL : 0 < L) (k : Vec3) :
    ∃ m : Fin 3 → ℤ, k ∈ freqCell L m := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hh : 0 < 2 * Real.pi / (L : ℝ) := by positivity
  let m : Fin 3 → ℤ := fun i => Int.ceil (k i / (2 * Real.pi / (L : ℝ)) - 1 / 2)
  refine ⟨m, fun i => ?_⟩
  have hlo : (m i : ℝ) < k i / (2 * Real.pi / (L : ℝ)) - 1 / 2 + 1 :=
    Int.ceil_lt_add_one _
  have hhi : k i / (2 * Real.pi / (L : ℝ)) - 1 / 2 ≤ (m i : ℝ) :=
    Int.le_ceil _
  have h1 : (m i : ℝ) - 1 / 2 < k i / (2 * Real.pi / (L : ℝ)) := by linarith
  have h2 : k i / (2 * Real.pi / (L : ℝ)) ≤ (m i : ℝ) + 1 / 2 := by linarith
  exact ⟨by have := mul_lt_mul_of_pos_left h1 hh; rwa [mul_div_cancel₀ _ hh.ne'] at this,
    by have := mul_le_mul_of_nonneg_left h2 hh.le; rwa [mul_div_cancel₀ _ hh.ne'] at this⟩

private lemma norm_sub_torusLatticeWaveVec_le_of_mem_freqCell {L : ℕ} (hL : 0 < L)
    {m : Fin 3 → ℤ} {k : Vec3} (hk : k ∈ freqCell L m) :
    ‖k - torusLatticeWaveVec L m‖ ≤ Real.sqrt 3 * Real.pi / (L : ℝ) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsq : ‖k - torusLatticeWaveVec L m‖ ^ 2 ≤ (Real.sqrt 3 * Real.pi / (L : ℝ)) ^ 2 := by
    rw [norm_sq_vec]
    have hcoord : ∀ i : Fin 3, ((k - torusLatticeWaveVec L m) i) ^ 2 ≤ (Real.pi / (L : ℝ)) ^ 2 := fun i => by
      have hi := hk i
      have hκ : torusLatticeWaveVec L m i = (2 * Real.pi / (L : ℝ)) * (m i : ℝ) := by
        simp [torusLatticeWaveVec, PiLp.smul_apply, intVec_apply]
      have hlo_eq : (2 * Real.pi / (L : ℝ)) * ((m i : ℝ) - 1 / 2) =
          (2 * Real.pi / (L : ℝ)) * (m i : ℝ) - Real.pi / (L : ℝ) := by ring
      have hhi_eq : (2 * Real.pi / (L : ℝ)) * ((m i : ℝ) + 1 / 2) =
          (2 * Real.pi / (L : ℝ)) * (m i : ℝ) + Real.pi / (L : ℝ) := by ring
      have habs : |k i - torusLatticeWaveVec L m i| ≤ Real.pi / (L : ℝ) := by
        rw [abs_le, hκ]
        exact ⟨by linarith [hi.1, hlo_eq], by linarith [hi.2, hhi_eq]⟩
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [PiLp.sub_apply, sq_abs] using h1
    calc ∑ i : Fin 3, ((k - torusLatticeWaveVec L m) i) ^ 2
        ≤ ∑ _i : Fin 3, (Real.pi / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * (Real.pi / (L : ℝ)) ^ 2 := by norm_num
      _ = (Real.sqrt 3 * Real.pi / (L : ℝ)) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hnn : 0 ≤ Real.sqrt 3 * Real.pi / (L : ℝ) := by positivity
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt hnn two_ne_zero
  linarith

private lemma support_subset_biUnion_freqCell {Bhat : Vec3 → Vec3C} {δ : ℝ} (_hδ : 0 < δ)
    (hsupp : ∀ k : Vec3, Bhat k ≠ 0 → δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ)
    {L : ℕ} (hL : 0 < L) (hL_step : Real.sqrt 3 * Real.pi / (L : ℝ) < δ) :
    Function.support Bhat ⊆ ⋃ m ∈ torusBallModes L, freqCell L m := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  intro k hk
  rw [Function.mem_support] at hk
  have ⟨hlo, hhi⟩ := hsupp k hk
  rcases exists_mem_freqCell hL k with ⟨m, hkm⟩
  have hdist := norm_sub_torusLatticeWaveVec_le_of_mem_freqCell hL hkm
  have hm_ne : m ≠ 0 := by
    intro h0; subst h0
    have hκ0 : torusLatticeWaveVec L 0 = 0 := by simp [torusLatticeWaveVec, intVec_zero]
    rw [hκ0, sub_zero] at hdist
    linarith
  have hm_lt : ‖intVec m‖ < (L : ℝ) / 2 := by
    have hκ_lt : ‖torusLatticeWaveVec L m‖ < Real.pi := by
      have htri : ‖torusLatticeWaveVec L m‖ ≤ ‖k‖ + ‖k - torusLatticeWaveVec L m‖ := by
        calc ‖torusLatticeWaveVec L m‖ = ‖k - (k - torusLatticeWaveVec L m)‖ := by abel_nf
          _ ≤ ‖k‖ + ‖k - torusLatticeWaveVec L m‖ := norm_sub_le _ _
      linarith
    unfold torusLatticeWaveVec at hκ_lt
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hκ_lt
    have hpi : 0 < 2 * Real.pi / (L : ℝ) := by positivity
    have : 2 * Real.pi / (L : ℝ) * ‖intVec m‖ < 2 * Real.pi / (L : ℝ) * ((L : ℝ) / 2) := by
      rwa [show 2 * Real.pi / (L : ℝ) * ((L : ℝ) / 2) = Real.pi by field_simp [hLr.ne']]
    exact (mul_lt_mul_iff_right₀ hpi).mp this
  exact Set.mem_biUnion (mem_torusBallModes.mpr ⟨hm_ne, hm_lt⟩) hkm

/-- Elementary Lipschitz bound `‖e^{i a} - e^{i b}‖ ≤ |a - b|`. -/
private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ))
  have hf : ∀ t : ℝ, HasDerivAt f (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    exact (h1.cexp).congr_deriv (by ring)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1)
    (fun t _ => (hf t).differentiableAt)
    (fun t _ => by
      rw [(hf t).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal])
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [f, Real.norm_eq_abs] using hmv

/-- **Uniform `O(1 / L)` Riemann-Sum Approximation on `openCubeD 0 s`**:
For any real band-limited Schwartz field `B0` whose physics Fourier transform `Bhat` is
supported in `{δ ≤ ‖k‖ ≤ π - δ}` (`0 < δ`) and satisfies Fourier inversion, there exist
`C_unif ≥ 0` and `L_min ≥ 4` such that for every `L ≥ L_min` and every `y ∈ openCubeD 0 s`,
`‖riemannTorusField Bhat L 0 y - B0 y‖ ≤ C_unif / L`. -/
private lemma exists_riemannTorusField_uniform_bound {B0 : SchwartzMap Vec3 Vec3}
    (hB0_bl : IsBandLimitedSchwartzField B0)
    {δ : ℝ} (hδ : 0 < δ)
    (hB0_supp : ∀ k : Vec3, vec3PhysFourierInt (fun x => vecToComplex 3 (B0 x)) k ≠ 0 →
      δ ≤ ‖k‖ ∧ ‖k‖ ≤ Real.pi - δ)
    (hB0_inv : ∀ x : Vec3, vecToComplex 3 (B0 x) =
      vec3PhysFourierInvInt (vec3PhysFourierInt (fun y => vecToComplex 3 (B0 y))) x)
    {s : ℝ} (hs : 0 < s) :
    ∃ (C_unif : ℝ) (L_min : ℕ),
      0 ≤ C_unif ∧ 4 ≤ L_min ∧
      ∀ (L : ℕ), L_min ≤ L → ∀ y ∈ openCubeD 0 s,
        ‖riemannTorusField (vec3PhysFourierInt (fun x => vecToComplex 3 (B0 x))) L 0 y - B0 y‖ ≤
          C_unif / (L : ℝ) := by
  let Bhat : Vec3 → Vec3C := vec3PhysFourierInt (fun x => vecToComplex 3 (B0 x))
  have hBhat_cd : ContDiff ℝ ∞ Bhat := hB0_bl.1
  have hBhat_cs : HasCompactSupport Bhat := hB0_bl.2.1
  have hBhat_herm : ∀ k : Vec3, Bhat (-k) = conjVecC (Bhat k) :=
    vec3PhysFourierInt_real_hermitian B0
  -- Global uniform bounds `‖Bhat k‖ ≤ M0` and `‖fderiv ℝ Bhat k‖ ≤ M1`.
  obtain ⟨M0, hM0_nn, hM0⟩ : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ k : Vec3, ‖Bhat k‖ ≤ M0 := by
    obtain ⟨M, hM⟩ := hBhat_cs.exists_bound_of_continuous hBhat_cd.continuous
    exact ⟨max M 0, le_max_right _ _, fun k => (hM k).trans (le_max_left _ _)⟩
  obtain ⟨M1, hM1_nn, hM1⟩ : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ k : Vec3, ‖fderiv ℝ Bhat k‖ ≤ M1 := by
    obtain ⟨M, hM⟩ := (hBhat_cs.fderiv ℝ).exists_bound_of_continuous (hBhat_cd.continuous_fderiv (by simp))
    exact ⟨max M 0, le_max_right _ _, fun k => (hM k).trans (le_max_left _ _)⟩
  have hBhat_lip : ∀ k₁ k₂ : Vec3, ‖Bhat k₁ - Bhat k₂‖ ≤ M1 * ‖k₁ - k₂‖ := fun k₁ k₂ =>
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun k _ => hBhat_cd.differentiable (by simp) k)
      (fun k _ => hM1 k) convex_univ (Set.mem_univ k₂) (Set.mem_univ k₁)
  let C_unif : ℝ := 3 * (Real.pi / 2) * (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi)
  let L_min : ℕ := max 4 (Nat.ceil (Real.sqrt 3 * Real.pi / δ) + 1)
  refine ⟨C_unif, L_min, by dsimp only [C_unif]; positivity, le_max_left _ _, fun L hL y hy => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_step : Real.sqrt 3 * Real.pi / (L : ℝ) < δ := by
    have h1 : Real.sqrt 3 * Real.pi / δ < (L : ℝ) := by
      have hceil : Real.sqrt 3 * Real.pi / δ ≤ (Nat.ceil (Real.sqrt 3 * Real.pi / δ) : ℝ) :=
        Nat.le_ceil _
      have hLge : (Nat.ceil (Real.sqrt 3 * Real.pi / δ) + 1 : ℕ) ≤ L := (le_max_right _ _).trans hL
      have hLgeR : (Nat.ceil (Real.sqrt 3 * Real.pi / δ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hLge
      linarith
    rw [div_lt_iff₀ hLr]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  have hy_norm : ‖y‖ ≤ Real.sqrt 3 * s / 2 := by
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt 3 * s / 2) ^ 2 := by
      rw [norm_sq_vec]
      have hc : ∀ i : Fin 3, (y i) ^ 2 ≤ (s / 2) ^ 2 := fun i => by
        have hyi := hy i
        simp only [PiLp.zero_apply, zero_sub, zero_add] at hyi
        have habs : |y i| ≤ s / 2 := abs_le.mpr ⟨hyi.1.le, hyi.2.le⟩
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using this
      calc ∑ i : Fin 3, (y i) ^ 2 ≤ ∑ _i : Fin 3, (s / 2) ^ 2 := Finset.sum_le_sum fun i _ => hc i
        _ = 3 * (s / 2) ^ 2 := by norm_num
        _ = (Real.sqrt 3 * s / 2) ^ 2 := by rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    linarith
  have hsupp_union := support_subset_biUnion_freqCell hδ hB0_supp hL_pos hL_step
  -- Bound each coordinate `i : Fin 3`.
  have hcoord : ∀ i : Fin 3,
      ‖riemannTorusField Bhat L 0 y i - B0 y i‖ ≤
        (Real.pi / 2) * (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ)) := fun i => by
    have hdiffC : ((riemannTorusField Bhat L 0 y i - B0 y i : ℝ) : ℂ) =
        (((2 * Real.pi) ^ 3 : ℝ)⁻¹ : ℂ) *
          ∑ m ∈ torusBallModes L,
            ∫ k in freqCell L m,
              (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i -
               Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i) := by
      have hL_eq : (riemannTorusField Bhat L 0 y i : ℂ) =
          (((2 * Real.pi) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∑ m ∈ torusBallModes L,
              ∫ _k in freqCell L m,
                Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i := by
        have hv := congrArg (fun v : Vec3C => v i) (riemannTorusFieldC_eq_vecToComplex hBhat_herm L 0 y)
        rw [vecToComplex_apply] at hv
        rw [hv]
        simp only [riemannTorusFieldC, sub_zero, PiLp.smul_apply, smul_eq_mul,
          WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [setIntegral_const, Measure.real_def, volume_freqCell hL_pos m,
          ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
        have hfac : ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) =
            (((2 * Real.pi) ^ 3 : ℝ)⁻¹ : ℂ) * (((2 * Real.pi / (L : ℝ)) ^ 3 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1; field_simp [h2pi, hLr.ne']
        rw [hfac]; ring
      have hB0_eq : (B0 y i : ℂ) =
          (((2 * Real.pi) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∑ m ∈ torusBallModes L,
              ∫ k in freqCell L m,
                Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i := by
        have hv := congrArg (fun v : Vec3C => v i) (hB0_inv y)
        rw [vecToComplex_apply, vec3PhysFourierInvInt_apply, physFourierInvInt] at hv
        rw [hv]
        congr 1
        let g : Vec3 → ℂ := fun k => Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i
        have hg_int : Integrable g volume := by
          have hcont : Continuous g :=
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
              ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hBhat_cd.continuous)
          have hcs : HasCompactSupport g :=
            hBhat_cs.mono fun k hk h0 => hk (by dsimp only [g]; rw [h0]; simp)
          exact hcont.integrable_of_hasCompactSupport hcs
        have hcompl : ∀ k ∉ ⋃ m ∈ torusBallModes L, freqCell L m, g k = 0 := fun k hk => by
          have h0 : Bhat k = 0 := by
            by_contra hne; exact hk (hsupp_union hne)
          simp [g, h0]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
        exact integral_biUnion_finset (torusBallModes L)
          (fun m _ => measurableSet_freqCell L m)
          ((pairwiseDisjoint_freqCell hL_pos).subset (Set.subset_univ _))
          (fun m _ => hg_int.integrableOn)
      rw [Complex.ofReal_sub, hL_eq, hB0_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfin : volume (freqCell L m) < ⊤ := by
        rw [volume_freqCell hL_pos m]; exact ENNReal.ofReal_lt_top
      have hint1 : IntegrableOn (fun _ : Vec3 =>
          Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i)
          (freqCell L m) volume := integrableOn_const hfin.ne
      have hint2 : IntegrableOn (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i)
          (freqCell L m) volume := by
        have hcont : Continuous (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hBhat_cd.continuous)
        have hcs : HasCompactSupport (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i) :=
          hBhat_cs.mono fun k hk h0 => hk (by simp [h0])
        exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
      exact (integral_sub hint1 hint2).symm
    have hnorm_eq : ‖riemannTorusField Bhat L 0 y i - B0 y i‖ =
        ‖((riemannTorusField Bhat L 0 y i - B0 y i : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    rw [hnorm_eq, hdiffC, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcell_bound : ∀ m ∈ torusBallModes L,
        ‖∫ k in freqCell L m,
            (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i -
             Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i)‖ ≤
          ((M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ))) *
            (2 * Real.pi / (L : ℝ)) ^ 3 := fun m _ => by
      have hpt : ∀ k ∈ freqCell L m,
          ‖Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i -
            Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i‖ ≤
          (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ)) := fun k hk => by
        have hdist : ‖torusLatticeWaveVec L m - k‖ ≤ Real.sqrt 3 * Real.pi / (L : ℝ) := by
          rw [norm_sub_rev]; exact norm_sub_torusLatticeWaveVec_le_of_mem_freqCell hL_pos hk
        have hsplit : Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i -
            Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i =
            (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) -
             Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) * Bhat (torusLatticeWaveVec L m) i +
            Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (Bhat (torusLatticeWaveVec L m) i - Bhat k i) := by ring
        rw [hsplit]
        have ht1 : ‖(Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) -
              Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) * Bhat (torusLatticeWaveVec L m) i‖ ≤
            M0 * (Real.sqrt 3 * s / 2) * (Real.sqrt 3 * Real.pi / (L : ℝ)) := by
          rw [norm_mul]
          have he1 := norm_exp_I_sub_exp_I_le ⟪torusLatticeWaveVec L m, y⟫_ℝ ⟪k, y⟫_ℝ
          have he2 : |⟪torusLatticeWaveVec L m, y⟫_ℝ - ⟪k, y⟫_ℝ| ≤
              (Real.sqrt 3 * Real.pi / (L : ℝ)) * (Real.sqrt 3 * s / 2) := by
            rw [← inner_sub_left]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul hdist hy_norm (norm_nonneg _) (by positivity))
          have hb1 : ‖Bhat (torusLatticeWaveVec L m) i‖ ≤ M0 :=
            (norm_coord_le_vec3C _ i).trans (hM0 _)
          calc ‖Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) -
                  Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ * ‖Bhat (torusLatticeWaveVec L m) i‖
              ≤ ((Real.sqrt 3 * Real.pi / (L : ℝ)) * (Real.sqrt 3 * s / 2)) * M0 :=
                mul_le_mul (he1.trans he2) hb1 (norm_nonneg _) (by positivity)
            _ = M0 * (Real.sqrt 3 * s / 2) * (Real.sqrt 3 * Real.pi / (L : ℝ)) := by ring
        have ht2 : ‖Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
              (Bhat (torusLatticeWaveVec L m) i - Bhat k i)‖ ≤
            M1 * (Real.sqrt 3 * Real.pi / (L : ℝ)) := by
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          have hsub : Bhat (torusLatticeWaveVec L m) i - Bhat k i =
              (Bhat (torusLatticeWaveVec L m) - Bhat k) i := rfl
          rw [hsub]
          calc ‖(Bhat (torusLatticeWaveVec L m) - Bhat k) i‖
              ≤ ‖Bhat (torusLatticeWaveVec L m) - Bhat k‖ := norm_coord_le_vec3C _ i
            _ ≤ M1 * ‖torusLatticeWaveVec L m - k‖ := hBhat_lip _ _
            _ ≤ M1 * (Real.sqrt 3 * Real.pi / (L : ℝ)) := mul_le_mul_of_nonneg_left hdist hM1_nn
        calc ‖(Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) -
                Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) * Bhat (torusLatticeWaveVec L m) i +
              Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (Bhat (torusLatticeWaveVec L m) i - Bhat k i)‖
            ≤ _ + _ := norm_add_le _ _
          _ ≤ M0 * (Real.sqrt 3 * s / 2) * (Real.sqrt 3 * Real.pi / (L : ℝ)) +
              M1 * (Real.sqrt 3 * Real.pi / (L : ℝ)) := add_le_add ht1 ht2
          _ = (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ)) := by ring
      have hnb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := freqCell L m)
        (hs := by rw [volume_freqCell hL_pos m]; exact ENNReal.ofReal_lt_top)
        (C := (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ)))
        hpt
      rw [Measure.real_def, volume_freqCell hL_pos m, ENNReal.toReal_ofReal (by positivity)] at hnb
      linarith
    have hsum_le : ‖∑ m ∈ torusBallModes L,
          ∫ k in freqCell L m,
            (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, y⟫_ℝ : ℂ)) * Bhat (torusLatticeWaveVec L m) i -
             Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Bhat k i)‖ ≤
        ((torusBallModes L).card : ℝ) *
          (((M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ))) *
            (2 * Real.pi / (L : ℝ)) ^ 3) := by
      calc ‖∑ m ∈ torusBallModes L, _‖
          ≤ ∑ m ∈ torusBallModes L, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ torusBallModes L,
              (((M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ))) *
                (2 * Real.pi / (L : ℝ)) ^ 3) := Finset.sum_le_sum hcell_bound
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdens : ((torusBallModes L).card : ℝ) / (L : ℝ) ^ 3 ≤ Real.pi / 2 := by
      have hlt : rhoMTorus L < Real.pi := rhoMTorus_lt_pi hL4
      unfold rhoMTorus torusBallModeCount at hlt
      rw [mul_div_assoc] at hlt
      linarith
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    set A : ℝ := (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ))
    have hfacA : ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * (((torusBallModes L).card : ℝ) * (A * (2 * Real.pi / (L : ℝ)) ^ 3)) =
        (((torusBallModes L).card : ℝ) / (L : ℝ) ^ 3) * A := by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      have hcancel : ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * (2 * Real.pi) ^ 3 = 1 :=
        inv_mul_cancel₀ (pow_ne_zero 3 h2pi_ne)
      calc ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * (((torusBallModes L).card : ℝ) * (A * ((2 * Real.pi) ^ 3 * ((L : ℝ) ^ 3)⁻¹)))
          = (((2 * Real.pi) ^ 3 : ℝ)⁻¹ * (2 * Real.pi) ^ 3) * (((torusBallModes L).card : ℝ) * ((L : ℝ) ^ 3)⁻¹ * A) := by ring
        _ = ((torusBallModes L).card : ℝ) * ((L : ℝ) ^ 3)⁻¹ * A := by rw [hcancel, one_mul]
    calc ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * ‖∑ m ∈ torusBallModes L, _‖
        ≤ ((2 * Real.pi) ^ 3 : ℝ)⁻¹ *
            (((torusBallModes L).card : ℝ) * (A * (2 * Real.pi / (L : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((torusBallModes L).card : ℝ) / (L : ℝ) ^ 3) * A := hfacA
      _ ≤ (Real.pi / 2) * A := mul_le_mul_of_nonneg_right hdens (by dsimp only [A]; positivity)
      _ = (Real.pi / 2) * (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ)) := by
          dsimp only [A]; ring
  -- Combine the 3 coordinates via `‖v‖ ≤ ∑_i |v i|`.
  have hvec_le : ‖riemannTorusField Bhat L 0 y - B0 y‖ ≤
      ∑ i : Fin 3, ‖riemannTorusField Bhat L 0 y i - B0 y i‖ := by
    have h1 : ‖riemannTorusField Bhat L 0 y - B0 y‖ ^ 2 ≤
        (∑ i : Fin 3, ‖riemannTorusField Bhat L 0 y i - B0 y i‖) ^ 2 := by
      rw [norm_sq_vec, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      rw [← sq_abs (riemannTorusField Bhat L 0 y 0 - B0 y 0),
        ← sq_abs (riemannTorusField Bhat L 0 y 1 - B0 y 1),
        ← sq_abs (riemannTorusField Bhat L 0 y 2 - B0 y 2)]
      nlinarith [abs_nonneg (riemannTorusField Bhat L 0 y 0 - B0 y 0),
        abs_nonneg (riemannTorusField Bhat L 0 y 1 - B0 y 1),
        abs_nonneg (riemannTorusField Bhat L 0 y 2 - B0 y 2)]
    have hnn : 0 ≤ ∑ i : Fin 3, ‖riemannTorusField Bhat L 0 y i - B0 y i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt hnn two_ne_zero
    linarith
  calc ‖riemannTorusField Bhat L 0 y - B0 y‖
      ≤ ∑ i : Fin 3, ‖riemannTorusField Bhat L 0 y i - B0 y i‖ := hvec_le
    _ ≤ ∑ _i : Fin 3, ((Real.pi / 2) * (M0 * (Real.sqrt 3 * s / 2) + M1) * (Real.sqrt 3 * Real.pi / (L : ℝ))) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = C_unif / (L : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_unif]
        ring

/-! #### 4.4 Concrete Odd-`L` Sinc Realization (`torusPhysFieldReal L τ q`) -/

/-- Exact equivalence between `PaperI.transverseProjMat` matrix-vector product and `transverseProjC`. -/
private lemma sum_transverseProjMat_eq_transverseProjC (k : Vec3) (v : Vec3C) (i : Fin 3) :
    ∑ a : Fin 3, ((PaperI.transverseProjMat k i a : ℝ) : ℂ) * v a = transverseProjC k v i := by
  by_cases hk : k = 0
  · subst hk; simp [PaperI.transverseProjMat, transverseProjC]
  · simp only [PaperI.transverseProjMat, transverseProjC, hk, ↓reduceIte, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
    have h1 : ∑ a : Fin 3, ((if i = a then (1 : ℝ) else 0 : ℝ) : ℂ) * v a = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [Ne.symm hai]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h2 : ∑ a : Fin 3, (((k i * k a / ‖k‖ ^ 2 : ℝ) : ℂ) * v a) =
        ⟪vecToComplex 3 k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ) * (k i : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_div, Complex.ofReal_mul]
      have hterm : ∀ a : Fin 3, (k i : ℂ) * (k a : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ) * v a =
          (v a * star ((vecToComplex 3 k) a)) / ((‖k‖ ^ 2 : ℝ) : ℂ) * (k i : ℂ) := fun a => by
        rw [vecToComplex_apply, Complex.star_def, Complex.conj_ofReal]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    rw [h1, h2]

/-- For every odd `L`, every sinc-lattice shift `τ`, every cube center `c`, every scalar `a : ℝ`,
and every transverse Hermitian Fourier profile `Bhat`, there exist explicit real sinc coordinates
`q : SincIdx L → ℝ` such that `torusPhysFieldReal L τ q = fun x => a • riemannTorusField Bhat L c x`. -/
private lemma exists_sincCoords_eq_smul_riemannTorusField {L : ℕ} (hL : Odd L) (τ c : Vec3)
    (a : ℝ) {Bhat : Vec3 → Vec3C}
    (htr : ∀ k : Vec3, transverseProjC k (Bhat k) = Bhat k)
    (hherm : ∀ k : Vec3, Bhat (-k) = conjVecC (Bhat k)) :
    ∃ q : SincIdx L → ℝ, torusPhysFieldReal L τ q = fun x => a • riemannTorusField Bhat L c x := by
  have hL_pos : 0 < L := by rcases hL with ⟨M, rfl⟩; omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  -- Target mode vector `d : CubicModeIdx L → ℂ` on `torusBallModes L ⊆ cubicModes L`.
  let d : CubicModeIdx L → ℂ := fun k =>
    if k.1.1 ∈ torusBallModes L then
      ((a : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1.1, c⟫_ℝ : ℂ))) *
        Bhat (torusLatticeWaveVec L k.1.1) k.2
    else 0
  have hd_herm : ∀ k : CubicModeIdx L,
      starRingEnd ℂ (d k) = d (negCubicMode k.1, k.2) := fun ⟨k, j⟩ => by
    dsimp only [d, negCubicMode]
    have hiff : (-k.1) ∈ torusBallModes L ↔ k.1 ∈ torusBallModes L :=
      ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
    by_cases hb : k.1 ∈ torusBallModes L
    · have hb' : -k.1 ∈ torusBallModes L := hiff.mpr hb
      simp only [hb, hb', ↓reduceIte, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        torusLatticeWaveVec_neg, hherm, conjVecC_apply, inner_neg_left, Complex.ofReal_neg]
      congr 1; congr 1; congr 1
      simp only [map_neg, Complex.conj_I]
      ring
    · have hb' : -k.1 ∉ torusBallModes L := mt hiff.mp hb
      simp [hb, hb']
  let v : SincIdx L → ℂ := (torusFieldDFT L τ)ᴴ *ᵥ d
  have hv_im : ∀ m : SincIdx L, (v m).im = 0 := fun m => by
    rw [← Complex.conj_eq_iff_im]
    dsimp only [v]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
      map_sum, map_mul, starRingEnd_self_apply, Fintype.sum_prod_type]
    refine Finset.sum_bij (fun k _ => negCubicMode k) (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => negCubicMode_involutive.injective h)
      (fun k _ => ⟨negCubicMode k, Finset.mem_univ _, negCubicMode_involutive k⟩)
      fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hd_herm (k, j), star_torusFieldDFT L τ (negCubicMode k, j) m, negCubicMode_involutive]
  let q : SincIdx L → ℝ := fun m => (v m).re
  have hq_eq_v : (fun m : SincIdx L => (q m : ℂ)) = v := by
    funext m
    dsimp only [q]
    exact (Complex.re_add_im (v m)).symm.trans (by rw [hv_im m]; simp) |>.symm
  have hsinc_eq : sincToModeVec L τ q = d := by
    unfold sincToModeVec
    rw [hq_eq_v]
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, torusFieldDFT_mul_conjTranspose hL τ, Matrix.one_mulVec]
  refine ⟨q, ?_⟩
  funext x
  apply (vecToComplex 3).injective
  ext i
  rw [vecToComplex_torusPhysFieldReal]
  have hL_rpow : (L : ℝ) ^ (-(3 / 2 : ℝ)) * (L : ℝ) ^ (-(3 / 2 : ℝ)) = ((L : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_add hLr, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hLr.le, Real.rpow_natCast]
  have hrhs : vecToComplex 3 (a • riemannTorusField Bhat L c x) i =
      (a : ℂ) * riemannTorusFieldC Bhat L c x i := by
    have h1 := congrArg (fun u : Vec3C => u i) (riemannTorusFieldC_eq_vecToComplex hherm L c x)
    rw [vecToComplex_apply] at h1
    simp only [vecToComplex_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, h1]
  rw [hrhs]
  unfold torusPhysField riemannTorusFieldC
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum_ball : ∑ k : cubicModes L,
        (if k.1 ∈ torusBallModes L then
          torusPlaneWave L k.1 x *
            ∑ j : Fin 3, ((PaperI.transverseProjMat (torusLatticeWaveVec L k.1) i j : ℝ) : ℂ) *
              sincToModeVec L τ q (k, j)
        else 0) =
      ∑ m ∈ torusBallModes L,
        (a : ℂ) * ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, x - c⟫_ℝ : ℂ)) *
            Bhat (torusLatticeWaveVec L m) i) := by
    have hterm_eq : ∀ k : cubicModes L,
        (if k.1 ∈ torusBallModes L then
          torusPlaneWave L k.1 x *
            ∑ j : Fin 3, ((PaperI.transverseProjMat (torusLatticeWaveVec L k.1) i j : ℝ) : ℂ) *
              sincToModeVec L τ q (k, j)
        else 0) =
        if k.1 ∈ torusBallModes L then
          (a : ℂ) * ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x - c⟫_ℝ : ℂ)) *
              Bhat (torusLatticeWaveVec L k.1) i)
        else 0 := fun k => by
      by_cases hb : k.1 ∈ torusBallModes L
      · simp only [hb, ↓reduceIte, hsinc_eq]
        have hpull : ∑ j : Fin 3, ((PaperI.transverseProjMat (torusLatticeWaveVec L k.1) i j : ℝ) : ℂ) *
              d (k, j) =
            ((a : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, c⟫_ℝ : ℂ))) *
              Bhat (torusLatticeWaveVec L k.1) i := by
          have h1 : ∀ j : Fin 3, ((PaperI.transverseProjMat (torusLatticeWaveVec L k.1) i j : ℝ) : ℂ) * d (k, j) =
              ((a : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, c⟫_ℝ : ℂ))) *
                (((PaperI.transverseProjMat (torusLatticeWaveVec L k.1) i j : ℝ) : ℂ) *
                  Bhat (torusLatticeWaveVec L k.1) j) := fun j => by
            simp only [d, hb, ↓reduceIte]; ring
          simp_rw [h1, ← Finset.mul_sum, sum_transverseProjMat_eq_transverseProjC, htr]
        rw [hpull]
        unfold torusPlaneWave
        have hexp : Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, c⟫_ℝ : ℂ)) =
            Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x - c⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]; congr 1; ring
        have hpowC : (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
            ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, hL_rpow]
        calc (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ)) *
              ((a : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, c⟫_ℝ : ℂ)) *
                Bhat (torusLatticeWaveVec L k.1) i)
            = (a : ℂ) * ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
              ((Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ)) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, c⟫_ℝ : ℂ))) *
                Bhat (torusLatticeWaveVec L k.1) i) := by ring
          _ = (a : ℂ) * ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x - c⟫_ℝ : ℂ)) *
                Bhat (torusLatticeWaveVec L k.1) i) := by rw [hpowC, hexp]
      · simp [hb]
    simp_rw [hterm_eq]
    rw [Finset.sum_coe_sort (cubicModes L)
      (fun m => if m ∈ torusBallModes L then
        (a : ℂ) * ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, x - c⟫_ℝ : ℂ)) *
            Bhat (torusLatticeWaveVec L m) i)
      else 0), ← Finset.sum_filter]
    have hfilt : (cubicModes L).filter (fun m => m ∈ torusBallModes L) = torusBallModes L := by
      ext m; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨torusBallModes_subset_cubicModes hL h, h⟩⟩
    rw [hfilt]
  rw [hsum_ball, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

/-! #### 4.5 Main Torus Counterexample Theorems (`prop:counterexample` Part (b) & Ratio Bound) -/

/-- Master torus approximation constructor: produces `L_0` (independent of `c`) and a transverse
Hermitian Fourier profile `Bhat` such that for all `L ≥ L_0`, `riemannTorusField Bhat L 0`
approximates `v_*` on `openCubeD 0 s` within `√(eps * s³)`. -/
private lemma exists_torus_target_approx {s Y η_err eps : ℝ}
    (hs4 : 4 ≤ s) (hY : 0 < Y) (hη_err : 0 < η_err) (heps : 0 < eps) :
    ∃ (Bhat : Vec3 → Vec3C) (r : ℝ) (L_0 : ℕ),
      0 < r ∧ r ≤ 1 / 2 ∧ 4 ≤ L_0 ∧
      (∀ k : Vec3, transverseProjC k (Bhat k) = Bhat k) ∧
      (∀ k : Vec3, Bhat (-k) = conjVecC (Bhat k)) ∧
      (2 / s ^ 3) * (avoidingGradConst * r) ≤ η_err ∧
      ∀ (L : ℕ), L_0 ≤ L →
        ∀ (hBL_mem : MemLp (riemannTorusField Bhat L 0) 2 (volume.restrict (openCubeD 0 s)))
          (hv_mem : MemLp (targetVorticityField 0 s r Y) 2 (volume.restrict (openCubeD 0 s))),
          ‖divFreeProjCube 0 (by linarith : 0 < s) (realFieldToL2 hBL_mem) - realFieldToL2 hv_mem‖ <
            Real.sqrt (eps * s ^ 3) := by
  have hs : 0 < s := by linarith
  obtain ⟨B0, r, hr_pos, hr_le, hB0_bl, ⟨δ, hδ, hB0_supp⟩, hB0_inv, hr_bound, hB0_approx⟩ :=
    exists_schwartz_target_approx 0 hs4 hY hη_err heps
  let Bhat : Vec3 → Vec3C := vec3PhysFourierInt (fun x => vecToComplex 3 (B0 x))
  have hBhat_tr : ∀ k : Vec3, transverseProjC k (Bhat k) = Bhat k := hB0_bl.2.2.2
  have hBhat_herm : ∀ k : Vec3, Bhat (-k) = conjVecC (Bhat k) :=
    vec3PhysFourierInt_real_hermitian B0
  obtain ⟨C_unif, L_min, hC_nn, hLmin4, hUnif⟩ :=
    exists_riemannTorusField_uniform_bound hB0_bl hδ hB0_supp hB0_inv hs
  let L_0 : ℕ := max L_min (Nat.ceil (2 * C_unif / Real.sqrt eps) + 1)
  refine ⟨Bhat, r, L_0, hr_pos, hr_le, hLmin4.trans (le_max_left _ _),
    hBhat_tr, hBhat_herm, hr_bound, fun L hL hBL_mem hv_mem => ?_⟩
  have hL_min : L_min ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := by have := hLmin4.trans hL_min; omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hB0_mem : MemLp (B0 : Vec3 → Vec3) 2 (volume.restrict (openCubeD 0 s)) :=
    (B0.memLp 2 volume).restrict _
  have hdiff_L2 : ‖realFieldToL2 hBL_mem - realFieldToL2 hB0_mem‖ ≤
      (C_unif / (L : ℝ)) * Real.sqrt (s ^ 3) := by
    have hsq : ‖realFieldToL2 hBL_mem - realFieldToL2 hB0_mem‖ ^ 2 ≤
        ((C_unif / (L : ℝ)) * Real.sqrt (s ^ 3)) ^ 2 := by
      rw [norm_sq_Lp_eq_integral]
      have hpt : (fun x : Vec3 => ‖((realFieldToL2 hBL_mem - realFieldToL2 hB0_mem : VecFieldL2 (openCubeD 0 s)) : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume.restrict (openCubeD 0 s)]
          fun x => ‖riemannTorusField Bhat L 0 x - B0 x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (realFieldToL2 hBL_mem) (realFieldToL2 hB0_mem),
          (memLp_vecToComplex_of_memLp hBL_mem).coeFn_toLp,
          (memLp_vecToComplex_of_memLp hB0_mem).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply]; dsimp only [realFieldToL2]; rw [h2, h3, ← map_sub, (vecToComplex 3).norm_map]
      rw [integral_congr_ae hpt]
      have hfin : volume (openCubeD (0 : Vec3) s) < ⊤ := by
        change volume (openCube (0 : Vec3) s) < ⊤
        rw [volume_openCube 0 hs.le]; exact ENNReal.ofReal_lt_top
      have hvol : (volume : Measure Vec3).real (openCubeD 0 s) = s ^ 3 := by
        rw [Measure.real_def]; change (volume (openCube (0 : Vec3) s)).toReal = s ^ 3
        rw [volume_openCube 0 hs.le, ENNReal.toReal_ofReal (by positivity)]
      have hmono : ∫ x in openCubeD 0 s, ‖riemannTorusField Bhat L 0 x - B0 x‖ ^ 2 ≤
          ∫ _ : Vec3 in openCubeD (0 : Vec3) s, (C_unif / (L : ℝ)) ^ 2 := by
        refine integral_mono_ae ((hBL_mem.sub hB0_mem).norm.integrable_sq) (integrableOn_const hfin.ne) ?_
        filter_upwards [ae_restrict_mem (isOpen_openCube 0 s).measurableSet] with y hy
        exact pow_le_pow_left₀ (norm_nonneg _) (hUnif L hL_min y hy) 2
      rw [setIntegral_const, smul_eq_mul, hvol] at hmono
      calc ∫ x in openCubeD 0 s, ‖riemannTorusField Bhat L 0 x - B0 x‖ ^ 2
          ≤ s ^ 3 * (C_unif / (L : ℝ)) ^ 2 := hmono
        _ = ((C_unif / (L : ℝ)) * Real.sqrt (s ^ 3)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    linarith
  -- Orthogonal projection `P'_Q` is nonexpansive: `‖P'_Q x‖ ≤ ‖x‖`.
  have hproj_le : ‖divFreeProjCube 0 hs (realFieldToL2 hBL_mem) -
      divFreeProjCube 0 hs (realFieldToL2 hB0_mem)‖ ≤
      ‖realFieldToL2 hBL_mem - realFieldToL2 hB0_mem‖ := by
    rw [← map_sub]
    have hsq := divFreeProjCube_norm_sq_le_sub_grad 0 hs (realFieldToL2 hBL_mem - realFieldToL2 hB0_mem) 0
    simp only [H1Space.grad_zero, sub_zero] at hsq
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (norm_nonneg _) two_ne_zero
    linarith
  have hC_lt : (C_unif / (L : ℝ)) * Real.sqrt (s ^ 3) < Real.sqrt (eps * s ^ 3) / 2 := by
    have hrt_eps : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
    have h1 : 2 * C_unif / Real.sqrt eps < (L : ℝ) := by
      have hceil : 2 * C_unif / Real.sqrt eps ≤ (Nat.ceil (2 * C_unif / Real.sqrt eps) : ℝ) :=
        Nat.le_ceil _
      have hLge : Nat.ceil (2 * C_unif / Real.sqrt eps) + 1 ≤ L := (le_max_right _ _).trans hL
      have hLgeR : (Nat.ceil (2 * C_unif / Real.sqrt eps) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hLge
      linarith
    have h2 : C_unif / (L : ℝ) < Real.sqrt eps / 2 := by
      rw [div_lt_iff₀ hLr]
      have := (div_lt_iff₀ hrt_eps).mp h1
      linarith
    rw [Real.sqrt_mul heps.le, mul_div_right_comm]
    exact mul_lt_mul_of_pos_right h2 (Real.sqrt_pos.mpr (by positivity))
  have hB0_lt := hB0_approx hB0_mem hv_mem
  calc ‖divFreeProjCube 0 hs (realFieldToL2 hBL_mem) - realFieldToL2 hv_mem‖
      = ‖(divFreeProjCube 0 hs (realFieldToL2 hBL_mem) - divFreeProjCube 0 hs (realFieldToL2 hB0_mem)) +
         (divFreeProjCube 0 hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem)‖ := by abel_nf
    _ ≤ ‖divFreeProjCube 0 hs (realFieldToL2 hBL_mem) - divFreeProjCube 0 hs (realFieldToL2 hB0_mem)‖ +
        ‖divFreeProjCube 0 hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem‖ := norm_add_le _ _
    _ ≤ (C_unif / (L : ℝ)) * Real.sqrt (s ^ 3) +
        ‖divFreeProjCube 0 hs (realFieldToL2 hB0_mem) - realFieldToL2 hv_mem‖ :=
        add_le_add (hproj_le.trans hdiff_L2) le_rfl
    _ < Real.sqrt (eps * s ^ 3) / 2 + Real.sqrt (eps * s ^ 3) / 2 := add_lt_add hC_lt hB0_lt
    _ = Real.sqrt (eps * s ^ 3) := by ring

/-- Helper: any `ContDiff ℝ ∞` field on `ℝ³` is `MemLp · 2` on `openCubeD c s`. -/
private lemma memLp_openCubeD_of_contDiff {B : Vec3 → Vec3} (hB : ContDiff ℝ ∞ B)
    (c : Vec3) {s : ℝ} (hs : 0 < s) :
    MemLp B 2 (volume.restrict (openCubeD c s)) := by
  have hQ_fin : volume (openCubeD c s) < ⊤ := by
    change volume (openCube c s) < ⊤; rw [volume_openCube c hs.le]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (openCubeD c s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have hcl : IsCompact (closure (openCubeD c s)) := by
    have hsub : openCubeD c s ⊆ closedBox (fun i => c i - s / 2) (fun i => c i + s / 2) :=
      openBox_subset_closedBox _ _
    exact (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBox _ _))
  obtain ⟨M, hM⟩ := hcl.exists_bound_of_continuousOn hB.continuous.continuousOn
  exact MemLp.of_bound hB.continuous.aestronglyMeasurable M
    (by filter_upwards [ae_restrict_mem (isOpen_openCube c s).measurableSet] with x hx
        exact hM x (subset_closure hx))

/-- **Paper I, Proposition C.2(b) (`prop:counterexample`)**:
Fix `s ≥ 4`, `ν ≥ 1`, `η ∈ [0, 1)`, and `e, u_b > 0`. There exists `L_0 : ℕ` (independent of
the cube position `c`) such that for every integer `L ≥ L_0` and every cube center `c : Vec3`,
there is a real physical-mode torus field `B` on `𝕋_L` (`0 < |k| < π`, transverse) satisfying
`E_0^N(Q(c, s); ν e B) < ν² (1 - η) (e² min(u'_Q(B), u_b) / s³)`. -/
theorem paperI_proposition_C_2_b {s : ℝ} (hs4 : 4 ≤ s)
    {ν : ℕ} (hν : 1 ≤ ν) {η e u_b : ℝ} (_hη0 : 0 ≤ η) (hη1 : η < 1) (he : 0 < e) (hub : 0 < u_b) :
    ∃ L_0 : ℕ, ∀ (L : ℕ), L_0 ≤ L → ∀ (c : Vec3),
      ∃ B : Vec3 → Vec3,
        IsTorusPhysModeField L B ∧
        E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • B x) <
          (ν : ℝ) ^ 2 * (1 - η) *
            (e ^ 2 * min (uPrimeCube c (by linarith : 0 < s) B) u_b / s ^ 3) := by
  have hs : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hν)
  let Y : ℝ := (ν : ℝ) ^ 2 * e ^ 2 * u_b / s ^ 3
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have h1mη : 0 < 1 - η := by linarith
  let eps : ℝ := min (Y / 16) ((1 - η) * Y / 16)
  have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
  obtain ⟨Bhat, r, L_0, hr_pos, hr_le, hL0_4, hBhat_tr, hBhat_herm, hr_bound, hTorus_approx⟩ :=
    exists_torus_target_approx hs4 hY_pos (show 0 < (1 - η) * Y / 8 by positivity) heps_pos
  refine ⟨L_0, fun L hL c => ?_⟩
  have hL_pos : 0 < L := by omega
  let a : ℝ := ((ν : ℝ) * e)⁻¹
  let B0 : Vec3 → Vec3 := fun y => a • riemannTorusField Bhat L 0 y
  let Bc : Vec3 → Vec3 := fun x => a • riemannTorusField Bhat L c x
  have hB0_phys : IsTorusPhysModeField L B0 :=
    (riemannTorusField_isTorusPhysModeField hBhat_tr hBhat_herm L 0).smul a
  have hBc_phys : IsTorusPhysModeField L Bc :=
    (riemannTorusField_isTorusPhysModeField hBhat_tr hBhat_herm L c).smul a
  have hBc_trans : Bc = fun x => B0 (x - c) := by
    funext x; dsimp only [Bc, B0]; rw [riemannTorusField_translate]
  have hB0_cd : ContDiff ℝ ∞ B0 := hB0_phys.contDiff hL_pos
  have hB0_mem : MemLp B0 2 (volume.restrict (openCubeD 0 s)) := memLp_openCubeD_of_contDiff hB0_cd 0 hs
  have hv_props := targetVorticityField_properties 0 hs hr_pos (by linarith) hY_pos
  have hv_mem : MemLp (targetVorticityField 0 s r Y) 2 (volume.restrict (openCubeD 0 s)) :=
    (hv_props.1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / Real.sqrt 2))
        ((subset_tsupport _).trans hv_props.2.1))).restrict _
  have hscale0 : (fun y : Vec3 => ((ν : ℝ) * e) • B0 y) = riemannTorusField Bhat L 0 := by
    funext y; dsimp only [B0, a]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hR0_mem : MemLp (riemannTorusField Bhat L 0) 2 (volume.restrict (openCubeD 0 s)) := by
    rw [← hscale0]; exact hB0_mem.const_smul ((ν : ℝ) * e)
  have happrox0 : ‖divFreeProjCube 0 hs (realFieldToL2 (hB0_mem.const_smul ((ν : ℝ) * e))) -
      realFieldToL2 hv_mem‖ < Real.sqrt (eps * s ^ 3) := by
    have hEqLp : realFieldToL2 (hB0_mem.const_smul ((ν : ℝ) * e)) = realFieldToL2 hR0_mem := by
      apply Lp.ext
      filter_upwards [(memLp_vecToComplex_of_memLp (hB0_mem.const_smul ((ν : ℝ) * e))).coeFn_toLp,
        (memLp_vecToComplex_of_memLp hR0_mem).coeFn_toLp] with x h1 h2
      dsimp only [realFieldToL2]; rw [h1, h2]
      exact congrArg (vecToComplex 3) (congrFun hscale0 x)
    rw [hEqLp]
    exact hTorus_approx L hL hR0_mem hv_mem
  have hstrict0 := prop_C_2_strict_of_approx 0 hs4 hr_pos hr_le hν hη1 he hub rfl heps_pos
    (min_le_left _ _) (min_le_right _ _) hr_bound (hB0_cd.of_le (by simp)) hB0_mem hv_mem happrox0
  refine ⟨Bc, hBc_phys, ?_⟩
  rw [hBc_trans, uPrimeCube_translate c hs hB0_mem]
  have hE_eq : E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • B0 (x - c)) =
      E0Neumann (openCube 0 s) (fun y => ((ν : ℝ) * e) • B0 y) :=
    E0Neumann_translate_openCube c s (fun y => ((ν : ℝ) * e) • B0 y)
  rwa [hE_eq]

/-- **Paper I, Proposition C.2(b) — Concrete Odd-`L` Sinc Coordinate Realization**:
For every odd integer `L ≥ L_0`, every sinc-lattice offset `τ : Vec3`, and every cube center
`c : Vec3`, there exist explicit real sinc coordinates `q : SincIdx L → ℝ` whose physical torus
field `B_q = torusPhysFieldReal L τ q` satisfies the counterexample inequality on `openCube c s`. -/
theorem paperI_proposition_C_2_b_torusPhysField {s : ℝ} (hs4 : 4 ≤ s)
    {ν : ℕ} (hν : 1 ≤ ν) {η e u_b : ℝ} (_hη0 : 0 ≤ η) (hη1 : η < 1) (he : 0 < e) (hub : 0 < u_b) :
    ∃ L_0 : ℕ, ∀ (L : ℕ), L_0 ≤ L → Odd L → ∀ (τ c : Vec3),
      ∃ q : SincIdx L → ℝ,
        E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • torusPhysFieldReal L τ q x) <
          (ν : ℝ) ^ 2 * (1 - η) *
            (e ^ 2 * min (uPrimeCube c (by linarith : 0 < s) (torusPhysFieldReal L τ q)) u_b / s ^ 3) := by
  have hs : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hν)
  let Y : ℝ := (ν : ℝ) ^ 2 * e ^ 2 * u_b / s ^ 3
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have h1mη : 0 < 1 - η := by linarith
  let eps : ℝ := min (Y / 16) ((1 - η) * Y / 16)
  have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
  obtain ⟨Bhat, r, L_0, hr_pos, hr_le, hL0_4, hBhat_tr, hBhat_herm, hr_bound, hTorus_approx⟩ :=
    exists_torus_target_approx hs4 hY_pos (show 0 < (1 - η) * Y / 8 by positivity) heps_pos
  refine ⟨L_0, fun L hL hL_odd τ c => ?_⟩
  have hL_pos : 0 < L := by omega
  let a : ℝ := ((ν : ℝ) * e)⁻¹
  obtain ⟨q, hq⟩ := exists_sincCoords_eq_smul_riemannTorusField hL_odd τ c a hBhat_tr hBhat_herm
  refine ⟨q, ?_⟩
  rw [hq]
  let B0 : Vec3 → Vec3 := fun y => a • riemannTorusField Bhat L 0 y
  have hB0_phys : IsTorusPhysModeField L B0 :=
    (riemannTorusField_isTorusPhysModeField hBhat_tr hBhat_herm L 0).smul a
  have hB0_cd : ContDiff ℝ ∞ B0 := hB0_phys.contDiff hL_pos
  have hB0_mem : MemLp B0 2 (volume.restrict (openCubeD 0 s)) := memLp_openCubeD_of_contDiff hB0_cd 0 hs
  have hv_props := targetVorticityField_properties 0 hs hr_pos (by linarith) hY_pos
  have hv_mem : MemLp (targetVorticityField 0 s r Y) 2 (volume.restrict (openCubeD 0 s)) :=
    (hv_props.1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / Real.sqrt 2))
        ((subset_tsupport _).trans hv_props.2.1))).restrict _
  have hscale0 : (fun y : Vec3 => ((ν : ℝ) * e) • B0 y) = riemannTorusField Bhat L 0 := by
    funext y; dsimp only [B0, a]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hR0_mem : MemLp (riemannTorusField Bhat L 0) 2 (volume.restrict (openCubeD 0 s)) := by
    rw [← hscale0]; exact hB0_mem.const_smul ((ν : ℝ) * e)
  have happrox0 : ‖divFreeProjCube 0 hs (realFieldToL2 (hB0_mem.const_smul ((ν : ℝ) * e))) -
      realFieldToL2 hv_mem‖ < Real.sqrt (eps * s ^ 3) := by
    have hEqLp : realFieldToL2 (hB0_mem.const_smul ((ν : ℝ) * e)) = realFieldToL2 hR0_mem := by
      apply Lp.ext
      filter_upwards [(memLp_vecToComplex_of_memLp (hB0_mem.const_smul ((ν : ℝ) * e))).coeFn_toLp,
        (memLp_vecToComplex_of_memLp hR0_mem).coeFn_toLp] with x h1 h2
      dsimp only [realFieldToL2]; rw [h1, h2]
      exact congrArg (vecToComplex 3) (congrFun hscale0 x)
    rw [hEqLp]
    exact hTorus_approx L hL hR0_mem hv_mem
  have hstrict0 := prop_C_2_strict_of_approx 0 hs4 hr_pos hr_le hν hη1 he hub rfl heps_pos
    (min_le_left _ _) (min_le_right _ _) hr_bound (hB0_cd.of_le (by simp)) hB0_mem hv_mem happrox0
  have hBc_trans : (fun x => a • riemannTorusField Bhat L c x) = fun x => B0 (x - c) := by
    funext x; dsimp only [B0]; rw [riemannTorusField_translate]
  rw [hBc_trans, uPrimeCube_translate c hs hB0_mem,
    E0Neumann_translate_openCube c s (fun y => ((ν : ℝ) * e) • B0 y)]
  exact hstrict0

/-- **Paper I, Proposition C.2(b) "Moreover" (arbitrarily small ratio on `𝕋_L`, uniform in `c`)**:
For any `s ≥ 4`, `ν ≥ 1`, `e > 0`, and `δ > 0`, there exists `L_0 : ℕ` (independent of `c`) such
that for every integer `L ≥ L_0` and every cube center `c : Vec3`, there is a physical-mode torus
field `B` on `𝕋_L` with `0 < μ̂_Q(ν e B)` and `E_0^N(Q(c, s); ν e B) / μ̂_Q(ν e B) < δ`. -/
theorem paperI_proposition_C_2_b_ratio_small {s : ℝ} (hs4 : 4 ≤ s)
    {ν : ℕ} (hν : 1 ≤ ν) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    ∃ L_0 : ℕ, ∀ (L : ℕ), L_0 ≤ L → ∀ (c : Vec3),
      ∃ B : Vec3 → Vec3,
        IsTorusPhysModeField L B ∧
        0 < muHatCube c (by linarith : 0 < s) (fun x => ((ν : ℝ) * e) • B x) ∧
        E0Neumann (openCube c s) (fun x => ((ν : ℝ) * e) • B x) /
          muHatCube c (by linarith : 0 < s) (fun x => ((ν : ℝ) * e) • B x) < δ := by
  have hs : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hν)
  let eps : ℝ := min (1 / 16 : ℝ) (δ / 16)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  obtain ⟨Bhat, r, L_0, hr_pos, hr_le, hL0_4, hBhat_tr, hBhat_herm, hr_bound, hTorus_approx⟩ :=
    exists_torus_target_approx hs4 zero_lt_one (show 0 < δ / 8 by positivity) heps_pos
  refine ⟨L_0, fun L hL c => ?_⟩
  have hL_pos : 0 < L := by omega
  let a : ℝ := ((ν : ℝ) * e)⁻¹
  let R0 : Vec3 → Vec3 := riemannTorusField Bhat L 0
  let Bc : Vec3 → Vec3 := fun x => a • riemannTorusField Bhat L c x
  have hR0_phys : IsTorusPhysModeField L R0 :=
    riemannTorusField_isTorusPhysModeField hBhat_tr hBhat_herm L 0
  have hBc_phys : IsTorusPhysModeField L Bc :=
    (riemannTorusField_isTorusPhysModeField hBhat_tr hBhat_herm L c).smul a
  have hR0_cd : ContDiff ℝ ∞ R0 := hR0_phys.contDiff hL_pos
  have hR0_mem : MemLp R0 2 (volume.restrict (openCubeD 0 s)) := memLp_openCubeD_of_contDiff hR0_cd 0 hs
  have hv_props := targetVorticityField_properties 0 hs hr_pos (by linarith) zero_lt_one
  have hv_mem : MemLp (targetVorticityField 0 s r 1) 2 (volume.restrict (openCubeD 0 s)) :=
    (hv_props.1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / Real.sqrt 2))
        ((subset_tsupport _).trans hv_props.2.1))).restrict _
  have happrox : ‖divFreeProjCube 0 hs (realFieldToL2 hR0_mem) - realFieldToL2 hv_mem‖ <
      Real.sqrt (eps * s ^ 3) := hTorus_approx L hL hR0_mem hv_mem
  have hup := E0Neumann_le_avoiding_bound 0 hs4 hr_pos hr_le zero_lt_one (hR0_cd.of_le (by simp)) hR0_mem hv_mem
  have hdiff_sq : ‖divFreeProjCube 0 hs (realFieldToL2 hR0_mem) - realFieldToL2 hv_mem‖ ^ 2 ≤ eps * s ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) happrox.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hE_le : E0Neumann (openCube 0 s) R0 ≤ δ / 4 := by
    have h2 : (2 / s ^ 3) * ‖divFreeProjCube 0 hs (realFieldToL2 hR0_mem) - realFieldToL2 hv_mem‖ ^ 2 ≤ 2 * eps := by
      calc (2 / s ^ 3) * ‖divFreeProjCube 0 hs (realFieldToL2 hR0_mem) - realFieldToL2 hv_mem‖ ^ 2
          ≤ (2 / s ^ 3) * (eps * s ^ 3) := mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
        _ = 2 * eps := by field_simp [hs.ne']
    have heps_δ : eps ≤ δ / 16 := min_le_right _ _
    linarith
  have hv_norm : ‖realFieldToL2 hv_mem‖ = Real.sqrt (s ^ 3) := by
    have hsq := (hv_props.2.2.2.2 hv_mem).2.2
    rw [one_mul] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hrt_eps : Real.sqrt (eps * s ^ 3) ≤ Real.sqrt (s ^ 3) / 4 := by
    have h1 : eps * s ^ 3 ≤ s ^ 3 / 16 := by nlinarith [min_le_left (1 / 16 : ℝ) (δ / 16), pow_pos hs 3]
    calc Real.sqrt (eps * s ^ 3) ≤ Real.sqrt (s ^ 3 / 16) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (s ^ 3) / 4 := by
          rw [Real.sqrt_div (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_lo : (3 / 4 : ℝ) * Real.sqrt (s ^ 3) ≤ ‖divFreeProjCube 0 hs (realFieldToL2 hR0_mem)‖ := by
    have h1 := norm_sub_norm_le (realFieldToL2 hv_mem) (divFreeProjCube 0 hs (realFieldToL2 hR0_mem))
    rw [hv_norm, norm_sub_rev] at h1; linarith
  have hmu_lo : (9 / 16 : ℝ) ≤ muHatCube 0 hs R0 := by
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_lo 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← uPrimeCube_eq 0 hs hR0_mem] at hsq
    unfold muHatCube; rw [le_div_iff₀ (pow_pos hs 3)]; nlinarith
  have hmu_pos : 0 < muHatCube 0 hs R0 := by linarith
  have hscale_c : (fun x : Vec3 => ((ν : ℝ) * e) • Bc x) = fun x => R0 (x - c) := by
    funext x; dsimp only [Bc, R0, a]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, riemannTorusField_translate]
  refine ⟨Bc, hBc_phys, ?_, ?_⟩
  · rw [hscale_c, muHatCube_translate c hs hR0_mem]; exact hmu_pos
  · rw [hscale_c, muHatCube_translate c hs hR0_mem, E0Neumann_translate_openCube c s R0,
      div_lt_iff₀ hmu_pos]
    calc E0Neumann (openCube 0 s) R0 ≤ δ / 4 := hE_le
      _ < δ * (9 / 16 : ℝ) := by linarith
      _ ≤ δ * muHatCube 0 hs R0 := mul_le_mul_of_nonneg_left hmu_lo hδ.le

end CounterexampleTorus

end PauliFierzUV.PaperI
