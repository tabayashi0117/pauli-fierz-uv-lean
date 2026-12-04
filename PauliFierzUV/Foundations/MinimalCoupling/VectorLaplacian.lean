import PauliFierzUV.Foundations.Operators.DirectIntegral
import PauliFierzUV.Foundations.Operators.Convergence
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.Sobolev.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Vector-Valued Fourier Transform, Laplacian, and Abstract Kato Diamagnetic Inequality

For an arbitrary complex Hilbert space `K` and Euclidean dimension `d : ℕ`, this module develops
the spatial operator calculus on `L²(ℝ^d; K) := Lp K 2 (volume : Measure (Vec d))`:

- unitary `L²`-dilation `dilateL2Vecₗᵢ` and physics-convention Fourier transform
  `physFourierVecₗᵢ d K : Lp K 2 volume ≃ₗᵢ[ℂ] Lp K 2 volume`,
- rank-one spatial tensor vectors `lpSmulVec φ v` (`(φ • v)(x) = φ(x) • v`), density of their
  span in `Lp K 2 volume`, and exact factorization
  `physFourierVecₗᵢ d K (lpSmulVec φ v) = lpSmulVec (physFourierₗᵢ d φ) v`,
- commutation of `physFourierVecₗᵢ d K` with constant decomposable bounded operators and
  constant-fiber self-adjoint direct integrals `liftConstOp d T`,
- vector-valued momentum operators `momOpVec d K μ` (`-i ∂_μ ⊗ I_K`) and negative Laplacian
  `negLaplacianVec d K` (`-Δ ⊗ I_K`),
- smooth radial cutoff `radialSmoothCutoff` (`eta0 (‖x‖² - 1)`), proving that `C_c^∞(ℝ^d; ℂ)`
  is an operator core of `negLaplacian d`,
- self-adjointness, exact intersection domain `D(-Δ ⊗ I_K) ∩ D(I ⊗ T)`, and smooth tensor core
  for the free combined Hamiltonian `freeCombinedOp d a b T` (`a • (-Δ ⊗ I_K) + b • (I ⊗ T)` for
  `a, b > 0` and `T ≥ 0`),
- abstract Hilbert-valued **Kato diamagnetic inequality** on `L²(ℝ^d; K)` via smooth compactly
  supported Yukawa-resolvent test functions and `L²`-density extension from an operator core.
-/

noncomputable section

open MeasureTheory Filter Topology ENNReal FourierTransform
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open PauliFierzUV.Foundations.Operators PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier PauliFierzUV.Foundations.Analysis.Sobolev

namespace PauliFierzUV.Foundations.MinimalCoupling

universe u

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### 1. Vector-Valued `L²`-Dilation and Physics Fourier Transform -/

section VectorFourier

private lemma inner_self_re_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma conjUnitary_apply_symm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₂ →ₗ.[ℂ] H₂) {x : H₁}
    (hx : x ∈ (LinearPMap.conjUnitary U.symm T).domain) (hUx : U x ∈ T.domain) :
    U (LinearPMap.conjUnitary U.symm T ⟨x, hx⟩) = T ⟨U x, hUx⟩ := by
  have h1 := conjUnitary_apply U.symm T ⟨U x, hUx⟩
  have hsub : (⟨x, hx⟩ : (LinearPMap.conjUnitary U.symm T).domain) =
      ⟨U.symm (U x), conjUnitary_mem U.symm T hUx⟩ :=
    Subtype.ext (U.symm_apply_apply x).symm
  rw [hsub, h1, U.apply_symm_apply]

private lemma quasiMeasurePreserving_smul_vec' {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : Vec d => c • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hc

omit [CompleteSpace K] in
private lemma eLpNorm_dilateVec_eq {d : ℕ} {c : ℝ} (hc : 0 < c) (f : Vec d → K) :
    eLpNorm (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (c • x)) 2
      (volume : Measure (Vec d)) =
    eLpNorm f 2 (volume : Measure (Vec d)) := by
  let t : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero c hc.ne'
  have hmap : Measure.map t (volume : Measure (Vec d)) =
      ENNReal.ofReal ((c ^ d)⁻¹) • (volume : Measure (Vec d)) := by
    have h := Measure.map_addHaar_smul (volume : Measure (Vec d)) hc.ne'
    have hdim : Module.finrank ℝ (Vec d) = d := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hc d))] at h
    exact h
  have hcomp : eLpNorm (f ∘ t) 2 volume = eLpNorm f 2 (Measure.map t volume) :=
    (t.measurableEmbedding.eLpNorm_map_measure (p := 2) (μ := volume) (g := f)).symm
  have hfun_eq : (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (c • x)) =
      (((c ^ ((d : ℝ) / 2) : ℝ) : ℂ)) • (f ∘ t) := rfl
  have hsmul : eLpNorm (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (c • x)) 2 volume =
      ENNReal.ofReal (c ^ ((d : ℝ) / 2)) * eLpNorm (f ∘ t) 2 volume := by
    rw [hfun_eq, eLpNorm_const_smul]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
  have hc_pow_pos : (0 : ℝ) < (c ^ d)⁻¹ := inv_pos.mpr (pow_pos hc d)
  rw [hsmul, hcomp, hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc_pow_pos).ne', smul_eq_mul,
    ← mul_assoc]
  have hcancel : ENNReal.ofReal (c ^ ((d : ℝ) / 2)) *
      (ENNReal.ofReal ((c ^ d)⁻¹)) ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    have hto : (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [hto, ENNReal.ofReal_rpow_of_nonneg hc_pow_pos.le (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    have hprod : c ^ ((d : ℝ) / 2) * ((c ^ d)⁻¹) ^ (2 : ℝ)⁻¹ = 1 := by
      rw [Real.inv_rpow (pow_nonneg hc.le d), ← Real.rpow_natCast c d,
        ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
      have hexp : (d : ℝ) / 2 + -((d : ℝ) * (2 : ℝ)⁻¹) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [hprod, ENNReal.ofReal_one]
  rw [hcancel, one_mul]

omit [CompleteSpace K] in
private lemma memLp_dilateVec {d : ℕ} {c : ℝ} (hc : 0 < c) {f : Vec d → K}
    (hf : MemLp f 2 (volume : Measure (Vec d))) :
    MemLp (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (c • x)) 2
      (volume : Measure (Vec d)) := by
  change eLpNorm (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (c • x)) 2
    (volume : Measure (Vec d)) < ⊤
  rw [eLpNorm_dilateVec_eq hc f]
  exact hf.eLpNorm_lt_top

/-- Unitary `L²`-dilation `(D_c f)(x) = c^{d/2} • f(c x)` on `Lp K 2 (volume : Measure (Vec d))`. -/
def dilateL2Vecₗᵢ {d : ℕ} (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {c : ℝ} (hc : 0 < c) :
    Lp K 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
  let toFun : Lp K 2 (volume : Measure (Vec d)) → Lp K 2 (volume : Measure (Vec d)) :=
    fun f => (memLp_dilateVec hc (Lp.memLp f)).toLp _
  let invFun : Lp K 2 (volume : Measure (Vec d)) → Lp K 2 (volume : Measure (Vec d)) :=
    fun f => (memLp_dilateVec (inv_pos.mpr hc) (Lp.memLp f)).toLp _
  have hnorm : ∀ f, ‖toFun f‖ = ‖f‖ := fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact eLpNorm_dilateVec_eq hc f
  have hmap_add : ∀ f g, toFun (f + g) = toFun f + toFun g := fun f g => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp (f + g))),
      Lp.coeFn_add (toFun f) (toFun g),
      MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp g)),
      (quasiMeasurePreserving_smul_vec' hc.ne').ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
  have hmap_smul : ∀ (a : ℂ) f, toFun (a • f) = a • toFun f := fun a f => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp (a • f))),
      Lp.coeFn_smul a (toFun f),
      MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp f)),
      (quasiMeasurePreserving_smul_vec' hc.ne').ae (Lp.coeFn_smul a f)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm]
  have hleft : ∀ f, invFun (toFun f) = f := fun f => by
    apply Lp.ext
    have hq := quasiMeasurePreserving_smul_vec' (d := d) (inv_ne_zero hc.ne')
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateVec (inv_pos.mpr hc) (Lp.memLp (toFun f))),
      hq.ae (MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp f)))] with x h1 h2
    rw [h1, h2, smul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, ← Complex.ofReal_mul,
      Real.inv_rpow hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', Complex.ofReal_one,
      one_smul]
  have hright : ∀ f, toFun (invFun f) = f := fun f => by
    apply Lp.ext
    have hq := quasiMeasurePreserving_smul_vec' (d := d) hc.ne'
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp (invFun f))),
      hq.ae (MemLp.coeFn_toLp (memLp_dilateVec (inv_pos.mpr hc) (Lp.memLp f)))] with x h1 h2
    rw [h1, h2, smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← Complex.ofReal_mul,
      Real.inv_rpow hc.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', Complex.ofReal_one,
      one_smul]
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        map_add' := hmap_add
        map_smul' := hmap_smul
        left_inv := hleft
        right_inv := hright }
    norm_map' := hnorm }

lemma dilateL2Vecₗᵢ_coe_ae {d : ℕ} {c : ℝ} (hc : 0 < c)
    (f : Lp K 2 (volume : Measure (Vec d))) :
    (dilateL2Vecₗᵢ K hc f : Vec d → K) =ᵐ[volume]
      fun x => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (c • x) :=
  MemLp.coeFn_toLp (memLp_dilateVec hc (Lp.memLp f))

/-- **Unitary Physics-Convention Fourier Transform on `L²(ℝ^d; K)`**:
`(physFourierVecₗᵢ d K f)(k) = (2π)^{-d/2} ∫ e^{-i ⟪k, x⟫} f(x) dx` for `f ∈ L¹ ∩ L²`. -/
def physFourierVecₗᵢ (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] :
    Lp K 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
  (Lp.fourierTransformₗᵢ (Vec d) K).trans (dilateL2Vecₗᵢ K (inv_pos.mpr Real.two_pi_pos))

@[simp]
lemma norm_physFourierVecₗᵢ {d : ℕ} (f : Lp K 2 (volume : Measure (Vec d))) :
    ‖physFourierVecₗᵢ d K f‖ = ‖f‖ :=
  (physFourierVecₗᵢ d K).norm_map f

@[simp]
lemma inner_physFourierVecₗᵢ {d : ℕ} (f g : Lp K 2 (volume : Measure (Vec d))) :
    ⟪physFourierVecₗᵢ d K f, physFourierVecₗᵢ d K g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (physFourierVecₗᵢ d K).inner_map_map f g

omit [CompleteSpace K] in
private lemma memLp_smul_const_vec {d : ℕ} {φ : Vec d → ℂ}
    (hφ : MemLp φ 2 (volume : Measure (Vec d))) (v : K) :
    MemLp (fun x => φ x • v) 2 (volume : Measure (Vec d)) :=
  (hφ.norm.const_mul ‖v‖).mono' (hφ.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (Eventually.of_forall fun x => by rw [norm_smul, mul_comm])

/-- Rank-one spatial tensor product `φ ⊗ v ∈ Lp K 2 volume` (`(φ • v)(x) = φ(x) • v`). -/
def lpSmulVec {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    Lp K 2 (volume : Measure (Vec d)) :=
  (memLp_smul_const_vec (Lp.memLp φ) v).toLp (fun x => (φ : Vec d → ℂ) x • v)

omit [CompleteSpace K] in
lemma lpSmulVec_coeFn_ae {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    (lpSmulVec φ v : Vec d → K) =ᵐ[volume] fun x => (φ : Vec d → ℂ) x • v :=
  (memLp_smul_const_vec (Lp.memLp φ) v).coeFn_toLp

omit [CompleteSpace K] in
lemma lpSmulVec_zero_left {d : ℕ} (v : K) :
    lpSmulVec (0 : Lp ℂ 2 (volume : Measure (Vec d))) v = 0 := by
  apply Lp.ext
  filter_upwards [lpSmulVec_coeFn_ae (0 : Lp ℂ 2 volume) v,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d)),
    Lp.coeFn_zero K 2 (volume : Measure (Vec d))] with x h1 h2 h3
  rw [h1, h2, h3]; simp

omit [CompleteSpace K] in
lemma lpSmulVec_zero_right {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) :
    lpSmulVec φ (0 : K) = 0 := by
  apply Lp.ext
  filter_upwards [lpSmulVec_coeFn_ae φ (0 : K),
    Lp.coeFn_zero K 2 (volume : Measure (Vec d))] with x h1 h2
  rw [h1, h2]; simp

omit [CompleteSpace K] in
lemma lpSmulVec_add_left {d : ℕ} (φ₁ φ₂ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    lpSmulVec (φ₁ + φ₂) v = lpSmulVec φ₁ v + lpSmulVec φ₂ v := by
  apply Lp.ext
  filter_upwards [lpSmulVec_coeFn_ae (φ₁ + φ₂) v, Lp.coeFn_add (lpSmulVec φ₁ v) (lpSmulVec φ₂ v),
    lpSmulVec_coeFn_ae φ₁ v, lpSmulVec_coeFn_ae φ₂ v, Lp.coeFn_add φ₁ φ₂] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h2 h5
  rw [h1, h2, h3, h4, h5, add_smul]

omit [CompleteSpace K] in
lemma lpSmulVec_add_right {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v₁ v₂ : K) :
    lpSmulVec φ (v₁ + v₂) = lpSmulVec φ v₁ + lpSmulVec φ v₂ := by
  apply Lp.ext
  filter_upwards [lpSmulVec_coeFn_ae φ (v₁ + v₂), Lp.coeFn_add (lpSmulVec φ v₁) (lpSmulVec φ v₂),
    lpSmulVec_coeFn_ae φ v₁, lpSmulVec_coeFn_ae φ v₂] with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4, smul_add]

omit [CompleteSpace K] in
lemma lpSmulVec_smul_left {d : ℕ} (c : ℂ) (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    lpSmulVec (c • φ) v = c • lpSmulVec φ v := by
  apply Lp.ext
  filter_upwards [lpSmulVec_coeFn_ae (c • φ) v, Lp.coeFn_smul c (lpSmulVec φ v),
    lpSmulVec_coeFn_ae φ v, Lp.coeFn_smul c φ] with x h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h4
  rw [h1, h2, h3, h4, mul_smul]

omit [CompleteSpace K] in
lemma lpSmulVec_smul_right {d : ℕ} (c : ℂ) (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    lpSmulVec φ (c • v) = c • lpSmulVec φ v := by
  apply Lp.ext
  filter_upwards [lpSmulVec_coeFn_ae φ (c • v), Lp.coeFn_smul c (lpSmulVec φ v),
    lpSmulVec_coeFn_ae φ v] with x h1 h2 h3
  simp only [Pi.smul_apply] at h2
  rw [h1, h2, h3, smul_comm]

lemma norm_lpSmulVec {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    ‖lpSmulVec φ v‖ = ‖φ‖ * ‖v‖ := by
  have h1 : ‖lpSmulVec φ v‖ ^ 2 = (‖φ‖ * ‖v‖) ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral, mul_pow, DirectIntegral.norm_sq_eq_integral,
      ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [lpSmulVec_coeFn_ae φ v] with x hx
    rw [hx, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1

omit [CompleteSpace K] in
lemma inner_lpSmulVec {d : ℕ} (φ₁ φ₂ : Lp ℂ 2 (volume : Measure (Vec d))) (v₁ v₂ : K) :
    ⟪lpSmulVec φ₁ v₁, lpSmulVec φ₂ v₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [lpSmulVec_coeFn_ae φ₁ v₁, lpSmulVec_coeFn_ae φ₂ v₂] with x h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

/-- `lpSmulVec (·) v` as a continuous linear map `Lp ℂ 2 volume →L[ℂ] Lp K 2 volume`. -/
def lpSmulVecCLM {d : ℕ} (v : K) :
    Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
  LinearMap.mkContinuous
    { toFun := fun φ => lpSmulVec φ v
      map_add' := fun φ₁ φ₂ => lpSmulVec_add_left φ₁ φ₂ v
      map_smul' := fun c φ => lpSmulVec_smul_left c φ v }
    ‖v‖ (fun φ => by change ‖lpSmulVec φ v‖ ≤ ‖v‖ * ‖φ‖; rw [norm_lpSmulVec, mul_comm])

@[simp]
lemma lpSmulVecCLM_apply {d : ℕ} (v : K) (φ : Lp ℂ 2 (volume : Measure (Vec d))) :
    lpSmulVecCLM v φ = lpSmulVec φ v := rfl

lemma dilateL2Vecₗᵢ_lpSmulVec {d : ℕ} {c : ℝ} (hc : 0 < c)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    dilateL2Vecₗᵢ K hc (lpSmulVec φ v) = lpSmulVec (dilateL2ₗᵢ hc φ) v := by
  apply Lp.ext
  have hq := quasiMeasurePreserving_smul_vec' (d := d) hc.ne'
  filter_upwards [dilateL2Vecₗᵢ_coe_ae hc (lpSmulVec φ v),
    hq.ae (lpSmulVec_coeFn_ae φ v),
    lpSmulVec_coeFn_ae (dilateL2ₗᵢ hc φ) v,
    dilateL2ₗᵢ_coe_ae hc φ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_smul]

/-- Exact factorization of `physFourierVecₗᵢ` on rank-one tensor vectors `φ • v`:
`physFourierVecₗᵢ d K (lpSmulVec φ v) = lpSmulVec (physFourierₗᵢ d φ) v`. -/
theorem physFourierVecₗᵢ_lpSmulVec {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    physFourierVecₗᵢ d K (lpSmulVec φ v) = lpSmulVec (physFourierₗᵢ d φ) v := by
  have hFT : Lp.fourierTransformₗᵢ (Vec d) K (lpSmulVec φ v) =
      lpSmulVec (Lp.fourierTransformₗᵢ (Vec d) ℂ φ) v := by
    let lhs : Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
      (Lp.fourierTransformₗᵢ (Vec d) K).toLinearIsometry.toContinuousLinearMap.comp (lpSmulVecCLM v)
    let rhs : Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
      (lpSmulVecCLM v).comp (Lp.fourierTransformₗᵢ (Vec d) ℂ).toLinearIsometry.toContinuousLinearMap
    suffices hclm : lhs = rhs from congrArg (fun L => L φ) hclm
    have heq : (lhs : Lp ℂ 2 volume → Lp K 2 volume) = (rhs : Lp ℂ 2 volume → Lp K 2 volume) := by
      refine Continuous.ext_on (SchwartzMap.denseRange_toLpCLM (E := Vec d) (F := ℂ)
        (p := 2) (μ := volume) ENNReal.ofNat_ne_top) lhs.continuous rhs.continuous ?_
      rintro _ ⟨ψ, rfl⟩
      change Lp.fourierTransformₗᵢ (Vec d) K (lpSmulVec (ψ.toLp 2 volume) v) =
        lpSmulVec (Lp.fourierTransformₗᵢ (Vec d) ℂ (ψ.toLp 2 volume)) v
      let S : ℂ →L[ℂ] K := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
      let ψv : SchwartzMap (Vec d) K := SchwartzMap.postcompCLM (𝕜 := ℂ) S ψ
      have hψv_toLp : lpSmulVec (ψ.toLp 2 volume) v = ψv.toLp 2 volume := by
        apply Lp.ext
        filter_upwards [lpSmulVec_coeFn_ae (ψ.toLp 2 volume) v, ψ.coeFn_toLp 2 volume,
          ψv.coeFn_toLp 2 volume] with x h1 h2 h3
        rw [h1, h2, h3]
        change (ψ x) • v = S (ψ x)
        simp [S]
      have hF_ψv : 𝓕 ψv = SchwartzMap.postcompCLM (𝕜 := ℂ) S (𝓕 ψ) := by
        ext k
        change VectorFourier.fourierIntegral Real.fourierChar (volume : Measure (Vec d)) (innerₗ (Vec d))
            (fun x => S (ψ x)) k =
          S (VectorFourier.fourierIntegral Real.fourierChar (volume : Measure (Vec d)) (innerₗ (Vec d)) ψ k)
        rw [Real.vector_fourierIntegral_eq_integral_exp_smul, Real.vector_fourierIntegral_eq_integral_exp_smul]
        have hint : Integrable (fun x : Vec d =>
            Complex.exp (((-2 * Real.pi * (innerₗ (Vec d) x k) : ℝ) : ℂ) * Complex.I) • ψ x) volume := by
          have h1 : Integrable (fun x : Vec d => ψ x) volume := ψ.integrable
          refine h1.norm.mono' (by
            have hc : Continuous (fun x : Vec d =>
                Complex.exp (((-2 * Real.pi * (innerₗ (Vec d) x k) : ℝ) : ℂ) * Complex.I)) :=
              Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp
                  (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
            exact hc.aestronglyMeasurable.smul ψ.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hcomm := S.integral_comp_comm hint
        rw [← hcomm]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (S.map_smul _ (ψ x)).symm
      rw [hψv_toLp]
      change 𝓕 (ψv.toLp 2 volume) = lpSmulVec (𝓕 (ψ.toLp 2 volume)) v
      rw [SchwartzMap.toLp_fourier_eq ψv, SchwartzMap.toLp_fourier_eq ψ, hF_ψv]
      apply Lp.ext
      filter_upwards [(SchwartzMap.postcompCLM (𝕜 := ℂ) S (𝓕 ψ)).coeFn_toLp 2 volume,
        lpSmulVec_coeFn_ae ((𝓕 ψ).toLp 2 volume) v, (𝓕 ψ).coeFn_toLp 2 volume] with k h1 h2 h3
      rw [h1, h2, h3]
      change S ((𝓕 ψ) k) = ((𝓕 ψ) k) • v
      simp [S]
    exact ContinuousLinearMap.ext (congrFun heq)
  change dilateL2Vecₗᵢ K (inv_pos.mpr Real.two_pi_pos) (Lp.fourierTransformₗᵢ (Vec d) K (lpSmulVec φ v)) =
    lpSmulVec (dilateL2ₗᵢ (inv_pos.mpr Real.two_pi_pos) (Lp.fourierTransformₗᵢ (Vec d) ℂ φ)) v
  rw [hFT, dilateL2Vecₗᵢ_lpSmulVec]

theorem physFourierVecₗᵢ_symm_lpSmulVec {d : ℕ} (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K) :
    (physFourierVecₗᵢ d K).symm (lpSmulVec φ v) = lpSmulVec ((physFourierₗᵢ d).symm φ) v := by
  apply (physFourierVecₗᵢ d K).injective
  rw [LinearIsometryEquiv.apply_symm_apply, physFourierVecₗᵢ_lpSmulVec,
    LinearIsometryEquiv.apply_symm_apply]

/-- The linear span of rank-one tensor vectors `{ lpSmulVec φ v }` is dense in `Lp K 2 volume`. -/
theorem dense_span_lpSmulVec (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] :
    Dense (Submodule.span ℂ { Ψ : Lp K 2 (volume : Measure (Vec d)) |
      ∃ (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : K), Ψ = lpSmulVec φ v } :
      Set (Lp K 2 (volume : Measure (Vec d)))) := by
  let S : Submodule ℂ (Lp K 2 (volume : Measure (Vec d))) :=
    Submodule.span ℂ { Ψ | ∃ (φ : Lp ℂ 2 volume) (v : K), Ψ = lpSmulVec φ v }
  intro f
  change f ∈ S.topologicalClosure
  have hfact : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine Lp.induction (E := K) (p := 2) (μ := (volume : Measure (Vec d)))
    ENNReal.ofNat_ne_top (fun g => g ∈ S.topologicalClosure) ?_ ?_ ?_ f
  · intro c s hs hμs
    have hmem : (indicatorConstLp 2 hs hμs.ne c : Lp K 2 volume) ∈ S := by
      have heq : (indicatorConstLp 2 hs hμs.ne c : Lp K 2 volume) =
          lpSmulVec (indicatorConstLp 2 hs hμs.ne (1 : ℂ) : Lp ℂ 2 volume) c := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := hs) (hμs := hμs.ne) (c := c),
          lpSmulVec_coeFn_ae (indicatorConstLp 2 hs hμs.ne (1 : ℂ) : Lp ℂ 2 volume) c,
          indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with x h1 h2 h3
        rw [h1, h2, h3]
        by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
      rw [heq]
      exact Submodule.subset_span ⟨_, c, rfl⟩
    exact S.le_topologicalClosure hmem
  · intro g₁ g₂ _ _ _ h1 h2
    exact S.topologicalClosure.add_mem h1 h2
  · exact S.isClosed_topologicalClosure

/-- Every constant-fiber decomposable bounded operator commutes with `physFourierVecₗᵢ d K`. -/
theorem physFourierVecₗᵢ_comp_decomposableCLM_const {d : ℕ} (B : K →L[ℂ] K) :
    let hM : IsStronglyMeasurableFamily (volume : Measure (Vec d)) (fun _ : Vec d => B) :=
      fun _ => aestronglyMeasurable_const
    let hB : IsEssBoundedFamily (volume : Measure (Vec d)) (fun _ : Vec d => B) ‖B‖ :=
      ⟨norm_nonneg B, Eventually.of_forall fun _ => le_rfl⟩
    let liftB : Lp K 2 (volume : Measure (Vec d)) →L[ℂ] Lp K 2 (volume : Measure (Vec d)) :=
      decomposableCLM volume hM hB
    (physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap.comp liftB =
      liftB.comp (physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap := by
  intro hM hB liftB
  have heq : (((physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap.comp liftB :
        Lp K 2 volume →L[ℂ] Lp K 2 volume) : Lp K 2 volume → Lp K 2 volume) =
      ((liftB.comp (physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap :
        Lp K 2 volume →L[ℂ] Lp K 2 volume) : Lp K 2 volume → Lp K 2 volume) := by
    refine Continuous.ext_on (dense_span_lpSmulVec d K)
      (((physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap.comp liftB).continuous)
      ((liftB.comp (physFourierVecₗᵢ d K).toLinearIsometry.toContinuousLinearMap).continuous) ?_
    intro Ψ hΨ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΨ
    · rintro _ ⟨φ, v, rfl⟩
      change physFourierVecₗᵢ d K (liftB (lpSmulVec φ v)) = liftB (physFourierVecₗᵢ d K (lpSmulVec φ v))
      have hact : ∀ ψ : Lp ℂ 2 (volume : Measure (Vec d)),
          liftB (lpSmulVec ψ v) = lpSmulVec ψ (B v) := fun ψ => by
        apply Lp.ext
        filter_upwards [decomposableCLM_coeFn hM hB (lpSmulVec ψ v),
          lpSmulVec_coeFn_ae ψ v, lpSmulVec_coeFn_ae ψ (B v)] with x h1 h2 h3
        rw [h1, h2, h3, map_smul]
      rw [hact φ, physFourierVecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec, hact]
    · simp
    · intro x y _ _ hx hy
      change physFourierVecₗᵢ d K (liftB x) = liftB (physFourierVecₗᵢ d K x) at hx
      change physFourierVecₗᵢ d K (liftB y) = liftB (physFourierVecₗᵢ d K y) at hy
      change physFourierVecₗᵢ d K (liftB (x + y)) = liftB (physFourierVecₗᵢ d K (x + y))
      rw [map_add, map_add, map_add, map_add, hx, hy]
    · intro c x _ hx
      change physFourierVecₗᵢ d K (liftB x) = liftB (physFourierVecₗᵢ d K x) at hx
      change physFourierVecₗᵢ d K (liftB (c • x)) = liftB (physFourierVecₗᵢ d K (c • x))
      rw [map_smul, map_smul, map_smul, map_smul, hx]
  exact ContinuousLinearMap.ext (congrFun heq)

end VectorFourier

/-! ### 2. Constant-Fiber Lifting, Momentum, and Vector-Valued Negative Laplacian -/

section VectorOperators

/-- Two self-adjoint operators with the same resolvent at some `z ∈ ρ(A) ∩ ρ(B)` are equal. -/
private lemma selfAdjoint_eq_of_resolvent_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : SelfAdjointOperator H} {z : ℂ}
    (hzA : z ∈ operatorResolventSet A.toPMap) (hzB : z ∈ operatorResolventSet B.toPMap)
    (hR : resolvent A.toPMap z = resolvent B.toPMap z) :
    A = B := by
  refine SelfAdjointOperator.ext (LinearPMap.ext ?_ ?_)
  · rw [← range_resolvent_eq_domain hzA, ← range_resolvent_eq_domain hzB, hR]
  · intro x hxA hxB
    have hmem : x ∈ LinearMap.range (resolvent A.toPMap z).toLinearMap := by
      rwa [range_resolvent_eq_domain hzA]
    obtain ⟨y, hy⟩ := hmem
    have hyA : resolvent A.toPMap z y = x := hy
    have hyB : resolvent B.toPMap z y = x := by rw [← hR, hyA]
    have hA := subScalar_resolvent_apply hzA y
    have hB := subScalar_resolvent_apply hzB y
    have hA' : A.toPMap ⟨x, hxA⟩ - z • x = y := by
      have : (⟨resolvent A.toPMap z y, resolvent_mem_domain hzA y⟩ : A.toPMap.domain) = ⟨x, hxA⟩ :=
        Subtype.ext hyA
      rwa [this, hyA] at hA
    have hB' : B.toPMap ⟨x, hxB⟩ - z • x = y := by
      have : (⟨resolvent B.toPMap z y, resolvent_mem_domain hzB y⟩ : B.toPMap.domain) = ⟨x, hxB⟩ :=
        Subtype.ext hyB
      rwa [this, hyB] at hB
    exact sub_left_inj.mp (hA'.trans hB'.symm)

/-- Constant-fiber operator family `x ↦ T` is measurable. -/
lemma isMeasurableOperatorFamily_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : SelfAdjointOperator K) :
    IsMeasurableOperatorFamily μ (fun _ : X => T) :=
  ⟨fun _ => aestronglyMeasurable_const, fun _ => aestronglyMeasurable_const⟩

/-- Lift a self-adjoint operator `T` on `K` to `I ⊗ T` on `Lp K 2 (volume : Measure (Vec d))`
via `directIntegralOp`. -/
def liftConstOp (d : ℕ) (T : SelfAdjointOperator K) :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  directIntegralOp (volume : Measure (Vec d)) (fun _ => T)
    (isMeasurableOperatorFamily_const volume T)

lemma liftConstOp_isSemiboundedBelow {d : ℕ} {T : SelfAdjointOperator K} {m : ℝ}
    (hm : T.toPMap.IsSemiboundedBelow m) :
    (liftConstOp d T).toPMap.IsSemiboundedBelow m :=
  directIntegralOp_isSemiboundedBelow (fun _ => T) _ (Eventually.of_forall fun _ => hm)

lemma liftConstOp_apply_lpSmulVec {d : ℕ} (T : SelfAdjointOperator K)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) (v : T.toPMap.domain) :
    ∃ hdom : lpSmulVec φ (v : K) ∈ (liftConstOp d T).toPMap.domain,
      (liftConstOp d T).toPMap ⟨lpSmulVec φ (v : K), hdom⟩ = lpSmulVec φ (T.toPMap v) := by
  classical
  have hmem : ∀ᵐ x ∂(volume : Measure (Vec d)), (lpSmulVec φ (v : K) : Vec d → K) x ∈ T.toPMap.domain := by
    filter_upwards [lpSmulVec_coeFn_ae φ (v : K)] with x hx
    rw [hx]
    exact T.toPMap.domain.smul_mem _ v.2
  have hact_ae : (fun x : Vec d =>
      if h : (lpSmulVec φ (v : K) : Vec d → K) x ∈ T.toPMap.domain
        then T.toPMap ⟨(lpSmulVec φ (v : K) : Vec d → K) x, h⟩ else 0) =ᵐ[volume]
      fun x : Vec d => (φ : Vec d → ℂ) x • T.toPMap v := by
    filter_upwards [lpSmulVec_coeFn_ae φ (v : K)] with x hx
    have hxd : (lpSmulVec φ (v : K) : Vec d → K) x ∈ T.toPMap.domain := by
      rw [hx]; exact T.toPMap.domain.smul_mem _ v.2
    simp only [hxd, ↓reduceDIte]
    have hsub : (⟨(lpSmulVec φ (v : K) : Vec d → K) x, hxd⟩ : T.toPMap.domain) =
        (φ : Vec d → ℂ) x • v := Subtype.ext hx
    rw [hsub, T.toPMap.map_smul]
  have hmemLp : MemLp (fun x : Vec d =>
      if h : (lpSmulVec φ (v : K) : Vec d → K) x ∈ T.toPMap.domain
        then T.toPMap ⟨(lpSmulVec φ (v : K) : Vec d → K) x, h⟩ else 0) 2 volume :=
    (memLp_smul_const_vec (Lp.memLp φ) (T.toPMap v)).ae_eq hact_ae.symm
  have hdom : lpSmulVec φ (v : K) ∈ (liftConstOp d T).toPMap.domain := ⟨hmem, hmemLp⟩
  refine ⟨hdom, ?_⟩
  apply Lp.ext
  filter_upwards [directIntegralPMap_coeFn (fun _ : Vec d => T) ⟨lpSmulVec φ (v : K), hdom⟩,
    hact_ae, lpSmulVec_coeFn_ae φ (T.toPMap v)] with x h1 h2 h3
  change ((directIntegralPMap volume (fun _ : Vec d => T) ⟨lpSmulVec φ (v : K), hdom⟩ : Lp K 2 volume) : Vec d → K) x = _
  rw [h1, h2, h3]

/-- `liftConstOp d T` commutes identically with the vector-valued Fourier transform
`physFourierVecₗᵢ d K`. -/
theorem liftConstOp_conj_physFourierVec (d : ℕ) (T : SelfAdjointOperator K) :
    (liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K) = liftConstOp d T := by
  have hres_L : Complex.I ∈ operatorResolventSet (liftConstOp d T).toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero (liftConstOp d T).isSelfAdjoint (by simp)).1
  have hres_C : Complex.I ∈ operatorResolventSet ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).isSelfAdjoint (by simp)).1
  have hres_eq : resolvent ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).toPMap Complex.I =
      resolvent (liftConstOp d T).toPMap Complex.I := by
    have hconj := resolvent_conjUnitary (physFourierVecₗᵢ d K) (liftConstOp d T).toPMap hres_L
    change resolvent (LinearPMap.conjUnitary (physFourierVecₗᵢ d K) (liftConstOp d T).toPMap) Complex.I = _
    rw [hconj]
    have hR : resolvent (liftConstOp d T).toPMap Complex.I =
        decomposableCLM volume (isMeasurableOperatorFamily_const volume T).1
          ⟨zero_le_one, Eventually.of_forall fun _ => by
            simpa using (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) T.isSelfAdjoint (by simp)).2⟩ :=
      resolvent_directIntegralOp_I (fun _ : Vec d => T) (isMeasurableOperatorFamily_const volume T)
    rw [hR]
    have hcomm := physFourierVecₗᵢ_comp_decomposableCLM_const (d := d) (resolvent T.toPMap Complex.I)
    let hM1 : IsStronglyMeasurableFamily (volume : Measure (Vec d))
        (fun _ : Vec d => resolvent T.toPMap Complex.I) :=
      (isMeasurableOperatorFamily_const volume T).1
    let hB1 : IsEssBoundedFamily (volume : Measure (Vec d))
        (fun _ : Vec d => resolvent T.toPMap Complex.I) 1 :=
      ⟨zero_le_one, Eventually.of_forall fun _ => by
        simpa using (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) T.isSelfAdjoint (by simp)).2⟩
    let hM2 : IsStronglyMeasurableFamily (volume : Measure (Vec d)) (fun _ : Vec d => resolvent T.toPMap Complex.I) :=
      fun _ => aestronglyMeasurable_const
    let hB2 : IsEssBoundedFamily (volume : Measure (Vec d)) (fun _ : Vec d => resolvent T.toPMap Complex.I)
        ‖resolvent T.toPMap Complex.I‖ :=
      ⟨norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
    have hdec_eq : decomposableCLM (volume : Measure (Vec d)) hM1 hB1 =
        decomposableCLM (volume : Measure (Vec d)) hM2 hB2 := by
      refine ContinuousLinearMap.ext fun Ψ => Lp.ext ?_
      filter_upwards [decomposableCLM_coeFn hM1 hB1 Ψ, decomposableCLM_coeFn hM2 hB2 Ψ] with x h1 h2
      rw [h1, h2]
    rw [hdec_eq]
    refine ContinuousLinearMap.ext fun Ψ => ?_
    have h1 := congrArg (fun L => L ((physFourierVecₗᵢ d K).symm Ψ)) hcomm
    simpa using h1
  exact selfAdjoint_eq_of_resolvent_eq hres_C hres_L hres_eq

/-- Real scalar multiplication `Ψ ↦ (m ·) • Ψ` on `Lp K 2 volume` via `directIntegralOp`. -/
def scalarMultOpVec (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {d : ℕ} (m : Vec d → ℝ) (hm : AEStronglyMeasurable m (volume : Measure (Vec d))) :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  have hmeas_z : ∀ (z : ℂ), z.im ≠ 0 →
      IsStronglyMeasurableFamily (volume : Measure (Vec d)) (fun x =>
        resolvent (SelfAdjointOperator.ofCLM (((m x : ℝ) : ℂ) • (1 : K →L[ℂ] K))
          (by
            have h1 : IsSelfAdjoint (((m x : ℝ) : ℂ)) := Complex.conj_ofReal (m x)
            exact h1.smul (IsSelfAdjoint.one _))).toPMap z) := fun z hz v => by
    have hres_pt : ∀ x : Vec d,
        resolvent (SelfAdjointOperator.ofCLM (((m x : ℝ) : ℂ) • (1 : K →L[ℂ] K))
          (by
            have h1 : IsSelfAdjoint (((m x : ℝ) : ℂ)) := Complex.conj_ofReal (m x)
            exact h1.smul (IsSelfAdjoint.one _))).toPMap z v =
        (((m x : ℂ) - z)⁻¹) • v := by
      intro x
      set A := SelfAdjointOperator.ofCLM (((m x : ℝ) : ℂ) • (1 : K →L[ℂ] K))
        (by
          have h1 : IsSelfAdjoint (((m x : ℝ) : ℂ)) := Complex.conj_ofReal (m x)
          exact h1.smul (IsSelfAdjoint.one _))
      have hne : (m x : ℂ) - z ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        exact hz him
      have hres := (mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint hz).1
      have hsub : A.toPMap ⟨(((m x : ℂ) - z)⁻¹) • v, trivial⟩ -
          z • ((((m x : ℂ) - z)⁻¹) • v) = v := by
        change (((m x : ℝ) : ℂ) • ((((m x : ℂ) - z)⁻¹) • v)) -
          z • ((((m x : ℂ) - z)⁻¹) • v) = v
        rw [← sub_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]
      have h1 := resolvent_subScalar_apply hres ⟨(((m x : ℂ) - z)⁻¹) • v, trivial⟩
      rwa [hsub] at h1
    simp_rw [hres_pt]
    have hmC : AEStronglyMeasurable (fun x : Vec d => ((m x : ℂ) - z)⁻¹) volume :=
      (measurable_inv.comp_aemeasurable
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable
    exact hmC.smul aestronglyMeasurable_const
  directIntegralOp (volume : Measure (Vec d))
    (fun x => SelfAdjointOperator.ofCLM (((m x : ℝ) : ℂ) • (1 : K →L[ℂ] K))
      (by
        have h1 : IsSelfAdjoint (((m x : ℝ) : ℂ)) := Complex.conj_ofReal (m x)
        exact h1.smul (IsSelfAdjoint.one _)))
    ⟨hmeas_z Complex.I (by simp), hmeas_z (-Complex.I) (by simp)⟩

lemma mem_scalarMultOpVec_domain_iff {d : ℕ} {m : Vec d → ℝ}
    (hm : AEStronglyMeasurable m (volume : Measure (Vec d)))
    (Ψ : Lp K 2 (volume : Measure (Vec d))) :
    Ψ ∈ (scalarMultOpVec K m hm).toPMap.domain ↔
      MemLp (fun x : Vec d => (m x : ℂ) • Ψ x) 2 (volume : Measure (Vec d)) := by
  classical
  change (∀ᵐ x ∂volume, (Ψ : Vec d → K) x ∈ (⊤ : Submodule ℂ K)) ∧
      MemLp (fun x : Vec d => if h : (Ψ : Vec d → K) x ∈ (⊤ : Submodule ℂ K)
        then ((m x : ℝ) : ℂ) • (Ψ : Vec d → K) x else 0) 2 volume ↔ _
  simp

lemma scalarMultOpVec_coeFn_ae {d : ℕ} {m : Vec d → ℝ}
    (hm : AEStronglyMeasurable m (volume : Measure (Vec d)))
    (Ψ : (scalarMultOpVec K m hm).toPMap.domain) :
    ((scalarMultOpVec K m hm).toPMap Ψ : Vec d → K) =ᵐ[volume]
      fun x : Vec d => (m x : ℂ) • (Ψ.1 : Vec d → K) x := by
  classical
  let fam : Vec d → SelfAdjointOperator K := fun x =>
    SelfAdjointOperator.ofCLM (((m x : ℝ) : ℂ) • (1 : K →L[ℂ] K))
      (by
        have h1 : IsSelfAdjoint (((m x : ℝ) : ℂ)) := Complex.conj_ofReal (m x)
        exact h1.smul (IsSelfAdjoint.one _))
  have h := directIntegralPMap_coeFn fam (⟨Ψ.1, Ψ.2⟩ : (directIntegralPMap (volume : Measure (Vec d)) fam).domain)
  filter_upwards [h] with x hx
  change ((directIntegralPMap (volume : Measure (Vec d)) fam ⟨Ψ.1, Ψ.2⟩ : Lp K 2 volume) : Vec d → K) x = _
  rw [hx]
  change (if h' : (Ψ.1 : Vec d → K) x ∈ (⊤ : Submodule ℂ K)
    then ((m x : ℝ) : ℂ) • (Ψ.1 : Vec d → K) x else 0) = _
  simp

/-- Momentum-space multiplication by `P_μ` on `Lp K 2 volume`. -/
def momMultOpVec (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : Fin d) :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  scalarMultOpVec K (fun P : Vec d => P μ) (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable

/-- Momentum-space multiplication by `‖P‖²` on `Lp K 2 volume`. -/
def momSqMultOpVec (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  scalarMultOpVec K (fun P : Vec d => ‖P‖ ^ 2) (by fun_prop : Continuous fun P : Vec d => ‖P‖ ^ 2).aestronglyMeasurable

/-- Vector-valued spatial momentum operator `p_μ = -i ∂_μ ⊗ I_K` on `Lp K 2 volume`. -/
def momOpVec (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : Fin d) :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  (momMultOpVec d K μ).conjUnitary (physFourierVecₗᵢ d K).symm

/-- Vector-valued negative Laplacian `-Δ ⊗ I_K` on `Lp K 2 volume`. -/
def negLaplacianVec (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  (momSqMultOpVec d K).conjUnitary (physFourierVecₗᵢ d K).symm

lemma momSqMultOpVec_isSemiboundedBelow_zero (d : ℕ) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (momSqMultOpVec d K).toPMap.IsSemiboundedBelow 0 := by
  dsimp only [momSqMultOpVec, scalarMultOpVec]
  refine directIntegralOp_isSemiboundedBelow _ _ (Eventually.of_forall fun P => ?_)
  refine ⟨(SelfAdjointOperator.isSymmetric _), fun v => ?_⟩
  simp only [zero_mul]
  change 0 ≤ (⟪(v : K), ((‖P‖ ^ 2 : ℝ) : ℂ) • (v : K)⟫_ℂ).re
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_self_re_sq]
  positivity

lemma negLaplacianVec_isSemiboundedBelow_zero (d : ℕ) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (negLaplacianVec d K).toPMap.IsSemiboundedBelow 0 :=
  conjUnitary_isSemiboundedBelow (physFourierVecₗᵢ d K).symm (momSqMultOpVec_isSemiboundedBelow_zero d K)

lemma mem_negLaplacianVec_domain_iff {d : ℕ} (Ψ : Lp K 2 (volume : Measure (Vec d))) :
    Ψ ∈ (negLaplacianVec d K).toPMap.domain ↔
      MemLp (fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) • (physFourierVecₗᵢ d K Ψ : Vec d → K) P) 2 volume := by
  have h1 : Ψ ∈ (negLaplacianVec d K).toPMap.domain ↔
      physFourierVecₗᵢ d K Ψ ∈ (momSqMultOpVec d K).toPMap.domain := by
    change Ψ ∈ (momSqMultOpVec d K).toPMap.domain.map (physFourierVecₗᵢ d K).symm.toLinearMap ↔ _
    rw [Submodule.mem_map]
    refine ⟨fun ⟨Φ, hΦ, hEq⟩ => ?_, fun h => ⟨physFourierVecₗᵢ d K Ψ, h, (physFourierVecₗᵢ d K).symm_apply_apply Ψ⟩⟩
    change (physFourierVecₗᵢ d K).symm Φ = Ψ at hEq
    rw [← hEq, (physFourierVecₗᵢ d K).apply_symm_apply]
    exact hΦ
  rw [h1]
  dsimp only [momSqMultOpVec]
  exact mem_scalarMultOpVec_domain_iff _ _

lemma mem_momOpVec_domain_iff {d : ℕ} (μ : Fin d) (Ψ : Lp K 2 (volume : Measure (Vec d))) :
    Ψ ∈ (momOpVec d K μ).toPMap.domain ↔
      MemLp (fun P : Vec d => (P μ : ℂ) • (physFourierVecₗᵢ d K Ψ : Vec d → K) P) 2 volume := by
  have h1 : Ψ ∈ (momOpVec d K μ).toPMap.domain ↔
      physFourierVecₗᵢ d K Ψ ∈ (momMultOpVec d K μ).toPMap.domain := by
    change Ψ ∈ (momMultOpVec d K μ).toPMap.domain.map (physFourierVecₗᵢ d K).symm.toLinearMap ↔ _
    rw [Submodule.mem_map]
    refine ⟨fun ⟨Φ, hΦ, hEq⟩ => ?_, fun h => ⟨physFourierVecₗᵢ d K Ψ, h, (physFourierVecₗᵢ d K).symm_apply_apply Ψ⟩⟩
    change (physFourierVecₗᵢ d K).symm Φ = Ψ at hEq
    rw [← hEq, (physFourierVecₗᵢ d K).apply_symm_apply]
    exact hΦ
  rw [h1]
  dsimp only [momMultOpVec]
  exact mem_scalarMultOpVec_domain_iff _ _

/-- Action of `momOpVec d K μ` on `lpSmulVec u v` for `u ∈ C¹_c(ℝ^d; ℂ)`:
`(-i ∂_μ ⊗ I_K)(u • v) = (-i ∂_μ u) • v`. -/
theorem momOpVec_apply_lpSmulVec {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (μ : Fin d) (v : K) :
    let hu2 : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hcs
    let hdu2 : MemLp (fun x => (-Complex.I) * fderiv ℝ u x (stdBasis μ)) 2 volume :=
      (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp))).const_mul _
    ∃ hdom : lpSmulVec (hu2.toLp u) v ∈ (momOpVec d K μ).toPMap.domain,
      (momOpVec d K μ).toPMap ⟨lpSmulVec (hu2.toLp u) v, hdom⟩ =
        lpSmulVec (hdu2.toLp (fun x => (-Complex.I) * fderiv ℝ u x (stdBasis μ))) v := by
  intro hu2 hdu2
  have hdu0 : MemLp (fun x => fderiv ℝ u x (stdBasis μ)) 2 volume :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis μ)) (by simp))
  have hsm : hdu2.toLp (fun x => (-Complex.I) * fderiv ℝ u x (stdBasis μ)) =
      (-Complex.I) • hdu0.toLp (fun x => fderiv ℝ u x (stdBasis μ)) := by
    apply Lp.ext
    filter_upwards [hdu2.coeFn_toLp, Lp.coeFn_smul (-Complex.I) (hdu0.toLp _), hdu0.coeFn_toLp]
      with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, h2, h3]
  have hF_ae : (physFourierVecₗᵢ d K (lpSmulVec (hdu2.toLp _) v) : Vec d → K) =ᵐ[volume]
      fun P : Vec d => (P μ : ℂ) • (physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v) : Vec d → K) P := by
    rw [hsm, lpSmulVec_smul_left, map_smul, physFourierVecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec]
    filter_upwards [Lp.coeFn_smul (-Complex.I) (lpSmulVec (physFourierₗᵢ d (hdu0.toLp _)) v),
      lpSmulVec_coeFn_ae (physFourierₗᵢ d (hdu0.toLp _)) v,
      physFourierₗᵢ_partial_contDiff_ae hu hcs μ hu2 hdu0,
      lpSmulVec_coeFn_ae (physFourierₗᵢ d (hu2.toLp u)) v] with P h1 h2 h3 h4
    simp only [Pi.smul_apply] at h1
    rw [h1, h2, h3, h4, smul_smul, smul_smul]
    congr 1
    calc (-Complex.I) * (Complex.I * (P μ : ℂ) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) P)
        = (-(Complex.I * Complex.I)) * ((P μ : ℂ) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) P) := by ring
      _ = (P μ : ℂ) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) P := by rw [Complex.I_mul_I]; ring
  have hdom_mom : physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v) ∈ (momMultOpVec d K μ).toPMap.domain := by
    dsimp only [momMultOpVec]
    rw [mem_scalarMultOpVec_domain_iff]
    exact (Lp.memLp (physFourierVecₗᵢ d K (lpSmulVec (hdu2.toLp _) v))).ae_eq hF_ae
  have hdom : lpSmulVec (hu2.toLp u) v ∈ (momOpVec d K μ).toPMap.domain := by
    rw [mem_momOpVec_domain_iff]
    exact (Lp.memLp (physFourierVecₗᵢ d K (lpSmulVec (hdu2.toLp _) v))).ae_eq hF_ae
  refine ⟨hdom, ?_⟩
  apply (physFourierVecₗᵢ d K).injective
  have hconj : physFourierVecₗᵢ d K ((momOpVec d K μ).toPMap ⟨lpSmulVec (hu2.toLp u) v, hdom⟩) =
      (momMultOpVec d K μ).toPMap ⟨physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v), hdom_mom⟩ :=
    conjUnitary_apply_symm (physFourierVecₗᵢ d K) (momMultOpVec d K μ).toPMap hdom hdom_mom
  rw [hconj]
  apply Lp.ext
  have hsc : ((momMultOpVec d K μ).toPMap ⟨physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v), hdom_mom⟩ : Vec d → K) =ᵐ[volume]
      fun P : Vec d => (P μ : ℂ) • (physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v) : Vec d → K) P :=
    scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ) (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable
      ⟨physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v), hdom_mom⟩
  filter_upwards [hsc, hF_ae] with P h1 h2
  rw [h1, h2]

/-- Action of `negLaplacianVec d K` on `lpSmulVec u v` for `u ∈ C²_c(ℝ^d; ℂ)`:
`(-Δ ⊗ I_K)(u • v) = (-Δ u) • v`. -/
theorem negLaplacianVec_apply_lpSmulVec {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (v : K) :
    let hu2 : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hcs
    let hlap2 : MemLp (fun x => -laplacianC u x) 2 volume := by
      have hdu_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
        (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
      have hcont : Continuous (fun x => -laplacianC u x) :=
        (continuous_finsetSum Finset.univ fun i _ =>
          ((hdu_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).neg
      have hcsL : HasCompactSupport (fun x => -laplacianC u x) := by
        refine (HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_).neg
        rw [Function.mem_support] at hx
        by_contra hnot
        apply hx
        unfold laplacianC
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : x ∉ tsupport (fun y => fderiv ℝ u y (stdBasis i)) := fun hm =>
          hnot ((tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp) (fderiv ℝ u)) hm)
        have h := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)))
          (fun hm => hi (tsupport_fderiv_subset ℝ hm))
        simp [h]
      exact hcont.memLp_of_hasCompactSupport hcsL
    ∃ hdom : lpSmulVec (hu2.toLp u) v ∈ (negLaplacianVec d K).toPMap.domain,
      (negLaplacianVec d K).toPMap ⟨lpSmulVec (hu2.toLp u) v, hdom⟩ =
        lpSmulVec (hlap2.toLp (fun x => -laplacianC u x)) v := by
  intro hu2 hlap2
  obtain ⟨hdom_sc, hlap_sc⟩ := negLaplacian_apply_contDiff hu hcs
  have hF_sc := physFourierₗᵢ_negLaplacian_ae ⟨hu2.toLp u, hdom_sc⟩
  rw [hlap_sc] at hF_sc
  have hF_ae : (physFourierVecₗᵢ d K (lpSmulVec (hlap2.toLp (fun x => -laplacianC u x)) v) : Vec d → K) =ᵐ[volume]
      fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) • (physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v) : Vec d → K) P := by
    rw [physFourierVecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec]
    filter_upwards [lpSmulVec_coeFn_ae (physFourierₗᵢ d (hlap2.toLp _)) v, hF_sc,
      lpSmulVec_coeFn_ae (physFourierₗᵢ d (hu2.toLp u)) v] with P h1 h2 h3
    rw [h1, h2, h3, smul_smul]
  have hdom_mom : physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v) ∈ (momSqMultOpVec d K).toPMap.domain := by
    dsimp only [momSqMultOpVec]
    rw [mem_scalarMultOpVec_domain_iff]
    exact (Lp.memLp (physFourierVecₗᵢ d K (lpSmulVec (hlap2.toLp _) v))).ae_eq hF_ae
  have hdom : lpSmulVec (hu2.toLp u) v ∈ (negLaplacianVec d K).toPMap.domain := by
    rw [mem_negLaplacianVec_domain_iff]
    exact (Lp.memLp (physFourierVecₗᵢ d K (lpSmulVec (hlap2.toLp _) v))).ae_eq hF_ae
  refine ⟨hdom, ?_⟩
  apply (physFourierVecₗᵢ d K).injective
  have hconj : physFourierVecₗᵢ d K ((negLaplacianVec d K).toPMap ⟨lpSmulVec (hu2.toLp u) v, hdom⟩) =
      (momSqMultOpVec d K).toPMap ⟨physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v), hdom_mom⟩ :=
    conjUnitary_apply_symm (physFourierVecₗᵢ d K) (momSqMultOpVec d K).toPMap hdom hdom_mom
  rw [hconj]
  apply Lp.ext
  have hsc : ((momSqMultOpVec d K).toPMap ⟨physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v), hdom_mom⟩ : Vec d → K) =ᵐ[volume]
      fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) • (physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v) : Vec d → K) P :=
    scalarMultOpVec_coeFn_ae (m := fun P : Vec d => ‖P‖ ^ 2)
      (by fun_prop : Continuous fun P : Vec d => ‖P‖ ^ 2).aestronglyMeasurable
      ⟨physFourierVecₗᵢ d K (lpSmulVec (hu2.toLp u) v), hdom_mom⟩
  filter_upwards [hsc, hF_ae] with P h1 h2
  rw [h1, h2]

end VectorOperators

/-! ### 3. Smooth Radial Cutoff, `C_c^∞` Core of `-Δ`, and Free Combined Operator -/

section FreeCombined

/-- Smooth radial cutoff `χ(x) = eta0 (‖x‖² - 1)` on `ℝ^d`:
`ContDiff ℝ ∞`, `0 ≤ χ ≤ 1`, `χ = 1` on `‖x‖ ≤ 1`, `χ = 0` on `‖x‖ ≥ √2`, compactly supported. -/
def radialSmoothCutoff (d : ℕ) (x : Vec d) : ℝ :=
  eta0 (‖x‖ ^ 2 - 1)

lemma contDiff_radialSmoothCutoff (d : ℕ) : ContDiff ℝ ∞ (radialSmoothCutoff d) := by
  unfold radialSmoothCutoff
  have hsq : ContDiff ℝ ∞ (fun x : Vec d => ‖x‖ ^ 2 - 1) :=
    (contDiff_id.norm_sq ℝ).sub contDiff_const
  exact contDiff_eta0.comp hsq

lemma radialSmoothCutoff_nonneg (d : ℕ) (x : Vec d) : 0 ≤ radialSmoothCutoff d x :=
  eta0_nonneg _

lemma radialSmoothCutoff_le_one (d : ℕ) (x : Vec d) : radialSmoothCutoff d x ≤ 1 :=
  eta0_le_one _

lemma radialSmoothCutoff_eq_one_of_norm_le_one {d : ℕ} {x : Vec d} (hx : ‖x‖ ≤ 1) :
    radialSmoothCutoff d x = 1 :=
  eta0_of_nonpos (by nlinarith [norm_nonneg x])

lemma radialSmoothCutoff_eq_zero_of_two_le_norm_sq {d : ℕ} {x : Vec d} (hx : 2 ≤ ‖x‖ ^ 2) :
    radialSmoothCutoff d x = 0 :=
  eta0_of_one_le (by linarith)

lemma hasCompactSupport_radialSmoothCutoff (d : ℕ) : HasCompactSupport (radialSmoothCutoff d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) 2) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have h0 : radialSmoothCutoff d x = 0 := radialSmoothCutoff_eq_zero_of_two_le_norm_sq (by nlinarith)
  exact hx h0

/-- The subspace of `Lp ℂ 2 volume` represented by smooth compactly supported functions
`C_c^∞(ℝ^d; ℂ)`. -/
def smoothCompactLp (d : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Vec d))) where
  carrier := { φ | ∃ (u : Vec d → ℂ) (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u),
    φ = (hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) hcs).toLp u }
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, hcs₁, rfl⟩ ⟨u₂, hu₂, hcs₂, rfl⟩
    have hcd₁₂ : ContDiff ℝ ∞ (u₁ + u₂) := hu₁.add hu₂
    refine ⟨u₁ + u₂, hcd₁₂, hcs₁.add hcs₂, ?_⟩
    have hm₁ := hu₁.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) hcs₁
    have hm₂ := hu₂.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) hcs₂
    have hm₁₂ := hcd₁₂.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) (hcs₁.add hcs₂)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hm₁.toLp u₁) (hm₂.toLp u₂),
      hm₁₂.coeFn_toLp, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.add_apply] at h1 ⊢
    rw [h1, h2, h3, h4]; rfl
  zero_mem' := by
    have h0cd : ContDiff ℝ ∞ (0 : Vec d → ℂ) := contDiff_const (c := (0 : ℂ))
    have h0m := h0cd.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) HasCompactSupport.zero
    refine ⟨(0 : Vec d → ℂ), h0cd, HasCompactSupport.zero, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d)), h0m.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  smul_mem' := by
    rintro c _ ⟨u, hu, hcs, rfl⟩
    have hcd_c : ContDiff ℝ ∞ (c • u) := contDiff_const.smul hu
    refine ⟨c • u, hcd_c, hcs.smul_left, ?_⟩
    have hm := hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) hcs
    have hmc := hcd_c.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) hcs.smul_left
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (hm.toLp u), hmc.coeFn_toLp, hm.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply] at h1 ⊢
    rw [h1, h2, h3]; rfl

lemma smoothCompactLp_le_negLaplacian_domain (d : ℕ) :
    smoothCompactLp d ≤ (negLaplacian d).toPMap.domain := by
  rintro _ ⟨u, hu, hcs, rfl⟩
  exact (negLaplacian_apply_contDiff (hu.of_le (by simp)) hcs).1

/-- Useful core criterion: for a nonnegative self-adjoint operator `A` (`-1 ∈ ρ(A)`), a subspace
`D ≤ D(A)` is a core of `A` iff `(A + 1)(D)` is dense in `H`. -/
theorem hasCore_of_dense_range_add_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : SelfAdjointOperator H} (h0 : A.toPMap.IsSemiboundedBelow 0)
    {D : Submodule ℂ H} (hD : D ≤ A.toPMap.domain)
    (hdense : Dense { v : H | ∃ x : D, A.toPMap ⟨x.1, hD x.2⟩ + (x : H) = v }) :
    A.toPMap.HasCore D := by
  have hgr_le : ∀ {S T : H →ₗ.[ℂ] H}, S ≤ T ↔ S.graph ≤ T.graph := fun {S T} => by
    constructor
    · intro hle p hp
      rw [LinearPMap.mem_graph_iff] at hp ⊢
      obtain ⟨x, hx1, hx2⟩ := hp
      exact ⟨⟨x.1, hle.1 x.2⟩, hx1, (hle.2 rfl).symm.trans hx2⟩
    · intro hgr
      refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
      · have hmem : (x, S ⟨x, hx⟩) ∈ T.graph :=
          hgr (by rw [LinearPMap.mem_graph_iff]; exact ⟨⟨x, hx⟩, rfl, rfl⟩)
        rw [LinearPMap.mem_graph_iff] at hmem
        obtain ⟨w, hw1, _⟩ := hmem
        have hw1' : w.1 = x := hw1
        exact hw1' ▸ w.2
      · have hmem : (x.1, S x) ∈ T.graph :=
          hgr (by rw [LinearPMap.mem_graph_iff]; exact ⟨x, rfl, rfl⟩)
        rw [LinearPMap.mem_graph_iff] at hmem
        obtain ⟨w, hw1, hw2⟩ := hmem
        have hwy : w = y := Subtype.ext (hw1.trans hxy)
        rw [← hwy, hw2]
  refine ⟨hD, ?_⟩
  have hcl : (A.toPMap.domRestrict D).IsClosable :=
    A.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hle : (A.toPMap.domRestrict D).closure ≤ A.toPMap := by
    rw [hgr_le]
    intro p hp
    have hp' : p ∈ closure (((A.toPMap.domRestrict D).graph : Set (H × H))) := by
      rw [← Submodule.topologicalClosure_coe, hcl.graph_closure_eq_closure_graph]
      exact hp
    have hsub : ((A.toPMap.domRestrict D).graph : Set (H × H)) ⊆ (A.toPMap.graph : Set (H × H)) :=
      hgr_le.mp LinearPMap.domRestrict_le
    exact closure_minimal hsub A.isClosed hp'
  refine le_antisymm hle ?_
  rw [hgr_le]
  intro p hp
  change p ∈ ((A.toPMap.domRestrict D).closure.graph : Set (H × H))
  rw [← hcl.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  rw [LinearPMap.mem_graph_iff] at hp
  obtain ⟨x, hx1, hx2⟩ := hp
  have hp_eq : p = (x.1, A.toPMap x) := Prod.ext hx1.symm hx2.symm
  rw [hp_eq]
  have hres : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint h0 (a := -1) (by norm_num)).1
  have hRnorm : ‖resolvent A.toPMap ((-1 : ℝ) : ℂ)‖ ≤ 1 := by
    have h := (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint h0 (a := -1) (by norm_num)).2
    simpa using h
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_ball, ⟨u, rfl⟩⟩ := Metric.dense_iff.mp hdense (A.toPMap x + (x : H)) (ε / 2) (by positivity)
  have hv_dist : ‖(A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H))‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hv_ball
  have hu_dist : ‖(u : H) - (x : H)‖ < ε / 2 := by
    have hRx : resolvent A.toPMap ((-1 : ℝ) : ℂ) (A.toPMap x + (x : H)) = (x : H) := by
      have h := resolvent_subScalar_apply hres x
      simpa [sub_neg_eq_add] using h
    have hRu : resolvent A.toPMap ((-1 : ℝ) : ℂ) (A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) = (u : H) := by
      have h := resolvent_subScalar_apply hres ⟨u.1, hD u.2⟩
      simpa [sub_neg_eq_add] using h
    have hdiff : (u : H) - (x : H) = resolvent A.toPMap ((-1 : ℝ) : ℂ)
        ((A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H))) := by
      rw [map_sub, hRu, hRx]
    rw [hdiff]
    calc ‖resolvent A.toPMap ((-1 : ℝ) : ℂ) ((A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H)))‖
        ≤ ‖resolvent A.toPMap ((-1 : ℝ) : ℂ)‖ *
          ‖(A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H))‖ :=
          mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _)
      _ < ε / 2 := by linarith
  have hAu_dist : ‖A.toPMap ⟨u.1, hD u.2⟩ - A.toPMap x‖ < ε := by
    have hsplit : A.toPMap ⟨u.1, hD u.2⟩ - A.toPMap x =
        ((A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H))) - ((u : H) - (x : H)) := by abel
    rw [hsplit]
    calc _ ≤ ‖(A.toPMap ⟨u.1, hD u.2⟩ + (u : H)) - (A.toPMap x + (x : H))‖ +
          ‖(u : H) - (x : H)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hv_dist hu_dist
      _ = ε := by ring
  refine ⟨((u : H), A.toPMap ⟨u.1, hD u.2⟩), ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨⟨u.1, u.2, hD u.2⟩, rfl, rfl⟩
  · rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    dsimp only
    exact ⟨by rw [norm_sub_rev]; linarith, by rw [norm_sub_rev]; exact hAu_dist⟩

/-! ### 4. Scaled Laplacian, Smooth Yukawa Solutions, and `C_c^∞` Core of `-Δ` -/

/-- Momentum-space self-adjoint multiplier `M_{a ‖k‖²}` on `L²(ℝ^d; ℂ)`. -/
def scaledMomSqOp (d : ℕ) (a : ℝ) : SelfAdjointOperator (Lp ℂ 2 (volume : Measure (Vec d))) :=
  multOpReal volume (fun k : Vec d => a * ‖k‖ ^ 2)
    (continuous_const.mul (continuous_norm.pow 2)).aestronglyMeasurable

/-- Scaled self-adjoint negative Laplacian `a (-Δ)` on `L²(ℝ^d; ℂ)`. -/
def scaledNegLaplacian (d : ℕ) (a : ℝ) : SelfAdjointOperator (Lp ℂ 2 (volume : Measure (Vec d))) :=
  (scaledMomSqOp d a).conjUnitary (physFourierₗᵢ d).symm

lemma scaledMomSqOp_isSemiboundedBelow_zero (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (scaledMomSqOp d a).toPMap.IsSemiboundedBelow 0 :=
  multOpReal_isSemiboundedBelow volume _ (Eventually.of_forall fun k => mul_nonneg ha (sq_nonneg ‖k‖))

lemma scaledNegLaplacian_isSemiboundedBelow_zero (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (scaledNegLaplacian d a).toPMap.IsSemiboundedBelow 0 :=
  conjUnitary_isSemiboundedBelow (physFourierₗᵢ d).symm (scaledMomSqOp_isSemiboundedBelow_zero d ha)

lemma scaledNegLaplacian_domain_eq (d : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (scaledNegLaplacian d a).toPMap.domain = (negLaplacian d).toPMap.domain := by
  ext ψ
  change ψ ∈ (scaledMomSqOp d a).toPMap.domain.map (physFourierₗᵢ d).symm.toLinearMap ↔
    ψ ∈ (momSqOp d).toPMap.domain.map (physFourierₗᵢ d).symm.toLinearMap
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨φ, ?_, rfl⟩
    change MemLp (fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * (φ : Vec d → ℂ) k) 2 volume
    have h1 : MemLp (fun k : Vec d => ((a * ‖k‖ ^ 2 : ℝ) : ℂ) * (φ : Vec d → ℂ) k) 2 volume := hφ
    have h2 := h1.const_mul (((a⁻¹ : ℝ) : ℂ))
    refine h2.ae_eq (Eventually.of_forall fun k => ?_)
    push_cast
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    field_simp [haC]
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨φ, ?_, rfl⟩
    change MemLp (fun k : Vec d => ((a * ‖k‖ ^ 2 : ℝ) : ℂ) * (φ : Vec d → ℂ) k) 2 volume
    have h1 : MemLp (fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * (φ : Vec d → ℂ) k) 2 volume := hφ
    have h2 := h1.const_mul (a : ℂ)
    refine h2.ae_eq (Eventually.of_forall fun k => ?_)
    push_cast; ring

lemma scaledNegLaplacian_apply (d : ℕ) {a : ℝ} (ha : a ≠ 0)
    (ψ : (negLaplacian d).toPMap.domain)
    (hdom : ψ.1 ∈ (scaledNegLaplacian d a).toPMap.domain :=
      (scaledNegLaplacian_domain_eq d ha).symm ▸ ψ.2) :
    (scaledNegLaplacian d a).toPMap ⟨ψ.1, hdom⟩ =
      (a : ℂ) • (negLaplacian d).toPMap ψ := by
  apply (physFourierₗᵢ d).injective
  have hmom : physFourierₗᵢ d ψ.1 ∈ (scaledMomSqOp d a).toPMap.domain := by
    rcases Submodule.mem_map.mp hdom with ⟨φ, hφ, hEq⟩
    change (physFourierₗᵢ d).symm φ = ψ.1 at hEq
    have hφeq : φ = physFourierₗᵢ d ψ.1 := by
      rw [← hEq, (physFourierₗᵢ d).apply_symm_apply]
    exact hφeq ▸ hφ
  have h1 : physFourierₗᵢ d ((scaledNegLaplacian d a).toPMap ⟨ψ.1, hdom⟩) =
      (scaledMomSqOp d a).toPMap ⟨physFourierₗᵢ d ψ.1, hmom⟩ :=
    conjUnitary_apply_symm (physFourierₗᵢ d) (scaledMomSqOp d a).toPMap hdom hmom
  rw [h1, map_smul]
  apply Lp.ext
  have hcoe_m : ((scaledMomSqOp d a).toPMap ⟨physFourierₗᵢ d ψ.1, hmom⟩ : Vec d → ℂ) =ᵐ[volume]
      fun k : Vec d => ((a * ‖k‖ ^ 2 : ℝ) : ℂ) * (physFourierₗᵢ d ψ.1 : Vec d → ℂ) k := by
    dsimp only [scaledMomSqOp] at hmom ⊢
    exact multOpRealPMap_coeFn_ae volume (fun k : Vec d => a * ‖k‖ ^ 2) ⟨physFourierₗᵢ d ψ.1, hmom⟩
  filter_upwards [hcoe_m,
    Lp.coeFn_smul (a : ℂ) (physFourierₗᵢ d ((negLaplacian d).toPMap ψ)),
    physFourierₗᵢ_negLaplacian_ae ψ] with k hk1 hk2 hk3
  simp only [Pi.smul_apply, smul_eq_mul] at hk2
  rw [hk1, hk2, hk3]
  push_cast; ring

/-- Exact scaling relation `(a (-Δ) + λ)⁻¹ = a⁻¹ (-Δ + λ / a)⁻¹` for `a, λ > 0`. -/
theorem shiftedResolvent_scaledNegLaplacian_eq (d : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    shiftedResolvent (scaledNegLaplacian d a).toPMap lam =
      ((a⁻¹ : ℝ) : ℂ) • shiftedResolvent (negLaplacian d).toPMap (lam / a) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hres0 : -((lam / a : ℝ) : ℂ) ∈ operatorResolventSet (negLaplacian d).toPMap := by
    have hlt : -(lam / a) < (0 : ℝ) := neg_lt_zero.mpr (div_pos hlam ha)
    have h := (mem_operatorResolventSet_of_lt_lowerBound (negLaplacian d).isSelfAdjoint
      (negLaplacian_isSemiboundedBelow d) hlt).1
    simpa using h
  unfold shiftedResolvent
  refine resolvent_eq_of_spec (fun y => ?_) (fun x => ?_)
  · have hmem0 : resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ)) y ∈ (negLaplacian d).toPMap.domain :=
      resolvent_mem_domain hres0 y
    have hmem_s0 : resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ)) y ∈ (scaledNegLaplacian d a).toPMap.domain := by
      rw [scaledNegLaplacian_domain_eq d ha.ne']; exact hmem0
    have hmem_s : ((a⁻¹ : ℝ) : ℂ) • resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ)) y ∈
        (scaledNegLaplacian d a).toPMap.domain :=
      Submodule.smul_mem _ _ hmem_s0
    refine ⟨hmem_s, ?_⟩
    change (scaledNegLaplacian d a).toPMap ⟨((a⁻¹ : ℝ) : ℂ) • _, hmem_s⟩ -
      (-(lam : ℂ)) • (((a⁻¹ : ℝ) : ℂ) • resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ)) y) = y
    have hsm : (scaledNegLaplacian d a).toPMap ⟨((a⁻¹ : ℝ) : ℂ) • _, hmem_s⟩ =
        ((a⁻¹ : ℝ) : ℂ) • (scaledNegLaplacian d a).toPMap ⟨_, hmem_s0⟩ :=
      (scaledNegLaplacian d a).toPMap.map_smul ((a⁻¹ : ℝ) : ℂ) ⟨_, hmem_s0⟩
    rw [hsm, scaledNegLaplacian_apply d ha.ne' ⟨_, hmem0⟩ hmem_s0, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul]
    have hspec := subScalar_resolvent_apply hres0 y
    have hcoeff : (-(lam : ℂ)) • (((a⁻¹ : ℝ) : ℂ) • resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ)) y) =
        (-((lam / a : ℝ) : ℂ)) • resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ)) y := by
      rw [smul_smul]
      congr 1; push_cast; field_simp [haC]
    rw [hcoeff]
    exact hspec
  · have hx0 : x.1 ∈ (negLaplacian d).toPMap.domain := by
      rw [← scaledNegLaplacian_domain_eq d ha.ne']; exact x.2
    have happ : (scaledNegLaplacian d a).toPMap x - (-(lam : ℂ)) • x.1 =
        (a : ℂ) • ((negLaplacian d).toPMap ⟨x.1, hx0⟩ - (-((lam / a : ℝ) : ℂ)) • x.1) := by
      have hact := scaledNegLaplacian_apply d ha.ne' ⟨x.1, hx0⟩ x.2
      rw [hact, smul_sub, smul_smul]
      congr 2; push_cast; field_simp [haC]
    change ((a⁻¹ : ℝ) : ℂ) • resolvent (negLaplacian d).toPMap (-((lam / a : ℝ) : ℂ))
      ((scaledNegLaplacian d a).toPMap x - (-(lam : ℂ)) • x.1) = x.1
    rw [happ, map_smul, resolvent_subScalar_apply hres0 ⟨x.1, hx0⟩,
      smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul]

/-- Pointwise a.e. Yukawa convolution formula for `(a (-Δ) + λ)⁻¹` (`a, λ > 0`). -/
theorem shiftedResolvent_scaledNegLaplacian_coe_ae (d : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    ((shiftedResolvent (scaledNegLaplacian d a).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun x : Vec d =>
        ∫ y : Vec d, ((a⁻¹ * yukawaKernel d 2 (lam / a) (x - y) : ℝ) : ℂ) * (f : Vec d → ℂ) y := by
  have hsm : shiftedResolvent (scaledNegLaplacian d a).toPMap lam f =
      ((a⁻¹ : ℝ) : ℂ) • shiftedResolvent (negLaplacian d).toPMap (lam / a) f := by
    rw [shiftedResolvent_scaledNegLaplacian_eq d ha hlam]; rfl
  rw [hsm]
  filter_upwards [Lp.coeFn_smul ((a⁻¹ : ℝ) : ℂ) (shiftedResolvent (negLaplacian d).toPMap (lam / a) f),
    shiftedResolvent_negLaplacian_coe_ae d (div_pos hlam ha) f] with x h1 h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  push_cast; ring

/-- Positivity preservation of `(a (-Δ) + λ)⁻¹` (`a, λ > 0`). -/
theorem shiftedResolvent_scaledNegLaplacian_positivityPreserving (d : ℕ) {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (f : Lp ℂ 2 (volume : Measure (Vec d)))
    (hreal : ∀ᵐ x : Vec d ∂volume, ((f : Vec d → ℂ) x).im = 0 ∧ 0 ≤ ((f : Vec d → ℂ) x).re) :
    ∀ᵐ x : Vec d ∂volume,
      (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) x).im = 0 ∧
      0 ≤ (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  have hsm : shiftedResolvent (scaledNegLaplacian d a).toPMap lam f =
      ((a⁻¹ : ℝ) : ℂ) • shiftedResolvent (negLaplacian d).toPMap (lam / a) f := by
    rw [shiftedResolvent_scaledNegLaplacian_eq d ha hlam]; rfl
  rw [hsm]
  filter_upwards [Lp.coeFn_smul ((a⁻¹ : ℝ) : ℂ) (shiftedResolvent (negLaplacian d).toPMap (lam / a) f),
    shiftedResolvent_negLaplacian_positivityPreserving d (div_pos hlam ha) f hreal] with x h1 ⟨him, hre⟩
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1]
  refine ⟨?_, ?_⟩
  · simp [Complex.mul_im, him]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ha.le) hre

/-- Distribution-style nonnegativity test via mollification: if `f ∈ L²_loc(ℝ^d; ℝ)` has
nonnegative integral against every nonnegative `g ∈ C_c^∞(ℝ^d; ℝ)`, then `0 ≤ f` a.e. -/
theorem ae_nonneg_of_integral_contDiff_mul_nonneg {d : ℕ} {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume)
    (h : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      0 ≤ ∫ x : Vec d, g x * f x) :
    ∀ᵐ x : Vec d ∂volume, 0 ≤ f x := by
  have hmoll_nn : ∀ (n : ℕ) (x : Vec d),
      0 ≤ mollify (1 / ((n : ℝ) + 1)) (by positivity) f x := fun n x => by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [mollify_apply_swap]
    let g : Vec d → ℝ := fun y => (stdBump d hε).normed volume (x - y)
    have hg_cd : ContDiff ℝ ∞ g :=
      ((stdBump d hε).contDiff_normed).comp (contDiff_const.sub contDiff_id)
    have hg_cs : HasCompactSupport g :=
      ((stdBump d hε).hasCompactSupport_normed).comp_homeomorph (Homeomorph.subLeft x)
    have hg_nn : ∀ y, 0 ≤ g y := fun y => (stdBump d hε).nonneg_normed (x - y)
    simpa [g, smul_eq_mul] using h g hg_cd hg_cs hg_nn
  filter_upwards [mollify_ae_tendsto hf] with x hx
  exact ge_of_tendsto' hx fun n => hmoll_nn n x

/-- Scaled Yukawa kernel `K_{a, λ}(z) = a⁻¹ G_{2, λ/a}(z)` for `(a (-Δ) + λ)⁻¹`. -/
def scaledYukawaKernel (d : ℕ) (a lam : ℝ) (z : Vec d) : ℝ :=
  a⁻¹ * yukawaKernel d 2 (lam / a) z

lemma scaledYukawaKernel_nonneg {d : ℕ} {a lam : ℝ} (ha : 0 < a) (z : Vec d) :
    0 ≤ scaledYukawaKernel d a lam z :=
  mul_nonneg (inv_nonneg.mpr ha.le) (yukawaKernel_nonneg two_pos (lam / a) z)

lemma scaledYukawaKernel_neg {d : ℕ} (a lam : ℝ) (z : Vec d) :
    scaledYukawaKernel d a lam (-z) = scaledYukawaKernel d a lam z := by
  simp [scaledYukawaKernel, yukawaKernel, heatKernel]

lemma integrable_scaledYukawaKernel {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Integrable (scaledYukawaKernel d a lam) volume :=
  (integrable_yukawaKernel two_pos (div_pos hlam ha)).const_mul a⁻¹

/-- Smooth Yukawa solution `w = K_{a, λ} ⋆ g` solving `(a (-Δ) + λ) w = g` for real
`g ∈ C_c^∞(ℝ^d; ℝ)`. -/
def yukawaSmoothSol (d : ℕ) (a lam : ℝ) (g : Vec d → ℝ) : Vec d → ℝ :=
  scaledYukawaKernel d a lam ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

lemma yukawaSmoothSol_apply (d : ℕ) (a lam : ℝ) (g : Vec d → ℝ) (x : Vec d) :
    yukawaSmoothSol d a lam g x =
      ∫ y : Vec d, scaledYukawaKernel d a lam (x - y) * g y := by
  unfold yukawaSmoothSol
  rw [convolution_eq_swap]
  rfl

lemma yukawaSmoothSol_contDiff {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
    ContDiff ℝ ∞ (yukawaSmoothSol d a lam g) :=
  hcs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_scaledYukawaKernel ha hlam).locallyIntegrable hg

lemma yukawaSmoothSol_nonneg {d : ℕ} {a lam : ℝ} (ha : 0 < a)
    {g : Vec d → ℝ} (hg : ∀ x, 0 ≤ g x) (x : Vec d) :
    0 ≤ yukawaSmoothSol d a lam g x := by
  rw [yukawaSmoothSol_apply]
  exact integral_nonneg fun y => mul_nonneg (scaledYukawaKernel_nonneg ha _) (hg y)

private lemma continuous_laplacianR {d : ℕ} {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacianR f) := by
  unfold laplacianR
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  have hdu : ContDiff ℝ 1 (fun z => fderiv ℝ f z (stdBasis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
  exact (hdu.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma hasCompactSupport_laplacianR {d : ℕ} {f : Vec d → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (laplacianR f) := by
  refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun z hz => ?_
  rw [Function.mem_support] at hz
  by_contra hnot
  apply hz; unfold laplacianR
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : z ∉ tsupport (fun y => fderiv ℝ f y (stdBasis i)) := fun hm =>
    hnot ((tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp) (fderiv ℝ f)) hm)
  have h0 := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun y => fderiv ℝ f y (stdBasis i)))
    (fun hm => hi (tsupport_fderiv_subset ℝ hm))
  simp [h0]

lemma fderiv_yukawaSmoothSol {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (x v : Vec d) :
    fderiv ℝ (yukawaSmoothSol d a lam g) x v =
      yukawaSmoothSol d a lam (fun y => fderiv ℝ g y v) x := by
  have hfd := hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_scaledYukawaKernel ha hlam).locallyIntegrable hg x
  change fderiv ℝ (scaledYukawaKernel d a lam ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x v = _
  rw [hfd.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_scaledYukawaKernel ha hlam).locallyIntegrable
    (hcs.fderiv (𝕜 := ℝ)) (hg.continuous_fderiv one_ne_zero) x v

lemma laplacianR_yukawaSmoothSol {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 2 g) (hcs : HasCompactSupport g) (x : Vec d) :
    laplacianR (yukawaSmoothSol d a lam g) x =
      yukawaSmoothSol d a lam (laplacianR g) x := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdu_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y => fderiv ℝ g y (stdBasis i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))
  have hdu_cs : ∀ i : Fin d, HasCompactSupport (fun y => fderiv ℝ g y (stdBasis i)) := fun i =>
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ (yukawaSmoothSol d a lam g) y (stdBasis i)) x (stdBasis i) =
        yukawaSmoothSol d a lam (fun y => fderiv ℝ (fun z => fderiv ℝ g z (stdBasis i)) y (stdBasis i)) x := by
    intro i
    have hfun : (fun y => fderiv ℝ (yukawaSmoothSol d a lam g) y (stdBasis i)) =
        yukawaSmoothSol d a lam (fun y => fderiv ℝ g y (stdBasis i)) :=
      funext fun y => fderiv_yukawaSmoothSol ha hlam hg1 hcs y (stdBasis i)
    rw [hfun]
    exact fderiv_yukawaSmoothSol ha hlam (hdu_cd i) (hdu_cs i) x (stdBasis i)
  unfold laplacianR
  simp_rw [hterm, yukawaSmoothSol_apply]
  have hint : ∀ i : Fin d, Integrable (fun y : Vec d =>
      scaledYukawaKernel d a lam (x - y) *
        fderiv ℝ (fun z => fderiv ℝ g z (stdBasis i)) y (stdBasis i)) volume := fun i => by
    have hd2_cont : Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ g z (stdBasis i)) y (stdBasis i)) :=
      ((hdu_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hd2_cs : HasCompactSupport (fun y => fderiv ℝ (fun z => fderiv ℝ g z (stdBasis i)) y (stdBasis i)) :=
      ((hdu_cs i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
    obtain ⟨M, hM⟩ := hd2_cont.bounded_above_of_compact_support hd2_cs
    have hKx : Integrable (fun y : Vec d => scaledYukawaKernel d a lam (x - y)) volume :=
      (integrable_scaledYukawaKernel ha hlam).comp_sub_left x
    refine (hKx.norm.const_mul (max M 0)).mono'
      (hKx.aestronglyMeasurable.mul hd2_cont.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left _ _)) (norm_nonneg _)
  rw [← integral_finsetSum Finset.univ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact (Finset.mul_sum _ _ _).symm

lemma memLp_yukawaSmoothSol {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : MemLp g 2 volume) :
    MemLp (yukawaSmoothSol d a lam g) 2 volume := by
  have hgC : MemLp (fun y => (g y : ℂ)) 2 volume :=
    hg.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => by simp)
  have hY := (yukawa_conv_memLp_and_norm_sq_le (d := d) two_pos (div_pos hlam ha) hgC).1
  have hYmul := hY.const_mul ((a⁻¹ : ℝ) : ℂ)
  have hY' : MemLp (fun x => (((a⁻¹ : ℝ) : ℂ) *
      ∫ y : Vec d, (yukawaKernel d 2 (lam / a) (x - y) : ℂ) * (g y : ℂ)).re) 2 volume :=
    hYmul.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable hYmul.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        have h1 := Complex.abs_re_le_norm (((a⁻¹ : ℝ) : ℂ) *
          ∫ y : Vec d, (yukawaKernel d 2 (lam / a) (x - y) : ℂ) * (g y : ℂ))
        simpa only [Real.norm_eq_abs] using h1)
  refine hY'.ae_eq (Eventually.of_forall fun x => ?_)
  rw [yukawaSmoothSol_apply]
  have hconv : ((a⁻¹ : ℝ) : ℂ) * ∫ y : Vec d, (yukawaKernel d 2 (lam / a) (x - y) : ℂ) * (g y : ℂ) =
      (((∫ y : Vec d, scaledYukawaKernel d a lam (x - y) * g y : ℝ)) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    unfold scaledYukawaKernel; push_cast; ring
  rw [hconv, Complex.ofReal_re]

lemma laplacianC_ofReal {d : ℕ} {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec d) :
    laplacianC (fun y => (f y : ℂ)) x = (laplacianR f x : ℂ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  unfold laplacianC laplacianR
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ y : Vec d, fderiv ℝ (fun z => (f z : ℂ)) y (stdBasis i) =
      (fderiv ℝ f y (stdBasis i) : ℂ) := fun y => by
    have hd := hf1.differentiable (by simp) y
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp y hd.hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ f) y (stdBasis i) = _
    rw [hcomp.fderiv]; rfl
  simp_rw [h1]
  have hdu : ContDiff ℝ 1 (fun y => fderiv ℝ f y (stdBasis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
  have hd2 := (hdu.differentiable (by simp) x).hasFDerivAt
  have hcomp2 := Complex.ofRealCLM.hasFDerivAt.comp x hd2
  change fderiv ℝ (Complex.ofRealCLM ∘ fun y => fderiv ℝ f y (stdBasis i)) x (stdBasis i) = _
  rw [hcomp2.fderiv]; rfl

private lemma yukawaSmoothSol_pde_rhs_ae {d : ℕ} {a lam : ℝ} (ha : 0 < a)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g)
    (hg2 : MemLp (fun y => (g y : ℂ)) 2 volume)
    (hdom_s : hg2.toLp (fun y => (g y : ℂ)) ∈ (scaledNegLaplacian d a).toPMap.domain) :
    (((scaledNegLaplacian d a).toPMap ⟨hg2.toLp (fun y => (g y : ℂ)), hdom_s⟩ -
      (-(lam : ℂ)) • hg2.toLp (fun y => (g y : ℂ)) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun y => (((a * (-laplacianR g y) + lam * g y : ℝ)) : ℂ) := by
  have hg2d : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hgC : ContDiff ℝ 2 (fun y => (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg2d
  have hcsC : HasCompactSupport (fun y => (g y : ℂ)) := hcs.comp_left Complex.ofReal_zero
  obtain ⟨hdom_g, hlap_g⟩ := negLaplacian_apply_contDiff hgC hcsC
  have hsub_eq : (scaledNegLaplacian d a).toPMap ⟨hg2.toLp (fun y => (g y : ℂ)), hdom_s⟩ -
      (-(lam : ℂ)) • hg2.toLp (fun y => (g y : ℂ)) =
      (a : ℂ) • (negLaplacian d).toPMap ⟨hg2.toLp (fun y => (g y : ℂ)), hdom_g⟩ +
      (lam : ℂ) • hg2.toLp (fun y => (g y : ℂ)) := by
    rw [scaledNegLaplacian_apply d ha.ne' ⟨hg2.toLp _, hdom_g⟩ hdom_s, neg_smul, sub_neg_eq_add]
  rw [hsub_eq, hlap_g]
  let hlap_mem : MemLp (fun y => -laplacianC (fun z => (g z : ℂ)) y) 2 (volume : Measure (Vec d)) :=
    ((Complex.continuous_ofReal.comp (continuous_laplacianR hg2d).neg).memLp_of_hasCompactSupport
      ((hasCompactSupport_laplacianR hcs).neg.comp_left Complex.ofReal_zero)).ae_eq
      (Eventually.of_forall fun y => by simp [laplacianC_ofReal hg2d y])
  have htoLp_eq : ∀ (h1 h2 : MemLp (fun y => -laplacianC (fun z => (g z : ℂ)) y) 2 (volume : Measure (Vec d))),
      h1.toLp (fun y => -laplacianC (fun z => (g z : ℂ)) y) =
      h2.toLp (fun y => -laplacianC (fun z => (g z : ℂ)) y) := fun _ _ => rfl
  rw [htoLp_eq _ hlap_mem]
  filter_upwards [Lp.coeFn_add ((a : ℂ) • hlap_mem.toLp _) ((lam : ℂ) • hg2.toLp (fun y => (g y : ℂ))),
    Lp.coeFn_smul (a : ℂ) (hlap_mem.toLp _), Lp.coeFn_smul (lam : ℂ) (hg2.toLp (fun y => (g y : ℂ))),
    hlap_mem.coeFn_toLp, hg2.coeFn_toLp] with y h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  rw [h1, h2, h3, h4, h5, laplacianC_ofReal hg2d y]
  push_cast; ring

private lemma yukawaSmoothSol_pde_conv_eq {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (y : Vec d) :
    ∫ z : Vec d, scaledYukawaKernel d a lam (y - z) * (a * (-laplacianR g z) + lam * g z) =
      a * (-laplacianR (yukawaSmoothSol d a lam g) y) + lam * yukawaSmoothSol d a lam g y := by
  have hg2d : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hKy : Integrable (fun z : Vec d => scaledYukawaKernel d a lam (y - z)) volume :=
    (integrable_scaledYukawaKernel ha hlam).comp_sub_left y
  have hmul_int : ∀ (u : Vec d → ℝ), Continuous u → HasCompactSupport u →
      Integrable (fun z : Vec d => scaledYukawaKernel d a lam (y - z) * u z) volume := fun u hu hcu => by
    obtain ⟨M, hM⟩ := hu.bounded_above_of_compact_support hcu
    refine (hKy.norm.const_mul (max M 0)).mono'
      (hKy.aestronglyMeasurable.mul hu.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM z).trans (le_max_left _ _)) (norm_nonneg _)
  have hint1 : Integrable (fun z => a * -(scaledYukawaKernel d a lam (y - z) * laplacianR g z)) volume :=
    ((hmul_int _ (continuous_laplacianR hg2d) (hasCompactSupport_laplacianR hcs)).neg).const_mul a
  have hint2 : Integrable (fun z => lam * (scaledYukawaKernel d a lam (y - z) * g z)) volume :=
    (hmul_int _ hg.continuous hcs).const_mul lam
  rw [laplacianR_yukawaSmoothSol ha hlam hg2d hcs y,
    yukawaSmoothSol_apply, yukawaSmoothSol_apply, ← integral_neg, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- Pointwise PDE identity: for any real `g ∈ C_c^∞(ℝ^d; ℝ)`, `w := yukawaSmoothSol d a lam g`
satisfies `a * (-laplacianR w x) + lam * w x = g x` for EVERY `x : Vec d`. -/
theorem yukawaSmoothSol_pde {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (x : Vec d) :
    a * (-laplacianR (yukawaSmoothSol d a lam g) x) + lam * yukawaSmoothSol d a lam g x = g x := by
  have hg2d : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hgC : ContDiff ℝ 2 (fun y => (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg2d
  have hcsC : HasCompactSupport (fun y => (g y : ℂ)) := hcs.comp_left Complex.ofReal_zero
  have hg2 : MemLp (fun y => (g y : ℂ)) 2 volume := hgC.continuous.memLp_of_hasCompactSupport hcsC
  have hdom_s : hg2.toLp (fun y => (g y : ℂ)) ∈ (scaledNegLaplacian d a).toPMap.domain := by
    rw [scaledNegLaplacian_domain_eq d ha.ne']
    exact (negLaplacian_apply_contDiff hgC hcsC).1
  have hres_s : (-(lam : ℂ)) ∈ operatorResolventSet (scaledNegLaplacian d a).toPMap := by
    have h := (mem_operatorResolventSet_of_lt_lowerBound (scaledNegLaplacian d a).isSelfAdjoint
      (scaledNegLaplacian_isSemiboundedBelow_zero d ha.le) (neg_lt_zero.mpr hlam)).1
    simpa using h
  have hinv := resolvent_subScalar_apply hres_s ⟨hg2.toLp (fun y => (g y : ℂ)), hdom_s⟩
  have hrhs_ae := yukawaSmoothSol_pde_rhs_ae (lam := lam) ha hg hcs hg2 hdom_s
  have hcoe := shiftedResolvent_scaledNegLaplacian_coe_ae d ha hlam
    ((scaledNegLaplacian d a).toPMap ⟨hg2.toLp (fun y => (g y : ℂ)), hdom_s⟩ -
      (-(lam : ℂ)) • hg2.toLp (fun y => (g y : ℂ)))
  change ((resolvent (scaledNegLaplacian d a).toPMap (-(lam : ℂ)) _ : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume] _ at hcoe
  rw [hinv] at hcoe
  have hreal_ae : (fun y : Vec d =>
      a * (-laplacianR (yukawaSmoothSol d a lam g) y) + lam * yukawaSmoothSol d a lam g y) =ᵐ[volume] g := by
    filter_upwards [hg2.coeFn_toLp, hcoe] with y h1 h2
    have hIeq : ∫ z : Vec d, ((a⁻¹ * yukawaKernel d 2 (lam / a) (y - z) : ℝ) : ℂ) *
          (((scaledNegLaplacian d a).toPMap ⟨hg2.toLp (fun w => (g w : ℂ)), hdom_s⟩ -
            (-(lam : ℂ)) • hg2.toLp (fun w => (g w : ℂ)) : Lp ℂ 2 volume) : Vec d → ℂ) z =
        (((a * (-laplacianR (yukawaSmoothSol d a lam g) y) + lam * yukawaSmoothSol d a lam g y : ℝ)) : ℂ) := by
      calc _ = ∫ z : Vec d, ((scaledYukawaKernel d a lam (y - z) * (a * (-laplacianR g z) + lam * g z) : ℝ) : ℂ) := by
            refine integral_congr_ae ?_
            filter_upwards [hrhs_ae] with z hz
            rw [hz]; unfold scaledYukawaKernel; push_cast; rfl
        _ = _ := by rw [integral_complex_ofReal, yukawaSmoothSol_pde_conv_eq ha hlam hg hcs y]
    have hC : (g y : ℂ) = (((a * (-laplacianR (yukawaSmoothSol d a lam g) y) +
        lam * yukawaSmoothSol d a lam g y : ℝ)) : ℂ) := by
      rw [← h1, h2, hIeq]
    exact (Complex.ofReal_inj.mp hC).symm
  have hcont_lhs : Continuous (fun y : Vec d =>
      a * (-laplacianR (yukawaSmoothSol d a lam g) y) + lam * yukawaSmoothSol d a lam g y) := by
    have hw := yukawaSmoothSol_contDiff ha hlam hg hcs
    exact (continuous_const.mul (continuous_laplacianR (hw.of_le (by simp))).neg).add
      (continuous_const.mul hw.continuous)
  exact congrFun ((hcont_lhs.ae_eq_iff_eq volume hg.continuous).mp hreal_ae) x

/-- Product-rule formula for `laplacianR (χ * w)` when `χ, w ∈ C²(ℝ^d; ℝ)`. -/
lemma laplacianR_mul {d : ℕ} {χ w : Vec d → ℝ} (hχ : ContDiff ℝ 2 χ) (hw : ContDiff ℝ 2 w) (x : Vec d) :
    laplacianR (fun y => χ y * w y) x =
      laplacianR χ x * w x +
        2 * ∑ i : Fin d, fderiv ℝ χ x (stdBasis i) * fderiv ℝ w x (stdBasis i) +
        χ x * laplacianR w x := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have h1 : ∀ (i : Fin d) (y : Vec d),
      fderiv ℝ (fun z => χ z * w z) y (stdBasis i) =
        fderiv ℝ χ y (stdBasis i) * w y + χ y * fderiv ℝ w y (stdBasis i) := fun i y => by
    have hd := (hχ1.differentiable (by simp) y).hasFDerivAt.mul
      (hw1.differentiable (by simp) y).hasFDerivAt
    have happ := congrArg (fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) hd.fderiv
    have hmul : (fun z => χ z * w z) = χ * w := rfl
    rw [hmul]
    simpa [add_apply, smul_apply, smul_eq_mul, mul_comm, add_comm] using happ
  have h2 : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ (fun z => χ z * w z) y (stdBasis i)) x (stdBasis i) =
        fderiv ℝ (fun y => fderiv ℝ χ y (stdBasis i)) x (stdBasis i) * w x +
          2 * (fderiv ℝ χ x (stdBasis i) * fderiv ℝ w x (stdBasis i)) +
          χ x * fderiv ℝ (fun y => fderiv ℝ w y (stdBasis i)) x (stdBasis i) := fun i => by
    have hfun : (fun y => fderiv ℝ (fun z => χ z * w z) y (stdBasis i)) =
        (fun y => fderiv ℝ χ y (stdBasis i)) * w + χ * (fun y => fderiv ℝ w y (stdBasis i)) :=
      funext (h1 i)
    rw [hfun]
    have hdχ : ContDiff ℝ 1 (fun y => fderiv ℝ χ y (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hχ.fderiv_right (m := 1) (by norm_num))
    have hdw : ContDiff ℝ 1 (fun y => fderiv ℝ w y (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have ht1 := ((hdχ.differentiable (by simp) x).hasFDerivAt).mul
      ((hw1.differentiable (by simp) x).hasFDerivAt)
    have ht2 := ((hχ1.differentiable (by simp) x).hasFDerivAt).mul
      ((hdw.differentiable (by simp) x).hasFDerivAt)
    have happ := congrArg (fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (ht1.add ht2).fderiv
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    linarith
  unfold laplacianR
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- Smooth compactly supported radial cutoff `χ_R(x) = radialSmoothCutoff d (R⁻¹ • x)` (`R > 0`). -/
def scaledRadialCutoff (d : ℕ) (R : ℝ) (x : Vec d) : ℝ :=
  radialSmoothCutoff d (R⁻¹ • x)

lemma contDiff_scaledRadialCutoff (d : ℕ) (R : ℝ) : ContDiff ℝ ∞ (scaledRadialCutoff d R) :=
  (contDiff_radialSmoothCutoff d).comp (contDiff_id.const_smul R⁻¹)

lemma hasCompactSupport_scaledRadialCutoff (d : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (scaledRadialCutoff d R) :=
  (hasCompactSupport_radialSmoothCutoff d).comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))

lemma fderiv_scaledRadialCutoff (d : ℕ) (R : ℝ) (x v : Vec d) :
    fderiv ℝ (scaledRadialCutoff d R) x v =
      R⁻¹ * fderiv ℝ (radialSmoothCutoff d) (R⁻¹ • x) v := by
  have h1 : HasFDerivAt (fun y : Vec d => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := (((contDiff_radialSmoothCutoff d).differentiable (by simp) (R⁻¹ • x)).hasFDerivAt).comp x h1
  change fderiv ℝ (radialSmoothCutoff d ∘ fun y : Vec d => R⁻¹ • y) x v = _
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

lemma laplacianR_scaledRadialCutoff (d : ℕ) (R : ℝ) (x : Vec d) :
    laplacianR (scaledRadialCutoff d R) x =
      (R⁻¹) ^ 2 * laplacianR (radialSmoothCutoff d) (R⁻¹ • x) := by
  have hχ2 : ContDiff ℝ 2 (radialSmoothCutoff d) := (contDiff_radialSmoothCutoff d).of_le (by simp)
  unfold laplacianR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (fun y => fderiv ℝ (scaledRadialCutoff d R) y (stdBasis i)) =
      fun y => R⁻¹ * ((fun z => fderiv ℝ (radialSmoothCutoff d) z (stdBasis i)) ∘ fun y => R⁻¹ • y) y :=
    funext fun y => fderiv_scaledRadialCutoff d R y (stdBasis i)
  rw [hfun]
  have hd_cd : ContDiff ℝ 1 (fun z => fderiv ℝ (radialSmoothCutoff d) z (stdBasis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp (hχ2.fderiv_right (m := 1) (by norm_num))
  have h1 : HasFDerivAt (fun y : Vec d => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := ((hd_cd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x h1).const_mul R⁻¹
  have happ := congrArg (fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) h2.fderiv
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at happ
  rw [happ]; ring

/-- Truncated smooth Yukawa approximation `f_n(x) = χ_{n+1}(x) * yukawaSmoothSol d a lam g x`:
belongs to `C_c^∞(ℝ^d; ℝ)`, preserves nonnegativity, converges in `L²` to `yukawaSmoothSol d a lam g`,
and `(a (-Δ) + λ) f_n → g` in `L²(ℝ^d; ℝ)` as `n → ∞`. -/
theorem cutoffYukawaApprox_properties {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
    let w := yukawaSmoothSol d a lam g
    let f : ℕ → Vec d → ℝ := fun n x => scaledRadialCutoff d ((n : ℝ) + 1) x * w x
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
    (∀ n, HasCompactSupport (f n)) ∧
    ((∀ x, 0 ≤ g x) → ∀ n x, 0 ≤ f n x) ∧
    Tendsto (fun n => ∫ x : Vec d, (f n x - w x) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x : Vec d, (a * (-laplacianR (f n) x) + lam * f n x - g x) ^ 2) atTop (𝓝 0) := by
  intro w f
  have hw_cd : ContDiff ℝ ∞ w := yukawaSmoothSol_contDiff ha hlam hg hcs
  have hw2 : MemLp w 2 volume :=
    memLp_yukawaSmoothSol ha hlam (hg.continuous.memLp_of_hasCompactSupport hcs)
  have hdw2 : ∀ i : Fin d, MemLp (fun x => fderiv ℝ w x (stdBasis i)) 2 volume := fun i => by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hfun : (fun x => fderiv ℝ w x (stdBasis i)) =
        yukawaSmoothSol d a lam (fun y => fderiv ℝ g y (stdBasis i)) :=
      funext fun x => fderiv_yukawaSmoothSol ha hlam hg1 hcs x (stdBasis i)
    rw [hfun]
    have hdg_cont : Continuous (fun y => fderiv ℝ g y (stdBasis i)) :=
      (hg1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdg_cs : HasCompactSupport (fun y => fderiv ℝ g y (stdBasis i)) :=
      (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
    exact memLp_yukawaSmoothSol ha hlam (hdg_cont.memLp_of_hasCompactSupport hdg_cs)
  have hf_cd : ∀ n, ContDiff ℝ ∞ (f n) := fun n =>
    (contDiff_scaledRadialCutoff d _).mul hw_cd
  have hf_cs : ∀ n, HasCompactSupport (f n) := fun n =>
    (hasCompactSupport_scaledRadialCutoff d (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mul_right
  have hf_nn : (∀ x, 0 ≤ g x) → ∀ n x, 0 ≤ f n x := fun hgnn n x =>
    mul_nonneg (radialSmoothCutoff_nonneg d _) (yukawaSmoothSol_nonneg ha hgnn x)
  have hlim_L2 : Tendsto (fun n => ∫ x : Vec d, (f n x - w x) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : Vec d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ ^ 2)
      (fun n => ((((hf_cd n).continuous.sub hw_cd.continuous).pow 2)).aestronglyMeasurable)
      hw2.norm.integrable_sq (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      have heq : f n x - w x = (radialSmoothCutoff d (((n : ℝ) + 1)⁻¹ • x) - 1) * w x := by
        dsimp only [f, scaledRadialCutoff]; ring
      rw [heq, mul_pow]
      have h01 := radialSmoothCutoff_nonneg d (((n : ℝ) + 1)⁻¹ • x)
      have hle1 := radialSmoothCutoff_le_one d (((n : ℝ) + 1)⁻¹ • x)
      have hsq : (radialSmoothCutoff d (((n : ℝ) + 1)⁻¹ • x) - 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (w x)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnorm : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 : scaledRadialCutoff d ((n : ℝ) + 1) x = 1 :=
        radialSmoothCutoff_eq_one_of_norm_le_one hnorm
      simp [f, h1]
  have hlim_pde : Tendsto (fun n => ∫ x : Vec d, (a * (-laplacianR (f n) x) + lam * f n x - g x) ^ 2)
      atTop (𝓝 0) := by
    have hχ := contDiff_radialSmoothCutoff d
    have hχ1 : ContDiff ℝ 1 (radialSmoothCutoff d) := hχ.of_le (by simp)
    have hχ2 : ContDiff ℝ 2 (radialSmoothCutoff d) := hχ.of_le (by simp)
    have hχ_cs := hasCompactSupport_radialSmoothCutoff d
    have hM1_ex : ∀ i : Fin d, ∃ M : ℝ, ∀ y : Vec d, |fderiv ℝ (radialSmoothCutoff d) y (stdBasis i)| ≤ M := fun i => by
      have hc : Continuous (fun y => fderiv ℝ (radialSmoothCutoff d) y (stdBasis i)) :=
        (hχ1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hcs' : HasCompactSupport (fun y => fderiv ℝ (radialSmoothCutoff d) y (stdBasis i)) :=
        (hχ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
      obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs'
      exact ⟨M, fun y => by simpa [Real.norm_eq_abs] using hM y⟩
    choose M1 hM1 using hM1_ex
    let M1max : ℝ := ∑ i : Fin d, max (M1 i) 0
    have hM1_le : ∀ i : Fin d, ∀ y : Vec d, |fderiv ℝ (radialSmoothCutoff d) y (stdBasis i)| ≤ M1max := fun i y => by
      have h1 : |fderiv ℝ (radialSmoothCutoff d) y (stdBasis i)| ≤ max (M1 i) 0 :=
        (hM1 i y).trans (le_max_left _ _)
      have h2 : max (M1 i) 0 ≤ ∑ j : Fin d, max (M1 j) 0 :=
        Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ i)
      exact h1.trans h2
    have hM1max_nn : 0 ≤ M1max := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hlapχ_cont : Continuous (laplacianR (radialSmoothCutoff d)) := continuous_laplacianR hχ2
    have hlapχ_cs : HasCompactSupport (laplacianR (radialSmoothCutoff d)) := hasCompactSupport_laplacianR hχ_cs
    obtain ⟨M2raw, hM2raw⟩ := hlapχ_cont.bounded_above_of_compact_support hlapχ_cs
    let M2 : ℝ := max M2raw 0
    have hM2 : ∀ y : Vec d, |laplacianR (radialSmoothCutoff d) y| ≤ M2 := fun y =>
      (show |laplacianR (radialSmoothCutoff d) y| ≤ M2raw by simpa [Real.norm_eq_abs] using hM2raw y).trans
        (le_max_left _ _)
    have hM2_nn : 0 ≤ M2 := le_max_right _ _
    have hdiff_eq : ∀ n x,
        a * (-laplacianR (f n) x) + lam * f n x - g x =
          (scaledRadialCutoff d ((n : ℝ) + 1) x - 1) * g x -
            a * (laplacianR (scaledRadialCutoff d ((n : ℝ) + 1)) x * w x) -
            2 * a * ∑ i : Fin d, fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) *
              fderiv ℝ w x (stdBasis i) := fun n x => by
      have hχR2 : ContDiff ℝ 2 (scaledRadialCutoff d ((n : ℝ) + 1)) :=
        (contDiff_scaledRadialCutoff d _).of_le (by simp)
      have hw2_cd : ContDiff ℝ 2 w := hw_cd.of_le (by simp)
      have hL := laplacianR_mul hχR2 hw2_cd x
      have hpde := congrArg (scaledRadialCutoff d ((n : ℝ) + 1) x * ·) (yukawaSmoothSol_pde ha hlam hg hcs x)
      dsimp only [f]
      rw [hL]
      linarith
    have h0 : (0 : ℝ) = ∫ _x : Vec d, (0 : ℝ) := by simp
    rw [h0]
    let dom : Vec d → ℝ := fun x =>
      3 * (g x) ^ 2 + 3 * (a * M2 * w x) ^ 2 +
        3 * (2 * a * M1max) ^ 2 * (d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2
    have hdom_int : Integrable dom volume := by
      have hg2 : Integrable (fun x => (g x) ^ 2) volume := by
        simpa [Real.norm_eq_abs, sq_abs] using (hg.continuous.memLp_of_hasCompactSupport hcs).norm.integrable_sq
      have hw2_int : Integrable (fun x => (w x) ^ 2) volume := by
        simpa [Real.norm_eq_abs, sq_abs] using hw2.norm.integrable_sq
      have hdw_int : Integrable (fun x => ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2) volume :=
        integrable_finsetSum Finset.univ fun i _ => by
          simpa [Real.norm_eq_abs, sq_abs] using (hdw2 i).norm.integrable_sq
      have ht2 : Integrable (fun x => 3 * (a * M2 * w x) ^ 2) volume := by
        have : (fun x => 3 * (a * M2 * w x) ^ 2) = fun x => (3 * (a * M2) ^ 2) * (w x) ^ 2 := by
          ext x; ring
        rw [this]; exact hw2_int.const_mul _
      exact ((hg2.const_mul 3).add ht2).add (hdw_int.const_mul _)
    refine tendsto_integral_of_dominated_convergence dom
      (fun n => by
        have hlap_cont : Continuous (laplacianR (f n)) := continuous_laplacianR ((hf_cd n).of_le (by simp))
        exact (((continuous_const.mul hlap_cont.neg).add (continuous_const.mul (hf_cd n).continuous)).sub
          hg.continuous).pow 2 |>.aestronglyMeasurable)
      hdom_int (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), hdiff_eq n x]
      set t1 := (scaledRadialCutoff d ((n : ℝ) + 1) x - 1) * g x
      set t2 := -(a * (laplacianR (scaledRadialCutoff d ((n : ℝ) + 1)) x * w x))
      set t3 := -(2 * a * ∑ i : Fin d, fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) *
        fderiv ℝ w x (stdBasis i))
      have h3sq : (t1 + t2 + t3) ^ 2 ≤ 3 * t1 ^ 2 + 3 * t2 ^ 2 + 3 * t3 ^ 2 := by
        nlinarith [sq_nonneg (t1 - t2), sq_nonneg (t2 - t3), sq_nonneg (t3 - t1)]
      have hRge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hRinv_le1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRge1
      have hRinv_nn : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      have ht1 : t1 ^ 2 ≤ (g x) ^ 2 := by
        dsimp only [t1, scaledRadialCutoff]
        rw [mul_pow]
        have h01 := radialSmoothCutoff_nonneg d (((n : ℝ) + 1)⁻¹ • x)
        have hle1 := radialSmoothCutoff_le_one d (((n : ℝ) + 1)⁻¹ • x)
        have hsq : (radialSmoothCutoff d (((n : ℝ) + 1)⁻¹ • x) - 1) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (g x)]
      have ht2 : t2 ^ 2 ≤ (a * M2 * w x) ^ 2 := by
        dsimp only [t2]
        rw [neg_sq, laplacianR_scaledRadialCutoff]
        have hlap_bd : |(((n : ℝ) + 1)⁻¹) ^ 2 * laplacianR (radialSmoothCutoff d) (((n : ℝ) + 1)⁻¹ • x)| ≤ M2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hsq1 : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by nlinarith
          calc _ ≤ 1 * M2 := mul_le_mul hsq1 (hM2 _) (abs_nonneg _) zero_le_one
            _ = M2 := one_mul _
        have habs : |a * ((((n : ℝ) + 1)⁻¹) ^ 2 * laplacianR (radialSmoothCutoff d) (((n : ℝ) + 1)⁻¹ • x) * w x)| ≤
            a * M2 * |w x| := by
          rw [abs_mul, abs_mul, abs_of_pos ha, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlap_bd (abs_nonneg _)) ha.le
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs, mul_pow] using hsq
      have ht3 : t3 ^ 2 ≤ (2 * a * M1max) ^ 2 * (d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2 := by
        dsimp only [t3]
        rw [neg_sq, mul_pow]
        have hsum_bd : |∑ i : Fin d, fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) *
            fderiv ℝ w x (stdBasis i)| ≤ M1max * ∑ i : Fin d, |fderiv ℝ w x (stdBasis i)| := by
          calc |∑ i : Fin d, _| ≤ ∑ i : Fin d, |fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) *
                fderiv ℝ w x (stdBasis i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin d, M1max * |fderiv ℝ w x (stdBasis i)| := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [fderiv_scaledRadialCutoff, abs_mul, abs_mul, abs_of_nonneg hRinv_nn]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                calc ((n : ℝ) + 1)⁻¹ * |fderiv ℝ (radialSmoothCutoff d) (((n : ℝ) + 1)⁻¹ • x) (stdBasis i)|
                    ≤ 1 * M1max := mul_le_mul hRinv_le1 (hM1_le i _) (abs_nonneg _) zero_le_one
                  _ = M1max := one_mul _
            _ = M1max * ∑ i : Fin d, |fderiv ℝ w x (stdBasis i)| := (Finset.mul_sum _ _ _).symm
        have hcs_sum : (∑ i : Fin d, |fderiv ℝ w x (stdBasis i)|) ^ 2 ≤
            (d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
            (fun _ => (1 : ℝ)) (fun i => |fderiv ℝ w x (stdBasis i)|)
          simpa [sq_abs] using h
        have hsq1 : (∑ i : Fin d, fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) *
            fderiv ℝ w x (stdBasis i)) ^ 2 ≤
            M1max ^ 2 * ((d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2) := by
          rw [← sq_abs]
          calc _ ≤ (M1max * ∑ i : Fin d, |fderiv ℝ w x (stdBasis i)|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hsum_bd 2
            _ = M1max ^ 2 * (∑ i : Fin d, |fderiv ℝ w x (stdBasis i)|) ^ 2 := mul_pow _ _ 2
            _ ≤ M1max ^ 2 * ((d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
        calc (2 * a) ^ 2 * (∑ i : Fin d, _) ^ 2
            ≤ (2 * a) ^ 2 * (M1max ^ 2 * ((d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
          _ = (2 * a * M1max) ^ 2 * (d : ℝ) * ∑ i : Fin d, (fderiv ℝ w x (stdBasis i)) ^ 2 := by ring
      have heq3 : (scaledRadialCutoff d ((n : ℝ) + 1) x - 1) * g x -
            a * (laplacianR (scaledRadialCutoff d ((n : ℝ) + 1)) x * w x) -
            2 * a * ∑ i : Fin d, fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) *
              fderiv ℝ w x (stdBasis i) = t1 + t2 + t3 := by
        dsimp only [t1, t2, t3]; ring
      rw [heq3]
      dsimp only [dom]
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖ + 1)] with n hn
      have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : ‖((n : ℝ) + 1)⁻¹ • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 : scaledRadialCutoff d ((n : ℝ) + 1) x = 1 :=
        radialSmoothCutoff_eq_one_of_norm_le_one hlt.le
      have hev : scaledRadialCutoff d ((n : ℝ) + 1) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        have hopen : IsOpen {y : Vec d | ‖((n : ℝ) + 1)⁻¹ • y‖ < 1} :=
          isOpen_lt ((continuous_const_smul _).norm) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with y hy
        exact radialSmoothCutoff_eq_one_of_norm_le_one (le_of_lt hy)
      have hfd0 : ∀ i : Fin d, fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) x (stdBasis i) = 0 := fun i => by
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
      have hlap0 : laplacianR (scaledRadialCutoff d ((n : ℝ) + 1)) x = 0 := by
        unfold laplacianR
        refine Finset.sum_eq_zero fun i _ => ?_
        have hopen : IsOpen {y : Vec d | ‖((n : ℝ) + 1)⁻¹ • y‖ < 1} :=
          isOpen_lt ((continuous_const_smul _).norm) continuous_const
        have hev_fd : (fun y => fderiv ℝ (scaledRadialCutoff d ((n : ℝ) + 1)) y (stdBasis i)) =ᶠ[𝓝 x]
            fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hlt] with y hy
          have hevy : scaledRadialCutoff d ((n : ℝ) + 1) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [hopen.mem_nhds hy] with z hz
            exact radialSmoothCutoff_eq_one_of_norm_le_one (le_of_lt hz)
          rw [hevy.fderiv_eq, fderiv_const_apply]; rfl
        rw [hev_fd.fderiv_eq, fderiv_const_apply]; rfl
      rw [hdiff_eq n x, h1, hlap0]
      simp [hfd0]
  exact ⟨hf_cd, hf_cs, hf_nn, hlim_L2, hlim_pde⟩

/-- `C_c^∞(ℝ^d; ℂ)` (`smoothCompactLp d`) is an operator core of `negLaplacian d`. -/
theorem negLaplacian_hasCore_smoothCompactLp (d : ℕ) :
    (negLaplacian d).toPMap.HasCore (smoothCompactLp d) := by
  refine hasCore_of_dense_range_add_one (negLaplacian_isSemiboundedBelow d)
    (smoothCompactLp_le_negLaplacian_domain d) ?_
  let R : Submodule ℂ (Lp ℂ 2 (volume : Measure (Vec d))) :=
    Submodule.span ℂ { v | ∃ x : smoothCompactLp d,
      (negLaplacian d).toPMap ⟨x.1, smoothCompactLp_le_negLaplacian_domain d x.2⟩ + x.1 = v }
  have hsub_eq : { v | ∃ x : smoothCompactLp d,
      (negLaplacian d).toPMap ⟨x.1, smoothCompactLp_le_negLaplacian_domain d x.2⟩ + x.1 = v } =
      (R : Set (Lp ℂ 2 (volume : Measure (Vec d)))) := by
    refine Set.Subset.antisymm (Submodule.subset_span) ?_
    intro v hv
    refine Submodule.span_induction (fun _ h => h) ?_ ?_ ?_ hv
    · refine ⟨0, ?_⟩
      change (negLaplacian d).toPMap 0 + 0 = 0
      rw [LinearPMap.map_zero, add_zero]
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      refine ⟨x + y, ?_⟩
      change (negLaplacian d).toPMap (⟨x.1, smoothCompactLp_le_negLaplacian_domain d x.2⟩ +
          ⟨y.1, smoothCompactLp_le_negLaplacian_domain d y.2⟩) + (x.1 + y.1) = _
      rw [(negLaplacian d).toPMap.map_add]; abel
    · rintro c _ _ ⟨x, rfl⟩
      refine ⟨c • x, ?_⟩
      change (negLaplacian d).toPMap (c • ⟨x.1, smoothCompactLp_le_negLaplacian_domain d x.2⟩) + c • x.1 = _
      rw [(negLaplacian d).toPMap.map_smul, smul_add]
  rw [hsub_eq, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : R.topologicalClosure = ⊤ by rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have hwo : ∀ (u : Vec d → ℂ) (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u),
      ⟪w, (negLaplacian d).toPMap ⟨(hu.continuous.memLp_of_hasCompactSupport hcs).toLp u,
        (negLaplacian_apply_contDiff (hu.of_le (by simp)) hcs).1⟩ +
        (hu.continuous.memLp_of_hasCompactSupport hcs).toLp u⟫_ℂ = 0 := fun u hu hcs =>
    (Submodule.mem_orthogonal' R w).mp hw _ (Submodule.subset_span ⟨⟨_, u, hu, hcs, rfl⟩, rfl⟩)
  -- For any real `g ∈ C_c^∞(ℝ^d; ℝ)`, `(-Δ + 1) f_n → g` in `L²`, hence `∫ g * conj(w) = 0`!
  have horth_g : ∀ (g : Vec d → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x : Vec d, g x • (starRingEnd ℂ) ((w : Vec d → ℂ) x) = 0 := fun g hg hcs => by
    obtain ⟨hf_cd, hf_cs, _, _, hlim_pde⟩ := cutoffYukawaApprox_properties (a := 1) (lam := 1)
      zero_lt_one zero_lt_one hg hcs
    set f : ℕ → Vec d → ℝ := fun n x => scaledRadialCutoff d ((n : ℝ) + 1) x * yukawaSmoothSol d 1 1 g x
    have hg_mem : MemLp (fun x => (g x : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp hg.continuous).memLp_of_hasCompactSupport
        (hcs.comp_left Complex.ofReal_zero)
    have hinner_zero : ∀ n : ℕ,
        ∫ x : Vec d, (((-laplacianR (f n) x + f n x : ℝ) : ℂ)) * (starRingEnd ℂ) ((w : Vec d → ℂ) x) = 0 := by
      intro n
      have hfnC_cd : ContDiff ℝ ∞ (fun x => (f n x : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hf_cd n)
      have hfnC_cs : HasCompactSupport (fun x => (f n x : ℂ)) :=
        (hf_cs n).comp_left Complex.ofReal_zero
      have h0 := hwo (fun x => (f n x : ℂ)) hfnC_cd hfnC_cs
      obtain ⟨hdom_n, hlap_n⟩ := negLaplacian_apply_contDiff (hfnC_cd.of_le (by simp)) hfnC_cs
      let hfn_lp : MemLp (fun x => (f n x : ℂ)) 2 (volume : Measure (Vec d)) :=
        hfnC_cd.continuous.memLp_of_hasCompactSupport hfnC_cs
      let hlap_lp : MemLp (fun x => -laplacianC (fun z => (f n z : ℂ)) x) 2 (volume : Measure (Vec d)) :=
        ((Complex.continuous_ofReal.comp (continuous_laplacianR ((hf_cd n).of_le (by simp))).neg).memLp_of_hasCompactSupport
          ((hasCompactSupport_laplacianR (hf_cs n)).neg.comp_left Complex.ofReal_zero)).ae_eq
          (Eventually.of_forall fun x => by simp [laplacianC_ofReal ((hf_cd n).of_le (by simp)) x])
      have htoLp_eq : ∀ (h1 h2 : MemLp (fun x => -laplacianC (fun z => (f n z : ℂ)) x) 2 (volume : Measure (Vec d))),
          h1.toLp _ = h2.toLp _ := fun _ _ => rfl
      rw [hlap_n, htoLp_eq _ hlap_lp, L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (hlap_lp.toLp _) (hfn_lp.toLp _),
        hlap_lp.coeFn_toLp, hfn_lp.coeFn_toLp] with x h1 h2 h3
      simp only [Pi.add_apply] at h1
      rw [RCLike.inner_apply, h1, h2, h3, laplacianC_ofReal ((hf_cd n).of_le (by simp)) x]
      push_cast; ring
    have hlim_int : Tendsto (fun n : ℕ =>
        ∫ x : Vec d, (((-laplacianR (f n) x + f n x : ℝ) : ℂ)) * (starRingEnd ℂ) ((w : Vec d → ℂ) x))
        atTop (𝓝 (∫ x : Vec d, g x • (starRingEnd ℂ) ((w : Vec d → ℂ) x))) := by
      have hfn_mem : ∀ n : ℕ, MemLp (fun x => ((-laplacianR (f n) x + f n x : ℝ) : ℂ)) 2 volume := fun n => by
        have hlap_cont : Continuous (laplacianR (f n)) := continuous_laplacianR ((hf_cd n).of_le (by simp))
        have hlap_cs : HasCompactSupport (laplacianR (f n)) := hasCompactSupport_laplacianR (hf_cs n)
        exact (Complex.continuous_ofReal.comp (hlap_cont.neg.add (hf_cd n).continuous)).memLp_of_hasCompactSupport
          ((hlap_cs.neg.add (hf_cs n)).comp_left Complex.ofReal_zero)
      have hLp_lim : Tendsto (fun n : ℕ => (hfn_mem n).toLp _) atTop (𝓝 (hg_mem.toLp _)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq_eq : ∀ n : ℕ, ‖(hfn_mem n).toLp _ - hg_mem.toLp _‖ ^ 2 =
            ∫ x : Vec d, (1 * (-laplacianR (f n) x) + 1 * f n x - g x) ^ 2 := fun n => by
          rw [DirectIntegral.norm_sq_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hfn_mem n).toLp _) (hg_mem.toLp _),
            (hfn_mem n).coeFn_toLp, hg_mem.coeFn_toLp] with x h1 h2 h3
          simp only [Pi.sub_apply] at h1
          rw [h1, h2, h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          ring
        have hsq_lim : Tendsto (fun n : ℕ => ‖(hfn_mem n).toLp _ - hg_mem.toLp _‖ ^ 2) atTop (𝓝 0) := by
          simp_rw [hsq_eq]; exact hlim_pde
        simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
      have hinner_lim : Tendsto (fun n : ℕ => ⟪w, (hfn_mem n).toLp _⟫_ℂ)
          atTop (𝓝 ⟪w, hg_mem.toLp _⟫_ℂ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hLp_lim
      have hL_eq : ∀ n : ℕ, ⟪w, (hfn_mem n).toLp _⟫_ℂ =
          ∫ x : Vec d, (((-laplacianR (f n) x + f n x : ℝ) : ℂ)) * (starRingEnd ℂ) ((w : Vec d → ℂ) x) := fun n => by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hfn_mem n).coeFn_toLp] with x hx
        rw [RCLike.inner_apply, hx]
      have hR_eq : ⟪w, hg_mem.toLp _⟫_ℂ =
          ∫ x : Vec d, g x • (starRingEnd ℂ) ((w : Vec d → ℂ) x) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, hx, Complex.real_smul]
      rw [hR_eq] at hinner_lim
      exact hinner_lim.congr hL_eq
    exact tendsto_nhds_unique (hlim_int.congr hinner_zero) tendsto_const_nhds
  -- `conj(w)` is locally integrable (since `w ∈ L²`), so `ae_eq_zero_of_integral_contDiff_smul_eq_zero` gives `w = 0`!
  have hw_loc : LocallyIntegrable (fun x : Vec d => (starRingEnd ℂ) ((w : Vec d → ℂ) x)) volume := by
    have hw_mem : MemLp (fun x : Vec d => (starRingEnd ℂ) ((w : Vec d → ℂ) x)) 2 volume :=
      (Lp.memLp w).norm.mono'
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
        (Eventually.of_forall fun x => by simp)
    exact hw_mem.locallyIntegrable one_le_two
  have hzero_ae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_loc horth_g
  apply Lp.ext
  filter_upwards [hzero_ae, Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with x hx h0
  rw [h0]
  have := congrArg (starRingEnd ℂ) hx
  simpa using this

/-! ### 5. Free Combined Operator `a (-Δ ⊗ I_K) + b (I ⊗ T)` and Smooth Tensor Core -/

/-- Self-adjoint operator `b • T + r • I` for `b > 0`, `r : ℝ`, and `T : SelfAdjointOperator K`. -/
def smulAddScalarOp (T : SelfAdjointOperator K) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    SelfAdjointOperator K where
  toPMap := ((b : ℂ) • T.toPMap).subScalar (-(r : ℂ))
  isSelfAdjoint := by
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hsym : (((b : ℂ) • T.toPMap).subScalar (-(r : ℂ))).IsSymmetric := by
      intro x y
      change ⟪(b : ℂ) • T.toPMap x - (-(r : ℂ)) • (x : K), (y : K)⟫_ℂ =
        ⟪(x : K), (b : ℂ) • T.toPMap y - (-(r : ℂ)) • (y : K)⟫_ℂ
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, map_neg, Complex.conj_ofReal,
        T.isSymmetric x y]
    refine isSelfAdjoint_of_range_subScalar_pm_I hsym (μ := 1) one_ne_zero ?_ ?_
    · rw [Submodule.eq_top_iff']
      intro y
      have hz : ((Complex.I - (r : ℂ)) / (b : ℂ)) ∈ operatorResolventSet T.toPMap := by
        refine (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint ?_).1
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
        simp [hb.ne']
      let x := resolvent T.toPMap ((Complex.I - (r : ℂ)) / (b : ℂ)) (((b⁻¹ : ℝ) : ℂ) • y)
      have hx : x ∈ T.toPMap.domain := resolvent_mem_domain hz _
      refine ⟨⟨x, hx⟩, ?_⟩
      have hspec := subScalar_resolvent_apply hz (((b⁻¹ : ℝ) : ℂ) • y)
      change ((b : ℂ) • T.toPMap ⟨x, hx⟩ - (-(r : ℂ)) • x) - (((1 : ℝ) : ℂ) * Complex.I) • x = y
      have hrew : ((b : ℂ) • T.toPMap ⟨x, hx⟩ - (-(r : ℂ)) • x) - (((1 : ℝ) : ℂ) * Complex.I) • x =
          (b : ℂ) • (T.toPMap ⟨x, hx⟩ - ((Complex.I - (r : ℂ)) / (b : ℂ)) • x) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hbC, sub_smul]
        simp only [Complex.ofReal_one, one_mul, neg_smul, sub_neg_eq_add]
        abel
      rw [hrew, hspec, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_smul]
    · rw [Submodule.eq_top_iff']
      intro y
      have hz : ((-Complex.I - (r : ℂ)) / (b : ℂ)) ∈ operatorResolventSet T.toPMap := by
        refine (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint ?_).1
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
        simp [hb.ne']
      let x := resolvent T.toPMap ((-Complex.I - (r : ℂ)) / (b : ℂ)) (((b⁻¹ : ℝ) : ℂ) • y)
      have hx : x ∈ T.toPMap.domain := resolvent_mem_domain hz _
      refine ⟨⟨x, hx⟩, ?_⟩
      have hspec := subScalar_resolvent_apply hz (((b⁻¹ : ℝ) : ℂ) • y)
      change ((b : ℂ) • T.toPMap ⟨x, hx⟩ - (-(r : ℂ)) • x) - (-(((1 : ℝ) : ℂ) * Complex.I)) • x = y
      have hrew : ((b : ℂ) • T.toPMap ⟨x, hx⟩ - (-(r : ℂ)) • x) - (-(((1 : ℝ) : ℂ) * Complex.I)) • x =
          (b : ℂ) • (T.toPMap ⟨x, hx⟩ - ((-Complex.I - (r : ℂ)) / (b : ℂ)) • x) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hbC, sub_smul]
        simp only [Complex.ofReal_one, one_mul, neg_smul, sub_neg_eq_add]
        abel
      rw [hrew, hspec, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_smul]

lemma smulAddScalarOp_domain (T : SelfAdjointOperator K) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    (smulAddScalarOp T hb r).toPMap.domain = T.toPMap.domain := rfl

lemma smulAddScalarOp_apply (T : SelfAdjointOperator K) {b : ℝ} (hb : 0 < b) (r : ℝ)
    (v : (smulAddScalarOp T hb r).toPMap.domain) :
    (smulAddScalarOp T hb r).toPMap v = (b : ℂ) • T.toPMap ⟨v.1, v.2⟩ + (r : ℂ) • (v : K) := by
  change (b : ℂ) • T.toPMap ⟨v.1, v.2⟩ - (-(r : ℂ)) • (v : K) = _
  rw [neg_smul, sub_neg_eq_add]

lemma smulAddScalarOp_isSemiboundedBelow (T : SelfAdjointOperator K)
    {b : ℝ} (hb : 0 < b) (r : ℝ) {m : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) :
    (smulAddScalarOp T hb r).toPMap.IsSemiboundedBelow (b * m + r) := by
  refine ⟨(smulAddScalarOp T hb r).isSymmetric, fun v => ?_⟩
  rw [smulAddScalarOp_apply T hb r v, inner_add_right, inner_smul_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, inner_self_re_sq]
  have hv := hm.2 ⟨v.1, v.2⟩
  nlinarith

lemma resolvent_smulAddScalarOp (T : SelfAdjointOperator K)
    {b : ℝ} (hb : 0 < b) (r : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    resolvent (smulAddScalarOp T hb r).toPMap w =
      ((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hz : ((w - (r : ℂ)) / (b : ℂ)) ∈ operatorResolventSet T.toPMap := by
    refine (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint ?_).1
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
    simp [hw, hb.ne']
  refine resolvent_eq_of_spec (fun y => ?_) (fun x => ?_)
  · have hmem : resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y ∈ T.toPMap.domain :=
      resolvent_mem_domain hz y
    have hsm : ((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y ∈
        (smulAddScalarOp T hb r).toPMap.domain := Submodule.smul_mem _ _ hmem
    refine ⟨hsm, ?_⟩
    change (smulAddScalarOp T hb r).toPMap ⟨((b⁻¹ : ℝ) : ℂ) • _, hsm⟩ -
      w • (((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y) = y
    rw [smulAddScalarOp_apply T hb r ⟨_, hsm⟩]
    have hsmT : T.toPMap ⟨((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y, hsm⟩ =
        ((b⁻¹ : ℝ) : ℂ) • T.toPMap ⟨resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y, hmem⟩ :=
      T.toPMap.map_smul ((b⁻¹ : ℝ) : ℂ) ⟨_, hmem⟩
    rw [hsmT, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_smul]
    have hspec := subScalar_resolvent_apply hz y
    have hcoeff : (r : ℂ) * ((b⁻¹ : ℝ) : ℂ) - w * ((b⁻¹ : ℝ) : ℂ) = -((w - (r : ℂ)) / (b : ℂ)) := by
      push_cast; field_simp [hbC]; ring
    have hrew : T.toPMap ⟨_, hmem⟩ + (r : ℂ) • (((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y) -
        w • (((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y) =
        T.toPMap ⟨_, hmem⟩ - ((w - (r : ℂ)) / (b : ℂ)) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ)) y := by
      rw [smul_smul, smul_smul, add_sub_assoc, ← sub_smul, hcoeff, neg_smul, ← sub_eq_add_neg]
    rw [hrew]
    exact hspec
  · have hrew : (smulAddScalarOp T hb r).toPMap x - w • (x : K) =
        (b : ℂ) • (T.toPMap ⟨x.1, x.2⟩ - ((w - (r : ℂ)) / (b : ℂ)) • (x : K)) := by
      rw [smulAddScalarOp_apply T hb r x, smul_sub, smul_smul, mul_div_cancel₀ _ hbC, sub_smul]
      abel
    change ((b⁻¹ : ℝ) : ℂ) • resolvent T.toPMap ((w - (r : ℂ)) / (b : ℂ))
      ((smulAddScalarOp T hb r).toPMap x - w • (x : K)) = (x : K)
    rw [hrew, map_smul, resolvent_subScalar_apply hz ⟨x.1, x.2⟩, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hb.ne', Complex.ofReal_one, one_smul]

/-- Momentum-space free combined direct-integral operator `P ↦ a ‖P‖² I + b T`. -/
def freeCombinedMomOp (d : ℕ) {a b : ℝ} (hb : 0 < b) (T : SelfAdjointOperator K) :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  have hmeas_w : ∀ (w : ℂ), w.im ≠ 0 →
      IsStronglyMeasurableFamily (volume : Measure (Vec d))
        (fun P : Vec d => resolvent (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap w) := fun w hw v => by
    have hres_eq : (fun P : Vec d => resolvent (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap w v) =
        fun P : Vec d => ((b⁻¹ : ℝ) : ℂ) •
          resolvent T.toPMap ((w - ((a * ‖P‖ ^ 2 : ℝ) : ℂ)) / (b : ℂ)) v := by
      ext P
      rw [resolvent_smulAddScalarOp T hb (a * ‖P‖ ^ 2) hw]
      rfl
    rw [hres_eq]
    let z : Vec d → ℂ := fun P => (w - ((a * ‖P‖ ^ 2 : ℝ) : ℂ)) / (b : ℂ)
    have hz_cont : Continuous z := by
      dsimp only [z]
      fun_prop
    have hz_mem : ∀ P : Vec d, z P ∈ operatorResolventSet T.toPMap ∧
        ‖resolvent T.toPMap (z P)‖ ≤ b / |w.im| := fun P => by
      have him : (z P).im = w.im * b⁻¹ := by
        dsimp only [z]
        have hsub : (w - ((a * ‖P‖ ^ 2 : ℝ) : ℂ)).im = w.im := by
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, hsub,
          Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
      have hne : (z P).im ≠ 0 := by rw [him]; exact mul_ne_zero hw (inv_ne_zero hb.ne')
      have h := mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint hne
      refine ⟨h.1, h.2.trans_eq ?_⟩
      rw [him, abs_mul, abs_of_pos (inv_pos.mpr hb), mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
    let M : ℝ := b / |w.im|
    have hM_nn : 0 ≤ M := div_nonneg hb.le (abs_nonneg _)
    have hR_cont : Continuous (fun P : Vec d => resolvent T.toPMap (z P) v) := by
      rw [continuous_iff_continuousAt]
      intro P₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      by_cases hv : ‖v‖ = 0
      · refine ⟨1, zero_lt_one, fun P _ => ?_⟩
        have hv0 : v = 0 := norm_eq_zero.mp hv
        simpa [hv0] using hε
      · have hdz : ContinuousAt z P₀ := hz_cont.continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdz (ε / (M ^ 2 * ‖v‖ + 1)) (by positivity)
        refine ⟨δ, hδ_pos, fun P hP => ?_⟩
        rw [dist_eq_norm]
        have hfirst := resolvent_sub_resolvent (hz_mem P).1 (hz_mem P₀).1
        have happ := congrArg (fun L : K →L[ℂ] K => L v) hfirst
        simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at happ
        rw [happ, norm_smul]
        calc ‖z P - z P₀‖ * ‖resolvent T.toPMap (z P) (resolvent T.toPMap (z P₀) v)‖
            ≤ ‖z P - z P₀‖ * (‖resolvent T.toPMap (z P)‖ * (‖resolvent T.toPMap (z P₀)‖ * ‖v‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ ≤ ‖z P - z P₀‖ * (M * (M * ‖v‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact mul_le_mul (hz_mem P).2
                (mul_le_mul_of_nonneg_right (hz_mem P₀).2 (norm_nonneg v))
                (mul_nonneg (norm_nonneg _) (norm_nonneg v)) hM_nn
          _ = dist (z P) (z P₀) * (M ^ 2 * ‖v‖) := by rw [dist_eq_norm]; ring
          _ < (ε / (M ^ 2 * ‖v‖ + 1)) * (M ^ 2 * ‖v‖ + 1) := by
              have hlt1 := hδ hP
              have hlt2 : M ^ 2 * ‖v‖ < M ^ 2 * ‖v‖ + 1 := lt_add_one _
              exact mul_lt_mul'' hlt1 hlt2 dist_nonneg (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
    exact (continuous_const.smul hR_cont).aestronglyMeasurable
  directIntegralOp (volume : Measure (Vec d))
    (fun P : Vec d => smulAddScalarOp T hb (a * ‖P‖ ^ 2))
    ⟨hmeas_w Complex.I (by simp), hmeas_w (-Complex.I) (by simp)⟩

/-- Free combined self-adjoint Hamiltonian `a (-Δ ⊗ I_K) + b (I ⊗ T)` on `L²(ℝ^d; K)`. -/
def freeCombinedOp (d : ℕ) {a b : ℝ} (hb : 0 < b) (T : SelfAdjointOperator K) :
    SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d))) :=
  (freeCombinedMomOp d (a := a) hb T).conjUnitary (physFourierVecₗᵢ d K).symm

lemma freeCombinedOp_isSemiboundedBelow_zero (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    (freeCombinedOp d (a := a) hb T).toPMap.IsSemiboundedBelow 0 := by
  refine conjUnitary_isSemiboundedBelow (physFourierVecₗᵢ d K).symm ?_
  dsimp only [freeCombinedMomOp]
  refine directIntegralOp_isSemiboundedBelow _ _ (Eventually.of_forall fun P => ?_)
  have h1 := smulAddScalarOp_isSemiboundedBelow T hb (a * ‖P‖ ^ 2) hT0
  refine ⟨h1.1, fun v => ?_⟩
  have hv := h1.2 v
  have hnn : 0 ≤ (b * 0 + a * ‖P‖ ^ 2) * ‖(v : K)‖ ^ 2 := by positivity
  linarith

/-- Exact intersection domain identity: for `a, b > 0` and `T ≥ 0`,
`D(a (-Δ ⊗ I_K) + b (I ⊗ T)) = D(-Δ ⊗ I_K) ∩ D(I ⊗ T)`. -/
theorem freeCombinedOp_domain_eq (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    (freeCombinedOp d (a := a) hb T).toPMap.domain =
      (negLaplacianVec d K).toPMap.domain ⊓ (liftConstOp d T).toPMap.domain := by
  classical
  -- First prove in momentum space: `D(freeCombinedMomOp) = D(momSqMultOpVec) ⊓ D(liftConstOp)`
  have hmom : (freeCombinedMomOp d (a := a) hb T).toPMap.domain =
      (momSqMultOpVec d K).toPMap.domain ⊓ (liftConstOp d T).toPMap.domain := by
    ext Φ
    constructor
    · rintro ⟨hae, hmem⟩
      -- Positivity of cross-term: `‖b T v + (a ‖P‖²) v‖² ≥ b² ‖T v‖² + (a ‖P‖²)² ‖v‖²`!
      have hcross : ∀ (P : Vec d) (v : K) (hv : v ∈ T.toPMap.domain),
          b ^ 2 * ‖T.toPMap ⟨v, hv⟩‖ ^ 2 + (a * ‖P‖ ^ 2) ^ 2 * ‖v‖ ^ 2 ≤
            ‖(b : ℂ) • T.toPMap ⟨v, hv⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • v‖ ^ 2 := fun P v hv => by
        rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hb.le, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have hre : RCLike.re ((b : ℂ) * (((a * ‖P‖ ^ 2 : ℝ) : ℂ) * ⟪T.toPMap ⟨v, hv⟩, v⟫_ℂ)) =
            b * (a * ‖P‖ ^ 2) * (⟪v, T.toPMap ⟨v, hv⟩⟫_ℂ).re := by
          rw [← mul_assoc, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
            ← inner_conj_symm, Complex.conj_re]
        rw [hre]
        have hTv : 0 ≤ (⟪v, T.toPMap ⟨v, hv⟩⟫_ℂ).re := by simpa using hT0.2 ⟨v, hv⟩
        have hprod_nn : 0 ≤ 2 * (b * (a * ‖P‖ ^ 2) * (⟪v, T.toPMap ⟨v, hv⟩⟫_ℂ).re) := by positivity
        linarith
      have hdom1 : Φ ∈ (momSqMultOpVec d K).toPMap.domain := by
        dsimp only [momSqMultOpVec]
        rw [mem_scalarMultOpVec_domain_iff]
        have hmeas : AEStronglyMeasurable
            (fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P) volume :=
          (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.smul
            (Lp.aestronglyMeasurable Φ)
        refine (hmem.norm.const_mul a⁻¹).mono' hmeas ?_
        filter_upwards [hae] with P hP
        have hP' : (Φ : Vec d → K) P ∈ T.toPMap.domain := hP
        have hP_sm : (Φ : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain := hP
        have hc := hcross P ((Φ : Vec d → K) P) hP'
        have hval : (if h : (Φ : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain
            then (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap ⟨(Φ : Vec d → K) P, h⟩ else 0) =
            (b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P := by
          simp only [hP_sm, ↓reduceDIte]
          exact smulAddScalarOp_apply T hb (a * ‖P‖ ^ 2) ⟨(Φ : Vec d → K) P, hP_sm⟩
        rw [hval, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖P‖)]
        have hsq_le : (a * ‖P‖ ^ 2 * ‖(Φ : Vec d → K) P‖) ^ 2 ≤
            ‖(b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P‖ ^ 2 := by
          rw [mul_pow]
          nlinarith [sq_nonneg (b * ‖T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩‖)]
        have hlin : a * ‖P‖ ^ 2 * ‖(Φ : Vec d → K) P‖ ≤
            ‖(b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P‖ := by
          nlinarith [mul_nonneg (mul_nonneg ha.le (sq_nonneg ‖P‖)) (norm_nonneg ((Φ : Vec d → K) P)),
            norm_nonneg ((b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P)]
        rw [inv_mul_eq_div, le_div_iff₀ ha]
        linarith
      have hdom2 : Φ ∈ (liftConstOp d T).toPMap.domain := by
        refine ⟨hae, ?_⟩
        -- `T(Φ(P))` is strongly measurable because `(b T + a ‖P‖²) Φ(P)` and `a ‖P‖² Φ(P)` both are!
        have hmeas_T : AEStronglyMeasurable
            (fun P : Vec d => if h : (Φ : Vec d → K) P ∈ T.toPMap.domain
              then T.toPMap ⟨(Φ : Vec d → K) P, h⟩ else 0) volume := by
          have hmeas_sub : AEStronglyMeasurable
              (fun P : Vec d => ((b⁻¹ : ℝ) : ℂ) •
                ((if h : (Φ : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain
                    then (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap ⟨(Φ : Vec d → K) P, h⟩ else 0) -
                  ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P)) volume := by
            exact aestronglyMeasurable_const.smul (hmem.aestronglyMeasurable.sub
              ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable.smul
                (Lp.aestronglyMeasurable Φ)))
          refine hmeas_sub.congr ?_
          filter_upwards [hae] with P hP
          have hP' : (Φ : Vec d → K) P ∈ T.toPMap.domain := hP
          have hP_sm : (Φ : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain := hP
          simp only [hP_sm, hP', ↓reduceDIte]
          rw [smulAddScalarOp_apply T hb (a * ‖P‖ ^ 2) ⟨(Φ : Vec d → K) P, hP_sm⟩,
            add_sub_cancel_right, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb.ne',
            Complex.ofReal_one, one_smul]
        refine (hmem.norm.const_mul b⁻¹).mono' hmeas_T ?_
        filter_upwards [hae] with P hP
        have hP' : (Φ : Vec d → K) P ∈ T.toPMap.domain := hP
        have hP_sm : (Φ : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain := hP
        have hc := hcross P ((Φ : Vec d → K) P) hP'
        simp only [hP', hP_sm, ↓reduceDIte]
        rw [smulAddScalarOp_apply T hb (a * ‖P‖ ^ 2) ⟨(Φ : Vec d → K) P, hP_sm⟩]
        have hsq_le : (b * ‖T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩‖) ^ 2 ≤
            ‖(b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P‖ ^ 2 := by
          rw [mul_pow]
          nlinarith [sq_nonneg (a * ‖P‖ ^ 2 * ‖(Φ : Vec d → K) P‖)]
        have hlin : b * ‖T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩‖ ≤
            ‖(b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P‖ := by
          nlinarith [mul_nonneg hb.le (norm_nonneg (T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩)),
            norm_nonneg ((b : ℂ) • T.toPMap ⟨(Φ : Vec d → K) P, hP'⟩ + ((a * ‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P)]
        rw [inv_mul_eq_div, le_div_iff₀ hb]
        linarith
      exact ⟨hdom1, hdom2⟩
    · rintro ⟨hdom1, ⟨hae, hmemT⟩⟩
      have hdom1' : MemLp (fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) • (Φ : Vec d → K) P) 2 volume :=
        (mem_scalarMultOpVec_domain_iff
          (by fun_prop : Continuous fun P : Vec d => ‖P‖ ^ 2).aestronglyMeasurable Φ).mp hdom1
      refine ⟨hae, ?_⟩
      have hsum := (hmemT.const_smul (b : ℂ)).add (hdom1'.const_smul (a : ℂ))
      refine hsum.ae_eq ?_
      filter_upwards [hae] with P hP
      have hP' : (Φ : Vec d → K) P ∈ T.toPMap.domain := hP
      have hP_sm : (Φ : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain := hP
      simp only [Pi.add_apply, Pi.smul_apply, hP', hP_sm, ↓reduceDIte]
      rw [smulAddScalarOp_apply T hb (a * ‖P‖ ^ 2) ⟨(Φ : Vec d → K) P, hP_sm⟩,
        smul_smul, ← Complex.ofReal_mul]
  -- Pull back along `(physFourierVecₗᵢ d K).symm` using `liftConstOp_conj_physFourierVec`!
  ext Ψ
  have h1 : Ψ ∈ (freeCombinedOp d (a := a) hb T).toPMap.domain ↔
      physFourierVecₗᵢ d K Ψ ∈ (freeCombinedMomOp d (a := a) hb T).toPMap.domain := by
    change Ψ ∈ (freeCombinedMomOp d (a := a) hb T).toPMap.domain.map (physFourierVecₗᵢ d K).symm.toLinearMap ↔ _
    rw [Submodule.mem_map]
    refine ⟨fun ⟨Φ, hΦ, hEq⟩ => ?_, fun h => ⟨physFourierVecₗᵢ d K Ψ, h, (physFourierVecₗᵢ d K).symm_apply_apply Ψ⟩⟩
    change (physFourierVecₗᵢ d K).symm Φ = Ψ at hEq
    rw [← hEq, (physFourierVecₗᵢ d K).apply_symm_apply]; exact hΦ
  have h2 : Ψ ∈ (negLaplacianVec d K).toPMap.domain ↔
      physFourierVecₗᵢ d K Ψ ∈ (momSqMultOpVec d K).toPMap.domain := by
    change Ψ ∈ (momSqMultOpVec d K).toPMap.domain.map (physFourierVecₗᵢ d K).symm.toLinearMap ↔ _
    rw [Submodule.mem_map]
    refine ⟨fun ⟨Φ, hΦ, hEq⟩ => ?_, fun h => ⟨physFourierVecₗᵢ d K Ψ, h, (physFourierVecₗᵢ d K).symm_apply_apply Ψ⟩⟩
    change (physFourierVecₗᵢ d K).symm Φ = Ψ at hEq
    rw [← hEq, (physFourierVecₗᵢ d K).apply_symm_apply]; exact hΦ
  have h3 : Ψ ∈ (liftConstOp d T).toPMap.domain ↔
      physFourierVecₗᵢ d K Ψ ∈ (liftConstOp d T).toPMap.domain := by
    have hconj := congrArg (fun S : SelfAdjointOperator (Lp K 2 volume) => S.toPMap.domain)
      (liftConstOp_conj_physFourierVec d T)
    have hmem : physFourierVecₗᵢ d K Ψ ∈ ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).toPMap.domain ↔
        Ψ ∈ (liftConstOp d T).toPMap.domain := by
      change physFourierVecₗᵢ d K Ψ ∈ (liftConstOp d T).toPMap.domain.map (physFourierVecₗᵢ d K).toLinearMap ↔ _
      rw [Submodule.mem_map]
      refine ⟨fun ⟨Φ, hΦ, hEq⟩ => ?_, fun h => ⟨Ψ, h, rfl⟩⟩
      change physFourierVecₗᵢ d K Φ = physFourierVecₗᵢ d K Ψ at hEq
      rw [← (physFourierVecₗᵢ d K).injective hEq]; exact hΦ
    rw [hconj] at hmem
    exact hmem.symm
  rw [h1, hmom]
  exact ⟨fun ⟨hx, hy⟩ => ⟨h2.mpr hx, h3.mpr hy⟩, fun ⟨hx, hy⟩ => ⟨h2.mp hx, h3.mp hy⟩⟩

/-- Exact action formula for `freeCombinedOp`:
`(freeCombinedOp d hb T) Ψ = a • (-Δ ⊗ I_K) Ψ + b • (I ⊗ T) Ψ` on `D(-Δ ⊗ I_K) ∩ D(I ⊗ T)`. -/
theorem freeCombinedOp_apply (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (Ψ : (freeCombinedOp d (a := a) hb T).toPMap.domain) :
    let h1 : Ψ.1 ∈ (negLaplacianVec d K).toPMap.domain :=
      ((SetLike.ext_iff.mp (freeCombinedOp_domain_eq d ha hb hT0) Ψ.1).mp Ψ.2).1
    let h2 : Ψ.1 ∈ (liftConstOp d T).toPMap.domain :=
      ((SetLike.ext_iff.mp (freeCombinedOp_domain_eq d ha hb hT0) Ψ.1).mp Ψ.2).2
    (freeCombinedOp d (a := a) hb T).toPMap Ψ =
      (a : ℂ) • (negLaplacianVec d K).toPMap ⟨Ψ.1, h1⟩ +
      (b : ℂ) • (liftConstOp d T).toPMap ⟨Ψ.1, h2⟩ := by
  intro h1 h2
  classical
  apply (physFourierVecₗᵢ d K).injective
  rw [map_add, map_smul, map_smul]
  have hF_dom : physFourierVecₗᵢ d K Ψ.1 ∈ (freeCombinedMomOp d (a := a) hb T).toPMap.domain := by
    rcases Submodule.mem_map.mp Ψ.2 with ⟨Φ, hΦ, hEq⟩
    change (physFourierVecₗᵢ d K).symm Φ = Ψ.1 at hEq
    have : Φ = physFourierVecₗᵢ d K Ψ.1 := by rw [← hEq, (physFourierVecₗᵢ d K).apply_symm_apply]
    exact this ▸ hΦ
  have hL_eq : physFourierVecₗᵢ d K ((freeCombinedOp d (a := a) hb T).toPMap Ψ) =
      (freeCombinedMomOp d (a := a) hb T).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hF_dom⟩ :=
    conjUnitary_apply_symm (physFourierVecₗᵢ d K) (freeCombinedMomOp d (a := a) hb T).toPMap Ψ.2 hF_dom
  have hN_dom : physFourierVecₗᵢ d K Ψ.1 ∈ (momSqMultOpVec d K).toPMap.domain := by
    rcases Submodule.mem_map.mp h1 with ⟨Φ, hΦ, hEq⟩
    change (physFourierVecₗᵢ d K).symm Φ = Ψ.1 at hEq
    have : Φ = physFourierVecₗᵢ d K Ψ.1 := by rw [← hEq, (physFourierVecₗᵢ d K).apply_symm_apply]
    exact this ▸ hΦ
  have hN_eq : physFourierVecₗᵢ d K ((negLaplacianVec d K).toPMap ⟨Ψ.1, h1⟩) =
      (momSqMultOpVec d K).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hN_dom⟩ :=
    conjUnitary_apply_symm (physFourierVecₗᵢ d K) (momSqMultOpVec d K).toPMap h1 hN_dom
  have hT_dom : physFourierVecₗᵢ d K Ψ.1 ∈ (liftConstOp d T).toPMap.domain := by
    have hconj := congrArg (fun S : SelfAdjointOperator (Lp K 2 volume) => S.toPMap.domain)
      (liftConstOp_conj_physFourierVec d T)
    have hm : physFourierVecₗᵢ d K Ψ.1 ∈ ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).toPMap.domain :=
      Submodule.mem_map.mpr ⟨Ψ.1, h2, rfl⟩
    rwa [hconj] at hm
  have hT_eq : physFourierVecₗᵢ d K ((liftConstOp d T).toPMap ⟨Ψ.1, h2⟩) =
      (liftConstOp d T).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hT_dom⟩ := by
    have hconj := liftConstOp_conj_physFourierVec d T
    have happ : ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).toPMap
        ⟨physFourierVecₗᵢ d K Ψ.1, Submodule.mem_map.mpr ⟨Ψ.1, h2, rfl⟩⟩ =
        physFourierVecₗᵢ d K ((liftConstOp d T).toPMap ⟨Ψ.1, h2⟩) :=
      conjUnitary_apply (physFourierVecₗᵢ d K) (liftConstOp d T).toPMap ⟨Ψ.1, h2⟩
    rw [← happ]
    have hpm : ((liftConstOp d T).conjUnitary (physFourierVecₗᵢ d K)).toPMap = (liftConstOp d T).toPMap :=
      congrArg SelfAdjointOperator.toPMap hconj
    have hpm_fun : ∀ {S₁ S₂ : Lp K 2 (volume : Measure (Vec d)) →ₗ.[ℂ] Lp K 2 (volume : Measure (Vec d))}
        (h : S₁ = S₂) {x : S₁.domain} {y : S₂.domain}, x.1 = y.1 → S₁ x = S₂ y := by
      rintro S _ rfl x y hxy; exact congrArg S (Subtype.ext hxy)
    exact hpm_fun hpm rfl
  rw [hL_eq, hN_eq, hT_eq]
  apply Lp.ext
  have hcoeF : ((freeCombinedMomOp d (a := a) hb T).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hF_dom⟩ : Vec d → K) =ᵐ[volume]
      fun P : Vec d => if h : (physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain
        then (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap ⟨(physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P, h⟩ else 0 := by
    dsimp only [freeCombinedMomOp] at hF_dom ⊢
    exact directIntegralPMap_coeFn _ ⟨physFourierVecₗᵢ d K Ψ.1, hF_dom⟩
  have hcoeN : ((momSqMultOpVec d K).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hN_dom⟩ : Vec d → K) =ᵐ[volume]
      fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) • (physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P :=
    scalarMultOpVec_coeFn_ae (m := fun P : Vec d => ‖P‖ ^ 2)
      (by fun_prop : Continuous fun P : Vec d => ‖P‖ ^ 2).aestronglyMeasurable
      ⟨physFourierVecₗᵢ d K Ψ.1, hN_dom⟩
  have hcoeT : ((liftConstOp d T).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hT_dom⟩ : Vec d → K) =ᵐ[volume]
      fun P : Vec d => if h : (physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P ∈ T.toPMap.domain
        then T.toPMap ⟨(physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P, h⟩ else 0 := by
    dsimp only [liftConstOp] at hT_dom ⊢
    exact directIntegralPMap_coeFn _ ⟨physFourierVecₗᵢ d K Ψ.1, hT_dom⟩
  filter_upwards [hcoeF,
    Lp.coeFn_add
      ((a : ℂ) • (momSqMultOpVec d K).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hN_dom⟩)
      ((b : ℂ) • (liftConstOp d T).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hT_dom⟩),
    Lp.coeFn_smul (a : ℂ) ((momSqMultOpVec d K).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hN_dom⟩),
    Lp.coeFn_smul (b : ℂ) ((liftConstOp d T).toPMap ⟨physFourierVecₗᵢ d K Ψ.1, hT_dom⟩),
    hcoeN, hcoeT, hF_dom.1] with P h1e h2e h3e h4e h5e h6e hP
  have hP' : (physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P ∈ T.toPMap.domain := hP
  have hP_sm : (physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P ∈ (smulAddScalarOp T hb (a * ‖P‖ ^ 2)).toPMap.domain := hP
  simp only [Pi.add_apply, Pi.smul_apply] at h2e h3e h4e
  rw [h1e, h2e, h3e, h4e, h5e, h6e]
  simp only [hP_sm, hP', ↓reduceDIte]
  rw [smulAddScalarOp_apply T hb (a * ‖P‖ ^ 2) ⟨(physFourierVecₗᵢ d K Ψ.1 : Vec d → K) P, hP_sm⟩,
    smul_smul, ← Complex.ofReal_mul, add_comm]

/-- Algebraic smooth tensor core `span { φ • v | φ ∈ C_c^∞(ℝ^d; ℂ), v ∈ D_K } ⊆ L²(ℝ^d; K)`. -/
def tensorCore (d : ℕ) (D_K : Submodule ℂ K) :
    Submodule ℂ (Lp K 2 (volume : Measure (Vec d))) :=
  Submodule.span ℂ { Ψ | ∃ (φ : smoothCompactLp d) (v : D_K), Ψ = lpSmulVec φ.1 v.1 }

lemma tensorCore_le_freeCombinedOp_domain (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {D_K : Submodule ℂ K} (hDK : D_K ≤ T.toPMap.domain) :
    tensorCore d D_K ≤ (freeCombinedOp d (a := a) hb T).toPMap.domain := by
  rw [freeCombinedOp_domain_eq d ha hb hT0]
  refine Submodule.span_le.mpr ?_
  rintro Ψ ⟨⟨φ, u, hu, hcs, rfl⟩, ⟨v, hv⟩, rfl⟩
  refine ⟨(negLaplacianVec_apply_lpSmulVec (hu.of_le (by simp)) hcs v).1,
    (liftConstOp_apply_lpSmulVec T _ ⟨v, hDK hv⟩).1⟩

private lemma freeCombinedOp_orth_dom (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {D_K : Submodule ℂ K} (hcore : T.toPMap.HasCore D_K)
    (W : Lp K 2 (volume : Measure (Vec d)))
    (hW : ∀ (φ : smoothCompactLp d) (v : D_K),
      ⟪W, (freeCombinedOp d (a := a) hb T).toPMap
        ⟨lpSmulVec φ.1 v.1, tensorCore_le_freeCombinedOp_domain d ha hb hT0 hcore.1
          (Submodule.subset_span ⟨φ, v, rfl⟩)⟩ + lpSmulVec φ.1 v.1⟫_ℂ = 0)
    (ψ : (negLaplacian d).toPMap.domain) (v : D_K) :
    ⟪W, (a : ℂ) • lpSmulVec ((negLaplacian d).toPMap ψ) v.1 +
      lpSmulVec ψ.1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)⟫_ℂ = 0 := by
  have hle := tensorCore_le_freeCombinedOp_domain d ha hb hT0 hcore.1
  have hW_smooth : ∀ (φ : smoothCompactLp d),
      ⟪W, (a : ℂ) • lpSmulVec ((negLaplacian d).toPMap ⟨φ.1, smoothCompactLp_le_negLaplacian_domain d φ.2⟩) v.1 +
        lpSmulVec φ.1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)⟫_ℂ = 0 := by
    intro φ
    have hmem_core : lpSmulVec φ.1 v.1 ∈ tensorCore d D_K := Submodule.subset_span ⟨φ, v, rfl⟩
    have h0 := hW φ v
    rcases φ with ⟨φ, u, hu, hcs, rfl⟩
    let hu2 := hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (Vec d))) hcs
    have hact := freeCombinedOp_apply d ha hb hT0 ⟨lpSmulVec (hu2.toLp u) v.1, hle hmem_core⟩
    obtain ⟨hdomN, hactN⟩ := negLaplacianVec_apply_lpSmulVec (hu.of_le (by simp)) hcs v.1
    obtain ⟨hdomN0, hactN0⟩ := negLaplacian_apply_contDiff (hu.of_le (by simp)) hcs
    obtain ⟨hdomT, hactT⟩ := liftConstOp_apply_lpSmulVec T (hu2.toLp u) ⟨v.1, hcore.1 v.2⟩
    have hEq : (freeCombinedOp d (a := a) hb T).toPMap ⟨lpSmulVec (hu2.toLp u) v.1, hle hmem_core⟩ +
        lpSmulVec (hu2.toLp u) v.1 =
        (a : ℂ) • lpSmulVec ((negLaplacian d).toPMap ⟨hu2.toLp u, hdomN0⟩) v.1 +
          lpSmulVec (hu2.toLp u) ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1) := by
      rw [hact, hactN, hactN0, hactT, lpSmulVec_add_right, lpSmulVec_smul_right]
      abel
    rwa [hEq] at h0
  have hcl_dom : ((negLaplacian d).toPMap.domRestrict (smoothCompactLp d)).IsClosable :=
    (negLaplacian d).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem_graph : (ψ.1, (negLaplacian d).toPMap ψ) ∈
      closure (((negLaplacian d).toPMap.domRestrict (smoothCompactLp d)).graph :
        Set (Lp ℂ 2 volume × Lp ℂ 2 volume)) := by
    rw [← Submodule.topologicalClosure_coe, hcl_dom.graph_closure_eq_closure_graph,
      (negLaplacian_hasCore_smoothCompactLp d).2]
    change (ψ.1, (negLaplacian d).toPMap ψ) ∈ (negLaplacian d).toPMap.graph
    rw [LinearPMap.mem_graph_iff]
    exact ⟨ψ, rfl, rfl⟩
  rw [mem_closure_iff_seq_limit] at hmem_graph
  obtain ⟨p, hp_mem, hp_lim⟩ := hmem_graph
  have hp_fst : Tendsto (fun n => (p n).1) atTop (𝓝 ψ.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_lim
  have hp_snd : Tendsto (fun n => (p n).2) atTop (𝓝 ((negLaplacian d).toPMap ψ)) :=
    continuous_snd.continuousAt.tendsto.comp hp_lim
  have hcont_rhs : Tendsto (fun n =>
      ⟪W, (a : ℂ) • lpSmulVec (p n).2 v.1 +
        lpSmulVec (p n).1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)⟫_ℂ)
      atTop (𝓝 ⟪W, (a : ℂ) • lpSmulVec ((negLaplacian d).toPMap ψ) v.1 +
        lpSmulVec ψ.1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)⟫_ℂ) := by
    have h1 : Tendsto (fun n => (a : ℂ) • lpSmulVec (p n).2 v.1) atTop
        (𝓝 ((a : ℂ) • lpSmulVec ((negLaplacian d).toPMap ψ) v.1)) :=
      ((lpSmulVecCLM v.1).continuous.continuousAt.tendsto.comp hp_snd).const_smul (a : ℂ)
    have h2 : Tendsto (fun n => lpSmulVec (p n).1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)) atTop
        (𝓝 (lpSmulVec ψ.1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1))) :=
      (lpSmulVecCLM ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)).continuous.continuousAt.tendsto.comp hp_fst
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp (h1.add h2)
  have hzero_n : ∀ n, ⟪W, (a : ℂ) • lpSmulVec (p n).2 v.1 +
      lpSmulVec (p n).1 ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + v.1)⟫_ℂ = 0 := fun n => by
    have hpn : p n ∈ ((negLaplacian d).toPMap.domRestrict (smoothCompactLp d)).graph := hp_mem n
    rw [LinearPMap.mem_graph_iff] at hpn
    obtain ⟨x, hx1, hx2⟩ := hpn
    have hx_s : x.1 ∈ smoothCompactLp d := x.2.1
    have hp1 : (p n).1 = x.1 := hx1.symm
    have hp2 : (p n).2 = (negLaplacian d).toPMap ⟨x.1, smoothCompactLp_le_negLaplacian_domain d hx_s⟩ :=
      hx2.symm
    rw [hp1, hp2]
    exact hW_smooth ⟨x.1, hx_s⟩
  exact tendsto_nhds_unique (hcont_rhs.congr hzero_n) tendsto_const_nhds

private lemma freeCombinedOp_orth_ind (d : ℕ) {a b : ℝ} {T : SelfAdjointOperator K}
    {D_K : Submodule ℂ K} (hDK : D_K ≤ T.toPMap.domain)
    (W : Lp K 2 (volume : Measure (Vec d)))
    (hW_dom : ∀ (ψ : (negLaplacian d).toPMap.domain) (v : D_K),
      ⟪W, (a : ℂ) • lpSmulVec ((negLaplacian d).toPMap ψ) v.1 +
        lpSmulVec ψ.1 ((b : ℂ) • T.toPMap ⟨v.1, hDK v.2⟩ + v.1)⟫_ℂ = 0)
    (R : ℕ) (s : Set (Vec d)) (hs : MeasurableSet s) (hsub : s ⊆ Metric.closedBall (0 : Vec d) (R : ℝ))
    (v : D_K) :
    ∫ P in s, ⟪(physFourierVecₗᵢ d K W : Vec d → K) P,
      ((b : ℂ) • T.toPMap ⟨v.1, hDK v.2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • v.1)⟫_ℂ = 0 := by
  have hs_fin : volume s < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have hη_mem : MemLp (s.indicator (fun _ : Vec d => (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hs_fin.ne)
  let η : Lp ℂ 2 (volume : Measure (Vec d)) := hη_mem.toLp _
  let ψ : Lp ℂ 2 (volume : Measure (Vec d)) := (physFourierₗᵢ d).symm η
  have hψ_dom : ψ ∈ (negLaplacian d).toPMap.domain := by
    rw [mem_negLaplacian_domain_iff]
    have hF : physFourierₗᵢ d ψ = η := (physFourierₗᵢ d).apply_symm_apply η
    rw [hF]
    refine (hη_mem.norm.const_mul ((R : ℝ) ^ 2)).mono'
      ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable η)) ?_
    filter_upwards [hη_mem.coeFn_toLp] with P hP
    change ‖((‖P‖ ^ 2 : ℝ) : ℂ) * (η : Vec d → ℂ) P‖ ≤ (R : ℝ) ^ 2 * ‖s.indicator (fun _ => (1 : ℂ)) P‖
    rw [hP, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖P‖)]
    by_cases hPs : P ∈ s
    · have hPR : ‖P‖ ≤ (R : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hsub hPs
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg P) hPR 2) (norm_nonneg _)
    · simp [hPs]
  have h0 := hW_dom ⟨ψ, hψ_dom⟩ v
  rw [← (physFourierVecₗᵢ d K).inner_map_map, map_add, map_smul,
    physFourierVecₗᵢ_lpSmulVec, physFourierVecₗᵢ_lpSmulVec, L2.inner_def] at h0
  have hFψ : physFourierₗᵢ d ψ = η := (physFourierₗᵢ d).apply_symm_apply η
  rw [← h0, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add
      ((a : ℂ) • lpSmulVec (physFourierₗᵢ d ((negLaplacian d).toPMap ⟨ψ, hψ_dom⟩)) v.1)
      (lpSmulVec (physFourierₗᵢ d ψ) ((b : ℂ) • T.toPMap ⟨v.1, hDK v.2⟩ + v.1)),
    Lp.coeFn_smul (a : ℂ) (lpSmulVec (physFourierₗᵢ d ((negLaplacian d).toPMap ⟨ψ, hψ_dom⟩)) v.1),
    lpSmulVec_coeFn_ae (physFourierₗᵢ d ((negLaplacian d).toPMap ⟨ψ, hψ_dom⟩)) v.1,
    physFourierₗᵢ_negLaplacian_ae ⟨ψ, hψ_dom⟩,
    lpSmulVec_coeFn_ae (physFourierₗᵢ d ψ) ((b : ℂ) • T.toPMap ⟨v.1, hDK v.2⟩ + v.1),
    hη_mem.coeFn_toLp] with P h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply, Pi.smul_apply] at h1 h2
  rw [h1, h2, h3, h4, h5, hFψ]
  change Set.indicator s _ P = ⟪(physFourierVecₗᵢ d K W : Vec d → K) P,
    (a : ℂ) • ((((‖P‖ ^ 2 : ℝ) : ℂ) * (η : Vec d → ℂ) P) • v.1) +
      (η : Vec d → ℂ) P • ((b : ℂ) • T.toPMap ⟨v.1, hDK v.2⟩ + v.1)⟫_ℂ
  rw [h6]
  by_cases hPs : P ∈ s
  · rw [Set.indicator_of_mem hPs, Set.indicator_of_mem hPs]
    congr 1
    rw [one_smul, mul_one, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      add_smul, one_smul]
    abel
  · simp [hPs]

private lemma core_approx_smulAdd {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {D_K : Submodule ℂ K} (hcore : T.toPMap.HasCore D_K)
    (y : K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : D_K, ‖((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + (r : ℂ) • v.1) - y‖ < ε := by
  have hres : (-(r / b : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap := by
    have h := (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hT0 (a := -(r / b))
      (neg_lt_zero.mpr (div_pos hr hb))).1
    simpa using h
  let z := resolvent T.toPMap (-(r / b : ℝ) : ℂ) (((b⁻¹ : ℝ) : ℂ) • y)
  have hz_dom : z ∈ T.toPMap.domain := resolvent_mem_domain hres _
  have hz_eq : (b : ℂ) • T.toPMap ⟨z, hz_dom⟩ + (r : ℂ) • z = y := by
    have hspec := subScalar_resolvent_apply hres (((b⁻¹ : ℝ) : ℂ) • y)
    have hrew : (b : ℂ) • T.toPMap ⟨z, hz_dom⟩ + (r : ℂ) • z =
        (b : ℂ) • (T.toPMap ⟨z, hz_dom⟩ - (-(r / b : ℝ) : ℂ) • z) := by
      rw [smul_sub, smul_smul]
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      have : (b : ℂ) * (-(r / b : ℝ) : ℂ) = -(r : ℂ) := by push_cast; field_simp [hbC]
      rw [this, neg_smul, sub_neg_eq_add]
    rw [hrew, hspec, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_smul]
  have hcl_T : (T.toPMap.domRestrict D_K).IsClosable :=
    T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hz_cl : (z, T.toPMap ⟨z, hz_dom⟩) ∈
      closure (((T.toPMap.domRestrict D_K).graph : Set (K × K))) := by
    rw [← Submodule.topologicalClosure_coe, hcl_T.graph_closure_eq_closure_graph, hcore.2]
    change (z, T.toPMap ⟨z, hz_dom⟩) ∈ T.toPMap.graph
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨z, hz_dom⟩, rfl, rfl⟩
  rw [Metric.mem_closure_iff] at hz_cl
  have hη_pos : 0 < ε / (b + r) := div_pos hε (by linarith)
  obtain ⟨p, hp_mem, hp_dist⟩ := hz_cl (ε / (b + r)) hη_pos
  have hpm : p ∈ (T.toPMap.domRestrict D_K).graph := hp_mem
  rw [LinearPMap.mem_graph_iff] at hpm
  obtain ⟨v, hv1, hv2⟩ := hpm
  refine ⟨⟨v.1, v.2.1⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp_dist
  have hv1' : (v : K) = p.1 := hv1
  have hv2' : T.toPMap ⟨v.1, hcore.1 v.2.1⟩ = p.2 := hv2
  have hd1 : ‖v.1 - z‖ < ε / (b + r) := by rw [norm_sub_rev, hv1']; exact hp_dist.1
  have hd2 : ‖T.toPMap ⟨v.1, hcore.1 v.2.1⟩ - T.toPMap ⟨z, hz_dom⟩‖ < ε / (b + r) := by
    rw [norm_sub_rev, hv2']; exact hp_dist.2
  rw [← hz_eq]
  have hsplit : ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2.1⟩ + (r : ℂ) • v.1) -
      ((b : ℂ) • T.toPMap ⟨z, hz_dom⟩ + (r : ℂ) • z) =
      (b : ℂ) • (T.toPMap ⟨v.1, hcore.1 v.2.1⟩ - T.toPMap ⟨z, hz_dom⟩) + (r : ℂ) • (v.1 - z) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsplit]
  calc ‖(b : ℂ) • (T.toPMap ⟨v.1, hcore.1 v.2.1⟩ - T.toPMap ⟨z, hz_dom⟩) + (r : ℂ) • (v.1 - z)‖
      ≤ ‖(b : ℂ) • (T.toPMap ⟨v.1, hcore.1 v.2.1⟩ - T.toPMap ⟨z, hz_dom⟩)‖ + ‖(r : ℂ) • (v.1 - z)‖ :=
        norm_add_le _ _
    _ = b * ‖T.toPMap ⟨v.1, hcore.1 v.2.1⟩ - T.toPMap ⟨z, hz_dom⟩‖ + r * ‖v.1 - z‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hr.le]
    _ < b * (ε / (b + r)) + r * (ε / (b + r)) :=
        add_lt_add (mul_lt_mul_of_pos_left hd2 hb) (mul_lt_mul_of_pos_left hd1 hr)
    _ = ε := by field_simp [(by linarith : b + r ≠ 0)]

private lemma freeCombinedOp_orth_box (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {D_K : Submodule ℂ K} (hcore : T.toPMap.HasCore D_K)
    (What : Lp K 2 (volume : Measure (Vec d)))
    (hWhat_ind : ∀ (R : ℕ) (s : Set (Vec d)), MeasurableSet s →
      s ⊆ Metric.closedBall (0 : Vec d) (R : ℝ) → ∀ v : D_K,
      ∫ P in s, ⟪(What : Vec d → K) P,
        ((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • v.1)⟫_ℂ = 0)
    (R : ℕ) (s : Set (Vec d)) (hs : MeasurableSet s)
    (hsub : s ⊆ Metric.closedBall (0 : Vec d) (R : ℝ)) (y : K) :
    ∫ P in s, ⟪(What : Vec d → K) P, y⟫_ℂ = 0 := by
  have hs_fin : volume s < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  let M_int : ℝ := (∫ P in s, ‖(What : Vec d → K) P‖) + 1
  have hWhat_intOn : IntegrableOn (fun P : Vec d => ‖(What : Vec d → K) P‖) s volume := by
    have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs_fin⟩
    exact ((Lp.memLp What).norm.restrict s).integrable one_le_two
  have hM_pos : 0 < M_int := by
    have : 0 ≤ ∫ P in s, ‖(What : Vec d → K) P‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp only [M_int]; linarith
  set δ : ℝ := ε / ((‖y‖ + 2) * M_int)
  have hδ_pos : 0 < δ := by positivity
  have hcov : ∀ P₀ ∈ Metric.closedBall (0 : Vec d) (R : ℝ),
      ∃ r > 0, ∀ P ∈ Metric.ball P₀ r, |a * ‖P‖ ^ 2 - a * ‖P₀‖ ^ 2| < min δ 1 := fun P₀ _ => by
    have hc : ContinuousAt (fun P : Vec d => a * ‖P‖ ^ 2) P₀ :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hc (min δ 1) (lt_min hδ_pos zero_lt_one)
    exact ⟨r, hr, fun P hP => by simpa [Real.dist_eq] using hball hP⟩
  choose rad hrad_pos hrad_bd using hcov
  have hopen_cov : Metric.closedBall (0 : Vec d) (R : ℝ) ⊆
      ⋃ P₀ : Metric.closedBall (0 : Vec d) (R : ℝ), Metric.ball P₀.1 (rad P₀.1 P₀.2) :=
    fun P hP => Set.mem_iUnion.mpr ⟨⟨P, hP⟩, Metric.mem_ball_self (hrad_pos P hP)⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : Vec d) (R : ℝ)).elim_finite_subcover
    (fun P₀ : Metric.closedBall (0 : Vec d) (R : ℝ) => Metric.ball P₀.1 (rad P₀.1 P₀.2))
    (fun _ => Metric.isOpen_ball) hopen_cov
  let L := t.toList
  let B : ℕ → Set (Vec d) := fun i =>
    if h : i < L.length then Metric.ball (L[i]).1 (rad (L[i]).1 (L[i]).2) else ∅
  let P_pt : ℕ → Vec d := fun i => if h : i < L.length then (L[i]).1 else 0
  let sj : ℕ → Set (Vec d) := fun j => (s ∩ B j) \ ⋃ i < j, B i
  have hsj_meas : ∀ j, MeasurableSet (sj j) := fun j => by
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k => by
      dsimp only [B]; split_ifs
      · exact Metric.isOpen_ball.measurableSet
      · exact MeasurableSet.empty
    exact (hs.inter (hB_meas j)).diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hB_meas i)
  have hsj_sub : ∀ j, sj j ⊆ s := fun j x hx => hx.1.1
  have hsj_disj : Pairwise fun i j => Disjoint (sj i) (sj j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1.2⟩)
  have hs_eq_union : s = ⋃ j ∈ Finset.range L.length, sj j := by
    ext x
    constructor
    · intro hxs
      have hx_cov := ht (hsub hxs)
      rw [Set.mem_iUnion₂] at hx_cov
      obtain ⟨P₀, hP₀t, hxB⟩ := hx_cov
      have hmemL : P₀ ∈ L := Finset.mem_toList.mpr hP₀t
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmemL
      have hex : ∃ j, j < L.length ∧ x ∈ B j := ⟨k, hk_lt, by
        simp only [B, hk_lt, ↓reduceDIte, hk_eq]; exact hxB⟩
      classical
      let j₀ := Nat.find hex
      have hj₀ : j₀ < L.length ∧ x ∈ B j₀ := Nat.find_spec hex
      refine Set.mem_iUnion₂.mpr ⟨j₀, Finset.mem_range.mpr hj₀.1, ⟨hxs, hj₀.2⟩, ?_⟩
      intro hxprev
      rw [Set.mem_iUnion₂] at hxprev
      obtain ⟨i, hilt, hxi⟩ := hxprev
      exact Nat.find_min hex hilt ⟨lt_trans hilt hj₀.1, hxi⟩
    · intro hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨j, _, hxj⟩ := hx
      exact hsj_sub j hxj
  have happrox_v : ∀ j : ℕ, ∃ v : D_K,
      ‖((b : ℂ) • T.toPMap ⟨v.1, hcore.1 v.2⟩ + ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • v.1) - y‖ < min δ 1 :=
    fun j => core_approx_smulAdd hb (by positivity : (0 : ℝ) < a * ‖P_pt j‖ ^ 2 + 1) hT0 hcore y
      (lt_min hδ_pos zero_lt_one)
  choose vj hvj using happrox_v
  have hvj_norm : ∀ j, ‖(vj j).1‖ ≤ ‖y‖ + 1 := fun j => by
    have hge : ‖(vj j).1‖ ^ 2 ≤
        (⟪(vj j).1, (b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1⟫_ℂ).re := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, inner_self_re_sq]
      have hTv : 0 ≤ (⟪(vj j).1, T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩⟫_ℂ).re := by
        simpa using hT0.2 ⟨(vj j).1, hcore.1 (vj j).2⟩
      have h1 : 0 ≤ b * (⟪(vj j).1, T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩⟫_ℂ).re := mul_nonneg hb.le hTv
      have h2 : 0 ≤ a * ‖P_pt j‖ ^ 2 * ‖(vj j).1‖ ^ 2 := by positivity
      linarith
    have hcs : (⟪(vj j).1, (b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1⟫_ℂ).re ≤
        ‖(vj j).1‖ * ‖(b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hle_op : ‖(vj j).1‖ ≤ ‖(b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1‖ := by
      by_cases h0 : ‖(vj j).1‖ = 0
      · rw [h0]; exact norm_nonneg _
      · have hpos : 0 < ‖(vj j).1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have htri : ‖(b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1‖ ≤ ‖y‖ + 1 := by
      have h1 := norm_add_le (((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1) - y) y
      rw [sub_add_cancel] at h1
      have h2 : ‖((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
          ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1) - y‖ < 1 :=
        (hvj j).trans_le (min_le_right δ 1)
      linarith
    exact hle_op.trans htri
  have hint_y : ∀ j ∈ Finset.range L.length,
      IntegrableOn (fun P : Vec d => ⟪(What : Vec d → K) P, y⟫_ℂ) (sj j) volume := fun j _ => by
    refine (hWhat_intOn.mono_set (hsj_sub j) |>.mul_const ‖y‖).mono'
      ((Lp.aestronglyMeasurable What).restrict.inner aestronglyMeasurable_const)
      (Eventually.of_forall fun P => norm_inner_le_norm _ _)
  have hsplit_int : ∫ P in s, ⟪(What : Vec d → K) P, y⟫_ℂ =
      ∑ j ∈ Finset.range L.length, ∫ P in sj j, ⟪(What : Vec d → K) P, y⟫_ℂ := by
    conv_lhs => rw [hs_eq_union]
    exact integral_biUnion_finset (Finset.range L.length) (fun j _ => hsj_meas j)
      (fun i _ j _ hij => hsj_disj hij) hint_y
  have hpiece_bd : ∀ j ∈ Finset.range L.length,
      ‖∫ P in sj j, ⟪(What : Vec d → K) P, y⟫_ℂ‖ ≤
        (δ * (‖y‖ + 2)) * ∫ P in sj j, ‖(What : Vec d → K) P‖ := fun j hj => by
    have hj_lt : j < L.length := Finset.mem_range.mp hj
    have hzero_j := hWhat_ind R (sj j) (hsj_meas j) ((hsj_sub j).trans hsub) (vj j)
    have hint_vj : IntegrableOn (fun P : Vec d => ⟪(What : Vec d → K) P,
        (b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1⟫_ℂ)
        (sj j) volume := by
      let C : ℝ := b * ‖T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩‖ + (a * (R : ℝ) ^ 2 + 1) * ‖(vj j).1‖
      have hC : ∀ P ∈ sj j,
          ‖(b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1‖ ≤ C := fun P hP => by
        have hPR : ‖P‖ ≤ (R : ℝ) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hsub (hsj_sub j hP)
        calc ‖(b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1‖
            ≤ b * ‖T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩‖ + (a * ‖P‖ ^ 2 + 1) * ‖(vj j).1‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb.le]
              · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          _ ≤ C := by dsimp only [C]; gcongr
      refine (hWhat_intOn.mono_set (hsj_sub j) |>.mul_const (max C 0)).mono' ?_ ?_
      · exact (Lp.aestronglyMeasurable What).restrict.inner
          (aestronglyMeasurable_const.add
            ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)).aestronglyMeasurable.smul
              aestronglyMeasurable_const))
      · filter_upwards [ae_restrict_mem (hsj_meas j)] with P hP
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hC P hP).trans (le_max_left _ _)) (norm_nonneg _))
    have hsub_int : ∫ P in sj j, ⟪(What : Vec d → K) P, y⟫_ℂ =
        ∫ P in sj j, ⟪(What : Vec d → K) P,
          y - ((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1)⟫_ℂ := by
      rw [← sub_zero (∫ P in sj j, ⟪(What : Vec d → K) P, y⟫_ℂ), ← hzero_j,
        ← integral_sub (hint_y j hj) hint_vj]
      refine setIntegral_congr_fun (hsj_meas j) fun P _ => (inner_sub_right _ _ _).symm
    rw [hsub_int]
    calc ‖∫ P in sj j, ⟪(What : Vec d → K) P, _⟫_ℂ‖
        ≤ ∫ P in sj j, ‖⟪(What : Vec d → K) P,
            y - ((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ + ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1)⟫_ℂ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ P in sj j, (δ * (‖y‖ + 2)) * ‖(What : Vec d → K) P‖ := by
          refine integral_mono_ae ((hint_y j hj).sub hint_vj |>.norm.congr (by
            filter_upwards with P; simp [inner_sub_right]))
            ((hWhat_intOn.mono_set (hsj_sub j)).const_mul _) ?_
          filter_upwards [ae_restrict_mem (hsj_meas j)] with P hP
          have hPB : P ∈ Metric.ball (L[j]).1 (rad (L[j]).1 (L[j]).2) := by
            have := hP.1.2
            simpa only [B, hj_lt, ↓reduceDIte] using this
          have hdiff_a : |a * ‖P‖ ^ 2 - a * ‖P_pt j‖ ^ 2| < min δ 1 := by
            simpa only [P_pt, hj_lt, ↓reduceDIte] using hrad_bd (L[j]).1 (L[j]).2 P hPB
          have hvec_bd : ‖y - ((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
              ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1)‖ ≤ δ * (‖y‖ + 2) := by
            have hrew : y - ((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
                  ((a * ‖P‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1) =
                (y - ((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
                  ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1)) -
                (((a * ‖P‖ ^ 2 - a * ‖P_pt j‖ ^ 2 : ℝ) : ℂ) • (vj j).1) := by
              rw [Complex.ofReal_sub, sub_smul]
              push_cast; rw [add_smul, add_smul]; abel
            rw [hrew]
            have h1 : ‖y - ((b : ℂ) • T.toPMap ⟨(vj j).1, hcore.1 (vj j).2⟩ +
                ((a * ‖P_pt j‖ ^ 2 + 1 : ℝ) : ℂ) • (vj j).1)‖ ≤ δ := by
              rw [norm_sub_rev]
              exact ((hvj j).trans_le (min_le_left δ 1)).le
            have h2 : ‖(((a * ‖P‖ ^ 2 - a * ‖P_pt j‖ ^ 2 : ℝ) : ℂ) • (vj j).1)‖ ≤ δ * (‖y‖ + 1) := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul ((hdiff_a.trans_le (min_le_left δ 1)).le) (hvj_norm j) (norm_nonneg _) hδ_pos.le
            calc _ ≤ _ + _ := norm_sub_le _ _
              _ ≤ δ + δ * (‖y‖ + 1) := add_le_add h1 h2
              _ = δ * (‖y‖ + 2) := by ring
          calc ‖⟪(What : Vec d → K) P, _⟫_ℂ‖
              ≤ ‖(What : Vec d → K) P‖ * ‖y - _‖ := norm_inner_le_norm _ _
            _ ≤ ‖(What : Vec d → K) P‖ * (δ * (‖y‖ + 2)) :=
                mul_le_mul_of_nonneg_left hvec_bd (norm_nonneg _)
            _ = (δ * (‖y‖ + 2)) * ‖(What : Vec d → K) P‖ := mul_comm _ _
      _ = (δ * (‖y‖ + 2)) * ∫ P in sj j, ‖(What : Vec d → K) P‖ := integral_const_mul _ _
  rw [hsplit_int]
  have hsum_What : ∑ j ∈ Finset.range L.length, ∫ P in sj j, ‖(What : Vec d → K) P‖ =
      ∫ P in s, ‖(What : Vec d → K) P‖ := by
    conv_rhs => rw [hs_eq_union]
    exact (integral_biUnion_finset (Finset.range L.length) (fun j _ => hsj_meas j)
      (fun i _ j _ hij => hsj_disj hij) (fun j _ => hWhat_intOn.mono_set (hsj_sub j))).symm
  calc ‖∑ j ∈ Finset.range L.length, ∫ P in sj j, ⟪(What : Vec d → K) P, y⟫_ℂ‖
      ≤ ∑ j ∈ Finset.range L.length, ‖∫ P in sj j, ⟪(What : Vec d → K) P, y⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range L.length, (δ * (‖y‖ + 2)) * ∫ P in sj j, ‖(What : Vec d → K) P‖ :=
        Finset.sum_le_sum hpiece_bd
    _ = (δ * (‖y‖ + 2)) * ∑ j ∈ Finset.range L.length, ∫ P in sj j, ‖(What : Vec d → K) P‖ :=
        (Finset.mul_sum _ _ _).symm
    _ = (δ * (‖y‖ + 2)) * ∫ P in s, ‖(What : Vec d → K) P‖ := by rw [hsum_What]
    _ ≤ (δ * (‖y‖ + 2)) * M_int := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [M_int]; linarith
    _ = ε := by
        dsimp only [δ]
        have hne : (‖y‖ + 2) * M_int ≠ 0 := by positivity
        field_simp [hne]

/-- **Smooth Tensor Core Theorem**: for `a, b > 0`, `T ≥ 0`, and any operator core `D_K` of `T`,
`tensorCore d D_K` is an operator core of `freeCombinedOp d hb T`. -/
theorem freeCombinedOp_hasCore (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : SelfAdjointOperator K} (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {D_K : Submodule ℂ K} (hcore : T.toPMap.HasCore D_K) :
    (freeCombinedOp d (a := a) hb T).toPMap.HasCore (tensorCore d D_K) := by
  have hle := tensorCore_le_freeCombinedOp_domain d ha hb hT0 hcore.1
  refine hasCore_of_dense_range_add_one (freeCombinedOp_isSemiboundedBelow_zero d ha.le hb hT0) hle ?_
  let R : Submodule ℂ (Lp K 2 (volume : Measure (Vec d))) :=
    Submodule.span ℂ { Ψ | ∃ x : tensorCore d D_K,
      (freeCombinedOp d (a := a) hb T).toPMap ⟨x.1, hle x.2⟩ + x.1 = Ψ }
  have hsub_eq : { Ψ | ∃ x : tensorCore d D_K,
      (freeCombinedOp d (a := a) hb T).toPMap ⟨x.1, hle x.2⟩ + x.1 = Ψ } =
      (R : Set (Lp K 2 (volume : Measure (Vec d)))) := by
    refine Set.Subset.antisymm Submodule.subset_span ?_
    intro Ψ hΨ
    refine Submodule.span_induction (fun _ h => h) ?_ ?_ ?_ hΨ
    · refine ⟨0, ?_⟩
      change (freeCombinedOp d (a := a) hb T).toPMap 0 + 0 = 0
      rw [LinearPMap.map_zero, add_zero]
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      refine ⟨x + y, ?_⟩
      change (freeCombinedOp d (a := a) hb T).toPMap (⟨x.1, hle x.2⟩ + ⟨y.1, hle y.2⟩) + (x.1 + y.1) = _
      rw [(freeCombinedOp d (a := a) hb T).toPMap.map_add]; abel
    · rintro c _ _ ⟨x, rfl⟩
      refine ⟨c • x, ?_⟩
      change (freeCombinedOp d (a := a) hb T).toPMap (c • ⟨x.1, hle x.2⟩) + c • x.1 = _
      rw [(freeCombinedOp d (a := a) hb T).toPMap.map_smul, smul_add]
  rw [hsub_eq, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : R.topologicalClosure = ⊤ by rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro W hW
  have hW_dom := freeCombinedOp_orth_dom d ha hb hT0 hcore W fun φ v =>
    (Submodule.mem_orthogonal' R W).mp hW _
      (Submodule.subset_span ⟨⟨lpSmulVec φ.1 v.1, Submodule.subset_span ⟨φ, v, rfl⟩⟩, rfl⟩)
  let What : Lp K 2 (volume : Measure (Vec d)) := physFourierVecₗᵢ d K W
  have hWhat_box := freeCombinedOp_orth_box d ha hb hT0 hcore What
    (fun R s hs hsub v => freeCombinedOp_orth_ind d hcore.1 W hW_dom R s hs hsub v)
  have hWhat_zero : What = 0 := by
    suffices horth : ∀ Ψ : Lp K 2 (volume : Measure (Vec d)), ⟪What, Ψ⟫_ℂ = 0 by
      have h0 := horth What
      rw [inner_self_eq_zero] at h0
      exact h0
    refine Lp.induction (E := K) (p := 2) (μ := (volume : Measure (Vec d)))
      ENNReal.ofNat_ne_top (fun Ψ => ⟪What, Ψ⟫_ℂ = 0) ?_ ?_ ?_
    · intro y s hs hs_fin
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hinner_eq : ⟪What, indicatorConstLp 2 hs hs_fin.ne y⟫_ℂ =
          ∫ P in s, ⟪(What : Vec d → K) P, y⟫_ℂ := by
        rw [L2.inner_def, ← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := hs) (hμs := hs_fin.ne) (c := y)] with P hP
        rw [hP]
        by_cases hPs : P ∈ s <;> simp [hPs]
      rw [hinner_eq]
      have hlim : Tendsto (fun R : ℕ => ∫ P in s ∩ Metric.closedBall (0 : Vec d) (R : ℝ),
          ⟪(What : Vec d → K) P, y⟫_ℂ) atTop (𝓝 (∫ P in s, ⟪(What : Vec d → K) P, y⟫_ℂ)) := by
        have hint_s : Integrable (fun P : Vec d => s.indicator (fun Q => ⟪(What : Vec d → K) Q, y⟫_ℂ) P) volume := by
          rw [integrable_indicator_iff hs]
          have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs_fin⟩
          have hW_int : IntegrableOn (fun P => ‖(What : Vec d → K) P‖) s volume :=
            ((Lp.memLp What).norm.restrict s).integrable one_le_two
          refine (hW_int.mul_const ‖y‖).mono'
            ((Lp.aestronglyMeasurable What).restrict.inner aestronglyMeasurable_const)
            (Eventually.of_forall fun P => norm_inner_le_norm _ _)
        simp_rw [← integral_indicator (hs.inter measurableSet_closedBall), ← integral_indicator hs]
        refine tendsto_integral_of_dominated_convergence
          (fun P => ‖s.indicator (fun Q => ⟪(What : Vec d → K) Q, y⟫_ℂ) P‖)
          (fun R => ((Lp.aestronglyMeasurable What).inner aestronglyMeasurable_const).indicator
            (hs.inter measurableSet_closedBall))
          hint_s.norm (fun R => Eventually.of_forall fun P => ?_) (Eventually.of_forall fun P => ?_)
        · by_cases hP : P ∈ s ∩ Metric.closedBall (0 : Vec d) (R : ℝ)
          · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP.1]
          · rw [Set.indicator_of_notMem hP, norm_zero]; exact norm_nonneg _
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖P‖)] with R hR
          have hPR : P ∈ Metric.closedBall (0 : Vec d) (R : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (Nat.le_ceil ‖P‖).trans (by exact_mod_cast hR)
          by_cases hPs : P ∈ s
          · rw [Set.indicator_of_mem (Set.mem_inter hPs hPR), Set.indicator_of_mem hPs]
          · rw [Set.indicator_of_notMem (fun h : P ∈ s ∩ Metric.closedBall (0 : Vec d) (R : ℝ) => hPs h.1),
              Set.indicator_of_notMem hPs]
      have hzero_R : ∀ R : ℕ, ∫ P in s ∩ Metric.closedBall (0 : Vec d) (R : ℝ),
          ⟪(What : Vec d → K) P, y⟫_ℂ = 0 := fun R =>
        hWhat_box R _ (hs.inter measurableSet_closedBall) Set.inter_subset_right y
      exact tendsto_nhds_unique (hlim.congr hzero_R) tendsto_const_nhds
    · intro f g _ _ _ hf hg
      rw [inner_add_right, hf, hg, add_zero]
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact (physFourierVecₗᵢ d K).injective (by simpa [What] using hWhat_zero)

end FreeCombined

/-! ### 6. Abstract Hilbert-Valued Kato Diamagnetic Inequality -/

section KatoDiamagnetic

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private lemma memLp_norm_ofReal {d : ℕ} (Φ : Lp K 2 (volume : Measure (Vec d))) :
    MemLp (fun x => (‖(Φ : Vec d → K) x‖ : ℂ)) 2 volume :=
  (Lp.memLp Φ).norm.mono'
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Φ).norm)
    (Eventually.of_forall fun _ => by simp)

/-- Pointwise norm embedding `normLp Φ : Lp ℂ 2 volume` sending `Φ : Lp K 2 volume` to
`x ↦ (‖Φ x‖ : ℂ)`. -/
def normLp {d : ℕ} (Φ : Lp K 2 (volume : Measure (Vec d))) :
    Lp ℂ 2 (volume : Measure (Vec d)) :=
  (memLp_norm_ofReal Φ).toLp (fun x => (‖(Φ : Vec d → K) x‖ : ℂ))

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
lemma normLp_coeFn_ae {d : ℕ} (Φ : Lp K 2 (volume : Measure (Vec d))) :
    ((normLp Φ : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun x : Vec d => (‖(Φ : Vec d → K) x‖ : ℂ) :=
  (memLp_norm_ofReal Φ).coeFn_toLp

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
lemma normLp_real_nonneg_ae {d : ℕ} (Φ : Lp K 2 (volume : Measure (Vec d))) :
    ∀ᵐ x : Vec d ∂volume,
      (((normLp Φ : Lp ℂ 2 volume) : Vec d → ℂ) x).im = 0 ∧
      0 ≤ (((normLp Φ : Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  filter_upwards [normLp_coeFn_ae Φ] with x hx
  rw [hx]
  exact ⟨by simp, norm_nonneg _⟩

lemma norm_normLp_sub_le {d : ℕ} (Φ Ψ : Lp K 2 (volume : Measure (Vec d))) :
    ‖normLp Φ - normLp Ψ‖ ≤ ‖Φ - Ψ‖ := by
  have hsq : ‖normLp Φ - normLp Ψ‖ ^ 2 ≤ ‖Φ - Ψ‖ ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral, DirectIntegral.norm_sq_eq_integral]
    refine integral_mono_ae (DirectIntegral.integrable_norm_sq _) (DirectIntegral.integrable_norm_sq _) ?_
    filter_upwards [Lp.coeFn_sub (normLp Φ) (normLp Ψ), normLp_coeFn_ae Φ, normLp_coeFn_ae Ψ,
      Lp.coeFn_sub Φ Ψ] with x h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1 h4
    rw [h1, h2, h3, h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  nlinarith [norm_nonneg (normLp Φ - normLp Ψ), norm_nonneg (Φ - Ψ)]

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private lemma kato_diamagnetic_eps_limit {d : ℕ} {a lam : ℝ}
    (Φ Ψ : Lp K 2 (volume : Measure (Vec d)))
    {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (hineq : ∀ (ε : ℝ), 0 < ε →
      ∫ x : Vec d, (a * (-laplacianR f x) + lam * f x) * Real.sqrt (‖(Φ : Vec d → K) x‖ ^ 2 + ε ^ 2) ≤
        (∫ x : Vec d, f x * ‖(Ψ : Vec d → K) x‖) + lam * ε * ∫ x : Vec d, f x) :
    ∫ x : Vec d, (a * (-laplacianR f x) + lam * f x) * ‖(Φ : Vec d → K) x‖ ≤
      ∫ x : Vec d, f x * ‖(Ψ : Vec d → K) x‖ := by
  let Lf : Vec d → ℝ := fun x => a * (-laplacianR f x) + lam * f x
  have hLf_cont : Continuous Lf :=
    (continuous_const.mul (continuous_laplacianR (hf.of_le (by simp))).neg).add
      (continuous_const.mul hf.continuous)
  have hLf_cs : HasCompactSupport Lf :=
    ((hasCompactSupport_laplacianR hcs).neg.mul_left).add (hcs.mul_left)
  have hLf_L1 : Integrable (fun x => |Lf x|) volume :=
    (continuous_abs.comp hLf_cont).integrable_of_hasCompactSupport (hLf_cs.comp_left abs_zero)
  have hLf_L2 : MemLp Lf 2 volume := hLf_cont.memLp_of_hasCompactSupport hLf_cs
  have hdom_int : Integrable (fun x => |Lf x| * (‖(Φ : Vec d → K) x‖ + 1)) volume := by
    have h1 : Integrable (fun x => |Lf x| * ‖(Φ : Vec d → K) x‖) volume :=
      hLf_L2.norm.integrable_mul (Lp.memLp Φ).norm
    have h2 := h1.add hLf_L1
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hlim_L : Tendsto (fun n : ℕ =>
      ∫ x : Vec d, Lf x * Real.sqrt (‖(Φ : Vec d → K) x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 (∫ x : Vec d, Lf x * ‖(Φ : Vec d → K) x‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |Lf x| * (‖(Φ : Vec d → K) x‖ + 1))
      (fun n => hLf_cont.aestronglyMeasurable.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable Φ).norm.pow 2).add aestronglyMeasurable_const)))
      hdom_int (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : ‖(Φ : Vec d → K) x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 ≤ (‖(Φ : Vec d → K) x‖ + 1) ^ 2 := by
        nlinarith [norm_nonneg ((Φ : Vec d → K) x), show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      calc Real.sqrt (‖(Φ : Vec d → K) x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)
          ≤ Real.sqrt ((‖(Φ : Vec d → K) x‖ + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖(Φ : Vec d → K) x‖ + 1 := Real.sqrt_sq (by linarith [norm_nonneg ((Φ : Vec d → K) x)])
    · have hsq_lim : Tendsto (fun n : ℕ => ‖(Φ : Vec d → K) x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)
          atTop (𝓝 (‖(Φ : Vec d → K) x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
      have hrt := hsq_lim.sqrt
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)] at hrt
      exact tendsto_const_nhds.mul hrt
  have hlim_R : Tendsto (fun n : ℕ =>
      (∫ x : Vec d, f x * ‖(Ψ : Vec d → K) x‖) + lam * (1 / ((n : ℝ) + 1)) * ∫ x : Vec d, f x)
      atTop (𝓝 (∫ x : Vec d, f x * ‖(Ψ : Vec d → K) x‖)) := by
    have h0 : Tendsto (fun n : ℕ => lam * (1 / ((n : ℝ) + 1)) * ∫ x : Vec d, f x) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := lam)).mul tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
        (∫ x : Vec d, f x)
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto hlim_L hlim_R
    (Eventually.of_forall fun n => hineq (1 / ((n : ℝ) + 1)) (by positivity))

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private lemma kato_diamagnetic_fubini {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (Ψ : Lp K 2 (volume : Measure (Vec d)))
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x : Vec d, yukawaSmoothSol d a lam g x * ‖(Ψ : Vec d → K) x‖ =
      ∫ y : Vec d, g y *
        (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) y).re := by
  have hw2 : MemLp (yukawaSmoothSol d a lam g) 2 volume :=
    memLp_yukawaSmoothSol ha hlam (hg.continuous.memLp_of_hasCompactSupport hcs)
  have hK_int : Integrable (scaledYukawaKernel d a lam) volume := integrable_scaledYukawaKernel ha hlam
  have hprod_meas : AEStronglyMeasurable
      (fun p : Vec d × Vec d => scaledYukawaKernel d a lam (p.1 - p.2) * g p.2 * ‖(Ψ : Vec d → K) p.1‖)
      ((volume : Measure (Vec d)).prod volume) := by
    have hsub_m : AEStronglyMeasurable (fun p : Vec d × Vec d => scaledYukawaKernel d a lam (p.1 - p.2))
        ((volume : Measure (Vec d)).prod volume) := by
      have hcomp : (fun p : Vec d × Vec d => scaledYukawaKernel d a lam (p.1 - p.2)) =
          (fun p : Vec d × Vec d => scaledYukawaKernel d a lam p.1) ∘ (fun p => (p.1 - p.2, p.2)) := rfl
      rw [hcomp]
      have hmp : MeasurePreserving (fun p : Vec d × Vec d => (p.1 - p.2, p.2))
          ((volume : Measure (Vec d)).prod volume) ((volume : Measure (Vec d)).prod volume) :=
        measurePreserving_sub_prod (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))
      exact (hK_int.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    exact (hsub_m.mul (hg.continuous.aestronglyMeasurable.comp_snd)).mul
      ((Lp.aestronglyMeasurable Ψ).norm.comp_fst)
  have hprod_int : Integrable
      (fun p : Vec d × Vec d => scaledYukawaKernel d a lam (p.1 - p.2) * g p.2 * ‖(Ψ : Vec d → K) p.1‖)
      ((volume : Measure (Vec d)).prod volume) := by
    rw [integrable_prod_iff hprod_meas]
    obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hcs
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · dsimp only
      have hKx : Integrable (fun y => scaledYukawaKernel d a lam (x - y)) volume :=
        hK_int.comp_sub_left x
      refine ((hKx.norm.const_mul (max Mg 0)).mul_const ‖(Ψ : Vec d → K) x‖).mono'
        (((hKx.aestronglyMeasurable).mul hg.continuous.aestronglyMeasurable).mul aestronglyMeasurable_const)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg _), mul_comm (max Mg 0)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hMg y).trans (le_max_left _ _)) (norm_nonneg _)) (norm_nonneg _)
    · have hwΨ : Integrable (fun x : Vec d => yukawaSmoothSol d a lam g x * ‖(Ψ : Vec d → K) x‖) volume :=
        hw2.integrable_mul (Lp.memLp Ψ).norm
      refine hwΨ.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      have hnn : ∀ y, ‖scaledYukawaKernel d a lam (x - y) * g y * ‖(Ψ : Vec d → K) x‖‖ =
          scaledYukawaKernel d a lam (x - y) * g y * ‖(Ψ : Vec d → K) x‖ := fun y =>
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (scaledYukawaKernel_nonneg ha _) (hg_nn y)) (norm_nonneg _))
      simp_rw [hnn]
      rw [integral_mul_const, ← yukawaSmoothSol_apply]
  have hL_fub : ∫ x : Vec d, yukawaSmoothSol d a lam g x * ‖(Ψ : Vec d → K) x‖ =
      ∫ x : Vec d, ∫ y : Vec d, scaledYukawaKernel d a lam (x - y) * g y * ‖(Ψ : Vec d → K) x‖ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [yukawaSmoothSol_apply, ← integral_mul_const]
  rw [hL_fub, integral_integral_swap hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [shiftedResolvent_scaledNegLaplacian_coe_ae d ha hlam (normLp Ψ)] with y hy
  have hR0_eq : (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) y).re =
      ∫ x : Vec d, scaledYukawaKernel d a lam (y - x) * ‖(Ψ : Vec d → K) x‖ := by
    rw [hy]
    have hcongr : ∫ x : Vec d, ((scaledYukawaKernel d a lam (y - x) : ℝ) : ℂ) * ((normLp Ψ : Vec d → ℂ) x) =
        ∫ x : Vec d, (((scaledYukawaKernel d a lam (y - x) * ‖(Ψ : Vec d → K) x‖ : ℝ)) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [normLp_coeFn_ae Ψ] with x hx
      rw [hx]; push_cast; rfl
    change (∫ x : Vec d, ((scaledYukawaKernel d a lam (y - x) : ℝ) : ℂ) * ((normLp Ψ : Vec d → ℂ) x)).re = _
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  rw [hR0_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hsym : scaledYukawaKernel d a lam (x - y) = scaledYukawaKernel d a lam (y - x) := by
    rw [← scaledYukawaKernel_neg a lam (y - x), neg_sub]
  rw [hsym]; ring

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- **Abstract Core Kato Diamagnetic Inequality**:
If `Φ, Ψ ∈ L²(ℝ^d; K)` satisfy for every `ε > 0` and every nonnegative `f ∈ C_c^∞(ℝ^d; ℝ)` the
regularized distributional subsolution bound
`∫ (a (-Δ f) + λ f) √(‖Φ‖² + ε²) ≤ ∫ f ‖Ψ‖ + λ ε ∫ f`,
then pointwise a.e., `‖Φ(x)‖ ≤ ((a (-Δ) + λ)⁻¹ ‖Ψ‖)(x)`. -/
theorem kato_diamagnetic_core_ineq {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (Φ Ψ : Lp K 2 (volume : Measure (Vec d)))
    (hineq : ∀ (ε : ℝ), 0 < ε →
      ∀ (f : Vec d → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
        ∫ x : Vec d, (a * (-laplacianR f x) + lam * f x) * Real.sqrt (‖(Φ : Vec d → K) x‖ ^ 2 + ε ^ 2) ≤
          (∫ x : Vec d, f x * ‖(Ψ : Vec d → K) x‖) + lam * ε * ∫ x : Vec d, f x) :
    ∀ᵐ x : Vec d ∂volume,
      ‖(Φ : Vec d → K) x‖ ≤
        (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  have hdist_f : ∀ (f : Vec d → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x : Vec d, (a * (-laplacianR f x) + lam * f x) * ‖(Φ : Vec d → K) x‖ ≤
        ∫ x : Vec d, f x * ‖(Ψ : Vec d → K) x‖ := fun f hf hcs hf_nn =>
    kato_diamagnetic_eps_limit Φ Ψ hf hcs (fun ε hε => hineq ε hε f hf hcs hf_nn)
  let R0Ψ : Vec d → ℝ := fun x =>
    (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) x).re
  have hR0Ψ_mem : MemLp R0Ψ 2 volume :=
    (Lp.memLp (shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ))).norm.mono'
      (Complex.continuous_re.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ))))
      (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm _)
  have hdiff_loc : LocallyIntegrable (fun x : Vec d => R0Ψ x - ‖(Φ : Vec d → K) x‖) volume :=
    (hR0Ψ_mem.sub (Lp.memLp Φ).norm).locallyIntegrable one_le_two
  suffices hnn_ae : ∀ᵐ x : Vec d ∂volume, 0 ≤ R0Ψ x - ‖(Φ : Vec d → K) x‖ by
    filter_upwards [hnn_ae] with x hx
    linarith
  refine ae_nonneg_of_integral_contDiff_mul_nonneg hdiff_loc fun g hg hcs hg_nn => ?_
  obtain ⟨hf_cd, hf_cs, hf_nn, hlim_w, hlim_g⟩ := cutoffYukawaApprox_properties ha hlam hg hcs
  set w := yukawaSmoothSol d a lam g
  set fn : ℕ → Vec d → ℝ := fun n x => scaledRadialCutoff d ((n : ℝ) + 1) x * w x
  have hw2 : MemLp w 2 volume := memLp_yukawaSmoothSol ha hlam (hg.continuous.memLp_of_hasCompactSupport hcs)
  have hg2 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hcs
  have hCS_lim : ∀ (u : ℕ → Vec d → ℝ) (v h : Vec d → ℝ),
      (∀ n, MemLp (u n) 2 volume) → MemLp v 2 volume → MemLp h 2 volume →
      Tendsto (fun n => ∫ x : Vec d, (u n x - v x) ^ 2) atTop (𝓝 0) →
      Tendsto (fun n => ∫ x : Vec d, u n x * h x) atTop (𝓝 (∫ x : Vec d, v x * h x)) := by
    intro u v h hu hv hh hsq
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n, ‖(∫ x : Vec d, u n x * h x) - ∫ x : Vec d, v x * h x‖ ≤
        Real.sqrt (∫ x : Vec d, (u n x - v x) ^ 2) * Real.sqrt (∫ x : Vec d, (h x) ^ 2) := fun n => by
      have hi1 : Integrable (fun x : Vec d => u n x * h x) volume := (hu n).integrable_mul hh
      have hi2 : Integrable (fun x : Vec d => v x * h x) volume := hv.integrable_mul hh
      rw [← integral_sub hi1 hi2]
      have heq : (fun x : Vec d => u n x * h x - v x * h x) = fun x => (u n x - v x) * h x := by
        ext x; ring
      rw [heq]
      have h1 : ‖∫ x : Vec d, (u n x - v x) * h x‖ ≤ ∫ x : Vec d, |u n x - v x| * |h x| := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
      have h2' : ∫ x : Vec d, |u n x - v x| * |h x| ≤
          Real.sqrt (∫ x : Vec d, (u n x - v x) ^ 2) * Real.sqrt (∫ x : Vec d, (h x) ^ 2) := by
        let f₁ : Lp ℝ 2 (volume : Measure (Vec d)) := ((hu n).sub hv).norm.toLp _
        let f₂ : Lp ℝ 2 (volume : Measure (Vec d)) := hh.norm.toLp _
        have hin : ∫ x : Vec d, |u n x - v x| * |h x| = ⟪f₁, f₂⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((hu n).sub hv).norm.coeFn_toLp, hh.norm.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, real_inner_eq_re_inner]
          simp [Real.norm_eq_abs, mul_comm]
        have hn1 : ‖f₁‖ = Real.sqrt (∫ x : Vec d, (u n x - v x) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg f₁), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [((hu n).sub hv).norm.coeFn_toLp] with x hx
          rw [hx, real_inner_self_eq_norm_sq]; simp [Real.norm_eq_abs, sq_abs]
        have hn2 : ‖f₂‖ = Real.sqrt (∫ x : Vec d, (h x) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg f₂), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hh.norm.coeFn_toLp] with x hx
          rw [hx, real_inner_self_eq_norm_sq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hin, ← hn1, ← hn2]
        exact (le_abs_self _).trans (abs_real_inner_le_norm f₁ f₂)
      exact h1.trans h2'
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    simpa using hsq.sqrt.mul_const (Real.sqrt (∫ x : Vec d, (h x) ^ 2))
  have hfn_L2 : ∀ n, MemLp (fn n) 2 volume := fun n =>
    (hf_cd n).continuous.memLp_of_hasCompactSupport (hf_cs n)
  have hLfn_L2 : ∀ n, MemLp (fun x => a * (-laplacianR (fn n) x) + lam * fn n x) 2 volume := fun n => by
    have hlap_cont : Continuous (laplacianR (fn n)) := continuous_laplacianR ((hf_cd n).of_le (by simp))
    have hlap_cs : HasCompactSupport (laplacianR (fn n)) := hasCompactSupport_laplacianR (hf_cs n)
    exact ((continuous_const.mul hlap_cont.neg).add (continuous_const.mul (hf_cd n).continuous)).memLp_of_hasCompactSupport
      ((hlap_cs.neg.mul_left).add ((hf_cs n).mul_left))
  have hlim1 := hCS_lim _ g (fun x => ‖(Φ : Vec d → K) x‖) hLfn_L2 hg2 (Lp.memLp Φ).norm hlim_g
  have hlim2 := hCS_lim fn w (fun x => ‖(Ψ : Vec d → K) x‖) hfn_L2 hw2 (Lp.memLp Ψ).norm hlim_w
  have hgw_le : ∫ x : Vec d, g x * ‖(Φ : Vec d → K) x‖ ≤ ∫ x : Vec d, w x * ‖(Ψ : Vec d → K) x‖ :=
    le_of_tendsto_of_tendsto hlim1 hlim2
      (Eventually.of_forall fun n => hdist_f (fn n) (hf_cd n) (hf_cs n) (hf_nn hg_nn n))
  rw [kato_diamagnetic_fubini ha hlam Ψ hg hcs hg_nn] at hgw_le
  have hsub_eq : ∫ x : Vec d, g x * (R0Ψ x - ‖(Φ : Vec d → K) x‖) =
      (∫ x : Vec d, g x * R0Ψ x) - ∫ x : Vec d, g x * ‖(Φ : Vec d → K) x‖ := by
    have hi1 : Integrable (fun x : Vec d => g x * R0Ψ x) volume := hg2.integrable_mul hR0Ψ_mem
    have hi2 : Integrable (fun x : Vec d => g x * ‖(Φ : Vec d → K) x‖) volume := hg2.integrable_mul (Lp.memLp Φ).norm
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  dsimp only [R0Ψ] at hsub_eq ⊢
  linarith

/-- **Extension of Kato Diamagnetic Inequality from an Operator Core to all `L²(ℝ^d; K)`**:
if `D` is an operator core of a nonnegative self-adjoint `H` and the resolvent bound holds for
all `Ψ = (H + λ) Φ` with `Φ ∈ D`, then it holds for EVERY `Ψ ∈ L²(ℝ^d; K)`. -/
theorem kato_diamagnetic_extend_of_core {d : ℕ} {a lam : ℝ} (_ha : 0 < a) (hlam : 0 < lam)
    {H : SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d)))}
    (hH0 : H.toPMap.IsSemiboundedBelow 0)
    {D : Submodule ℂ (Lp K 2 (volume : Measure (Vec d)))} (hcore : H.toPMap.HasCore D)
    (hcore_bd : ∀ Φ : D,
      ∀ᵐ x : Vec d ∂volume,
        ‖(Φ.1 : Vec d → K) x‖ ≤
          (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam
            (normLp (H.toPMap ⟨Φ.1, hcore.1 Φ.2⟩ + (lam : ℂ) • Φ.1)) : Lp ℂ 2 volume) : Vec d → ℂ) x).re)
    (Ψ : Lp K 2 (volume : Measure (Vec d))) :
    ∀ᵐ x : Vec d ∂volume,
      ‖(shiftedResolvent H.toPMap lam Ψ : Vec d → K) x‖ ≤
        (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  have hres : (-(lam : ℂ)) ∈ operatorResolventSet H.toPMap := by
    have h := (mem_operatorResolventSet_of_lt_lowerBound H.isSelfAdjoint hH0 (neg_lt_zero.mpr hlam)).1
    simpa using h
  let Φ0 : Lp K 2 (volume : Measure (Vec d)) := shiftedResolvent H.toPMap lam Ψ
  have hΦ0_dom : Φ0 ∈ H.toPMap.domain := resolvent_mem_domain hres Ψ
  have hΦ0_eq : H.toPMap ⟨Φ0, hΦ0_dom⟩ + (lam : ℂ) • Φ0 = Ψ := by
    have h := subScalar_resolvent_apply hres Ψ
    simpa [Φ0, shiftedResolvent, neg_smul, sub_neg_eq_add] using h
  have hcl : (H.toPMap.domRestrict D).IsClosable :=
    H.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem_graph : (Φ0, H.toPMap ⟨Φ0, hΦ0_dom⟩) ∈
      closure (((H.toPMap.domRestrict D).graph : Set (Lp K 2 volume × Lp K 2 volume))) := by
    rw [← Submodule.topologicalClosure_coe, hcl.graph_closure_eq_closure_graph, hcore.2]
    change (Φ0, H.toPMap ⟨Φ0, hΦ0_dom⟩) ∈ H.toPMap.graph
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨Φ0, hΦ0_dom⟩, rfl, rfl⟩
  rw [mem_closure_iff_seq_limit] at hmem_graph
  obtain ⟨p, hp_mem, hp_lim⟩ := hmem_graph
  have hp_spec : ∀ n, ∃ Φ : D, (p n).1 = Φ.1 ∧ (p n).2 = H.toPMap ⟨Φ.1, hcore.1 Φ.2⟩ := fun n => by
    have hpn : p n ∈ (H.toPMap.domRestrict D).graph := hp_mem n
    rw [LinearPMap.mem_graph_iff] at hpn
    obtain ⟨x, hx1, hx2⟩ := hpn
    exact ⟨⟨x.1, x.2.1⟩, hx1.symm, hx2.symm⟩
  choose Φn hΦn1 hΦn2 using hp_spec
  let Ψn : ℕ → Lp K 2 (volume : Measure (Vec d)) := fun n =>
    H.toPMap ⟨(Φn n).1, hcore.1 (Φn n).2⟩ + (lam : ℂ) • (Φn n).1
  have hΦn_lim : Tendsto (fun n => (Φn n).1) atTop (𝓝 Φ0) :=
    (continuous_fst.continuousAt.tendsto.comp hp_lim).congr hΦn1
  have hΨn_lim : Tendsto Ψn atTop (𝓝 Ψ) := by
    have h2 : Tendsto (fun n => H.toPMap ⟨(Φn n).1, hcore.1 (Φn n).2⟩) atTop (𝓝 (H.toPMap ⟨Φ0, hΦ0_dom⟩)) :=
      (continuous_snd.continuousAt.tendsto.comp hp_lim).congr hΦn2
    rw [← hΦ0_eq]
    exact h2.add (hΦn_lim.const_smul (lam : ℂ))
  have hnorm_lim : Tendsto (fun n => normLp (Ψn n)) atTop (𝓝 (normLp Ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_normLp_sub_le (Ψn n) Ψ) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp hΨn_lim
  have hR0_lim : Tendsto (fun n => shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp (Ψn n)))
      atTop (𝓝 (shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ))) :=
    (shiftedResolvent (scaledNegLaplacian d a).toPMap lam).continuous.continuousAt.tendsto.comp hnorm_lim
  obtain ⟨ns1, hns1_mono, hns1_ae⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hΦn_lim).exists_seq_tendsto_ae
  have hR0_sub : Tendsto (fun k => shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp (Ψn (ns1 k))))
      atTop (𝓝 (shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ))) :=
    hR0_lim.comp hns1_mono.tendsto_atTop
  obtain ⟨ns2, hns2_mono, hns2_ae⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hR0_sub).exists_seq_tendsto_ae
  have hbd_all : ∀ᵐ x : Vec d ∂volume, ∀ k : ℕ,
      ‖((Φn (ns1 (ns2 k))).1 : Vec d → K) x‖ ≤
        (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam
          (normLp (Ψn (ns1 (ns2 k)))) : Lp ℂ 2 volume) : Vec d → ℂ) x).re :=
    ae_all_iff.mpr fun k => hcore_bd (Φn (ns1 (ns2 k)))
  filter_upwards [hns1_ae, hns2_ae, hbd_all] with x hx1 hx2 hxbd
  have hL : Tendsto (fun k => ‖((Φn (ns1 (ns2 k))).1 : Vec d → K) x‖) atTop (𝓝 ‖(Φ0 : Vec d → K) x‖) :=
    (hx1.comp hns2_mono.tendsto_atTop).norm
  have hR : Tendsto (fun k =>
      (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam
        (normLp (Ψn (ns1 (ns2 k)))) : Lp ℂ 2 volume) : Vec d → ℂ) x).re)
      atTop (𝓝 (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) x).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hx2
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hxbd)

/-- **One-Stop Abstract Kato Diamagnetic Theorem**:
combines `kato_diamagnetic_core_ineq` and `kato_diamagnetic_extend_of_core`. -/
theorem kato_diamagnetic_of_core_ineq {d : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {H : SelfAdjointOperator (Lp K 2 (volume : Measure (Vec d)))}
    (hH0 : H.toPMap.IsSemiboundedBelow 0)
    {D : Submodule ℂ (Lp K 2 (volume : Measure (Vec d)))} (hcore : H.toPMap.HasCore D)
    (hineq : ∀ (Φ : D) (ε : ℝ), 0 < ε →
      ∀ (f : Vec d → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
        ∫ x : Vec d, (a * (-laplacianR f x) + lam * f x) * Real.sqrt (‖(Φ.1 : Vec d → K) x‖ ^ 2 + ε ^ 2) ≤
          (∫ x : Vec d, f x * ‖((H.toPMap ⟨Φ.1, hcore.1 Φ.2⟩ + (lam : ℂ) • Φ.1 : Lp K 2 volume) : Vec d → K) x‖) +
          lam * ε * ∫ x : Vec d, f x)
    (Ψ : Lp K 2 (volume : Measure (Vec d))) :
    ∀ᵐ x : Vec d ∂volume,
      ‖(shiftedResolvent H.toPMap lam Ψ : Vec d → K) x‖ ≤
        (((shiftedResolvent (scaledNegLaplacian d a).toPMap lam (normLp Ψ) : Lp ℂ 2 volume) : Vec d → ℂ) x).re :=
  kato_diamagnetic_extend_of_core ha hlam hH0 hcore
    (fun Φ => kato_diamagnetic_core_ineq ha hlam Φ.1
      (H.toPMap ⟨Φ.1, hcore.1 Φ.2⟩ + (lam : ℂ) • Φ.1) (hineq Φ))
    Ψ

end KatoDiamagnetic

end PauliFierzUV.Foundations.MinimalCoupling
