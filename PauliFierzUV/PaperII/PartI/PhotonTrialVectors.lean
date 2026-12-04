import PauliFierzUV.Foundations.Fock.PhotonSpace
import PauliFierzUV.PaperII.PartI.AngularIntegrals
import PauliFierzUV.PaperII.PartI.OctahedralSymmetry
import PauliFierzUV.PaperII.PartI.TrialOptimization

/-!
# Paper II, Part I: Concrete One-Photon Coupling and Trial Vectors in `TransversePhotonSpace 3`

This file constructs the exact Pauli–Fierz one-photon coupling vectors `u_{Λ,0,μ}` and the
Part I coherent-boost trial vectors `f_ε`, `k_μ f_ε`, and `ω f_ε` inside the concrete transverse
one-photon Hilbert space `TransversePhotonSpace 3` (Paper II, `arXiv:2610.34125`, Sections 2, 3, 5):

1. **Chiral octahedral subgroup** `octOrth : OctElem → Matrix.orthogonalGroup (Fin 3) ℝ` and
   unitary representation `octRotUnitary g := rotUnitary (octOrth g)` on `TransversePhotonSpace 3`.
2. **Radial transverse vector constructor** `transverseOfRealRad` and coordinate-weighted version
   `mulCoordTransverse`, proving `MemLp`, transversality, reality (`pointwiseConj` &
   `reflectionConj`), linearity in the polarization vector `v : Vec3`, and exact `O(3)` equivariance
   under `rotUnitary R`.
3. **Pauli–Fierz sharp-cutoff coupling vectors** `pfCouplingVec Λ μ : TransversePhotonSpace 3`:
   - `O(3)` rotation equivariance `rotUnitary R (pfCouplingVec Λ μ) = ∑ ν, R_{νμ} • pfCouplingVec Λ ν`
     (Lemma 5.1 one-photon input),
   - exact dilation scaling `dilateUnitary ha (pfCouplingVec Λ μ) = a • pfCouplingVec (Λ / a) μ`
     (Lemma 2.3 `lem:scaling` one-photon input).
4. **Part I trial vectors** `partITrialVec ε m k1 K`, `partITrialVecK μ ε m k1 K`, and
   `partITrialVecOmega ε m k1 K`:
   - Eq. (5.1) odd-coordinate orthogonality `⟪f_ε, k_μ f_ε⟫_ℂ = 0`,
   - Eq. (5.2) vertex inner product `⟪u_{Λ,0,μ}, f_ε⟫_ℂ = ε_μ · S` for `K ≤ Λ`,
   - Section 5.4 energy identity `Re ⟪f_ε, ω f_ε⟫_ℂ + (1/(2m)) ∑_μ ‖k_μ f_ε‖² = S` and recoil
     bound `∑_μ ‖k_μ f_ε‖² ≤ N_K`,
   - Exact transversality identity `∑_μ k_μ f_{e_μ} = 0`,
   - **Lemma 5.2(i)** on `TransversePhotonSpace 3`: both the 24-element octahedral-average
     vanishing for arbitrary real-linear functionals (no ground-state invariance needed) and
     pointwise vanishing for `O`-invariant functionals.
-/

noncomputable section

open MeasureTheory Set Real
open scoped InnerProductSpace BigOperators ENNReal Matrix

namespace PauliFierzUV.PaperII.PartI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock (TransversePhotonSpace rotUnitary rotUnitary_coeFn_ae
  dilateUnitary dilateUnitary_coeFn_ae orthVecEquiv orthVecEquiv_apply orthVecCEquiv
  orthVecCEquiv_apply pointwiseConj pointwiseConj_coeFn_ae reflectionConj reflectionConj_coeFn_ae
  vecCConj_apply)

/-! ### 1. Compatibility of `transverseProj` and Chiral Octahedral `O(3)` Embedding -/

lemma transverseProj_eq_fock (k v : Vec3) :
    PauliFierzUV.PaperII.PartI.transverseProj k v =
      PauliFierzUV.Foundations.Fock.transverseProj k v := rfl

/-- Embed the 24-element chiral octahedral group `OctElem` into `Matrix.orthogonalGroup (Fin 3) ℝ`. -/
def octOrth (g : OctElem) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨octMat g, by
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      octMat_transpose_mul g⟩

/-- Unitary representation of the 24-element chiral octahedral group on `TransversePhotonSpace 3`. -/
def octRotUnitary (g : OctElem) :
    TransversePhotonSpace 3 ≃ₗᵢ[ℂ] TransversePhotonSpace 3 :=
  rotUnitary (octOrth g)

lemma orthVecEquiv_octOrth_apply (g : OctElem) (v : Vec3) (i : Fin 3) :
    orthVecEquiv (octOrth g) v i = octApplyFun g v.ofLp i := by
  rw [orthVecEquiv_apply]
  change (Matrix.toEuclideanLin (octMat g) v) i = octApplyFun g v.ofLp i
  simp [Matrix.toEuclideanLin, octMat_mulVec]

lemma orthVecEquiv_stdBasis (R : Matrix.orthogonalGroup (Fin 3) ℝ) (μ : Fin 3) :
    orthVecEquiv R (stdBasis μ) = ∑ ν : Fin 3, (R.1 ν μ) • stdBasis ν := by
  ext i
  rw [orthVecEquiv_apply]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, stdBasis_apply, Finset.sum_apply]

lemma orthVecCEquiv_vecToComplex (R : Matrix.orthogonalGroup (Fin 3) ℝ) (v : Vec3) :
    orthVecCEquiv R (vecToComplex 3 v) = vecToComplex 3 (orthVecEquiv R v) := by
  ext i
  rw [orthVecCEquiv_apply, vecToComplex_apply, orthVecEquiv_apply]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma orthVecEquiv_inv_coord (R : Matrix.orthogonalGroup (Fin 3) ℝ) (k : Vec3) (μ : Fin 3) :
    (orthVecEquiv R⁻¹ k) μ = ∑ ν : Fin 3, R.1 ν μ * k ν := by
  rw [orthVecEquiv_apply]
  have hinv : (R⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1 = R.1ᵀ := by
    change star R.1 = R.1ᵀ
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hinv]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma orthVecEquiv_transverseProj (R : Matrix.orthogonalGroup (Fin 3) ℝ) (k v : Vec3) :
    orthVecEquiv R (transverseProj (orthVecEquiv R⁻¹ k) v) =
      transverseProj k (orthVecEquiv R v) := by
  have h1 := transverseProj_linearIsometryEquiv (orthVecEquiv R) (orthVecEquiv R⁻¹ k) v
  have hinv : orthVecEquiv R (orthVecEquiv R⁻¹ k) = k := by
    ext i
    rw [orthVecEquiv_apply, orthVecEquiv_apply]
    simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hinv] at h1
  exact h1.symm

/-! ### 2. Radial Transverse and Coordinate-Weighted Photon Vectors -/

private lemma measurable_transverseProj_vec (v : Vec3) :
    Measurable (fun k : Vec3 => vecToComplex 3 (transverseProj k v)) := by
  have hreal : Measurable (fun k : Vec3 => transverseProj k v) := by
    unfold transverseProj
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact measurable_const.sub
      (((continuous_id.inner continuous_const).measurable.div
        (continuous_norm.measurable.pow_const 2)).smul measurable_id)
  exact (vecToComplex 3).continuous.measurable.comp hreal

private lemma transverseOfRealRad_memLp (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    MemLp (fun k : Vec3 => (φ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k v)) 2 volume := by
  have hmeas : Measurable (fun k : Vec3 => (φ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k v)) :=
    (Complex.continuous_ofReal.measurable.comp (hφ_m.comp continuous_norm.measurable)).smul
      (measurable_transverseProj_vec v)
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
  refine (hφ_sq.mul_const (‖v‖ ^ 2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hn : ‖(φ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k v)‖ ^ 2 =
      (φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      (vecToComplex 3).norm_map]
  rw [hn]
  have hproj : ‖transverseProj k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    by_cases hk : k = 0
    · rw [hk, transverseProj_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [norm_sq_transverseProj k v hk]
      linarith [sq_nonneg (⟪v, k⟫_ℝ / ‖k‖)]
  exact mul_le_mul_of_nonneg_left hproj (sq_nonneg _)

/-- Construct an element of `TransversePhotonSpace 3` from a real radial profile `φ : ℝ → ℝ`
and polarization vector `v : Vec3`, representing `k ↦ (φ ‖k‖ : ℂ) • P_⊥(k̂) v`. -/
def transverseOfRealRad (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    TransversePhotonSpace 3 :=
  TransversePhotonSpace.mk ((transverseOfRealRad_memLp φ v hφ_m hφ_sq).toLp _) (by
    filter_upwards [(transverseOfRealRad_memLp φ v hφ_m hφ_sq).coeFn_toLp] with k hk
    rw [hk]
    have hsum : ∑ μ : Fin 3, (k μ : ℂ) * ((φ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k v)) μ =
        (φ ‖k‖ : ℂ) * ((⟪k, transverseProj k v⟫_ℝ : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [PiLp.smul_apply, vecToComplex_apply]
      ring
    rw [hsum, inner_self_transverseProj, Complex.ofReal_zero, mul_zero])

lemma transverseOfRealRad_coeFn_ae (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    ((transverseOfRealRad φ v hφ_m hφ_sq).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => (φ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k v) :=
  (transverseOfRealRad_memLp φ v hφ_m hφ_sq).coeFn_toLp

lemma transverseOfRealRad_add (φ : ℝ → ℝ) (v w : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    transverseOfRealRad φ (v + w) hφ_m hφ_sq =
      transverseOfRealRad φ v hφ_m hφ_sq + transverseOfRealRad φ w hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseOfRealRad_coeFn_ae φ (v + w) hφ_m hφ_sq,
    Lp.coeFn_add (transverseOfRealRad φ v hφ_m hφ_sq).toLp (transverseOfRealRad φ w hφ_m hφ_sq).toLp,
    transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq,
    transverseOfRealRad_coeFn_ae φ w hφ_m hφ_sq] with k h1 h2 h3 h4
  simp only [TransversePhotonSpace.toLp_add, Pi.add_apply] at h2 ⊢
  rw [h1, h2, h3, h4, transverseProj_add, map_add, smul_add]

lemma transverseOfRealRad_smul (φ : ℝ → ℝ) (c : ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    transverseOfRealRad φ (c • v) hφ_m hφ_sq =
      (c : ℂ) • transverseOfRealRad φ v hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseOfRealRad_coeFn_ae φ (c • v) hφ_m hφ_sq,
    Lp.coeFn_smul (c : ℂ) (transverseOfRealRad φ v hφ_m hφ_sq).toLp,
    transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq] with k h1 h2 h3
  simp only [TransversePhotonSpace.toLp_smul, Pi.smul_apply] at h2 ⊢
  rw [h1, h2, h3, transverseProj_smul, (vecToComplex 3).map_smul]
  ext i
  simp [PiLp.smul_apply, Complex.real_smul]
  ring

lemma transverseOfRealRad_sum {ι : Type*} (s : Finset ι) (φ : ℝ → ℝ) (v : ι → Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    transverseOfRealRad φ (∑ i ∈ s, v i) hφ_m hφ_sq =
      ∑ i ∈ s, transverseOfRealRad φ (v i) hφ_m hφ_sq := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply TransversePhotonSpace.ext_ae
      filter_upwards [transverseOfRealRad_coeFn_ae φ 0 hφ_m hφ_sq,
        Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)] with k h1 h2
      simp only [Finset.sum_empty, TransversePhotonSpace.toLp_zero] at h2 ⊢
      rw [h1, h2, transverseProj_eq_fock, PauliFierzUV.Foundations.Fock.transverseProj_zero_right,
        map_zero, smul_zero]
      rfl
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, transverseOfRealRad_add, ih]

lemma rotUnitary_transverseOfRealRad (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    rotUnitary R (transverseOfRealRad φ v hφ_m hφ_sq) =
      transverseOfRealRad φ (orthVecEquiv R v) hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  have hqmp := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  filter_upwards [rotUnitary_coeFn_ae R (transverseOfRealRad φ v hφ_m hφ_sq),
    hqmp.ae_eq_comp (transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq),
    transverseOfRealRad_coeFn_ae φ (orthVecEquiv R v) hφ_m hφ_sq] with k h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, map_smul, (orthVecEquiv R⁻¹).norm_map, orthVecCEquiv_vecToComplex,
    orthVecEquiv_transverseProj]

lemma pointwiseConj_transverseOfRealRad (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    (pointwiseConj 3).toEquiv (transverseOfRealRad φ v hφ_m hφ_sq) =
      transverseOfRealRad φ v hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [pointwiseConj_coeFn_ae (transverseOfRealRad φ v hφ_m hφ_sq),
    transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq] with k h1 h2
  rw [h1, h2]
  ext μ
  simp [vecCConj_apply, PiLp.smul_apply, vecToComplex_apply]

lemma reflectionConj_transverseOfRealRad (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume) :
    (reflectionConj 3).toEquiv (transverseOfRealRad φ v hφ_m hφ_sq) =
      transverseOfRealRad φ v hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  have hneg_mp : MeasurePreserving (fun k : Vec3 => -k) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Vec3)).measurePreserving
  filter_upwards [reflectionConj_coeFn_ae (transverseOfRealRad φ v hφ_m hφ_sq),
    hneg_mp.quasiMeasurePreserving.ae_eq_comp (transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq),
    transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq] with k h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, norm_neg, transverseProj_neg]
  ext μ
  simp [vecCConj_apply, PiLp.smul_apply, vecToComplex_apply]

/-- Inner product of two radial transverse vectors in `TransversePhotonSpace 3`. -/
lemma inner_transverseOfRealRad (φ₁ φ₂ : ℝ → ℝ) (v₁ v₂ : Vec3)
    (hφ₁_m : Measurable φ₁) (hφ₁_sq : Integrable (fun k : Vec3 => (φ₁ ‖k‖) ^ 2) volume)
    (hφ₂_m : Measurable φ₂) (hφ₂_sq : Integrable (fun k : Vec3 => (φ₂ ‖k‖) ^ 2) volume) :
    ⟪transverseOfRealRad φ₁ v₁ hφ₁_m hφ₁_sq, transverseOfRealRad φ₂ v₂ hφ₂_m hφ₂_sq⟫_ℂ =
      ((∫ k : Vec3, φ₁ ‖k‖ * φ₂ ‖k‖ * ⟪transverseProj k v₁, transverseProj k v₂⟫_ℝ : ℝ) : ℂ) := by
  rw [← TransversePhotonSpace.inner_toLp, L2.inner_def]
  have hae : (fun k : Vec3 =>
      ⟪(transverseOfRealRad φ₁ v₁ hφ₁_m hφ₁_sq).toLp k,
       (transverseOfRealRad φ₂ v₂ hφ₂_m hφ₂_sq).toLp k⟫_ℂ) =ᵐ[volume]
      fun k => ((φ₁ ‖k‖ * φ₂ ‖k‖ * ⟪transverseProj k v₁, transverseProj k v₂⟫_ℝ : ℝ) : ℂ) := by
    filter_upwards [transverseOfRealRad_coeFn_ae φ₁ v₁ hφ₁_m hφ₁_sq,
      transverseOfRealRad_coeFn_ae φ₂ v₂ hφ₂_m hφ₂_sq] with k h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      PauliFierzUV.Foundations.Fock.inner_vecToComplex_vecToComplex]
    push_cast
    ring
  rw [integral_congr_ae hae]
  exact integral_ofReal (f := fun k : Vec3 =>
    φ₁ ‖k‖ * φ₂ ‖k‖ * ⟪transverseProj k v₁, transverseProj k v₂⟫_ℝ)

private lemma mulCoordTransverse_memLp (μ : Fin 3) (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    MemLp (fun k : Vec3 => ((k μ * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k v)) 2 volume := by
  have hmeas : Measurable (fun k : Vec3 =>
      ((k μ * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k v)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable.mul
        (hφ_m.comp continuous_norm.measurable))).smul (measurable_transverseProj_vec v)
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
  refine (hφ_sq.mul_const (‖v‖ ^ 2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hn : ‖((k μ * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k v)‖ ^ 2 =
      (k μ) ^ 2 * (φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      (vecToComplex 3).norm_map]
  rw [hn]
  have hcoord : (k μ) ^ 2 ≤ ‖k‖ ^ 2 := by
    have h1 : |k μ| ≤ ‖k‖ := PiLp.norm_apply_le k μ
    rw [← sq_abs (k μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hproj : ‖transverseProj k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    by_cases hk : k = 0
    · rw [hk, transverseProj_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [norm_sq_transverseProj k v hk]
      linarith [sq_nonneg (⟪v, k⟫_ℝ / ‖k‖)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcoord (sq_nonneg _)) hproj
    (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Construct a coordinate-weighted transverse vector `k ↦ (k_μ * φ ‖k‖ : ℂ) • P_⊥(k̂) v` in
`TransversePhotonSpace 3`. -/
def mulCoordTransverse (μ : Fin 3) (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    TransversePhotonSpace 3 :=
  TransversePhotonSpace.mk ((mulCoordTransverse_memLp μ φ v hφ_m hφ_sq).toLp _) (by
    filter_upwards [(mulCoordTransverse_memLp μ φ v hφ_m hφ_sq).coeFn_toLp] with k hk
    rw [hk]
    have hsum : ∑ ν : Fin 3, (k ν : ℂ) *
          (((k μ * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k v)) ν =
        ((k μ * φ ‖k‖ : ℝ) : ℂ) * ((⟪k, transverseProj k v⟫_ℝ : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp [PiLp.smul_apply, vecToComplex_apply]
      ring
    rw [hsum, inner_self_transverseProj, Complex.ofReal_zero, mul_zero])

lemma mulCoordTransverse_coeFn_ae (μ : Fin 3) (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    ((mulCoordTransverse μ φ v hφ_m hφ_sq).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((k μ * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k v) :=
  (mulCoordTransverse_memLp μ φ v hφ_m hφ_sq).coeFn_toLp

lemma mulCoordTransverse_add (μ : Fin 3) (φ : ℝ → ℝ) (v w : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    mulCoordTransverse μ φ (v + w) hφ_m hφ_sq =
      mulCoordTransverse μ φ v hφ_m hφ_sq + mulCoordTransverse μ φ w hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [mulCoordTransverse_coeFn_ae μ φ (v + w) hφ_m hφ_sq,
    Lp.coeFn_add (mulCoordTransverse μ φ v hφ_m hφ_sq).toLp
      (mulCoordTransverse μ φ w hφ_m hφ_sq).toLp,
    mulCoordTransverse_coeFn_ae μ φ v hφ_m hφ_sq,
    mulCoordTransverse_coeFn_ae μ φ w hφ_m hφ_sq] with k h1 h2 h3 h4
  simp only [TransversePhotonSpace.toLp_add, Pi.add_apply] at h2 ⊢
  rw [h1, h2, h3, h4, transverseProj_add, map_add, smul_add]

lemma mulCoordTransverse_smul (μ : Fin 3) (φ : ℝ → ℝ) (c : ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    mulCoordTransverse μ φ (c • v) hφ_m hφ_sq =
      (c : ℂ) • mulCoordTransverse μ φ v hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [mulCoordTransverse_coeFn_ae μ φ (c • v) hφ_m hφ_sq,
    Lp.coeFn_smul (c : ℂ) (mulCoordTransverse μ φ v hφ_m hφ_sq).toLp,
    mulCoordTransverse_coeFn_ae μ φ v hφ_m hφ_sq] with k h1 h2 h3
  simp only [TransversePhotonSpace.toLp_smul, Pi.smul_apply] at h2 ⊢
  rw [h1, h2, h3, transverseProj_smul, (vecToComplex 3).map_smul]
  ext i
  simp [PiLp.smul_apply, Complex.real_smul]
  ring

/-- **Paper II, Lemma 5.2(i) one-photon rotation equivariance**:
`rotUnitary R (k_μ f_v) = ∑_ν R_{νμ} • (k_ν f_{R v})`. -/
theorem rotUnitary_mulCoordTransverse (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (μ : Fin 3) (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    rotUnitary R (mulCoordTransverse μ φ v hφ_m hφ_sq) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) • mulCoordTransverse ν φ (orthVecEquiv R v) hφ_m hφ_sq := by
  apply TransversePhotonSpace.ext_ae
  have hqmp := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  have hsum_ae : ((∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
      mulCoordTransverse ν φ (orthVecEquiv R v) hφ_m hφ_sq).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        (((k ν * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k (orthVecEquiv R v))) := by
    have htoLp : (∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        mulCoordTransverse ν φ (orthVecEquiv R v) hφ_m hφ_sq).toLp =
        ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
          (mulCoordTransverse ν φ (orthVecEquiv R v) hφ_m hφ_sq).toLp := by
      simp only [Fin.sum_univ_three, TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_smul]
    rw [htoLp]
    filter_upwards [Lp.coeFn_add (((R.1 0 μ : ℝ) : ℂ) •
        (mulCoordTransverse 0 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp +
        ((R.1 1 μ : ℝ) : ℂ) • (mulCoordTransverse 1 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp)
        (((R.1 2 μ : ℝ) : ℂ) • (mulCoordTransverse 2 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp),
      Lp.coeFn_add (((R.1 0 μ : ℝ) : ℂ) •
        (mulCoordTransverse 0 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp)
        (((R.1 1 μ : ℝ) : ℂ) • (mulCoordTransverse 1 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp),
      Lp.coeFn_smul ((R.1 0 μ : ℝ) : ℂ) (mulCoordTransverse 0 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp,
      Lp.coeFn_smul ((R.1 1 μ : ℝ) : ℂ) (mulCoordTransverse 1 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp,
      Lp.coeFn_smul ((R.1 2 μ : ℝ) : ℂ) (mulCoordTransverse 2 φ (orthVecEquiv R v) hφ_m hφ_sq).toLp,
      mulCoordTransverse_coeFn_ae 0 φ (orthVecEquiv R v) hφ_m hφ_sq,
      mulCoordTransverse_coeFn_ae 1 φ (orthVecEquiv R v) hφ_m hφ_sq,
      mulCoordTransverse_coeFn_ae 2 φ (orthVecEquiv R v) hφ_m hφ_sq]
      with k ha1 ha2 hs0 hs1 hs2 hc0 hc1 hc2
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply] at ha1 ha2 hs0 hs1 hs2 ⊢
    rw [ha1, ha2, hs0, hs1, hs2, hc0, hc1, hc2]
  filter_upwards [rotUnitary_coeFn_ae R (mulCoordTransverse μ φ v hφ_m hφ_sq),
    hqmp.ae_eq_comp (mulCoordTransverse_coeFn_ae μ φ v hφ_m hφ_sq), hsum_ae] with k h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, map_smul, (orthVecEquiv R⁻¹).norm_map, orthVecCEquiv_vecToComplex,
    orthVecEquiv_transverseProj, orthVecEquiv_inv_coord]
  rw [Finset.sum_mul]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  ring

/-- **Paper II, Lemma 5.2(i) transversality trace identity**:
`∑_μ k_μ f_{e_μ} = 0` in `TransversePhotonSpace 3`. -/
theorem sum_mulCoordTransverse_stdBasis_eq_zero (φ : ℝ → ℝ)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    ∑ μ : Fin 3, mulCoordTransverse μ φ (stdBasis μ) hφ_m hφ_sq = 0 := by
  apply TransversePhotonSpace.ext_ae
  have htoLp : (∑ μ : Fin 3, mulCoordTransverse μ φ (stdBasis μ) hφ_m hφ_sq).toLp =
      ∑ μ : Fin 3, (mulCoordTransverse μ φ (stdBasis μ) hφ_m hφ_sq).toLp := by
    simp only [Fin.sum_univ_three, TransversePhotonSpace.toLp_add]
  rw [htoLp, TransversePhotonSpace.toLp_zero]
  filter_upwards [Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3),
    Lp.coeFn_add ((mulCoordTransverse 0 φ (stdBasis 0) hφ_m hφ_sq).toLp +
      (mulCoordTransverse 1 φ (stdBasis 1) hφ_m hφ_sq).toLp)
      (mulCoordTransverse 2 φ (stdBasis 2) hφ_m hφ_sq).toLp,
    Lp.coeFn_add (mulCoordTransverse 0 φ (stdBasis 0) hφ_m hφ_sq).toLp
      (mulCoordTransverse 1 φ (stdBasis 1) hφ_m hφ_sq).toLp,
    mulCoordTransverse_coeFn_ae 0 φ (stdBasis 0) hφ_m hφ_sq,
    mulCoordTransverse_coeFn_ae 1 φ (stdBasis 1) hφ_m hφ_sq,
    mulCoordTransverse_coeFn_ae 2 φ (stdBasis 2) hφ_m hφ_sq] with k h0 ha1 ha2 hc0 hc1 hc2
  simp only [Fin.sum_univ_three, Pi.add_apply] at ha1 ha2 ⊢
  rw [h0, ha1, ha2, hc0, hc1, hc2]
  have hcomb : ∀ i : Fin 3,
      (((k 0 * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k (stdBasis 0)) +
       ((k 1 * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k (stdBasis 1)) +
       ((k 2 * φ ‖k‖ : ℝ) : ℂ) • vecToComplex 3 (transverseProj k (stdBasis 2))) i =
      (φ ‖k‖ : ℂ) * ((transverseProj k (∑ μ : Fin 3, k μ • stdBasis μ) i : ℝ) : ℂ) := fun i => by
    rw [transverseProj_sum, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, vecToComplex_apply, transverseProj_smul,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  ext i
  rw [hcomb i, ← vec_eq_sum_stdBasis k, transverseProj_self]
  simp

/-- **Paper II, Equation (5.1)**: `⟪f_v, k_μ f_v⟫_ℂ = 0` by oddness under `k ↦ -k`. -/
theorem inner_transverseOfRealRad_mulCoord_eq_zero (μ : Fin 3) (φ : ℝ → ℝ) (v : Vec3)
    (hφ_m : Measurable φ) (hφ_sq : Integrable (fun k : Vec3 => (φ ‖k‖) ^ 2) volume)
    (hφ_ksq : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * (φ ‖k‖) ^ 2) volume) :
    ⟪transverseOfRealRad φ v hφ_m hφ_sq, mulCoordTransverse μ φ v hφ_m hφ_ksq⟫_ℂ = 0 := by
  rw [← TransversePhotonSpace.inner_toLp, L2.inner_def]
  have hae : (fun k : Vec3 =>
      ⟪(transverseOfRealRad φ v hφ_m hφ_sq).toLp k,
       (mulCoordTransverse μ φ v hφ_m hφ_ksq).toLp k⟫_ℂ) =ᵐ[volume]
      fun k => ((k μ * ((φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [transverseOfRealRad_coeFn_ae φ v hφ_m hφ_sq,
      mulCoordTransverse_coeFn_ae μ φ v hφ_m hφ_ksq] with k h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      PauliFierzUV.Foundations.Fock.inner_vecToComplex_vecToComplex, real_inner_self_eq_norm_sq]
    push_cast
    ring
  rw [integral_congr_ae hae]
  have hof : (∫ a : Vec3, ((a μ * ((φ ‖a‖) ^ 2 * ‖transverseProj a v‖ ^ 2) : ℝ) : ℂ)) =
      ((∫ k : Vec3, k μ * ((φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2) : ℝ) : ℂ) := integral_ofReal
  rw [hof]
  have hodd : ∫ k : Vec3, k μ * ((φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2) = 0 := by
    have hneg : ∫ k : Vec3, k μ * ((φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2) =
        ∫ k : Vec3, (-k) μ * ((φ ‖-k‖) ^ 2 * ‖transverseProj (-k) v‖ ^ 2) :=
      ((LinearIsometryEquiv.neg ℝ (E := Vec3)).measurePreserving.integral_comp
        (LinearIsometryEquiv.neg ℝ (E := Vec3)).toHomeomorph.measurableEmbedding
        (fun k : Vec3 => k μ * ((φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2))).symm
    have hneg2 : (fun k : Vec3 => (-k) μ * ((φ ‖-k‖) ^ 2 * ‖transverseProj (-k) v‖ ^ 2)) =
        fun k : Vec3 => -(k μ * ((φ ‖k‖) ^ 2 * ‖transverseProj k v‖ ^ 2)) := by
      ext k; simp [norm_neg, transverseProj_neg]
    rw [hneg2, integral_neg] at hneg
    linarith
  rw [hodd, Complex.ofReal_zero]

/-! ### 3. Pauli–Fierz Sharp-Cutoff Coupling Vector `pfCouplingVec` -/

/-- Radial coupling profile `r ↦ 1_{r ≤ Λ} / √((2π)³ (2 r))` (`0` at `r = 0`). -/
def pfCouplingRad (Λ : ℝ) (r : ℝ) : ℝ :=
  if r ≤ Λ then Real.sqrt (1 / ((2 * π) ^ 3 * (2 * r))) else 0

lemma measurable_pfCouplingRad (Λ : ℝ) : Measurable (pfCouplingRad Λ) := by
  unfold pfCouplingRad
  exact Measurable.ite (measurableSet_Iic)
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))
    measurable_const

lemma integrable_pfCouplingRad_sq {Λ : ℝ} (_hΛ : 0 < Λ) :
    Integrable (fun k : Vec3 => (pfCouplingRad Λ ‖k‖) ^ 2) volume := by
  let Φ : ℝ → ℝ := (Ioc 0 Λ).indicator (fun r => 1 / ((2 * π) ^ 3 * (2 * r)))
  have hΦ_m : Measurable Φ :=
    (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))).indicator
      measurableSet_Ioc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun r => r / (16 * π ^ 3)) := by
      ext r
      by_cases hr : r ∈ Ioc (0 : ℝ) Λ
      · simp only [Φ, Set.indicator_of_mem hr]
        have hr0 : r ≠ 0 := hr.1.ne'
        field_simp [hr0, Real.pi_pos.ne']; ring
      · simp [Φ, Set.indicator_of_notMem hr]
    rw [heq]
    have hsub : Ioc (0 : ℝ) Λ ⊆ Ioi 0 := fun _ hr => hr.1
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 hsub]
    exact (continuous_id.div_const (16 * π ^ 3)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hbase := integrable_vec3_spherical (norm_stdBasis 2) Φ (fun _ => 1) hΦ_m measurable_const
    hΦ_int (by simpa using Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine hbase.congr ?_
  have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
  filter_upwards [h0] with k hk
  have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk
  simp only [mul_one, pfCouplingRad, Φ]
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, ↓reduceIte, Set.indicator_of_mem (show ‖k‖ ∈ Ioc 0 Λ from ⟨hkpos, hle⟩)]
    rw [Real.sq_sqrt (by positivity)]
  · simp [hle]

/-- **Sharp-cutoff Pauli–Fierz coupling vector** `u_{Λ,0,μ} ∈ TransversePhotonSpace 3`
(Paper II, Sections 2.1 and 3.1). -/
def pfCouplingVec {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) : TransversePhotonSpace 3 :=
  transverseOfRealRad (pfCouplingRad Λ) (stdBasis μ)
    (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)

/-- **Paper II, Lemma 5.1 one-photon rotation equivariance**:
`rotUnitary R (u_{Λ,0,μ}) = ∑_ν R_{νμ} • u_{Λ,0,ν}`. -/
theorem rotUnitary_pfCouplingVec (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    rotUnitary R (pfCouplingVec hΛ μ) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) • pfCouplingVec hΛ ν := by
  unfold pfCouplingVec
  rw [rotUnitary_transverseOfRealRad, orthVecEquiv_stdBasis, transverseOfRealRad_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact transverseOfRealRad_smul _ _ _ _ _

/-- **Paper II, Lemma 2.3 (`lem:scaling`) one-photon dilation scaling**:
for `a > 0`, `dilateUnitary ha (u_{Λ,0,μ}) = a • u_{Λ / a, 0, μ}`. -/
theorem dilateUnitary_pfCouplingVec {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) (μ : Fin 3) :
    dilateUnitary ha (pfCouplingVec hΛ μ) =
      (a : ℂ) • pfCouplingVec (div_pos hΛ ha) μ := by
  apply TransversePhotonSpace.ext_ae
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure Vec3) ha.ne'
  filter_upwards [dilateUnitary_coeFn_ae ha (pfCouplingVec hΛ μ),
    hqmp.ae_eq_comp (transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis μ)
      (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)),
    Lp.coeFn_smul (a : ℂ) (pfCouplingVec (div_pos hΛ ha) μ).toLp,
    transverseOfRealRad_coeFn_ae (pfCouplingRad (Λ / a)) (stdBasis μ)
      (measurable_pfCouplingRad (Λ / a)) (integrable_pfCouplingRad_sq (div_pos hΛ ha))]
    with k h1 h2 h3 h4
  simp only [Function.comp_apply, TransversePhotonSpace.toLp_smul, Pi.smul_apply] at h2 h3 ⊢
  rw [h1, h3]
  unfold pfCouplingVec
  rw [h2, h4, smul_smul, smul_smul]
  have hnorm : ‖a • k‖ = a * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
  have hproj : transverseProj (a • k) (stdBasis μ) = transverseProj k (stdBasis μ) :=
    PauliFierzUV.Foundations.Fock.transverseProj_scale ha.ne' k (stdBasis μ)
  rw [hnorm, hproj]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  unfold pfCouplingRad
  have hiff : a * ‖k‖ ≤ Λ ↔ ‖k‖ ≤ Λ / a := by
    rw [le_div_iff₀' ha]
  by_cases hle : ‖k‖ ≤ Λ / a
  · have hle' : a * ‖k‖ ≤ Λ := hiff.2 hle
    simp only [hle, hle', ↓reduceIte]
    have hpow : a ^ (((3 : ℕ) : ℝ) / 2) = a * Real.sqrt a := by
      have hsplit : ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [hsplit, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * (a * ‖k‖)))) =
        (Real.sqrt a)⁻¹ * Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) := by
      have hrew : 1 / ((2 * π) ^ 3 * (2 * (a * ‖k‖))) =
          a⁻¹ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) := by ring
      rw [hrew, Real.sqrt_mul (inv_nonneg.2 ha.le), Real.sqrt_inv]
    rw [hpow, hsq]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    field_simp [hsa]
  · have hle' : ¬ a * ‖k‖ ≤ Λ := fun h => hle (hiff.1 h)
    simp [hle, hle']

/-! ### 4. Paper II Part I Trial Vectors `f_ε`, `k_μ f_ε`, and `ω f_ε` -/

/-- Radial profile `g_p(r) = 1_{[k1,K]}(r) · r^p · ϰ(r) · Ω_m(r)⁻¹` for `p = 0, 1`. -/
def partIRadProfile (p : ℕ) (m k1 K : ℝ) (r : ℝ) : ℝ :=
  (Icc k1 K).indicator
    (fun r => r ^ p * Real.sqrt (1 / ((2 * π) ^ 3 * (2 * r))) * (omegaDisp m r)⁻¹) r

lemma measurable_partIRadProfile (p : ℕ) (m k1 K : ℝ) :
    Measurable (partIRadProfile p m k1 K) := by
  unfold partIRadProfile
  refine (((measurable_id.pow_const p).mul
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))).mul
    ((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv)).indicator
    measurableSet_Icc

lemma integrable_partIRadProfile_sq (p q : ℕ) {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) :
    Integrable (fun k : Vec3 => ‖k‖ ^ q * (partIRadProfile p m k1 K ‖k‖) ^ 2) volume := by
  let Φ : ℝ → ℝ := (Icc k1 K).indicator
    (fun r => r ^ (q + 2 * p) * (1 / ((2 * π) ^ 3 * (2 * r))) * (omegaDisp m r)⁻¹ ^ 2)
  have hΦ_m : Measurable Φ :=
    (((measurable_id.pow_const (q + 2 * p)).mul
      (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id)))).mul
      (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).pow_const 2)).indicator
      measurableSet_Icc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Icc k1 K).indicator
        (fun r => r ^ 2 * (r ^ (q + 2 * p) * (1 / ((2 * π) ^ 3 * (2 * r))) * (omegaDisp m r)⁻¹ ^ 2)) := by
      ext r; by_cases hr : r ∈ Icc k1 K <;> simp [Φ, Set.indicator, hr]
    rw [heq]
    have hsub : Icc k1 K ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_lt_of_le hk1 hr.1
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Icc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub]
    refine ContinuousOn.integrableOn_Icc fun r hr => ?_
    have hr0 : 0 < r := lt_of_lt_of_le hk1 hr.1
    have hω : omegaDisp m r ≠ 0 := (omegaDisp_pos hm hr0).ne'
    have hden : (2 * π) ^ 3 * (2 * r) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (by positivity)) (mul_ne_zero two_ne_zero hr0.ne')
    exact ((continuousAt_id.pow 2).mul
      (((continuousAt_id.pow (q + 2 * p)).mul
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))
          hden)).mul
        (((continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))).inv₀ hω).pow 2))).continuousWithinAt
  have hbase := integrable_vec3_spherical (norm_stdBasis 2) Φ (fun _ => 1) hΦ_m measurable_const
    hΦ_int (by simpa using Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine hbase.congr (ae_of_all _ fun k => ?_)
  simp only [mul_one, partIRadProfile, Φ]
  by_cases hmem : ‖k‖ ∈ Icc k1 K
  · simp only [Set.indicator_of_mem hmem]
    have hk0 : 0 < ‖k‖ := lt_of_lt_of_le hk1 hmem.1
    have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) ^ 2 = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow (‖k‖ ^ p * _) _, mul_pow (‖k‖ ^ p) _, hsq, pow_add, pow_mul, sq]
    ring
  · simp [Set.indicator_of_notMem hmem]

/-- **Paper II, Section 5.1 trial vector** `f_ε ∈ TransversePhotonSpace 3`:
`f_ε(k) = ϰ_k Ω_k⁻¹ 1_{[k1,K]}(|k|) P_⊥(k̂) ε`. -/
def partITrialVec (ε : Vec3) {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) :
    TransversePhotonSpace 3 :=
  transverseOfRealRad (partIRadProfile 0 m k1 K) ε
    (measurable_partIRadProfile 0 m k1 K)
    (by simpa using integrable_partIRadProfile_sq 0 0 hm hk1)

/-- **Paper II, Section 5.1 weighted trial vector** `k_μ f_ε ∈ TransversePhotonSpace 3`. -/
def partITrialVecK (μ : Fin 3) (ε : Vec3) {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) :
    TransversePhotonSpace 3 :=
  mulCoordTransverse μ (partIRadProfile 0 m k1 K) ε
    (measurable_partIRadProfile 0 m k1 K)
    (integrable_partIRadProfile_sq 0 2 hm hk1)

/-- **Paper II, Section 5.1 energy-weighted trial vector** `ω f_ε ∈ TransversePhotonSpace 3`. -/
def partITrialVecOmega (ε : Vec3) {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) :
    TransversePhotonSpace 3 :=
  transverseOfRealRad (partIRadProfile 1 m k1 K) ε
    (measurable_partIRadProfile 1 m k1 K)
    (by simpa using integrable_partIRadProfile_sq 1 0 hm hk1)

/-- **Paper II, Equation (5.1)**: `⟪f_ε, k_μ f_ε⟫_ℂ = 0`. -/
theorem partITrialVec_inner_k_eq_zero (μ : Fin 3) (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) :
    ⟪partITrialVec ε hm hk1 (K := K), partITrialVecK μ ε hm hk1 (K := K)⟫_ℂ = 0 :=
  inner_transverseOfRealRad_mulCoord_eq_zero μ _ ε _ _ _

/-- **Paper II, Equation (5.2)**: for `0 < k1 < K ≤ Λ`,
`⟪u_{Λ,0,μ}, f_ε⟫_ℂ = ε_μ · S`. -/
theorem pfCouplingVec_inner_partITrialVec (μ : Fin 3) (ε : Vec3) {m k1 K Λ : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) (hKΛ : K ≤ Λ) :
    ⟪pfCouplingVec (lt_trans (lt_trans hk1 hK) (lt_of_le_of_lt hKΛ (lt_add_one Λ)) |>
        fun _ => lt_of_lt_of_le (lt_trans hk1 hK) hKΛ) μ,
      partITrialVec ε hm hk1 (K := K)⟫_ℂ = ((ε μ * partIS m k1 K : ℝ) : ℂ) := by
  unfold pfCouplingVec partITrialVec
  rw [inner_transverseOfRealRad]
  congr 1
  rw [← partI_vertex_3d_eq μ ε hm hk1 hK]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  unfold pfCouplingRad partIRadProfile varkappaSq
  by_cases hmem : ‖k‖ ∈ Icc k1 K
  · have hle : ‖k‖ ≤ Λ := le_trans hmem.2 hKΛ
    have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk1 hmem.1
    simp only [hle, ↓reduceIte, Set.indicator_of_mem hmem, pow_zero, one_mul]
    have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
        Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) :=
      Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
          (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹) *
          ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ
          = (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
              Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))) * (omegaDisp m ‖k‖)⁻¹ *
              ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ := by ring
      _ = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp m ‖k‖)⁻¹ *
            ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ := by rw [hsq]
  · simp [Set.indicator_of_notMem hmem]

/-- **Paper II, Section 5.4 recoil norm-squared identity**:
`∑_μ ‖k_μ f_ε‖² = ∫ |k|² ϰ_k² g(|k|)² |P_⊥(k̂) ε|² d³k ≤ N_K`. -/
theorem sum_norm_sq_partITrialVecK_eq (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) :
    ∑ μ : Fin 3, ‖partITrialVecK μ ε hm hk1 (K := K)‖ ^ 2 =
      ∫ k : Vec3, ‖k‖ ^ 2 * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2 := by
  have hterm : ∀ μ : Fin 3,
      ‖partITrialVecK μ ε hm hk1 (K := K)‖ ^ 2 =
        ∫ k : Vec3, (k μ) ^ 2 * varkappaSq k *
          ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2 := fun μ => by
    have hnorm : ‖partITrialVecK μ ε hm hk1 (K := K)‖ ^ 2 =
        (⟪partITrialVecK μ ε hm hk1 (K := K), partITrialVecK μ ε hm hk1 (K := K)⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖partITrialVecK μ ε hm hk1 (K := K)‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, ← TransversePhotonSpace.inner_toLp, L2.inner_def]
    have hae : (fun k : Vec3 =>
        ⟪(partITrialVecK μ ε hm hk1 (K := K)).toLp k,
         (partITrialVecK μ ε hm hk1 (K := K)).toLp k⟫_ℂ) =ᵐ[volume]
        fun k => (((k μ) ^ 2 * varkappaSq k *
          ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k1 K) ε
        (measurable_partIRadProfile 0 m k1 K) (integrable_partIRadProfile_sq 0 2 hm hk1)] with k hk
      unfold partITrialVecK
      rw [hk, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        PauliFierzUV.Foundations.Fock.inner_vecToComplex_vecToComplex, real_inner_self_eq_norm_sq,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      unfold partIRadProfile varkappaSq
      by_cases hmem : ‖k‖ ∈ Icc k1 K
      · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk1 hmem.1
        simp only [Set.indicator_of_mem hmem, pow_zero, one_mul]
        have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
            Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) :=
          Real.mul_self_sqrt (by positivity)
        calc
          k μ * (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹) *
              (k μ * (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹) *
                ‖transverseProj k ε‖ ^ 2)
              = (k μ) ^ 2 *
                (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                  Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))) *
                (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by ring
          _ = (k μ) ^ 2 * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by rw [hsq]
      · simp [Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hae]
    have hof : (∫ a : Vec3, (((a μ) ^ 2 * varkappaSq a *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖a‖) *
        ‖transverseProj a ε‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ k : Vec3, (k μ) ^ 2 * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [hof, Complex.ofReal_re]
  have hint_μ : ∀ μ : Fin 3, Integrable (fun k : Vec3 =>
      (k μ) ^ 2 * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2) volume := fun μ => by
    have hdom := (integrable_partIRadProfile_sq 0 2 hm hk1 (K := K)).mul_const (‖ε‖ ^ 2)
    have hmeas : Measurable (fun k : Vec3 =>
        (k μ) ^ 2 * varkappaSq k *
          ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2) := by
      have hm1 : Measurable (fun k : Vec3 => (k μ) ^ 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable.pow_const 2
      have hm2 : Measurable varkappaSq :=
        measurable_const.div (measurable_const.mul (measurable_const.mul continuous_norm.measurable))
      have hm3 : Measurable (fun k : Vec3 => (Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) :=
        ((((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).pow_const 2).indicator
          measurableSet_Icc).comp continuous_norm.measurable
      have hm4 : Measurable (fun k : Vec3 => ‖transverseProj k ε‖ ^ 2) := by
        have hproj := (measurable_transverseProj_vec ε).norm.pow_const 2
        have heq : (fun k : Vec3 => ‖transverseProj k ε‖ ^ 2) =
            fun k : Vec3 => ‖vecToComplex 3 (transverseProj k ε)‖ ^ 2 := by
          ext k; simp [(vecToComplex 3).norm_map]
        rw [heq]; exact hproj
      exact ((hm1.mul hm2).mul hm3).mul hm4
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg]
    · unfold partIRadProfile varkappaSq
      by_cases hmem : ‖k‖ ∈ Icc k1 K
      · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk1 hmem.1
        have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) ^ 2 = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) :=
          Real.sq_sqrt (by positivity)
        simp only [Set.indicator_of_mem hmem, pow_zero, one_mul]
        rw [mul_pow _ ((omegaDisp m ‖k‖)⁻¹), hsq]
        have hcoord : (k μ) ^ 2 ≤ ‖k‖ ^ 2 := by
          have h1 : |k μ| ≤ ‖k‖ := PiLp.norm_apply_le k μ
          rw [← sq_abs (k μ)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hproj : ‖transverseProj k ε‖ ^ 2 ≤ ‖ε‖ ^ 2 := by
          by_cases hk : k = 0
          · rw [hk, transverseProj_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
          · rw [norm_sq_transverseProj k ε hk]
            linarith [sq_nonneg (⟪ε, k⟫_ℝ / ‖k‖)]
        have hmid : 0 ≤ 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp m ‖k‖)⁻¹ ^ 2 := by positivity
        calc
          (k μ) ^ 2 * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ ^ 2 *
              ‖transverseProj k ε‖ ^ 2
              = (k μ) ^ 2 * (1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp m ‖k‖)⁻¹ ^ 2) *
                  ‖transverseProj k ε‖ ^ 2 := by ring
          _ ≤ ‖k‖ ^ 2 * (1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp m ‖k‖)⁻¹ ^ 2) * ‖ε‖ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcoord hmid) hproj (sq_nonneg _)
                  (mul_nonneg (sq_nonneg _) hmid)
      · simp [Set.indicator_of_notMem hmem]
    · by_cases hmem : ‖k‖ ∈ Icc k1 K
      · simp only [Set.indicator_of_mem hmem]
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (varkappaSq_nonneg k)) (sq_nonneg _))
          (sq_nonneg _)
      · simp [Set.indicator_of_notMem hmem]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hsum_k : ∑ μ : Fin 3, (k μ) ^ 2 = ‖k‖ ^ 2 := (norm_sq_vec k).symm
  calc
    ∑ μ : Fin 3, (k μ) ^ 2 * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2
        = (∑ μ : Fin 3, (k μ) ^ 2) * (varkappaSq k *
            ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
            ‖transverseProj k ε‖ ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ => by ring
    _ = ‖k‖ ^ 2 * varkappaSq k *
          ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2 := by rw [hsum_k]; ring

/-- **Paper II, Section 5.4 recoil bound**: for unit `ε`, `∑_μ ‖k_μ f_ε‖² ≤ N_K`. -/
theorem sum_norm_sq_partITrialVecK_le {ε : Vec3} (hε : ‖ε‖ = 1) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    ∑ μ : Fin 3, ‖partITrialVecK μ ε hm hk1 (K := K)‖ ^ 2 ≤ partIN m K := by
  rw [sum_norm_sq_partITrialVecK_eq]
  exact partI_recoil_3d_le hε hm hk1 hK

/-- **Paper II, Section 5.4 exact trial-energy identity**:
`Re ⟪f_ε, ω f_ε⟫_ℂ + (1 / (2 m)) ∑_μ ‖k_μ f_ε‖² = partIS m k1 K`. -/
theorem partITrialVec_energy_sum_eq {ε : Vec3} (hε : ‖ε‖ = 1) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    (⟪partITrialVec ε hm hk1 (K := K), partITrialVecOmega ε hm hk1 (K := K)⟫_ℂ).re +
      (1 / (2 * m)) * ∑ μ : Fin 3, ‖partITrialVecK μ ε hm hk1 (K := K)‖ ^ 2 =
      partIS m k1 K := by
  rw [sum_norm_sq_partITrialVecK_eq]
  have hω : (⟪partITrialVec ε hm hk1 (K := K), partITrialVecOmega ε hm hk1 (K := K)⟫_ℂ).re =
      ∫ k : Vec3, ‖k‖ * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2 := by
    unfold partITrialVec partITrialVecOmega
    rw [inner_transverseOfRealRad, Complex.ofReal_re]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
    unfold partIRadProfile varkappaSq
    by_cases hmem : ‖k‖ ∈ Icc k1 K
    · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk1 hmem.1
      simp only [Set.indicator_of_mem hmem, pow_zero, pow_one, one_mul]
      have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
          Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) :=
        Real.mul_self_sqrt (by positivity)
      calc
        Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ *
            (‖k‖ * Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹) *
            ‖transverseProj k ε‖ ^ 2
            = ‖k‖ * (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))) *
                (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by ring
        _ = ‖k‖ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
              (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by rw [hsq]
    · simp [Set.indicator_of_notMem hmem]
  rw [hω]
  exact partI_energy_sum_3d_eq hε hm hk1 hK

/-! ### 5. Paper II, Lemma 5.2(i) on `TransversePhotonSpace 3` (Octahedral & Exact `SO(3)`) -/

/-- **Paper II, Lemma 5.2(i) (unconditional 24-element octahedral average)**:
for ANY real-linear functional `T : TransversePhotonSpace 3 →ₗ[ℝ] ℝ` (such as
`ζ ↦ Re ⟪ψ, Φ(ζ) ψ⟫` for an arbitrary state `ψ` — NO rotational invariance of `ψ` needed!)
and ANY vector `ε : Vec3`:
`(1/24) ∑_{g ∈ O} ∑_μ ε_μ T (octRotUnitary g (k_μ f_ε)) = 0`. -/
theorem octahedral_avg_partITrialVecK_eq_zero
    (T : TransversePhotonSpace 3 →ₗ[ℝ] ℝ) (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) :
    (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3,
      ε μ * T (octRotUnitary g (partITrialVecK μ ε hm hk1 (K := K))) = 0 := by
  -- Define the real bilinear form `B u w = ∑_ν u_ν T (k_ν f_w)` on `Fin 3 → ℝ`.
  let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun u w =>
    ∑ ν : Fin 3, u ν * T (partITrialVecK ν (WithLp.toLp 2 w) hm hk1 (K := K))
  have hB_bil : ∀ u w : Fin 3 → ℝ,
      B u w = ∑ i : Fin 3, ∑ j : Fin 3, u i * w j *
        T (partITrialVecK i (stdBasis j) hm hk1 (K := K)) := fun u w => by
    dsimp only [B]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : WithLp.toLp 2 w = ∑ j : Fin 3, w j • stdBasis j := by
      simpa using vec_eq_sum_stdBasis (WithLp.toLp 2 w)
    have hlin : partITrialVecK i (WithLp.toLp 2 w) hm hk1 (K := K) =
        ∑ j : Fin 3, (w j : ℂ) • partITrialVecK i (stdBasis j) hm hk1 (K := K) := by
      conv_lhs => rw [hw]
      unfold partITrialVecK
      rw [Fin.sum_univ_three, mulCoordTransverse_add, mulCoordTransverse_add,
        mulCoordTransverse_smul, mulCoordTransverse_smul, mulCoordTransverse_smul,
        Fin.sum_univ_three]
    rw [hlin, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsmul : ((w j : ℂ) • partITrialVecK i (stdBasis j) hm hk1 (K := K)) =
        (w j) • partITrialVecK i (stdBasis j) hm hk1 (K := K) := rfl
    rw [hsmul, map_smul, smul_eq_mul]
    ring
  -- Express each `g`-term as `B (octApplyFun g ε) (octApplyFun g ε)`.
  have hterm : ∀ g : OctElem,
      ∑ μ : Fin 3, ε μ * T (octRotUnitary g (partITrialVecK μ ε hm hk1 (K := K))) =
        B (octApplyFun g ε.ofLp) (octApplyFun g ε.ofLp) := fun g => by
    have hrot : ∀ μ : Fin 3,
        T (octRotUnitary g (partITrialVecK μ ε hm hk1 (K := K))) =
          ∑ ν : Fin 3, (octMat g ν μ) *
            T (partITrialVecK ν (orthVecEquiv (octOrth g) ε) hm hk1 (K := K)) := fun μ => by
      dsimp only [octRotUnitary, partITrialVecK]
      rw [rotUnitary_mulCoordTransverse, map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change T ((octMat g ν μ) • partITrialVecK ν (orthVecEquiv (octOrth g) ε) hm hk1 (K := K)) = _
      rw [map_smul, smul_eq_mul]
      rfl
    simp_rw [hrot, Finset.mul_sum]
    rw [Finset.sum_comm]
    dsimp only [B]
    have hvec : WithLp.toLp 2 (octApplyFun g ε.ofLp) = orthVecEquiv (octOrth g) ε := by
      ext i
      exact (orthVecEquiv_octOrth_apply g ε i).symm
    rw [hvec]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hmat : ∑ μ : Fin 3, ε μ * (octMat g ν μ) = octApplyFun g ε.ofLp ν := by
      have h1 := congrFun (octMat_mulVec g ε.ofLp) ν
      rw [← h1]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    calc
      ∑ μ : Fin 3, ε μ * (octMat g ν μ *
          T (partITrialVecK ν (orthVecEquiv (octOrth g) ε) hm hk1 (K := K)))
          = (∑ μ : Fin 3, ε μ * octMat g ν μ) *
              T (partITrialVecK ν (orthVecEquiv (octOrth g) ε) hm hk1 (K := K)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ => by ring
      _ = octApplyFun g ε.ofLp ν *
            T (partITrialVecK ν (orthVecEquiv (octOrth g) ε) hm hk1 (K := K)) := by rw [hmat]
  simp_rw [hterm, hB_bil]
  have havg := avg_octApplyFun_quadratic ε.ofLp
    (fun i j => T (partITrialVecK i (stdBasis j) hm hk1 (K := K)))
  have htrace : ∑ i : Fin 3, T (partITrialVecK i (stdBasis i) hm hk1 (K := K)) = 0 := by
    rw [← map_sum]
    unfold partITrialVecK
    rw [sum_mulCoordTransverse_stdBasis_eq_zero, map_zero]
  rw [havg, htrace]
  ring

/-- **Paper II, Lemma 5.2(i) (exact `O`-invariant version)**:
if `T : TransversePhotonSpace 3 →ₗ[ℝ] ℝ` is invariant under the 24-element octahedral group
`∀ g : OctElem, T (octRotUnitary g ζ) = T ζ`, then `T (k_μ f_ε) = 0` for EVERY `μ` and `ε`. -/
theorem partITrialVecK_eq_zero_of_oct_invariant
    (T : TransversePhotonSpace 3 →ₗ[ℝ] ℝ)
    (hinv : ∀ (g : OctElem) (ζ : TransversePhotonSpace 3), T (octRotUnitary g ζ) = T ζ)
    (μ : Fin 3) (ε : Vec3) {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) :
    T (partITrialVecK μ ε hm hk1 (K := K)) = 0 := by
  -- First show `T (k_i f_{e_j}) = 0` for all `i, j : Fin 3`.
  have hbasis : ∀ i j : Fin 3, T (partITrialVecK i (stdBasis j) hm hk1 (K := K)) = 0 := by
    let M : Fin 3 → Fin 3 → ℝ := fun i j => T (partITrialVecK i (stdBasis j) hm hk1 (K := K))
    -- `M` satisfies `M i j = (octMat g * M * (octMat g)ᵀ) i j` for all `g ∈ O`, equivalently
    -- `∑_μ u_μ M_{μν} w_ν = ∑_μ (octApplyFun g u)_μ M_{μν} (octApplyFun g w)_ν`.
    have hM_inv : ∀ (g : OctElem) (u w : Vec3),
        ∑ i : Fin 3, ∑ j : Fin 3, u i * w j * M i j =
          ∑ i : Fin 3, ∑ j : Fin 3, octApplyFun g u.ofLp i * octApplyFun g w.ofLp j * M i j := by
      intro g u w
      have h1 : ∀ x y : Vec3,
          ∑ i : Fin 3, ∑ j : Fin 3, x i * y j * M i j =
            ∑ i : Fin 3, x i * T (partITrialVecK i y hm hk1 (K := K)) := fun x y => by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hy : y = ∑ j : Fin 3, y j • stdBasis j := vec_eq_sum_stdBasis y
        have hlin : partITrialVecK i y hm hk1 (K := K) =
            ∑ j : Fin 3, (y j : ℂ) • partITrialVecK i (stdBasis j) hm hk1 (K := K) := by
          conv_lhs => rw [hy]
          unfold partITrialVecK
          rw [Fin.sum_univ_three, mulCoordTransverse_add, mulCoordTransverse_add,
            mulCoordTransverse_smul, mulCoordTransverse_smul, mulCoordTransverse_smul,
            Fin.sum_univ_three]
        rw [hlin, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsmul : ((y j : ℂ) • partITrialVecK i (stdBasis j) hm hk1 (K := K)) =
            (y j) • partITrialVecK i (stdBasis j) hm hk1 (K := K) := rfl
        rw [hsmul, map_smul, smul_eq_mul]
        dsimp only [M]; ring
      rw [h1 u w]
      have h2 : ∑ i : Fin 3, u i * T (partITrialVecK i w hm hk1 (K := K)) =
          ∑ i : Fin 3, u i * T (octRotUnitary g (partITrialVecK i w hm hk1 (K := K))) := by
        refine Finset.sum_congr rfl fun i _ => by rw [hinv g]
      rw [h2]
      have hrot : ∀ i : Fin 3,
          T (octRotUnitary g (partITrialVecK i w hm hk1 (K := K))) =
            ∑ ν : Fin 3, (octMat g ν i) *
              T (partITrialVecK ν (orthVecEquiv (octOrth g) w) hm hk1 (K := K)) := fun i => by
        dsimp only [octRotUnitary, partITrialVecK]
        rw [rotUnitary_mulCoordTransverse, map_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        change T ((octMat g ν i) • partITrialVecK ν (orthVecEquiv (octOrth g) w) hm hk1 (K := K)) = _
        rw [map_smul, smul_eq_mul]
        rfl
      simp_rw [hrot, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hu_vec : WithLp.toLp 2 (octApplyFun g u.ofLp) = orthVecEquiv (octOrth g) u := by
        ext i; exact (orthVecEquiv_octOrth_apply g u i).symm
      have hw_vec : WithLp.toLp 2 (octApplyFun g w.ofLp) = orthVecEquiv (octOrth g) w := by
        ext i; exact (orthVecEquiv_octOrth_apply g w i).symm
      have h3 : ∑ ν : Fin 3, ∑ i : Fin 3, u i * (octMat g ν i *
            T (partITrialVecK ν (orthVecEquiv (octOrth g) w) hm hk1 (K := K))) =
          ∑ ν : Fin 3, (orthVecEquiv (octOrth g) u) ν *
            T (partITrialVecK ν (orthVecEquiv (octOrth g) w) hm hk1 (K := K)) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hmat : ∑ i : Fin 3, u i * octMat g ν i = (orthVecEquiv (octOrth g) u) ν := by
          rw [orthVecEquiv_octOrth_apply, ← congrFun (octMat_mulVec g u.ofLp) ν]
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [← hmat, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h3, ← h1 (orthVecEquiv (octOrth g) u) (orthVecEquiv (octOrth g) w)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [orthVecEquiv_octOrth_apply, orthVecEquiv_octOrth_apply]
    -- Show `M i j = 0` for `i ≠ j` using sign-flip elements `(1, b₀, b₁)` and for `i = j` using
    -- `octahedral_avg_partITrialVecK_eq_zero`!
    intro i j
    by_cases hij : i = j
    · subst hij
      have havg := octahedral_avg_partITrialVecK_eq_zero T (stdBasis i) hm hk1 (K := K)
      have hinv_sum : ∀ g : OctElem,
          ∑ ν : Fin 3, (stdBasis i) ν *
            T (octRotUnitary g (partITrialVecK ν (stdBasis i) hm hk1 (K := K))) = M i i := fun g => by
        simp only [hinv g, stdBasis_apply]
        rw [Finset.sum_eq_single i]
        · simp [M]
        · intro ν _ hνi; simp [hνi]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hinv_sum] at havg
      rw [Finset.sum_const, Finset.card_univ, card_octElem] at havg
      norm_num at havg
      exact havg
    · -- Pick the half-turn in `O` keeping the third axis `k ∉ {i, j}` fixed and negating `i` and `j`:
      -- wait: negating both `i` and `j` leaves `u_i w_j` invariant! Instead pick the half-turn keeping
      -- `i` fixed (`+1`) and negating the other two axes (including `j`, `-1`)!
      let g : OctElem :=
        match i with
        | 0 => (1, true, false)
        | 1 => (1, false, true)
        | 2 => (1, false, false)
      have hg1 : g.1 = 1 := by fin_cases i <;> rfl
      have hgi : octSign g i = 1 := by
        fin_cases i <;> simp [g, octSign, boolSign, map_one]
      have hgj : octSign g j = -1 := by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | simp [g, octSign, boolSign, map_one]
      have hu : octApplyFun g (stdBasis i).ofLp = (stdBasis i).ofLp := by
        ext r
        simp only [octApplyFun, hg1, Equiv.Perm.one_apply, stdBasis_apply]
        by_cases hri : r = i
        · subst hri; simp [hgi]
        · simp [hri]
      have hw : octApplyFun g (stdBasis j).ofLp = -(stdBasis j).ofLp := by
        ext r
        simp only [octApplyFun, hg1, Equiv.Perm.one_apply, Pi.neg_apply, stdBasis_apply]
        by_cases hrj : r = j
        · subst hrj; simp [hgj]
        · simp [hrj]
      have hinv_ij := hM_inv g (stdBasis i) (stdBasis j)
      rw [hu, hw] at hinv_ij
      have hlhs : ∑ r : Fin 3, ∑ s : Fin 3, (stdBasis i) r * (stdBasis j) s * M r s = M i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hsj; simp [stdBasis_apply, hsj]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro r _ hri; simp [stdBasis_apply, hri]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hrhs : ∑ r : Fin 3, ∑ s : Fin 3,
          (stdBasis i).ofLp r * (-(stdBasis j).ofLp) s * M r s = -M i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hsj; simp [stdBasis_apply, hsj]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro r _ hri; simp [stdBasis_apply, hri]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hlhs, hrhs] at hinv_ij
      linarith
  have hε : ε = ∑ j : Fin 3, ε j • stdBasis j := vec_eq_sum_stdBasis ε
  have hlin : partITrialVecK μ ε hm hk1 (K := K) =
      ∑ j : Fin 3, (ε j : ℂ) • partITrialVecK μ (stdBasis j) hm hk1 (K := K) := by
    conv_lhs => rw [hε]
    unfold partITrialVecK
    rw [Fin.sum_univ_three, mulCoordTransverse_add, mulCoordTransverse_add,
      mulCoordTransverse_smul, mulCoordTransverse_smul, mulCoordTransverse_smul,
      Fin.sum_univ_three]
  rw [hlin, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsmul : ((ε j : ℂ) • partITrialVecK μ (stdBasis j) hm hk1 (K := K)) =
      (ε j) • partITrialVecK μ (stdBasis j) hm hk1 (K := K) := rfl
  rw [hsmul, map_smul, hbasis μ j, smul_zero]

end PauliFierzUV.PaperII.PartI
