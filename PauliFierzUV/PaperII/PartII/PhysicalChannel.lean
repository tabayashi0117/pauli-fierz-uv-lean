import Mathlib.Analysis.InnerProductSpace.l2Space
import PauliFierzUV.Foundations.Analysis.Fourier.BandLimited
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.MinimalCoupling
import PauliFierzUV.PaperII.PartI.MainTheorem
import PauliFierzUV.PaperII.PartII.ShellAndEdgeAssembly

/-!
# Paper II, Part II: Concrete Physical Field Channel, Fiber Velocity Calculus, and Full-Space Bridge

This module instantiates the concrete Q-space and configuration-space Part II framework of
Paper II (`arXiv:2610.34125`, Sections 2, 6–11, Appendix F) directly on the physical
minimal-coupling Pauli–Fierz Hamiltonian `Foundations.MinimalCoupling.{fiberHamiltonian,fullHamiltonian}`
and the concrete 3D sharp-cutoff model `PaperII.PartI.{pfSharpCutoffData,pfFiberHamiltonian,pfFullHamiltonian}`:

1. **Part II computational-unit Hamiltonians**:
   - `partIIFiberHamiltonian`, `partIIFullHamiltonian`, and exact identification with
     `PaperII.PartI.{pfFiberHamiltonian,pfFullHamiltonian,pfFiberEnergy}` (`Λ = π`, `m = c⁻¹`, `κ = 1`).
2. **Real Hilbert basis for `reflectionConj 3`, `RealFieldL2` countable ONB, and `S = √ω` ↔ `H_f`**:
   - Existence of a countable `(reflectionConj 3)`-real Hilbert basis `physRealBasis` of
     `TransversePhotonSpace 3` and a countable Hilbert basis `realFieldL2Basis : HilbertBasis ℕ ℝ RealFieldL2`.
   - One-photon dispersion square-root `sqrtOmegaOp = transverseMultOp 3 (√‖k‖)` and the exact
     quadratic-form coincidence `ofLinearPMap (weightedAnnihilate sqrtOmegaOp) = (Hf 3).form`:
     `D(a_{√ω}) = Q(H_f)`, `⟪a_{√ω} φ, a_{√ω} ψ⟫ = q_{H_f}(φ, ψ)`, and `‖a_{√ω} ψ‖² = q_{H_f}[ψ]`.
3. **Concrete Physical Field Channel (`physFieldChannel`) & `LocalShiftCompat`**:
   - Ball-cutoff transverse smearing `smearVecBall Λ R` with exact Plancherel contraction
     `2 ‖√ω · smearVecBall Λ R v‖² ≤ ‖v‖²` and Hilbert–Schmidt summability.
   - Measurable `RealFieldL2`-valued physical field `physFieldA Λ R`, concrete `FieldChannel`
     (`physFieldChannel`), exact a.e. pairing `⟪physFieldA q, v⟫ = qFieldReRep (smearVecBall Λ R v) q`,
     and Koopman-conjugated `LocalShiftCompat` (`physFieldChannel_localShiftCompat`).
4. **Stone Generator for `P_f`, Concrete `partIIVelOp`, Boost/Agmon Calculus, & Full-Space Lifting**:
   - Strong continuity and Stone generator theorem (`physShiftGroup_generator`) for `physShiftGroup j t`.
   - Concrete fiber velocity `partIIVelOp` with `hV_comm` (`partIIVelOp_comm_inClassC`,
     `partIIVelOp_comm_exp_inClassC`), `hV_shift` (`partIIVelOp_shift_phaseMulOp`), `hH_res`
     (`fiberHamiltonian_zero_hH_res`), boost variational bound (`fiberHamiltonian_boost_variational_lower`),
     and concrete Setting 6.5 wave-packet reduction (`fullHamiltonian_wavePacket_fiber_lower`).
5. **Block-Projection Q-Space Countable-Sum Bridge**:
   - Countable `ℕ`-padded ONB of any `P : BlockProj s` (`blockProj_exists_countable_onb`),
     a.e. `ENNReal`-sum representation of `P.blockEnergy z (physFieldA q)` for `SubGaussianBridge`
     (`blockProj_blockEnergy_physFieldA_eq_tsum_ae`), and unitary translation-invariance of
     finite trace and operator-norm bounds (`blockProj_smearVecBall_trace_opNorm_translate_invariant`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal NNReal LinearPMap

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperII

/-! ### 1. Part II Computational-Unit Sharp-Cutoff Hamiltonians -/

section SharpCutoffData

/-- Canonical Part II computational-unit fiber Hamiltonian at band `|k| ≤ π`, dispersion `κ = 1`,
kinetic coefficient `c > 0`, and charge `e ∈ ℝ` (Paper II, Section 2.2). -/
def partIIFiberHamiltonian (c e : ℝ) (hc : 0 < c) (P : Vec3) :
    SelfAdjointOperator (FockSpace (TransversePhotonSpace 3)) :=
  fiberHamiltonian (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c e 1 hc zero_lt_one P

/-- Canonical Part II computational-unit full-space Hamiltonian at band `|k| ≤ π` (`κ = 1`). -/
def partIIFullHamiltonian (c e : ℝ) (hc : 0 < c) :
    SelfAdjointOperator (Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)) :=
  fullHamiltonian (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c e 1 hc zero_lt_one

/-- Exact identification of `partIIFiberHamiltonian c e hc P` with
`PartI.pfFiberHamiltonian c⁻¹ Real.pi e (inv_pos.mpr hc) Real.pi_pos P`. -/
lemma partIIFiberHamiltonian_eq_pfFiberHamiltonian (c e : ℝ) (hc : 0 < c) (P : Vec3) :
    partIIFiberHamiltonian c e hc P =
      PartI.pfFiberHamiltonian c⁻¹ Real.pi e (inv_pos.mpr hc) Real.pi_pos P := by
  unfold partIIFiberHamiltonian PartI.pfFiberHamiltonian
  have haux : ∀ (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂), c₁ = c₂ →
      fiberHamiltonian (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c₁ e 1 h₁ zero_lt_one P =
      fiberHamiltonian (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c₂ e 1 h₂ zero_lt_one P := by
    rintro c _ _ _ rfl; rfl
  exact haux c (1 / c⁻¹) hc (by positivity) (by rw [one_div, inv_inv])

/-- Exact identification of `partIIFullHamiltonian c e hc` with
`PartI.pfFullHamiltonian c⁻¹ Real.pi e (inv_pos.mpr hc) Real.pi_pos`. -/
lemma partIIFullHamiltonian_eq_pfFullHamiltonian (c e : ℝ) (hc : 0 < c) :
    partIIFullHamiltonian c e hc =
      PartI.pfFullHamiltonian c⁻¹ Real.pi e (inv_pos.mpr hc) Real.pi_pos := by
  unfold partIIFullHamiltonian PartI.pfFullHamiltonian
  have haux : ∀ (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂), c₁ = c₂ →
      fullHamiltonian (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c₁ e 1 h₁ zero_lt_one =
      fullHamiltonian (PartI.pfSharpCutoffData Real.pi Real.pi_pos) c₂ e 1 h₂ zero_lt_one := by
    rintro c _ _ _ rfl; rfl
  exact haux c (1 / c⁻¹) hc (by positivity) (by rw [one_div, inv_inv])

/-- Fiber diamagnetic inequality for `partIIFiberHamiltonian`. -/
theorem partIIFiberHamiltonian_diamagnetic (c e : ℝ) (hc : 0 < c) (P : Vec3) :
    infSpectrum (partIIFiberHamiltonian c e hc 0).toPMap ≤
      infSpectrum (partIIFiberHamiltonian c e hc P).toPMap := by
  rw [partIIFiberHamiltonian_eq_pfFiberHamiltonian, partIIFiberHamiltonian_eq_pfFiberHamiltonian]
  exact PartI.pfFiberHamiltonian_diamagnetic (inv_pos.mpr hc) Real.pi_pos P

/-- Full-space ground energy equals zero-momentum fiber energy for `partIIFullHamiltonian`. -/
theorem partIIFullHamiltonian_infSpectrum_eq_fiber_zero (c e : ℝ) (hc : 0 < c) :
    infSpectrum (partIIFullHamiltonian c e hc).toPMap =
      infSpectrum (partIIFiberHamiltonian c e hc 0).toPMap := by
  rw [partIIFullHamiltonian_eq_pfFullHamiltonian, partIIFiberHamiltonian_eq_pfFiberHamiltonian,
    PartI.pfFullHamiltonian_infSpectrum_eq_fiber_zero, PartI.pfFiberEnergy_eq]

end SharpCutoffData

/-! ### 2. Real Hilbert Basis for `reflectionConj 3`, `RealFieldL2` Countable ONB, and `S = √ω` ↔ `H_f` -/

section RealBasisAndSqrtOmega

private lemma countable_of_orthonormal_separable {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal 𝕜 v) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hchoose : ∀ i : ι, ∃ d ∈ D, dist (v i) d < 1 / 2 := fun i => by
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.1 hD_dense (v i) (1 / 2) (by norm_num)
    exact ⟨d, hdD, by rwa [dist_comm]⟩
  choose f hfD hfd using hchoose
  have hinj : Function.Injective (fun i : ι => (⟨f i, hfD i⟩ : D)) := by
    intro i j hij
    by_contra hne
    have hdist : dist (v i) (v j) = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖v i - v j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := 𝕜), hv.1 i, hv.1 j, hv.2 hne, map_zero]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1
        (by rw [hsq, Real.sq_sqrt (by norm_num)])
    have hfi : f i = f j := congrArg Subtype.val hij
    have htri : dist (v i) (v j) ≤ dist (v i) (f i) + dist (v j) (f j) := by
      rw [hfi, dist_comm (v j) (f j)]; exact dist_triangle _ _ _
    have hlt : Real.sqrt 2 < 1 := by linarith [hfd i, hfd j]
    have hsq2 : (Real.sqrt 2) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg 2) two_ne_zero
    rw [Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2
  have : Countable D := hD_count.to_subtype
  exact hinj.countable

/-- Every separable complex Hilbert space with a conjugation `J` possesses a countable
`J`-real Hilbert basis (proved directly via Zorn's lemma on `J`-real orthonormal subsets). -/
theorem exists_countable_real_hilbertBasis.{u} {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] [TopologicalSpace.SeparableSpace ℌ]
    (J : Conjugation ℌ) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ ℌ),
      ∀ i : ι, J.toEquiv (b i) = b i := by
  let 𝒞 : Set (Set ℌ) :=
    {s | (∀ x ∈ s, J.IsReal x) ∧ Orthonormal ℂ ((↑) : s → ℌ)}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro x ⟨s, hsc, hxs⟩; exact (hc hsc).1 x hxs
    · refine ⟨fun ⟨x, s, hsc, hxs⟩ => (hc hsc).2.1 ⟨x, hxs⟩, ?_⟩
      rintro ⟨x, sx, hsx, hxx⟩ ⟨y, sy, hsy, hyy⟩ hne
      have hxy : x ≠ y := fun h => hne (Subtype.ext h)
      rcases hch.total hsx hsy with hsub | hsub
      · exact (hc hsy).2.2 (show (⟨x, hsub hxx⟩ : sy) ≠ ⟨y, hyy⟩ from fun h => hxy (congrArg Subtype.val h))
      · exact (hc hsx).2.2 (show (⟨x, hxx⟩ : sx) ≠ ⟨y, hsub hyy⟩ from fun h => hxy (congrArg Subtype.val h))
  obtain ⟨w, hw_mem, hw_max⟩ := zorn_subset 𝒞 hchain
  have hw_real : ∀ x ∈ w, J.IsReal x := hw_mem.1
  have hw_ortho : Orthonormal ℂ ((↑) : w → ℌ) := hw_mem.2
  have hcount_w : Countable w := countable_of_orthonormal_separable hw_ortho
  have hw_bot : (Submodule.span ℂ w)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have horth_f : ∀ x ∈ w, ⟪x, f⟫_ℂ = 0 := fun x hx =>
      (Submodule.mem_orthogonal _ f).1 hf x (Submodule.subset_span hx)
    have horth_Jf : ∀ x ∈ w, ⟪x, J.toEquiv f⟫_ℂ = 0 := fun x hx => by
      have h1 : ⟪x, J.toEquiv f⟫_ℂ = ⟪f, x⟫_ℂ := by
        calc ⟪x, J.toEquiv f⟫_ℂ = ⟪J.toEquiv x, J.toEquiv f⟫_ℂ := by rw [hw_real x hx]
          _ = ⟪f, x⟫_ℂ := J.inner_map_map x f
      rw [h1, ← inner_conj_symm, horth_f x hx, map_zero]
    have hreal_orth_zero : ∀ u : ℌ, J.IsReal u → (∀ x ∈ w, ⟪x, u⟫_ℂ = 0) → u = 0 := by
      intro u hu_real hu_orth
      by_contra hu_ne
      have hnu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
      let u0 : ℌ := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have hu0_norm : ‖u0‖ = 1 := by
        dsimp only [u0]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnu_pos.le),
          inv_mul_cancel₀ hnu_pos.ne']
      have hu0_real : J.IsReal u0 := by
        change J.toEquiv (((‖u‖⁻¹ : ℝ) : ℂ) • u) = ((‖u‖⁻¹ : ℝ) : ℂ) • u
        rw [map_smulₛₗ, Complex.conj_ofReal, hu_real]
      have hu0_orth : ∀ x ∈ w, ⟪x, u0⟫_ℂ = 0 := fun x hx => by
        dsimp only [u0]; rw [inner_smul_right, hu_orth x hx, mul_zero]
      have hu0_not_mem : u0 ∉ w := fun hm => by
        have h0 := hu0_orth u0 hm
        rw [inner_self_eq_zero] at h0
        rw [h0, norm_zero] at hu0_norm
        norm_num at hu0_norm
      have hins_mem : insert u0 w ∈ 𝒞 := by
        refine ⟨fun x hx => ?_, ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hne => ?_⟩⟩
        · rcases Set.mem_insert_iff.1 hx with rfl | hxw
          · exact hu0_real
          · exact hw_real x hxw
        · rcases Set.mem_insert_iff.1 hx with rfl | hxw
          · exact hu0_norm
          · exact hw_ortho.1 ⟨x, hxw⟩
        · have hxy : x ≠ y := fun h => hne (Subtype.ext h)
          rcases Set.mem_insert_iff.1 hx with rfl | hxw <;>
          rcases Set.mem_insert_iff.1 hy with rfl | hyw
          · exact absurd rfl hxy
          · dsimp only; rw [← inner_conj_symm, hu0_orth y hyw, map_zero]
          · exact hu0_orth x hxw
          · exact hw_ortho.2 (show (⟨x, hxw⟩ : w) ≠ ⟨y, hyw⟩ from fun h => hxy (congrArg Subtype.val h))
      have hsub := hw_max hins_mem (Set.subset_insert u0 w)
      exact hu0_not_mem (hsub (Set.mem_insert u0 w))
    let f_re : ℌ := ((1 / 2 : ℝ) : ℂ) • (f + J.toEquiv f)
    let f_im : ℌ := (-(Complex.I / 2)) • (f - J.toEquiv f)
    have hfre_real : J.IsReal f_re := by
      change J.toEquiv _ = _
      dsimp only [f_re]; rw [map_smulₛₗ, Complex.conj_ofReal, map_add, J.involutive, add_comm]
    have hfim_real : J.IsReal f_im := by
      change J.toEquiv _ = _
      dsimp only [f_im]
      rw [map_smulₛₗ, map_neg, map_div₀, Complex.conj_I, map_ofNat, map_sub, J.involutive]
      have hsub : J.toEquiv f - f = -(f - J.toEquiv f) := by abel
      rw [hsub, smul_neg, ← neg_smul]
      congr 1; ring
    have hfre0 : f_re = 0 := hreal_orth_zero f_re hfre_real fun x hx => by
      dsimp only [f_re]; rw [inner_smul_right, inner_add_right, horth_f x hx, horth_Jf x hx, add_zero, mul_zero]
    have hfim0 : f_im = 0 := hreal_orth_zero f_im hfim_real fun x hx => by
      dsimp only [f_im]; rw [inner_smul_right, inner_sub_right, horth_f x hx, horth_Jf x hx, sub_zero, mul_zero]
    have hsplit : f = f_re + Complex.I • f_im := by
      dsimp only [f_re, f_im]
      rw [smul_smul]
      have h1 : Complex.I * -(Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) := by
        push_cast; rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring
      rw [h1, smul_add, smul_sub]
      calc f = (1 : ℂ) • f := (one_smul ℂ f).symm
        _ = (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • f := by norm_num
        _ = ((1 / 2 : ℝ) : ℂ) • f + ((1 / 2 : ℝ) : ℂ) • f := add_smul _ _ _
        _ = ((1 / 2 : ℝ) : ℂ) • f + ((1 / 2 : ℝ) : ℂ) • J.toEquiv f +
              (((1 / 2 : ℝ) : ℂ) • f - ((1 / 2 : ℝ) : ℂ) • J.toEquiv f) := by abel
    rw [hsplit, hfre0, hfim0, smul_zero, add_zero]
  have hspan_top : (Submodule.span ℂ (Set.range ((↑) : w → ℌ))).topologicalClosure = ⊤ := by
    rw [Subtype.range_coe, Submodule.topologicalClosure_eq_top_iff]; exact hw_bot
  exact ⟨↥w, hcount_w, HilbertBasis.mk hw_ortho hspan_top.ge, fun i => by
    change J.toEquiv (HilbertBasis.mk hw_ortho hspan_top.ge i) = _
    rw [HilbertBasis.coe_mk]; exact hw_real i.1 i.2⟩

/-- Canonical countable index type for the Q-space representation of `TransversePhotonSpace 3`. -/
def PhysQIdx : Type :=
  Classical.choose (exists_countable_real_hilbertBasis (reflectionConj 3))

instance instCountablePhysQIdx : Countable PhysQIdx :=
  Classical.choose (Classical.choose_spec (exists_countable_real_hilbertBasis (reflectionConj 3)))

/-- Canonical `(reflectionConj 3)`-real Hilbert basis of `TransversePhotonSpace 3`. -/
def physRealBasis : HilbertBasis PhysQIdx ℂ (TransversePhotonSpace 3) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_countable_real_hilbertBasis (reflectionConj 3))))

lemma physRealBasis_isReal (i : PhysQIdx) :
    (reflectionConj 3).toEquiv (physRealBasis i) = physRealBasis i :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_countable_real_hilbertBasis (reflectionConj 3)))) i

/-- Separability of `RealFieldL2 := Lp Vec3 2 volume` (via isometric real-embedding into
`Lp (VecC 3) 2 volume`). -/
instance instSeparableSpaceRealFieldL2 : TopologicalSpace.SeparableSpace RealFieldL2 := by
  let embL : RealFieldL2 →L[ℝ] Lp (VecC 3) 2 (volume : Measure Vec3) :=
    (vecToComplex 3).toContinuousLinearMap.compLpL 2 (volume : Measure Vec3)
  have hiso : Isometry embL := Isometry.of_dist_eq fun A B => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hsq : ‖embL (A - B)‖ ^ 2 = ‖A - B‖ ^ 2 := by
      rw [DirectIntegral.norm_sq_eq_integral, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(vecToComplex 3).toContinuousLinearMap.coeFn_compLp (A - B)]
        with x hx
      have hx' : (embL (A - B) : Vec3 → VecC 3) x = vecToComplex 3 ((A - B : RealFieldL2) x) := hx
      rw [hx', real_inner_self_eq_norm_sq, (vecToComplex 3).norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have : SecondCountableTopology (Lp (VecC 3) 2 (volume : Measure Vec3)) :=
    UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology RealFieldL2 :=
    hiso.isUniformInducing.isInducing.secondCountableTopology
  infer_instance

/-- Existence of a `ℕ`-indexed orthonormal Hilbert basis of `RealFieldL2`. -/
theorem exists_nat_hilbertBasis_realFieldL2 : Nonempty (HilbertBasis ℕ ℝ RealFieldL2) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ RealFieldL2
  have hcount : Countable w := countable_of_orthonormal_separable b.orthonormal
  have hinf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype w := Fintype.ofFinite w
    let N : ℕ := Fintype.card w + 1
    let cCube (n : ℕ) : Set Vec3 := closedCube (((2 * (n : ℝ)) • stdBasis (0 : Fin 3))) 1
    have hmeas_c : ∀ n : ℕ, MeasurableSet (cCube n) := fun n => measurableSet_closedCube _ 1
    have hfin_c : ∀ n : ℕ, volume (cCube n) ≠ ⊤ := fun n => (volume_closedCube_lt_top _ 1).ne
    let u : Fin N → RealFieldL2 := fun n =>
      indicatorConstLp 2 (hmeas_c n.1) (hfin_c n.1) (stdBasis (0 : Fin 3))
    have hu_ortho : Orthonormal ℝ u := by
      refine ⟨fun n => ?_, fun m n hmn => ?_⟩
      · have hsq : ‖u n‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (fun x : Vec3 => ⟪(u n : Vec3 → Vec3) x, (u n : Vec3 → Vec3) x⟫_ℝ) =ᵐ[volume]
              (cCube n.1).indicator (fun _ => (1 : ℝ)) := by
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hmeas_c n.1) (hμs := hfin_c n.1)
              (c := stdBasis (0 : Fin 3))] with x hx
            rw [hx]
            by_cases hm : x ∈ cCube n.1
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, real_inner_self_eq_norm_sq]
              simp [stdBasis]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inner_zero_left]
          rw [integral_congr_ae hcongr, integral_indicator (hmeas_c n.1), setIntegral_const,
            smul_eq_mul, mul_one, Measure.real, volume_closedCube _ zero_le_one]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
      · change ⟪u m, u n⟫_ℝ = 0
        rw [L2.inner_def]
        have hsep : ∃ i : Fin 3, (1 : ℝ) ≤
            |((2 * (m.1 : ℝ)) • stdBasis (0 : Fin 3)) i - ((2 * (n.1 : ℝ)) • stdBasis (0 : Fin 3)) i| := by
          refine ⟨0, ?_⟩
          have h0 : (stdBasis (0 : Fin 3) : Vec3) 0 = 1 := by simp [stdBasis]
          simp only [PiLp.smul_apply, smul_eq_mul, h0, mul_one]
          have hne : m.1 ≠ n.1 := fun h => hmn (Fin.ext h)
          have h1 : (1 : ℝ) ≤ |(m.1 : ℝ) - (n.1 : ℝ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hlt' : (m.1 : ℝ) + 1 ≤ (n.1 : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have hgt' : (n.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          rw [show 2 * (m.1 : ℝ) - 2 * (n.1 : ℝ) = 2 * ((m.1 : ℝ) - (n.1 : ℝ)) by ring, abs_mul]
          norm_num; linarith
        have hnull : (cCube m.1 ∩ cCube n.1)ᶜ ∈ ae (volume : Measure Vec3) := by
          rw [mem_ae_iff, compl_compl]
          exact closedCube_inter_measure_zero_of_sep zero_le_one hsep
        have hzero : (fun x : Vec3 => ⟪(u m : Vec3 → Vec3) x, (u n : Vec3 → Vec3) x⟫_ℝ) =ᵐ[volume]
            fun _ => 0 := by
          filter_upwards [hnull,
            indicatorConstLp_coeFn (p := 2) (hs := hmeas_c m.1) (hμs := hfin_c m.1) (c := stdBasis (0 : Fin 3)),
            indicatorConstLp_coeFn (p := 2) (hs := hmeas_c n.1) (hμs := hfin_c n.1) (c := stdBasis (0 : Fin 3))]
            with x hx hm hn
          rw [hm, hn]
          simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hx
          rcases hx with h1 | h2
          · rw [Set.indicator_of_notMem h1, inner_zero_left]
          · rw [Set.indicator_of_notMem h2, inner_zero_right]
        rw [integral_congr_ae hzero, integral_zero]
    let φ : RealFieldL2 →ₗ[ℝ] (w → ℝ) :=
      { toFun := fun x i => b.repr x i
        map_add' := fun x y => funext fun i => by simp
        map_smul' := fun r x => funext fun i => by simp }
    have hφ_inj : Function.Injective φ := fun x y hxy =>
      b.repr.injective (lp.ext hxy)
    have hli : LinearIndependent ℝ (φ ∘ u) :=
      hu_ortho.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 hφ_inj)
    have hcard_le : Fintype.card (Fin N) ≤ Module.finrank ℝ (w → ℝ) :=
      hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hcard_le
    omega
  have eqv : w ≃ ℕ := Classical.choice (nonempty_equiv_of_countable (α := w) (β := ℕ))
  have hortho_nat : Orthonormal ℝ (fun n : ℕ => b (eqv.symm n)) :=
    b.orthonormal.comp eqv.symm eqv.symm.injective
  have hrange_eq : Set.range (fun n : ℕ => b (eqv.symm n)) = Set.range b := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨eqv.symm n, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨eqv i, by simp⟩
  have hdense : ⊤ ≤ (Submodule.span ℝ (Set.range (fun n : ℕ => b (eqv.symm n)))).topologicalClosure := by
    rw [hrange_eq, b.dense_span]
  exact ⟨HilbertBasis.mk hortho_nat hdense⟩

/-- Canonical `ℕ`-indexed orthonormal Hilbert basis of `RealFieldL2`. -/
def realFieldL2Basis : HilbertBasis ℕ ℝ RealFieldL2 :=
  Classical.choice exists_nat_hilbertBasis_realFieldL2

/-- One-photon dispersion square-root operator `(S f)(k) = √‖k‖ f(k)` on `TransversePhotonSpace 3`. -/
def sqrtOmegaOp : SelfAdjointOperator (TransversePhotonSpace 3) :=
  transverseMultOp 3 (m := fun k : Vec3 => Real.sqrt ‖k‖)
    (Real.continuous_sqrt.comp continuous_norm).measurable

lemma sqrtOmegaOp_mem_domain_iff (f : TransversePhotonSpace 3) :
    f ∈ sqrtOmegaOp.toPMap.domain ↔
      MemLp (fun k : Vec3 => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • f.toLp k) 2 (volume : Measure Vec3) :=
  Iff.rfl

lemma sqrtOmegaOp_coeFn_ae (f : sqrtOmegaOp.toPMap.domain) :
    ((sqrtOmegaOp.toPMap f).toLp : Vec3 → VecC 3) =ᵐ[volume]
      fun k => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • f.1.toLp k :=
  f.2.coeFn_toLp

lemma photonEnergyOp_domain_le_sqrtOmegaOp (f : (photonEnergyOp 3).toPMap.domain) :
    f.1 ∈ sqrtOmegaOp.toPMap.domain := by
  rw [sqrtOmegaOp_mem_domain_iff]
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • f.1.toLp k) volume :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.1.toLp)
  have hdom : MemLp (fun k : Vec3 => ‖f.1.toLp k‖ + ‖((‖k‖ : ℝ) : ℂ) • f.1.toLp k‖) 2 volume :=
    (Lp.memLp f.1.toLp).norm.add f.2.norm
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg k)]
  have hle : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := by
    have hsq : 0 ≤ (Real.sqrt ‖k‖ - 1) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (norm_nonneg k), Real.sqrt_nonneg ‖k‖]
  nlinarith [norm_nonneg (f.1.toLp k)]

lemma sqrtOmegaOp_apply_mem_sqrtOmegaOp (f : (photonEnergyOp 3).toPMap.domain) :
    sqrtOmegaOp.toPMap ⟨f.1, photonEnergyOp_domain_le_sqrtOmegaOp f⟩ ∈ sqrtOmegaOp.toPMap.domain := by
  rw [sqrtOmegaOp_mem_domain_iff]
  refine f.2.ae_eq ?_
  filter_upwards [sqrtOmegaOp_coeFn_ae ⟨f.1, photonEnergyOp_domain_le_sqrtOmegaOp f⟩] with k hk
  rw [hk, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg k)]
  rfl

lemma sqrtOmegaOp_sq_apply (f : (photonEnergyOp 3).toPMap.domain) :
    sqrtOmegaOp.toPMap ⟨sqrtOmegaOp.toPMap ⟨f.1, photonEnergyOp_domain_le_sqrtOmegaOp f⟩,
      sqrtOmegaOp_apply_mem_sqrtOmegaOp f⟩ = (photonEnergyOp 3).toPMap f := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [sqrtOmegaOp_coeFn_ae ⟨_, sqrtOmegaOp_apply_mem_sqrtOmegaOp f⟩,
    sqrtOmegaOp_coeFn_ae ⟨f.1, photonEnergyOp_domain_le_sqrtOmegaOp f⟩,
    transverseMultOp_coeFn_ae 3 continuous_norm.measurable f] with k h1 h2 h3
  rw [h1, h2, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg k)]
  exact h3.symm

private lemma selfAdjoint_eq_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : SelfAdjointOperator H} (hAB : A.toPMap ≤ B.toPMap) : A = B := by
  ext1
  have hBA : B.toPMap ≤ A.toPMap := by
    have hdom : B.toPMap.domain ≤ A.toPMap.domain := fun x hx => by
      have hinner : ∀ y : A.toPMap.domain, ⟪B.toPMap ⟨x, hx⟩, (y : H)⟫_ℂ = ⟪x, A.toPMap y⟫_ℂ := fun y => by
        rw [@hAB.2 y ⟨y.1, hAB.1 y.2⟩ rfl, B.isSymmetric ⟨x, hx⟩ ⟨y.1, hAB.1 y.2⟩]
      have hmem_adj : x ∈ (A.toPMap†).domain :=
        LinearPMap.mem_adjoint_domain_of_exists x ⟨B.toPMap ⟨x, hx⟩, hinner⟩
      rwa [LinearPMap.isSelfAdjoint_def.1 A.isSelfAdjoint] at hmem_adj
    exact ⟨hdom, fun x y hxy => (@hAB.2 y x hxy.symm).symm⟩
  exact le_antisymm hAB hBA

/-- **Exact Quadratic-Form Identification `ofLinearPMap (weightedAnnihilate sqrtOmegaOp) = (Hf 3).form`**:
the closed quadratic form `ψ ↦ ‖a_{√ω} ψ‖²` coincides identically with the canonical quadratic form
of `Hf 3 = dΓ(‖k‖)`. -/
theorem weightedAnnihilate_sqrtOmega_form_eq_Hf_form :
    SemiboundedForm.ofLinearPMap (weightedAnnihilate sqrtOmegaOp) = (Hf 3).form (Hf_bddBelow 3) := by
  let qA := SemiboundedForm.ofLinearPMap (weightedAnnihilate sqrtOmegaOp)
  have hqA_closed : qA.IsClosed :=
    SemiboundedForm.ofLinearPMap_isClosed (weightedAnnihilate_isClosed sqrtOmegaOp)
  have hqA_dense : Dense (qA.domain : Set (FockSpace (TransversePhotonSpace 3))) :=
    weightedAnnihilate_isDenselyDefined sqrtOmegaOp
  let T_A : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3)) :=
    qA.toSelfAdjointOperator hqA_closed hqA_dense
  have hexp_mem_T : ∀ g : (photonEnergyOp 3).toPMap.domain,
      ∃ hmem : expVec (g : TransversePhotonSpace 3) ∈ T_A.toPMap.domain,
        T_A.toPMap ⟨expVec (g : TransversePhotonSpace 3), hmem⟩ =
          (Hf 3).toPMap ⟨expVec (g : TransversePhotonSpace 3),
            expVec_mem_dGamma (photonEnergyOp 3) g⟩ := fun g => by
    have hgS : g.1 ∈ sqrtOmegaOp.toPMap.domain := photonEnergyOp_domain_le_sqrtOmegaOp g
    have hSg_dom := sqrtOmegaOp_apply_mem_sqrtOmegaOp g
    have hSSg_eq := sqrtOmegaOp_sq_apply g
    obtain ⟨hExp_dom, hExp_eq⟩ := weightedAnnihilate_expVec sqrtOmegaOp ⟨g.1, hgS⟩
    have hinner : ∀ φ : qA.domain,
        qA.toSesq φ ⟨expVec (g : TransversePhotonSpace 3), hExp_dom⟩ =
          ⟪(φ : FockSpace (TransversePhotonSpace 3)),
            (Hf 3).toPMap ⟨expVec (g : TransversePhotonSpace 3),
              expVec_mem_dGamma (photonEnergyOp 3) g⟩⟫_ℂ := fun φ => by
      change ⟪weightedAnnihilate sqrtOmegaOp φ,
          weightedAnnihilate sqrtOmegaOp ⟨expVec g.1, hExp_dom⟩⟫_ℂ = _
      rw [hExp_eq]
      have hctr_inner : ⟪weightedAnnihilate sqrtOmegaOp φ,
            tmulHilbert (sqrtOmegaOp.toPMap ⟨g.1, hgS⟩) (expVec g.1)⟫_ℂ =
          ⟪contractLeft (sqrtOmegaOp.toPMap ⟨g.1, hgS⟩) (weightedAnnihilate sqrtOmegaOp φ),
            expVec g.1⟫_ℂ := by
        rw [← inner_conj_symm, inner_tmulHilbert_eq_inner_contractLeft, inner_conj_symm]
      rw [hctr_inner]
      obtain ⟨hφ_cr, hφ_eq⟩ := weightedAnnihilate_contractLeft sqrtOmegaOp φ ⟨_, hSg_dom⟩
      rw [hφ_eq]
      have hφ_cr2 : φ.1 ∈ createDomain ((photonEnergyOp 3).toPMap g) := hSSg_eq ▸ hφ_cr
      have hcr_cast : annihilate (sqrtOmegaOp.toPMap ⟨_, hSg_dom⟩) ⟨φ.1, hφ_cr⟩ =
          annihilate ((photonEnergyOp 3).toPMap g) ⟨φ.1, hφ_cr2⟩ := by
        have haux : ∀ (u v : TransversePhotonSpace 3) (huv : u = v)
            (hu : φ.1 ∈ createDomain u) (hv : φ.1 ∈ createDomain v),
            annihilate u ⟨φ.1, hu⟩ = annihilate v ⟨φ.1, hv⟩ := by
          rintro u _ rfl _ _; rfl
        exact haux _ _ hSSg_eq hφ_cr hφ_cr2
      rw [hcr_cast]
      change _ = ⟪φ.1, (dGamma (photonEnergyOp 3)).toPMap ⟨expVec g.1, expVec_mem_dGamma _ g⟩⟫_ℂ
      rw [dGamma_expVec (photonEnergyOp 3) g]
      have hadj := inner_create_eq_inner_annihilate ((photonEnergyOp 3).toPMap g)
        ⟨expVec g.1, expVec_mem_createDomain _ _⟩ ⟨φ.1, hφ_cr2⟩
      exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) hadj.symm).trans (inner_conj_symm _ _))
    have hmem : expVec (g : TransversePhotonSpace 3) ∈ T_A.toPMap.domain :=
      ⟨hExp_dom, (Hf 3).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonEnergyOp 3) g⟩, hinner⟩
    exact ⟨hmem, SemiboundedForm.associatedPMap_eq_of_inner hqA_dense ⟨_, hmem⟩ hinner⟩
  let E : Submodule ℂ (FockSpace (TransversePhotonSpace 3)) :=
    Submodule.span ℂ {ψ | ∃ g : (photonEnergyOp 3).toPMap.domain, ψ = expVec (g : TransversePhotonSpace 3)}
  have hcore : (Hf 3).toPMap.HasCore E := dGamma_hasCore_expVec (photonEnergyOp 3)
  have hE_eq : ∀ ψ : E, ∃ hT : ψ.1 ∈ T_A.toPMap.domain,
      T_A.toPMap ⟨ψ.1, hT⟩ = (Hf 3).toPMap ⟨ψ.1, hcore.1 ψ.2⟩ := by
    intro ⟨ψ, hψ⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨g, rfl⟩
      exact hexp_mem_T g
    · refine ⟨T_A.toPMap.domain.zero_mem, ?_⟩
      change T_A.toPMap 0 = (Hf 3).toPMap 0
      rw [LinearPMap.map_zero, LinearPMap.map_zero]
    · rintro x y hx hy ⟨hxT, hxEq⟩ ⟨hyT, hyEq⟩
      refine ⟨T_A.toPMap.domain.add_mem hxT hyT, ?_⟩
      have h1 : (⟨x + y, T_A.toPMap.domain.add_mem hxT hyT⟩ : T_A.toPMap.domain) =
          ⟨x, hxT⟩ + ⟨y, hyT⟩ := Subtype.ext rfl
      have h2 : (⟨x + y, hcore.1 (E.add_mem hx hy)⟩ : (Hf 3).toPMap.domain) =
          ⟨x, hcore.1 hx⟩ + ⟨y, hcore.1 hy⟩ := Subtype.ext rfl
      rw [h1, h2, T_A.toPMap.map_add, (Hf 3).toPMap.map_add, hxEq, hyEq]
    · rintro c x hx ⟨hxT, hxEq⟩
      refine ⟨T_A.toPMap.domain.smul_mem c hxT, ?_⟩
      have h1 : (⟨c • x, T_A.toPMap.domain.smul_mem c hxT⟩ : T_A.toPMap.domain) =
          c • ⟨x, hxT⟩ := Subtype.ext rfl
      have h2 : (⟨c • x, hcore.1 (E.smul_mem c hx)⟩ : (Hf 3).toPMap.domain) =
          c • ⟨x, hcore.1 hx⟩ := Subtype.ext rfl
      rw [h1, h2, T_A.toPMap.map_smul, (Hf 3).toPMap.map_smul, hxEq]
  have hHf_le_TA : (Hf 3).toPMap ≤ T_A.toPMap := by
    have hE_le : (Hf 3).toPMap.domRestrict E ≤ T_A.toPMap := by
      refine ⟨fun x hx => (hE_eq ⟨x, hx.1⟩).1, fun {x} {y} hxy => ?_⟩
      obtain ⟨hT, hEq⟩ := hE_eq ⟨x.1, x.2.1⟩
      have hy : y = ⟨x.1, hT⟩ := Subtype.ext hxy.symm
      rw [hy, hEq]
      rfl
    have h1 := T_A.isClosed.isClosable.closure_mono hE_le
    rw [hcore.2, LinearPMap.eq_of_eq_graph
      (T_A.isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
        T_A.isClosed.submodule_topologicalClosure_eq)] at h1
    exact h1
  have hHf_eq_TA : Hf 3 = T_A := selfAdjoint_eq_of_le hHf_le_TA
  have hdom_eq : (Hf 3).toPMap.domain = qA.associatedDomain :=
    congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) hHf_eq_TA
  have hcore_qA : qA.HasFormCore (Hf 3).toPMap.domain := by
    rw [hdom_eq]
    exact SemiboundedForm.hasFormCore_associatedDomain hqA_closed hqA_dense
  refine SemiboundedForm.eq_of_hasFormCore_eq hqA_closed ((Hf 3).form_isClosed (Hf_bddBelow 3))
    hcore_qA ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)) fun x => ?_
  rw [(Hf 3).form_eval_domain (Hf_bddBelow 3) x]
  have hx_assoc : x.1 ∈ qA.associatedDomain := hdom_eq ▸ x.2
  have hTx : (Hf 3).toPMap x = qA.associatedPMap hqA_dense ⟨x.1, hx_assoc⟩ := by
    have haux : ∀ (S₁ S₂ : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3))) (h : S₁ = S₂)
        (u : S₁.toPMap.domain) (v : S₂.toPMap.domain), u.1 = v.1 → S₁.toPMap u = S₂.toPMap v := by
      rintro S _ rfl ⟨u, _⟩ ⟨_, _⟩ rfl; rfl
    exact haux (Hf 3) T_A hHf_eq_TA x ⟨x.1, hx_assoc⟩ rfl
  rw [hTx, SemiboundedForm.associatedPMap_inner qA hqA_dense ⟨x.1, hx_assoc⟩ ⟨x.1, hcore_qA.le_domain x.2⟩]
  rfl

theorem weightedAnnihilate_sqrtOmega_domain_eq_Hf_form :
    (weightedAnnihilate sqrtOmegaOp).domain = ((Hf 3).form (Hf_bddBelow 3)).domain :=
  congrArg SemiboundedForm.domain weightedAnnihilate_sqrtOmega_form_eq_Hf_form

theorem inner_weightedAnnihilate_sqrtOmega_eq_Hf_form
    (φ ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ⟪weightedAnnihilate sqrtOmegaOp ⟨φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ φ.2⟩,
      weightedAnnihilate sqrtOmegaOp ⟨ψ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ ψ.2⟩⟫_ℂ =
      ((Hf 3).form (Hf_bddBelow 3)).toSesq φ ψ := by
  have haux : ∀ (q₁ q₂ : SemiboundedForm (FockSpace (TransversePhotonSpace 3))) (hq : q₁ = q₂)
      (x₁ : q₁.domain) (x₂ : q₂.domain) (y₁ : q₁.domain) (y₂ : q₂.domain),
      x₁.1 = x₂.1 → y₁.1 = y₂.1 → q₁.toSesq x₁ y₁ = q₂.toSesq x₂ y₂ := by
    rintro q _ rfl ⟨x, _⟩ ⟨_, _⟩ ⟨y, _⟩ ⟨_, _⟩ rfl rfl; rfl
  exact haux _ _ weightedAnnihilate_sqrtOmega_form_eq_Hf_form _ φ _ ψ rfl rfl

theorem norm_sq_weightedAnnihilate_sqrtOmega_eq_Hf_form
    (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ‖weightedAnnihilate sqrtOmegaOp ⟨ψ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ ψ.2⟩‖ ^ 2 =
      ((Hf 3).form (Hf_bddBelow 3)).eval ψ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_weightedAnnihilate_sqrtOmega_eq_Hf_form]
  rfl

end RealBasisAndSqrtOmega

/-! ### 3. Ball-Cutoff Physical `FieldChannel`, Koopman Conjugation, and `LocalShiftCompat` -/

section PhysicalFieldChannel

private lemma realFieldL2_norm_sq_eq_integral (v : RealFieldL2) :
    ‖v‖ ^ 2 = ∫ x : Vec3, ‖(v : Vec3 → Vec3) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

private def ballIndicatorL2Fun (R : ℝ) (v : RealFieldL2) : RealFieldL2 :=
  ((Lp.memLp v).indicator (measurableSet_closedBall (x := (0 : Vec3)) (ε := R)).nullMeasurableSet).toLp
    ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3))

private lemma ballIndicatorL2Fun_coeFn_ae (R : ℝ) (v : RealFieldL2) :
    (ballIndicatorL2Fun R v : Vec3 → Vec3) =ᵐ[volume]
      (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) :=
  MemLp.coeFn_toLp _

private lemma norm_ballIndicatorL2Fun_le (R : ℝ) (v : RealFieldL2) :
    ‖ballIndicatorL2Fun R v‖ ≤ ‖v‖ := by
  have hsq : ‖ballIndicatorL2Fun R v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [realFieldL2_norm_sq_eq_integral, realFieldL2_norm_sq_eq_integral]
    have hle : (fun x : Vec3 => ‖(ballIndicatorL2Fun R v : Vec3 → Vec3) x‖ ^ 2) ≤ᵐ[volume]
        fun x : Vec3 => ‖(v : Vec3 → Vec3) x‖ ^ 2 := by
      filter_upwards [ballIndicatorL2Fun_coeFn_ae R v] with x hx
      rw [hx]
      by_cases hm : x ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    exact integral_mono_ae ((Lp.memLp (ballIndicatorL2Fun R v)).norm.integrable_sq)
      ((Lp.memLp v).norm.integrable_sq) hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private def ballIndicatorL2Lin (R : ℝ) : RealFieldL2 →ₗ[ℝ] RealFieldL2 where
  toFun := ballIndicatorL2Fun R
  map_add' := fun u v => by
    apply Lp.ext
    filter_upwards [ballIndicatorL2Fun_coeFn_ae R (u + v),
      Lp.coeFn_add (ballIndicatorL2Fun R u) (ballIndicatorL2Fun R v),
      ballIndicatorL2Fun_coeFn_ae R u, ballIndicatorL2Fun_coeFn_ae R v,
      Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h5, Pi.add_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
  map_smul' := fun r v => by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [ballIndicatorL2Fun_coeFn_ae R (r • v),
      Lp.coeFn_smul r (ballIndicatorL2Fun R v),
      ballIndicatorL2Fun_coeFn_ae R v, Lp.coeFn_smul r v] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4, Pi.smul_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

/-- Orthogonal projection `v ↦ 1_{closedBall 0 R} v` on `RealFieldL2`. -/
def ballIndicatorL2 (R : ℝ) : RealFieldL2 →L[ℝ] RealFieldL2 :=
  (ballIndicatorL2Lin R).mkContinuous 1 fun v => by
    rw [one_mul]
    exact norm_ballIndicatorL2Fun_le R v

lemma ballIndicatorL2_coeFn_ae (R : ℝ) (v : RealFieldL2) :
    (ballIndicatorL2 R v : Vec3 → Vec3) =ᵐ[volume]
      (Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) :=
  ballIndicatorL2Fun_coeFn_ae R v

lemma ballIndicatorL2_symm (R : ℝ) (u v : RealFieldL2) :
    ⟪ballIndicatorL2 R u, v⟫_ℝ = ⟪u, ballIndicatorL2 R v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ballIndicatorL2_coeFn_ae R u, ballIndicatorL2_coeFn_ae R v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left, inner_zero_right]

lemma ballIndicatorL2_eq_self_of_ae_zero {R : ℝ} {v : RealFieldL2}
    (hv : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.closedBall (0 : Vec3) R → (v : Vec3 → Vec3) x = 0) :
    ballIndicatorL2 R v = v := by
  apply Lp.ext
  filter_upwards [ballIndicatorL2_coeFn_ae R v, hv] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, h2 hx]

lemma ballIndicatorL2_eq_iff_ae_eq {R : ℝ} {u v : RealFieldL2} :
    ballIndicatorL2 R u = ballIndicatorL2 R v ↔
      ∀ᵐ x : Vec3 ∂volume, x ∈ Metric.closedBall (0 : Vec3) R →
        (u : Vec3 → Vec3) x = (v : Vec3 → Vec3) x := by
  constructor
  · intro h
    have hae : (ballIndicatorL2 R u : Vec3 → Vec3) =ᵐ[volume] (ballIndicatorL2 R v : Vec3 → Vec3) :=
      h ▸ EventuallyEq.rfl
    filter_upwards [hae, ballIndicatorL2_coeFn_ae R u, ballIndicatorL2_coeFn_ae R v] with x h1 h2 h3 hx
    rw [h2, h3, Set.indicator_of_mem hx, Set.indicator_of_mem hx] at h1
    exact h1
  · intro h
    apply Lp.ext
    filter_upwards [h, ballIndicatorL2_coeFn_ae R u, ballIndicatorL2_coeFn_ae R v] with x h1 h2 h3
    rw [h2, h3]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact h1 hx
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private lemma memLp_cosVecFun (R : ℝ) (k : Vec3) (μ : Fin 3) :
    MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.cos ⟪k, x⟫_ℝ • stdBasis μ))
      2 (volume : Measure Vec3) := by
  have hs : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hmeas : AEStronglyMeasurable
      ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.cos ⟪k, x⟫_ℝ • stdBasis μ))
      volume :=
    ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).smul
      continuous_const).aestronglyMeasurable.indicator hs
  have hdom : MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec3)) (r := R)).ne)
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
    have hstd : ‖stdBasis μ‖ = 1 := by simp [stdBasis]
    rw [hstd, mul_one]; exact Real.abs_cos_le_one _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]

private lemma memLp_sinVecFun (R : ℝ) (k : Vec3) (μ : Fin 3) :
    MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.sin ⟪k, x⟫_ℝ • stdBasis μ))
      2 (volume : Measure Vec3) := by
  have hs : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hmeas : AEStronglyMeasurable
      ((Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.sin ⟪k, x⟫_ℝ • stdBasis μ))
      volume :=
    ((Real.continuous_sin.comp (continuous_const.inner continuous_id)).smul
      continuous_const).aestronglyMeasurable.indicator hs
  have hdom : MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec3)) (r := R)).ne)
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
    have hstd : ‖stdBasis μ‖ = 1 := by simp [stdBasis]
    rw [hstd, mul_one]; exact Real.abs_sin_le_one _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]

/-- Cosine test vector `x ↦ 1_{B_R}(x) cos(⟪k, x⟫) e_μ` in `RealFieldL2`. -/
private def cosVec (R : ℝ) (k : Vec3) (μ : Fin 3) : RealFieldL2 :=
  (memLp_cosVecFun R k μ).toLp _

/-- Sine test vector `x ↦ 1_{B_R}(x) sin(⟪k, x⟫) e_μ` in `RealFieldL2`. -/
private def sinVec (R : ℝ) (k : Vec3) (μ : Fin 3) : RealFieldL2 :=
  (memLp_sinVecFun R k μ).toLp _

private lemma cosVec_coeFn_ae (R : ℝ) (k : Vec3) (μ : Fin 3) :
    (cosVec R k μ : Vec3 → Vec3) =ᵐ[volume]
      (Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.cos ⟪k, x⟫_ℝ • stdBasis μ) :=
  (memLp_cosVecFun R k μ).coeFn_toLp

private lemma sinVec_coeFn_ae (R : ℝ) (k : Vec3) (μ : Fin 3) :
    (sinVec R k μ : Vec3 → Vec3) =ᵐ[volume]
      (Metric.closedBall (0 : Vec3) R).indicator (fun x : Vec3 => Real.sin ⟪k, x⟫_ℝ • stdBasis μ) :=
  (memLp_sinVecFun R k μ).coeFn_toLp

private lemma cosVec_neg (R : ℝ) (k : Vec3) (μ : Fin 3) : cosVec R (-k) μ = cosVec R k μ := by
  apply Lp.ext
  filter_upwards [cosVec_coeFn_ae R (-k) μ, cosVec_coeFn_ae R k μ] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, inner_neg_left, Real.cos_neg]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private lemma sinVec_neg (R : ℝ) (k : Vec3) (μ : Fin 3) : sinVec R (-k) μ = -sinVec R k μ := by
  apply Lp.ext
  filter_upwards [sinVec_coeFn_ae R (-k) μ, Lp.coeFn_neg (sinVec R k μ), sinVec_coeFn_ae R k μ] with x h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3]
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, inner_neg_left, Real.sin_neg, neg_smul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, neg_zero]

private lemma norm_sq_cosVec_add_sinVec (R : ℝ) (k : Vec3) (μ : Fin 3) :
    ‖cosVec R k μ‖ ^ 2 + ‖sinVec R k μ‖ ^ 2 = volume.real (Metric.closedBall (0 : Vec3) R) := by
  rw [realFieldL2_norm_sq_eq_integral (cosVec R k μ),
    realFieldL2_norm_sq_eq_integral (sinVec R k μ),
    ← integral_add ((Lp.memLp (cosVec R k μ)).norm.integrable_sq)
      ((Lp.memLp (sinVec R k μ)).norm.integrable_sq)]
  have hcongr : (fun x : Vec3 => ‖(cosVec R k μ : Vec3 → Vec3) x‖ ^ 2 +
      ‖(sinVec R k μ : Vec3 → Vec3) x‖ ^ 2) =ᵐ[volume]
      (Metric.closedBall (0 : Vec3) R).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [cosVec_coeFn_ae R k μ, sinVec_coeFn_ae R k μ] with x hc hs
    rw [hc, hs]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hstd : ‖stdBasis μ‖ = 1 := by simp [stdBasis]
      rw [hstd, mul_one, mul_one, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  rw [integral_congr_ae hcongr, integral_indicator (measurableSet_closedBall (x := (0 : Vec3))),
    setIntegral_const, smul_eq_mul, mul_one]

/-- Physics-convention Fourier transform of `1_{B_R} v` at momentum `k`:
`vecPhysFourierBall R v k μ = ∫_{B_R} e^{-i ⟪k, x⟫} v_μ(x) dx = ⟪cosVec, v⟫ - i ⟪sinVec, v⟫`. -/
private def vecPhysFourierBall (R : ℝ) (v : RealFieldL2) (k : Vec3) : VecC 3 :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun μ =>
    ((⟪cosVec R k μ, v⟫_ℝ : ℝ) : ℂ) - Complex.I * ((⟪sinVec R k μ, v⟫_ℝ : ℝ) : ℂ)

private lemma vecPhysFourierBall_apply (R : ℝ) (v : RealFieldL2) (k : Vec3) (μ : Fin 3) :
    vecPhysFourierBall R v k μ =
      ((⟪cosVec R k μ, v⟫_ℝ : ℝ) : ℂ) - Complex.I * ((⟪sinVec R k μ, v⟫_ℝ : ℝ) : ℂ) :=
  rfl

private lemma vecPhysFourierBall_add (R : ℝ) (u v : RealFieldL2) (k : Vec3) :
    vecPhysFourierBall R (u + v) k = vecPhysFourierBall R u k + vecPhysFourierBall R v k := by
  ext μ
  simp only [PiLp.add_apply, vecPhysFourierBall_apply, inner_add_right, Complex.ofReal_add]
  ring

private lemma vecPhysFourierBall_smul (R : ℝ) (r : ℝ) (v : RealFieldL2) (k : Vec3) :
    vecPhysFourierBall R (r • v) k = (r : ℂ) • vecPhysFourierBall R v k := by
  ext μ
  simp only [PiLp.smul_apply, smul_eq_mul, vecPhysFourierBall_apply, inner_smul_right,
    Complex.ofReal_mul]
  ring

private lemma vecPhysFourierBall_neg (R : ℝ) (v : RealFieldL2) (k : Vec3) :
    vecPhysFourierBall R v (-k) = vecCConj 3 (vecPhysFourierBall R v k) := by
  ext μ
  rw [vecCConj_apply, vecPhysFourierBall_apply, vecPhysFourierBall_apply, cosVec_neg, sinVec_neg,
    inner_neg_left]
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma inner_stdBasis_eq_apply (μ : Fin 3) (w : Vec3) : ⟪stdBasis μ, w⟫_ℝ = w μ := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

private lemma integrable_ballIndicator_coord (R : ℝ) (v : RealFieldL2) (μ : Fin 3) :
    Integrable (fun x : Vec3 =>
      (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) volume := by
  have hs : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hmem : MemLp (fun x : Vec3 =>
      (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x : Vec3 =>
        (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) volume := by
      have h1 : AEStronglyMeasurable
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3)) volume :=
        (Lp.aestronglyMeasurable v).indicator hs
      exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj μ).continuous).comp_aestronglyMeasurable h1
    refine (((Lp.memLp v).indicator hs.nullMeasurableSet).norm).mono'
      hmeas (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le _ μ
  have : IsFiniteMeasure ((volume : Measure Vec3).restrict (Metric.closedBall (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have h1 : IntegrableOn (fun x : Vec3 =>
      (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ))
      (Metric.closedBall (0 : Vec3) R) volume :=
    (hmem.restrict (Metric.closedBall (0 : Vec3) R)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine (h1.integrable_indicator hs).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; dsimp only; rw [Set.indicator_of_notMem hx]; simp

private lemma vecPhysFourierBall_coord_eq_physFourierInt (R : ℝ) (v : RealFieldL2) (k : Vec3) (μ : Fin 3) :
    vecPhysFourierBall R v k μ =
      physFourierInt (fun x : Vec3 =>
        (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) k := by
  rw [vecPhysFourierBall_apply, physFourierInt]
  have hcos : ⟪cosVec R k μ, v⟫_ℝ =
      ∫ x : Vec3, Real.cos ⟪k, x⟫_ℝ *
        ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cosVec_coeFn_ae R k μ] with x hx
    rw [hx]
    by_cases hm : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left, RCLike.conj_to_real,
        inner_stdBasis_eq_apply]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inner_zero_left]
      simp
  have hsin : ⟪sinVec R k μ, v⟫_ℝ =
      ∫ x : Vec3, Real.sin ⟪k, x⟫_ℝ *
        ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [sinVec_coeFn_ae R k μ] with x hx
    rw [hx]
    by_cases hm : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left, RCLike.conj_to_real,
        inner_stdBasis_eq_apply]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inner_zero_left]
      simp
  have hint_c : Integrable (fun x : Vec3 =>
      (((Real.cos ⟪k, x⟫_ℝ *
        ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ) : ℝ) : ℂ))) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Vec3 =>
        (((Real.cos ⟪k, x⟫_ℝ *
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ) : ℝ) : ℂ))) volume := by
      have h1 : AEStronglyMeasurable (fun x : Vec3 =>
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ)) volume :=
        (EuclideanSpace.proj μ).continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable v).indicator (measurableSet_closedBall (x := (0 : Vec3))))
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).aestronglyMeasurable.mul h1)
    refine (integrable_ballIndicator_coord R v μ).norm.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint_s : Integrable (fun x : Vec3 =>
      Complex.I * (((Real.sin ⟪k, x⟫_ℝ *
        ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ) : ℝ) : ℂ))) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Vec3 =>
        (((Real.sin ⟪k, x⟫_ℝ *
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ) : ℝ) : ℂ))) volume := by
      have h1 : AEStronglyMeasurable (fun x : Vec3 =>
          ((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ)) volume :=
        (EuclideanSpace.proj μ).continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable v).indicator (measurableSet_closedBall (x := (0 : Vec3))))
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Real.continuous_sin.comp (continuous_const.inner continuous_id)).aestronglyMeasurable.mul h1)
    refine ((integrable_ballIndicator_coord R v μ).norm.mono' hmeas (Eventually.of_forall fun x => ?_)).const_mul Complex.I
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [hcos, hsin, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_sub hint_c hint_s]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hexp : Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      ((Real.cos ⟪k, x⟫_ℝ : ℝ) : ℂ) - Complex.I * ((Real.sin ⟪k, x⟫_ℝ : ℝ) : ℂ) := by
    have h1 := Complex.exp_mul_I (-(⟪k, x⟫_ℝ : ℂ))
    rw [show -(⟪k, x⟫_ℝ : ℂ) * Complex.I = -Complex.I * (⟪k, x⟫_ℝ : ℂ) by ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    rw [h1]; ring
  dsimp only
  rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul]; ring

private lemma continuous_vecPhysFourierBall (R : ℝ) (v : RealFieldL2) :
    Continuous (vecPhysFourierBall R v) := by
  have hcomp : Continuous (fun k : Vec3 => fun μ : Fin 3 => vecPhysFourierBall R v k μ) := by
    refine continuous_pi fun μ => ?_
    have heq : (fun k : Vec3 => vecPhysFourierBall R v k μ) =
        physFourierInt (fun x : Vec3 =>
          (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) :=
      funext fun k => vecPhysFourierBall_coord_eq_physFourierInt R v k μ
    rw [heq]
    exact continuous_physFourierInt (integrable_ballIndicator_coord R v μ)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hcomp

private lemma norm_sq_vecPhysFourierBall (R : ℝ) (v : RealFieldL2) (k : Vec3) :
    ‖vecPhysFourierBall R v k‖ ^ 2 =
      ∑ μ : Fin 3, (⟪cosVec R k μ, v⟫_ℝ ^ 2 + ⟪sinVec R k μ, v⟫_ℝ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [vecPhysFourierBall_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, sq]

private lemma norm_sq_vecPhysFourierBall_le (R : ℝ) (v : RealFieldL2) (k : Vec3) :
    ‖vecPhysFourierBall R v k‖ ^ 2 ≤
      (3 * volume.real (Metric.closedBall (0 : Vec3) R)) * ‖v‖ ^ 2 := by
  rw [norm_sq_vecPhysFourierBall]
  calc ∑ μ : Fin 3, (⟪cosVec R k μ, v⟫_ℝ ^ 2 + ⟪sinVec R k μ, v⟫_ℝ ^ 2)
      ≤ ∑ μ : Fin 3, (‖cosVec R k μ‖ ^ 2 * ‖v‖ ^ 2 + ‖sinVec R k μ‖ ^ 2 * ‖v‖ ^ 2) := by
        refine Finset.sum_le_sum fun μ _ => add_le_add ?_ ?_
        · have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (cosVec R k μ) v) 2
          rwa [sq_abs, mul_pow] at h
        · have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (sinVec R k μ) v) 2
          rwa [sq_abs, mul_pow] at h
    _ = ∑ μ : Fin 3, (volume.real (Metric.closedBall (0 : Vec3) R) * ‖v‖ ^ 2) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← add_mul, norm_sq_cosVec_add_sinVec]
    _ = (3 * volume.real (Metric.closedBall (0 : Vec3) R)) * ‖v‖ ^ 2 := by
        simp [Finset.sum_const]; ring

private lemma tsum_sq_inner_realFieldL2Basis (u : RealFieldL2) :
    HasSum (fun n : ℕ => ⟪realFieldL2Basis n, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem := lp.memℓp (realFieldL2Basis.repr u)
  rw [memℓp_gen_iff hp] at hmem
  have hsumm : Summable fun n : ℕ => ⟪realFieldL2Basis n, u⟫_ℝ ^ 2 := by
    refine hmem.congr fun n => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, realFieldL2Basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have heq : ∑' n : ℕ, ⟪realFieldL2Basis n, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum hp (realFieldL2Basis.repr u)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, realFieldL2Basis.repr.norm_map] at hnorm
    rw [hnorm]
    refine tsum_congr fun n => ?_
    rw [Real.rpow_two, realFieldL2Basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [← heq]
  exact hsumm.hasSum

private lemma tsum_norm_sq_vecPhysFourierBall (R : ℝ) (k : Vec3) :
    ∑' n : ℕ, ‖vecPhysFourierBall R (realFieldL2Basis n) k‖ ^ 2 =
      3 * volume.real (Metric.closedBall (0 : Vec3) R) := by
  have hμ : ∀ μ : Fin 3, HasSum (fun n : ℕ =>
      ⟪cosVec R k μ, realFieldL2Basis n⟫_ℝ ^ 2 + ⟪sinVec R k μ, realFieldL2Basis n⟫_ℝ ^ 2)
      (‖cosVec R k μ‖ ^ 2 + ‖sinVec R k μ‖ ^ 2) := fun μ => by
    have hc := (tsum_sq_inner_realFieldL2Basis (cosVec R k μ)).congr_fun fun n => by
      rw [real_inner_comm]
    have hs := (tsum_sq_inner_realFieldL2Basis (sinVec R k μ)).congr_fun fun n => by
      rw [real_inner_comm]
    exact hc.add hs
  have hfin : HasSum (fun n : ℕ => ∑ μ : Fin 3,
      (⟪cosVec R k μ, realFieldL2Basis n⟫_ℝ ^ 2 + ⟪sinVec R k μ, realFieldL2Basis n⟫_ℝ ^ 2))
      (∑ μ : Fin 3, (‖cosVec R k μ‖ ^ 2 + ‖sinVec R k μ‖ ^ 2)) :=
    hasSum_sum fun μ _ => hμ μ
  have hsum := hfin.congr_fun fun n => norm_sq_vecPhysFourierBall R (realFieldL2Basis n) k
  rw [hsum.tsum_eq]
  simp_rw [norm_sq_cosVec_add_sinVec]
  simp [Finset.sum_const]

private lemma vecPhysFourierBall_translate {R R_loc : ℝ} {a : Vec3} {v : RealFieldL2}
    (hR : R_loc + ‖a‖ ≤ R)
    (hv : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.closedBall (0 : Vec3) R_loc → (v : Vec3 → Vec3) x = 0)
    (k : Vec3) :
    vecPhysFourierBall R (fieldTranslate (-a) v) k =
      Complex.exp (Complex.I * (⟪k, a⟫_ℝ : ℂ)) • vecPhysFourierBall R v k := by
  ext μ
  rw [PiLp.smul_apply, smul_eq_mul, vecPhysFourierBall_coord_eq_physFourierInt,
    vecPhysFourierBall_coord_eq_physFourierInt, physFourierInt, physFourierInt, ← integral_const_mul]
  have hshift : (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
      (((Metric.closedBall (0 : Vec3) R).indicator ((fieldTranslate (-a) v : RealFieldL2) : Vec3 → Vec3) x μ : ℝ) : ℂ))
      =ᵐ[volume] fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (((v : Vec3 → Vec3) (x + a) μ : ℝ) : ℂ) := by
    have hv_sh := (MeasureTheory.measurePreserving_add_right (volume : Measure Vec3) a).quasiMeasurePreserving.ae hv
    filter_upwards [fieldTranslate_coeFn_ae (-a) v, hv_sh] with x h1 h2
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hx, h1, sub_neg_eq_add]
    · rw [Set.indicator_of_notMem hx]
      have hnot : x + a ∉ Metric.closedBall (0 : Vec3) R_loc := by
        intro hm
        apply hx
        rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
        have htri : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
          calc ‖x‖ = ‖(x + a) - a‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖x + a‖ + ‖a‖ := norm_sub_le _ _
        linarith
      rw [h2 hnot]
  rw [integral_congr_ae hshift]
  have hchg := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec3))
    (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y - a⟫_ℝ : ℂ)) * (((v : Vec3 → Vec3) y μ : ℝ) : ℂ)) a
  have hL_eq : ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (((v : Vec3 → Vec3) (x + a) μ : ℝ) : ℂ) =
      ∫ y : Vec3, Complex.exp (-Complex.I * (⟪k, y - a⟫_ℝ : ℂ)) * (((v : Vec3 → Vec3) y μ : ℝ) : ℂ) := by
    rw [← hchg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [add_sub_cancel_right]
  rw [hL_eq]
  refine integral_congr_ae ?_
  filter_upwards [hv] with y hy
  have hball : (((v : Vec3 → Vec3) y μ : ℝ) : ℂ) =
      (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) y μ : ℝ) : ℂ) := by
    by_cases hyl : y ∈ Metric.closedBall (0 : Vec3) R_loc
    · have hyR : y ∈ Metric.closedBall (0 : Vec3) R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hyl ⊢
        linarith [norm_nonneg a]
      rw [Set.indicator_of_mem hyR]
    · rw [hy hyl]
      by_cases hyR : y ∈ Metric.closedBall (0 : Vec3) R
      · rw [Set.indicator_of_mem hyR, hy hyl]
      · rw [Set.indicator_of_notMem hyR]
  rw [hball, inner_sub_right, Complex.ofReal_sub, mul_sub, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma transverseProjC_neg_vecCConj (k : Vec3) (z : VecC 3) :
    transverseProjC (-k) (vecCConj 3 z) = vecCConj 3 (transverseProjC k z) := by
  by_cases hk : k = 0
  · subst hk; simp [transverseProjC]
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [transverseProjC, hk, hnk, ↓reduceIte, norm_neg]
    ext μ
    simp only [vecCConj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_mul,
      map_div₀, Complex.conj_ofReal, vecToComplex_apply, PiLp.neg_apply, Complex.ofReal_neg,
      inner_vecToComplex_left, map_sum, Complex.conj_ofReal]
    have hsum : (∑ ν : Fin 3, -(k ν : ℂ) * (starRingEnd ℂ) (z ν)) =
        -(∑ ν : Fin 3, (k ν : ℂ) * (starRingEnd ℂ) (z ν)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    simp only [neg_mul] at hsum ⊢
    rw [Finset.sum_neg_distrib]
    ring

/-- Pointwise momentum-space kernel of the ball-cutoff smearing operator `smearVecBall Λ R`. -/
private def smearVecBallFun (Λ R : ℝ) (v : RealFieldL2) (k : Vec3) : VecC 3 :=
  if ‖k‖ ≤ Λ then
    ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ)) •
      transverseProjC k (vecPhysFourierBall R v k)
  else 0

private lemma aestronglyMeasurable_smearVecBallFun (Λ R : ℝ) (v : RealFieldL2) :
    AEStronglyMeasurable (smearVecBallFun Λ R v) (volume : Measure Vec3) := by
  have hmeas_c : Measurable (fun k : Vec3 =>
      ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ))) := by fun_prop
  have hmeas_p : Measurable (fun k : Vec3 => transverseProjC k (vecPhysFourierBall R v k)) :=
    (measurable_transverseProjC 3).comp (measurable_id.prodMk (continuous_vecPhysFourierBall R v).measurable)
  have hmeas : Measurable (smearVecBallFun Λ R v) :=
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      (hmeas_c.smul hmeas_p) measurable_const
  exact hmeas.aestronglyMeasurable

private lemma integrable_smearWeight (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (fun k : Vec3 =>
      if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) (volume : Measure Vec3) := by
  have hmeas : Measurable (fun k : Vec3 =>
      if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) :=
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      (by fun_prop) measurable_const
  let c0 : ℝ := 2⁻¹ * ((2 * Real.pi) ^ 3)⁻¹
  have hint_ball : IntegrableOn (fun k : Vec3 => c0 * ‖k‖⁻¹)
      (Metric.ball (0 : Vec3) (Λ + 1)) volume :=
    (integrableOn_inv_norm_ball (by linarith : 0 < Λ + 1)).const_mul c0
  refine (hint_ball.integrable_indicator measurableSet_ball).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  by_cases hk : ‖k‖ ≤ Λ
  · have hm : k ∈ Metric.ball (0 : Vec3) (Λ + 1) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [Set.indicator_of_mem hm, ite_eq_left hk, Real.norm_of_nonneg (by positivity), mul_inv]
    dsimp only [c0]; linarith
  · rw [ite_eq_right hk, norm_zero]
    by_cases hm : k ∈ Metric.ball (0 : Vec3) (Λ + 1)
    · rw [Set.indicator_of_mem hm]; dsimp only [c0]; positivity
    · rw [Set.indicator_of_notMem hm]

private lemma norm_sq_smearVecBallFun_le (Λ R : ℝ) (v : RealFieldL2) (k : Vec3) :
    ‖smearVecBallFun Λ R v k‖ ^ 2 ≤
      (if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
        ‖vecPhysFourierBall R v k‖ ^ 2 := by
  have hpi3 : (0 : ℝ) ≤ (2 * Real.pi) ^ 3 := pow_nonneg Real.two_pi_pos.le 3
  have h2k : (0 : ℝ) ≤ 2 * ‖k‖ := mul_nonneg (by norm_num) (norm_nonneg k)
  by_cases hk : ‖k‖ ≤ Λ
  · simp only [smearVecBallFun, hk, ↓reduceIte, norm_smul, Complex.norm_real]
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (2 * ‖k‖)))
        (inv_nonneg.2 (Real.sqrt_nonneg ((2 * Real.pi) ^ 3)))),
      mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt h2k, Real.sq_sqrt hpi3]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2)
      (mul_nonneg (inv_nonneg.2 h2k) (inv_nonneg.2 hpi3))
  · simp [smearVecBallFun, hk]

private lemma memLp_smearVecBallFun (Λ R : ℝ) (hΛ : 0 < Λ) (v : RealFieldL2) :
    MemLp (smearVecBallFun Λ R v) 2 (volume : Measure Vec3) := by
  have hmeas := aestronglyMeasurable_smearVecBallFun Λ R v
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  let M : ℝ := (3 * volume.real (Metric.closedBall (0 : Vec3) R)) * ‖v‖ ^ 2
  refine ((integrable_smearWeight Λ hΛ).mul_const M).mono' (hmeas.norm.pow 2)
    (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (norm_sq_smearVecBallFun_le Λ R v k).trans
    (mul_le_mul_of_nonneg_left (norm_sq_vecPhysFourierBall_le R v k) (by split_ifs <;> positivity))

private def smearVecBallMap (Λ R : ℝ) (hΛ : 0 < Λ) (v : RealFieldL2) : TransversePhotonSpace 3 :=
  TransversePhotonSpace.mk ((memLp_smearVecBallFun Λ R hΛ v).toLp (smearVecBallFun Λ R v)) (by
    filter_upwards [(memLp_smearVecBallFun Λ R hΛ v).coeFn_toLp] with k hk
    rw [hk]
    by_cases hle : ‖k‖ ≤ Λ
    · simp only [smearVecBallFun, hle, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
      have hpull : ∑ μ : Fin 3, (k μ : ℂ) *
          ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) *
            transverseProjC k (vecPhysFourierBall R v k) μ) =
          ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ)) *
            ∑ μ : Fin 3, (k μ : ℂ) * transverseProjC k (vecPhysFourierBall R v k) μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
      rw [hpull, transverseProjC_ortho, mul_zero]
    · simp [smearVecBallFun, hle])

private lemma smearVecBallMap_coeFn_ae (Λ R : ℝ) (hΛ : 0 < Λ) (v : RealFieldL2) :
    ((smearVecBallMap Λ R hΛ v).toLp : Vec3 → VecC 3) =ᵐ[volume] smearVecBallFun Λ R v :=
  (memLp_smearVecBallFun Λ R hΛ v).coeFn_toLp

private lemma norm_smearVecBallMap_le (Λ R : ℝ) (hΛ : 0 < Λ) (v : RealFieldL2) :
    ‖smearVecBallMap Λ R hΛ v‖ ≤
      Real.sqrt (∫ k : Vec3,
        (if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
          (3 * volume.real (Metric.closedBall (0 : Vec3) R))) * ‖v‖ := by
  let C : ℝ := Real.sqrt (∫ k : Vec3,
      (if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
        (3 * volume.real (Metric.closedBall (0 : Vec3) R)))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hint_nn : 0 ≤ ∫ k : Vec3,
      (if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
        (3 * volume.real (Metric.closedBall (0 : Vec3) R)) :=
    integral_nonneg fun k => mul_nonneg (by split_ifs <;> positivity) (by positivity)
  have hsq : ‖smearVecBallMap Λ R hΛ v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [← TransversePhotonSpace.norm_toLp, DirectIntegral.norm_sq_eq_integral, mul_pow,
      Real.sq_sqrt hint_nn, ← integral_mul_const]
    have hcongr : (fun k : Vec3 => ‖((smearVecBallMap Λ R hΛ v).toLp : Vec3 → VecC 3) k‖ ^ 2)
        =ᵐ[volume] fun k : Vec3 => ‖smearVecBallFun Λ R v k‖ ^ 2 := by
      filter_upwards [smearVecBallMap_coeFn_ae Λ R hΛ v] with k hk; rw [hk]
    rw [integral_congr_ae hcongr]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_smearVecBallFun Λ R v)).1
      (memLp_smearVecBallFun Λ R hΛ v))
      (((integrable_smearWeight Λ hΛ).mul_const _).mul_const _)
      (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [mul_assoc]
    exact (norm_sq_smearVecBallFun_le Λ R v k).trans
      (mul_le_mul_of_nonneg_left (norm_sq_vecPhysFourierBall_le R v k) (by split_ifs <;> positivity))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg v))).1 hsq

/-- Ball-cutoff physical smearing operator `smearVecBall Λ R : RealFieldL2 →L[ℝ] TransversePhotonSpace 3`:
for any `v ∈ RealFieldL2`, maps `v` to the one-photon vector corresponding to
`∫_{B_R} ⟪A_Λ(x), v(x)⟫ dx`. -/
def smearVecBall (Λ R : ℝ) (hΛ : 0 < Λ) (_hR : 0 < R) :
    RealFieldL2 →L[ℝ] TransversePhotonSpace 3 :=
  LinearMap.mkContinuous
    { toFun := smearVecBallMap Λ R hΛ
      map_add' := fun u v => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [smearVecBallMap_coeFn_ae Λ R hΛ (u + v),
          Lp.coeFn_add (smearVecBallMap Λ R hΛ u).toLp (smearVecBallMap Λ R hΛ v).toLp,
          smearVecBallMap_coeFn_ae Λ R hΛ u, smearVecBallMap_coeFn_ae Λ R hΛ v] with k h1 h2 h3 h4
        change ((smearVecBallMap Λ R hΛ (u + v)).toLp : Vec3 → VecC 3) k =
          (((smearVecBallMap Λ R hΛ u).toLp + (smearVecBallMap Λ R hΛ v).toLp :
            Lp (VecC 3) 2 volume) : Vec3 → VecC 3) k
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hle : ‖k‖ ≤ Λ
        · simp only [smearVecBallFun, hle, ↓reduceIte, vecPhysFourierBall_add, transverseProjC_add, smul_add]
        · simp [smearVecBallFun, hle]
      map_smul' := fun r v => by
        apply TransversePhotonSpace.ext_ae
        simp only [RingHom.id_apply]
        filter_upwards [smearVecBallMap_coeFn_ae Λ R hΛ (r • v),
          Lp.coeFn_smul (r : ℂ) (smearVecBallMap Λ R hΛ v).toLp,
          smearVecBallMap_coeFn_ae Λ R hΛ v] with k h1 h2 h3
        change ((smearVecBallMap Λ R hΛ (r • v)).toLp : Vec3 → VecC 3) k =
          (((r : ℂ) • (smearVecBallMap Λ R hΛ v).toLp :
            Lp (VecC 3) 2 volume) : Vec3 → VecC 3) k
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hle : ‖k‖ ≤ Λ
        · simp only [smearVecBallFun, hle, ↓reduceIte, vecPhysFourierBall_smul, transverseProjC_smul, smul_smul]
          congr 1; ring
        · simp [smearVecBallFun, hle] }
    _ (norm_smearVecBallMap_le Λ R hΛ)

lemma smearVecBall_coeFn_ae (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (v : RealFieldL2) :
    ((smearVecBall Λ R hΛ hR v).toLp : Vec3 → VecC 3) =ᵐ[volume] smearVecBallFun Λ R v :=
  smearVecBallMap_coeFn_ae Λ R hΛ v

/-- Every smeared ball-cutoff vector is `(reflectionConj 3)`-real. -/
lemma smearVecBall_isReal (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (v : RealFieldL2) :
    (reflectionConj 3).IsReal (smearVecBall Λ R hΛ hR v) := by
  change (reflectionConj 3).toEquiv (smearVecBall Λ R hΛ hR v) = smearVecBall Λ R hΛ hR v
  apply TransversePhotonSpace.ext_ae
  have hneg := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
    (smearVecBall_coeFn_ae Λ R hΛ hR v)
  filter_upwards [reflectionConj_coeFn_ae (smearVecBall Λ R hΛ hR v),
    smearVecBall_coeFn_ae Λ R hΛ hR v, hneg] with k h1 h2 h3
  rw [h1, h2]
  have h3' : ((smearVecBall Λ R hΛ hR v).toLp : Vec3 → VecC 3) (-k) = smearVecBallFun Λ R v (-k) := h3
  rw [h3']
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [smearVecBallFun, norm_neg, hle, ↓reduceIte, map_smulₛₗ, Complex.conj_ofReal,
      vecPhysFourierBall_neg, transverseProjC_neg_vecCConj]
    exact congrArg _ ((vecCConj 3).left_inv _)
  · simp [smearVecBallFun, norm_neg, hle]

/-- Every smeared ball-cutoff vector lies in `D(sqrtOmegaOp)` (`S = √‖k‖`). -/
lemma smearVecBall_mem_sqrtOmegaOp (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (v : RealFieldL2) :
    smearVecBall Λ R hΛ hR v ∈ sqrtOmegaOp.toPMap.domain := by
  rw [sqrtOmegaOp_mem_domain_iff]
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • (smearVecBall Λ R hΛ hR v).toLp k) volume :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  refine ((Lp.memLp (smearVecBall Λ R hΛ hR v).toLp).norm.const_mul (Real.sqrt Λ)).mono' hmeas ?_
  filter_upwards [smearVecBall_coeFn_ae Λ R hΛ hR v] with k hk
  rw [hk, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hle : ‖k‖ ≤ Λ
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _)
  · simp [smearVecBallFun, hle]

/-- **Exact Plancherel Contraction (`hι_contr`)**: `2 * ‖√ω · smearVecBall Λ R v‖² ≤ ‖v‖²`. -/
theorem smearVecBall_ι_S_contr (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (v : RealFieldL2) :
    2 * ‖sqrtOmegaOp.toPMap ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩‖ ^ 2 ≤
      ‖v‖ ^ 2 := by
  have hs : MeasurableSet (Metric.closedBall (0 : Vec3) R) := measurableSet_closedBall
  have hpl : ∀ μ : Fin 3,
      Integrable (fun k : Vec3 => ‖vecPhysFourierBall R v k μ‖ ^ 2) volume ∧
      ∫ k : Vec3, ‖vecPhysFourierBall R v k μ‖ ^ 2 =
        (2 * Real.pi) ^ 3 * ∫ x : Vec3,
          ‖(((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)‖ ^ 2 := fun μ => by
    have hmem2 : MemLp (fun x : Vec3 =>
        (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) 2 volume := by
      have hmeas : AEStronglyMeasurable (fun x : Vec3 =>
          (((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)) volume :=
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj μ).continuous).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable v).indicator hs)
      refine (((Lp.memLp v).indicator hs.nullMeasurableSet).norm).mono'
        hmeas (Eventually.of_forall fun x => ?_)
      rw [Complex.norm_real]; exact PiLp.norm_apply_le _ μ
    have ⟨hm, heq⟩ := plancherel_physFourierInt (integrable_ballIndicator_coord R v μ) hmem2
    simp_rw [vecPhysFourierBall_coord_eq_physFourierInt R v _ μ]
    exact ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm, heq⟩
  have hLHS : ‖sqrtOmegaOp.toPMap ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩‖ ^ 2 ≤
      (2⁻¹ * ((2 * Real.pi) ^ 3)⁻¹) * ∫ k : Vec3, ‖vecPhysFourierBall R v k‖ ^ 2 := by
    let sw := sqrtOmegaOp.toPMap ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩
    change ‖sw‖ ^ 2 ≤ _
    rw [← TransversePhotonSpace.norm_toLp sw, DirectIntegral.norm_sq_eq_integral sw.toLp, ← integral_const_mul]
    have hint_rhs : Integrable (fun k : Vec3 => ‖vecPhysFourierBall R v k‖ ^ 2) volume := by
      have heq : (fun k : Vec3 => ‖vecPhysFourierBall R v k‖ ^ 2) =
          fun k : Vec3 => ∑ μ : Fin 3, ‖vecPhysFourierBall R v k μ‖ ^ 2 :=
        funext fun k => EuclideanSpace.norm_sq_eq _
      rw [heq]
      exact integrable_finsetSum Finset.univ fun μ _ => (hpl μ).1
    refine integral_mono_ae ((Lp.memLp sw.toLp).norm.integrable_sq) (hint_rhs.const_mul _) ?_
    filter_upwards [sqrtOmegaOp_coeFn_ae ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩,
      smearVecBall_coeFn_ae Λ R hΛ hR v] with k h1 h2
    change ‖(sw.toLp : Vec3 → VecC 3) k‖ ^ 2 ≤ _
    rw [show (sw.toLp : Vec3 → VecC 3) k = ((Real.sqrt ‖k‖ : ℝ) : ℂ) • (smearVecBall Λ R hΛ hR v).toLp k from h1,
      h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (norm_nonneg k)]
    by_cases hle : ‖k‖ ≤ Λ
    · have hbd := norm_sq_smearVecBallFun_le Λ R v k
      rw [ite_eq_left hle] at hbd
      calc ‖k‖ * ‖smearVecBallFun Λ R v k‖ ^ 2
          ≤ ‖k‖ * ((2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ * ‖vecPhysFourierBall R v k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg k)
        _ ≤ 2⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ * ‖vecPhysFourierBall R v k‖ ^ 2 := by
            by_cases hk0 : ‖k‖ = 0
            · rw [hk0, zero_mul]; positivity
            · have heq : ‖k‖ * ((2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ * ‖vecPhysFourierBall R v k‖ ^ 2) =
                  2⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ * ‖vecPhysFourierBall R v k‖ ^ 2 := by
                field_simp [hk0]
              exact le_of_eq heq
    · simp only [smearVecBallFun, hle, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  have hInt_eq : ∫ k : Vec3, ‖vecPhysFourierBall R v k‖ ^ 2 =
      (2 * Real.pi) ^ 3 * ∫ x : Vec3, ‖(Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x‖ ^ 2 := by
    have hL : (fun k : Vec3 => ‖vecPhysFourierBall R v k‖ ^ 2) =
        fun k : Vec3 => ∑ μ : Fin 3, ‖vecPhysFourierBall R v k μ‖ ^ 2 :=
      funext fun k => EuclideanSpace.norm_sq_eq _
    rw [hL, integral_finsetSum Finset.univ (fun μ _ => (hpl μ).1)]
    simp_rw [(hpl _).2]
    rw [← Finset.mul_sum]
    congr 1
    have hint_x : ∀ μ : Fin 3, Integrable (fun x : Vec3 =>
        ‖(((Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ : ℝ) : ℂ)‖ ^ 2) volume := fun μ => by
      refine (((Lp.memLp v).norm.integrable_sq)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj μ).continuous).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable v).indicator hs) |>.norm.pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real]
        calc ‖(Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x μ‖ ^ 2
            ≤ ‖(Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ μ) 2
          _ ≤ ‖(v : Vec3 → Vec3) x‖ ^ 2 := by
              by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    rw [← integral_finsetSum Finset.univ fun μ _ => hint_x μ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun μ _ => by rw [Complex.norm_real]
  have hBall_le : ∫ x : Vec3, ‖(Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x‖ ^ 2 ≤
      ‖v‖ ^ 2 := by
    rw [realFieldL2_norm_sq_eq_integral v]
    refine integral_mono_ae
      (((Lp.memLp v).indicator hs.nullMeasurableSet).norm.integrable_sq)
      ((Lp.memLp v).norm.integrable_sq) (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  rw [hInt_eq] at hLHS
  have hpi : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 Real.two_pi_pos.ne'
  have hsimp : 2⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 3 *
      ∫ x : Vec3, ‖(Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x‖ ^ 2) =
      2⁻¹ * ∫ x : Vec3, ‖(Metric.closedBall (0 : Vec3) R).indicator (v : Vec3 → Vec3) x‖ ^ 2 := by
    field_simp [hpi]
  rw [hsimp] at hLHS
  linarith

/-- Bounded real-linear embedding `ι_S : RealFieldL2 →L[ℝ] TransversePhotonSpace 3` mapping
`v ↦ √ω · smearVecBall Λ R v`. -/
def smearVecBallSqrtCLM (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) :
    RealFieldL2 →L[ℝ] TransversePhotonSpace 3 :=
  LinearMap.mkContinuous
    { toFun := fun v => sqrtOmegaOp.toPMap ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩
      map_add' := fun u v => by
        have h1 : (⟨smearVecBall Λ R hΛ hR (u + v), smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR (u + v)⟩ :
            sqrtOmegaOp.toPMap.domain) =
            ⟨smearVecBall Λ R hΛ hR u, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR u⟩ +
            ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩ :=
          Subtype.ext (map_add _ u v)
        rw [h1, sqrtOmegaOp.toPMap.map_add]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply]
        have h1 : (⟨smearVecBall Λ R hΛ hR (r • v), smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR (r • v)⟩ :
            sqrtOmegaOp.toPMap.domain) =
            (r : ℂ) • ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩ :=
          Subtype.ext ((map_smul (smearVecBall Λ R hΛ hR) r v).trans (Complex.coe_smul r _).symm)
        rw [h1, sqrtOmegaOp.toPMap.map_smul]
        exact Complex.coe_smul r _ }
    1 fun v => by
      rw [one_mul]
      have h := smearVecBall_ι_S_contr Λ R hΛ hR v
      have hsq : ‖sqrtOmegaOp.toPMap ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩‖ ^ 2 ≤
          ‖v‖ ^ 2 := by linarith [sq_nonneg ‖sqrtOmegaOp.toPMap ⟨smearVecBall Λ R hΛ hR v, smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR v⟩‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).1 hsq

/-- **Hilbert–Schmidt Summability**: `∑' n, ‖smearVecBall Λ R (realFieldL2Basis n)‖² < ∞`. -/
theorem smearVecBall_summable_norm_sq (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) :
    Summable fun n : ℕ => ‖smearVecBall Λ R hΛ hR (realFieldL2Basis n)‖ ^ 2 := by
  have hterm : ∀ n : ℕ, ENNReal.ofReal (‖smearVecBall Λ R hΛ hR (realFieldL2Basis n)‖ ^ 2) =
      ∫⁻ k : Vec3, ENNReal.ofReal (‖smearVecBallFun Λ R (realFieldL2Basis n) k‖ ^ 2) ∂volume := fun n => by
    rw [← TransversePhotonSpace.norm_toLp, DirectIntegral.norm_sq_eq_integral]
    have hcongr : (fun k : Vec3 => ‖((smearVecBall Λ R hΛ hR (realFieldL2Basis n)).toLp : Vec3 → VecC 3) k‖ ^ 2)
        =ᵐ[volume] fun k : Vec3 => ‖smearVecBallFun Λ R (realFieldL2Basis n) k‖ ^ 2 := by
      filter_upwards [smearVecBall_coeFn_ae Λ R hΛ hR (realFieldL2Basis n)] with k hk; rw [hk]
    rw [integral_congr_ae hcongr,
      ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_smearVecBallFun Λ R _)).1
          (memLp_smearVecBallFun Λ R hΛ _))
        (Eventually.of_forall fun _ => sq_nonneg _)]
  have hmeas : ∀ n : ℕ, Measurable (fun k : Vec3 =>
      ENNReal.ofReal (‖smearVecBallFun Λ R (realFieldL2Basis n) k‖ ^ 2)) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
        ((by fun_prop : Measurable fun k : Vec3 =>
          ((((Real.sqrt (2 * ‖k‖))⁻¹ * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ))).smul
          ((measurable_transverseProjC 3).comp
            (measurable_id.prodMk (continuous_vecPhysFourierBall R (realFieldL2Basis n)).measurable)))
        measurable_const).norm.pow_const 2)
  have hfin : ∑' n : ℕ, ENNReal.ofReal (‖smearVecBall Λ R hΛ hR (realFieldL2Basis n)‖ ^ 2) ≠ ⊤ := by
    simp_rw [hterm]
    rw [← lintegral_tsum fun n => (hmeas n).aemeasurable]
    have hbd_int : Integrable (fun k : Vec3 =>
        (if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
          (3 * volume.real (Metric.closedBall (0 : Vec3) R))) volume :=
      (integrable_smearWeight Λ hΛ).mul_const _
    have hle : ∫⁻ k : Vec3, ∑' n : ℕ, ENNReal.ofReal (‖smearVecBallFun Λ R (realFieldL2Basis n) k‖ ^ 2) ∂volume ≤
        ∫⁻ k : Vec3, ENNReal.ofReal
          ((if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
            (3 * volume.real (Metric.closedBall (0 : Vec3) R))) ∂volume := by
      refine lintegral_mono fun k => ?_
      have hsumm : Summable fun n : ℕ => ‖vecPhysFourierBall R (realFieldL2Basis n) k‖ ^ 2 := by
        have hμ : ∀ μ : Fin 3, Summable fun n : ℕ =>
            ⟪cosVec R k μ, realFieldL2Basis n⟫_ℝ ^ 2 + ⟪sinVec R k μ, realFieldL2Basis n⟫_ℝ ^ 2 := fun μ =>
          ((tsum_sq_inner_realFieldL2Basis (cosVec R k μ)).congr_fun fun n => by rw [real_inner_comm]).summable.add
            ((tsum_sq_inner_realFieldL2Basis (sinVec R k μ)).congr_fun fun n => by rw [real_inner_comm]).summable
        exact (summable_sum fun μ (_ : μ ∈ Finset.univ) => hμ μ).congr fun n =>
          (norm_sq_vecPhysFourierBall R (realFieldL2Basis n) k).symm
      calc ∑' n : ℕ, ENNReal.ofReal (‖smearVecBallFun Λ R (realFieldL2Basis n) k‖ ^ 2)
          ≤ ∑' n : ℕ, ENNReal.ofReal
              ((if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
                ‖vecPhysFourierBall R (realFieldL2Basis n) k‖ ^ 2) :=
            ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (norm_sq_smearVecBallFun_le Λ R _ k)
        _ = ENNReal.ofReal (∑' n : ℕ,
              (if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
                ‖vecPhysFourierBall R (realFieldL2Basis n) k‖ ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _))
              (hsumm.mul_left _)).symm
        _ = ENNReal.ofReal ((if ‖k‖ ≤ Λ then (2 * ‖k‖)⁻¹ * ((2 * Real.pi) ^ 3)⁻¹ else 0) *
              (3 * volume.real (Metric.closedBall (0 : Vec3) R))) := by
            rw [tsum_mul_left, tsum_norm_sq_vecPhysFourierBall]
    exact ne_top_of_le_ne_top (by
      rw [← ofReal_integral_eq_lintegral_ofReal hbd_int
        (Eventually.of_forall fun k => mul_nonneg (by split_ifs <;> positivity) (by positivity))]
      exact ENNReal.ofReal_ne_top) hle
  exact (ENNReal.summable_toReal hfin).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)

/-- Exact translation equivariance of `smearVecBall` for test vectors supported in `closedBall 0 R_loc`
when `R_loc + ‖a‖ ≤ R`. -/
theorem smearVecBall_translate {Λ R R_loc : ℝ} (hΛ : 0 < Λ) (hR : 0 < R) {a : Vec3} {v : RealFieldL2}
    (hRad : R_loc + ‖a‖ ≤ R)
    (hv : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.closedBall (0 : Vec3) R_loc → (v : Vec3 → Vec3) x = 0) :
    phaseShiftUnitary a (smearVecBall Λ R hΛ hR v) =
      smearVecBall Λ R hΛ hR (fieldTranslate (-a) v) := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae a (smearVecBall Λ R hΛ hR v),
    smearVecBall_coeFn_ae Λ R hΛ hR v,
    smearVecBall_coeFn_ae Λ R hΛ hR (fieldTranslate (-a) v)] with k h1 h2 h3
  rw [h1, h2, h3]
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [smearVecBallFun, hle, ↓reduceIte, vecPhysFourierBall_translate hRad hv k,
      transverseProjC_smul, smul_smul]
    congr 1; ring
  · simp [smearVecBallFun, hle]

/-- Physical translation unitary group `U_j(t) = Γ(phaseShiftUnitary (t • e_j))` on Fock space. -/
def physShiftGroup (j : Fin 3) (t : ℝ) :
    FockSpace (TransversePhotonSpace 3) ≃ₗᵢ[ℂ] FockSpace (TransversePhotonSpace 3) :=
  secondQuantUnitary (phaseShiftUnitary (t • stdBasis j))

private lemma fock_clm_eq_of_expVec {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {A B : FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (h : ∀ f : ℌ, A (expVec f) = B (expVec f)) (ψ : FockSpace ℌ) : A ψ = B ψ := by
  have hcl : IsClosed {φ : FockSpace ℌ | A φ = B φ} := isClosed_eq A.continuous B.continuous
  have hspan : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆ {φ | A φ = B φ} := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨f, rfl⟩; exact h f
    · simp
    · intro x y _ _ hx hy; simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
    · intro c x _ hx; simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
    change ψ ∈ (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure
    rw [dense_span_expVec ℌ]; trivial
  exact hcl.closure_subset_iff.2 hspan hmem

lemma physShiftGroup_zero (j : Fin 3) :
    physShiftGroup j 0 = LinearIsometryEquiv.refl ℂ (FockSpace (TransversePhotonSpace 3)) := by
  ext1 ψ
  exact fock_clm_eq_of_expVec
    (A := (physShiftGroup j 0).toLinearIsometry.toContinuousLinearMap)
    (B := ContinuousLinearMap.id ℂ _)
    (fun f => by
      change secondQuantUnitary (phaseShiftUnitary ((0 : ℝ) • stdBasis j)) (expVec f) = expVec f
      rw [zero_smul, phaseShiftUnitary_zero, expVec_apply_secondQuantUnitary]; rfl) ψ

lemma physShiftGroup_neg (j : Fin 3) (t : ℝ) :
    physShiftGroup j (-t) = (physShiftGroup j t).symm := by
  unfold physShiftGroup
  rw [neg_smul, ← phaseShiftUnitary_symm, secondQuantUnitary_symm]

lemma physShiftGroup_add (j : Fin 3) (s t : ℝ) (ψ : FockSpace (TransversePhotonSpace 3)) :
    physShiftGroup j (s + t) ψ = physShiftGroup j s (physShiftGroup j t ψ) :=
  fock_clm_eq_of_expVec
    (A := (physShiftGroup j (s + t)).toLinearIsometry.toContinuousLinearMap)
    (B := ((physShiftGroup j s).toLinearIsometry.toContinuousLinearMap).comp
      (physShiftGroup j t).toLinearIsometry.toContinuousLinearMap)
    (fun f => by
      change secondQuantUnitary (phaseShiftUnitary ((s + t) • stdBasis j)) (expVec f) =
        secondQuantUnitary (phaseShiftUnitary (s • stdBasis j))
          (secondQuantUnitary (phaseShiftUnitary (t • stdBasis j)) (expVec f))
      rw [expVec_apply_secondQuantUnitary, expVec_apply_secondQuantUnitary,
        expVec_apply_secondQuantUnitary, add_smul, phaseShiftUnitary_add]) ψ

private lemma lintegral_sq_qFieldReRep {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i) {h : ℌ} (hh : J.IsReal h) :
    ∫⁻ q : QSpace ι, ENNReal.ofReal ((qFieldReRep b h q) ^ 2) ∂qMeasure ι =
      ENNReal.ofReal (‖h‖ ^ 2) := by
  have hnorm : ‖qField b h‖ = ‖h‖ := by
    dsimp only [qField]; rw [(gaussField ι).norm_map, b.repr.norm_map]
  have hsq : ‖qField b h‖ ^ 2 = ∫ q : QSpace ι, ‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι :=
    DirectIntegral.norm_sq_eq_integral (qField b h)
  have hcongr : (fun q : QSpace ι => ENNReal.ofReal ((qFieldReRep b h q) ^ 2)) =ᵐ[qMeasure ι]
      fun q : QSpace ι => ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2) := by
    filter_upwards [qFieldReRep_ae_eq b h, qField_real_im_zero hb hh] with q h1 h2
    rw [← h1, Complex.sq_norm, Complex.normSq_apply, h2, mul_zero, add_zero, sq]
  rw [lintegral_congr_ae hcongr,
    ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (qField b h)).norm.integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _), ← hsq, hnorm]

open Classical in
/-- Canonical measurable `RealFieldL2`-valued Q-space field realization `physFieldA Λ R`. -/
def physFieldA (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (q : QSpace PhysQIdx) : RealFieldL2 :=
  let X : ℕ → ℝ := fun n =>
    qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) q
  if hsum : Summable fun n : ℕ => (X n) ^ 2 then
    realFieldL2Basis.repr.symm ⟨X, by
      apply memℓp_gen
      refine hsum.congr fun n => ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩
  else 0

lemma physFieldA_summable_ae (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) :
    ∀ᵐ q ∂qMeasure PhysQIdx,
      Summable fun n : ℕ =>
        (qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) q) ^ 2 := by
  let X (n : ℕ) (q : QSpace PhysQIdx) : ℝ :=
    qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) q
  have hmeas_tsum : Measurable fun q : QSpace PhysQIdx =>
      ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2) := by
    have heq : (fun q : QSpace PhysQIdx => ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2)) =
        fun q => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal ((X n q) ^ 2) :=
      funext fun q => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
      ENNReal.measurable_ofReal.comp ((measurable_qFieldReRep physRealBasis _).pow_const 2)
  have hfin : ∫⁻ q : QSpace PhysQIdx, ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2) ∂qMeasure PhysQIdx ≠ ⊤ := by
    rw [lintegral_tsum (f := fun n q => ENNReal.ofReal ((X n q) ^ 2)) fun n =>
      (ENNReal.measurable_ofReal.comp
        ((measurable_qFieldReRep physRealBasis _).pow_const 2)).aemeasurable]
    have hterm : ∀ n : ℕ, ∫⁻ q : QSpace PhysQIdx, ENNReal.ofReal ((X n q) ^ 2) ∂qMeasure PhysQIdx =
        ENNReal.ofReal (‖smearVecBall Λ R hΛ hR (realFieldL2Basis n)‖ ^ 2) := fun n =>
      lintegral_sq_qFieldReRep (reflectionConj 3) physRealBasis physRealBasis_isReal
        (smearVecBall_isReal Λ R hΛ hR _)
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      (smearVecBall_summable_norm_sq Λ R hΛ hR)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hmeas_tsum hfin] with q hq
  exact (ENNReal.summable_toReal hq.ne).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)

lemma measurable_comp_physFieldA (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R)
    {Θ : RealFieldL2 → ℝ} (hΘ : Continuous Θ) :
    Measurable (fun q => Θ (physFieldA Λ R hΛ hR q)) := by
  let _ : MeasurableSpace RealFieldL2 := borel RealFieldL2
  have _ : BorelSpace RealFieldL2 := ⟨rfl⟩
  let X (n : ℕ) (q : QSpace PhysQIdx) : ℝ :=
    qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) q
  let S : Set (QSpace PhysQIdx) :=
    {q | ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2) ≠ ⊤}
  have hmeas_tsum : Measurable fun q : QSpace PhysQIdx =>
      ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2) := by
    have heq : (fun q : QSpace PhysQIdx => ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2)) =
        fun q => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal ((X n q) ^ 2) :=
      funext fun q => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
      ENNReal.measurable_ofReal.comp ((measurable_qFieldReRep physRealBasis _).pow_const 2)
  have hS_meas : MeasurableSet S := hmeas_tsum (measurableSet_singleton ⊤).compl
  let A_N (N : ℕ) (q : QSpace PhysQIdx) : RealFieldL2 :=
    S.indicator (fun q => ∑ n ∈ Finset.range N, X n q • realFieldL2Basis n) q
  have hAN_meas : ∀ N : ℕ, Measurable (A_N N) := fun N =>
    (Finset.measurable_sum (Finset.range N) fun n _ =>
      (measurable_qFieldReRep physRealBasis _).smul measurable_const).indicator hS_meas
  have hA_meas : Measurable (physFieldA Λ R hΛ hR) := by
    refine measurable_of_tendsto_metrizable hAN_meas (tendsto_pi_nhds.2 fun q => ?_)
    by_cases hq : q ∈ S
    · have hsum : Summable fun n : ℕ => (X n q) ^ 2 :=
        (ENNReal.summable_toReal hq).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
      have hAq : physFieldA Λ R hΛ hR q = realFieldL2Basis.repr.symm ⟨fun n => X n q, by
          apply memℓp_gen
          exact hsum.congr fun n => by rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩ := by
        simp only [physFieldA, X, dite_eq_left hsum]
      rw [hAq]
      have hhs := realFieldL2Basis.hasSum_repr (realFieldL2Basis.repr.symm ⟨fun n => X n q, by
        apply memℓp_gen
        exact hsum.congr fun n => by rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩)
      have hhs' : HasSum (fun n : ℕ => X n q • realFieldL2Basis n)
          (realFieldL2Basis.repr.symm ⟨fun n => X n q, by
            apply memℓp_gen
            exact hsum.congr fun n => by rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩) := by
        refine hhs.congr_fun fun n => ?_
        rw [realFieldL2Basis.repr.apply_symm_apply]
      have htend := hhs'.tendsto_sum_nat
      refine htend.congr fun N => ?_
      dsimp only [A_N]
      rw [Set.indicator_of_mem hq]
    · have hnsum : ¬ Summable fun n : ℕ => (X n q) ^ 2 := by
        intro hs
        apply hq
        change ∑' n : ℕ, ENNReal.ofReal ((X n q) ^ 2) ≠ ⊤
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
        exact ENNReal.ofReal_ne_top
      have hAq : physFieldA Λ R hΛ hR q = 0 := by simp only [physFieldA, X, dite_eq_right hnsum]
      rw [hAq]
      refine tendsto_const_nhds.congr fun N => ?_
      dsimp only [A_N]
      rw [Set.indicator_of_notMem hq]
  exact hΘ.measurable.comp hA_meas

/-- Concrete ball-cutoff physical `FieldChannel` on `RealFieldL2` for `Λ > 0, R > 0`. -/
def physFieldChannel (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) :
    FieldChannel (reflectionConj 3) physRealBasis physRealBasis_isReal sqrtOmegaOp physShiftGroup RealFieldL2 where
  e := realFieldL2Basis
  h := fun n => ⟨smearVecBall Λ R hΛ hR (realFieldL2Basis n), smearVecBall_mem_sqrtOmegaOp Λ R hΛ hR _⟩
  hh_real := fun n => smearVecBall_isReal Λ R hΛ hR _
  ι_S := smearVecBallSqrtCLM Λ R hΛ hR
  hι_S := fun _ => rfl
  A := physFieldA Λ R hΛ hR
  hA_coord := fun n => by
    filter_upwards [physFieldA_summable_ae Λ R hΛ hR,
      qFieldReRep_ae_eq physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n))] with q hsum hrep
    have hAq : physFieldA Λ R hΛ hR q = realFieldL2Basis.repr.symm ⟨fun m =>
        qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis m)) q, by
      apply memℓp_gen
      exact hsum.congr fun m => by rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]⟩ := by
      simp only [physFieldA, dite_eq_left hsum]
    rw [hAq, ← realFieldL2Basis.repr_apply_apply, realFieldL2Basis.repr.apply_symm_apply]
    exact hrep.symm

lemma physFieldChannel_hA_meas (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) :
    ∀ Θ : RealFieldL2 → ℝ, Continuous Θ → Measurable (fun q => Θ ((physFieldChannel Λ R hΛ hR).A q)) :=
  fun _ hΘ => measurable_comp_physFieldA Λ R hΛ hR hΘ

lemma physFieldChannel_hι_contr (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) :
    ∀ v : RealFieldL2, 2 * ‖(physFieldChannel Λ R hΛ hR).ι_S v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  fun v => smearVecBall_ι_S_contr Λ R hΛ hR v

/-- Almost-everywhere pairing identity for EVERY `v : RealFieldL2`:
`⟪physFieldA Λ R q, v⟫_ℝ = qFieldReRep physRealBasis (smearVecBall Λ R v) q` a.e. -/
theorem physFieldChannel_pair_ae (Λ R : ℝ) (hΛ : 0 < Λ) (hR : 0 < R) (v : RealFieldL2) :
    ∀ᵐ q ∂qMeasure PhysQIdx,
      ⟪physFieldA Λ R hΛ hR q, v⟫_ℝ =
        qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR v) q := by
  let c (n : ℕ) : ℝ := realFieldL2Basis.repr v n
  let vN (N : ℕ) : RealFieldL2 := ∑ n ∈ Finset.range N, c n • realFieldL2Basis n
  have hvN_tend : Tendsto vN atTop (𝓝 v) := (realFieldL2Basis.hasSum_repr v).tendsto_sum_nat
  have hsm_tend : Tendsto (fun N => smearVecBall Λ R hΛ hR (vN N)) atTop (𝓝 (smearVecBall Λ R hΛ hR v)) :=
    (smearVecBall Λ R hΛ hR).continuous.tendsto v |>.comp hvN_tend
  have hqf_tend : Tendsto (fun N => qField physRealBasis (smearVecBall Λ R hΛ hR (vN N))) atTop
      (𝓝 (qField physRealBasis (smearVecBall Λ R hΛ hR v))) :=
    ((gaussField PhysQIdx).continuous.comp physRealBasis.repr.continuous).tendsto _ |>.comp hsm_tend
  have hmeas_tend : TendstoInMeasure (qMeasure PhysQIdx)
      (fun N q => (qField physRealBasis (smearVecBall Λ R hΛ hR (vN N)) : QSpace PhysQIdx → ℂ) q) atTop
      (qField physRealBasis (smearVecBall Λ R hΛ hR v) : QSpace PhysQIdx → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hqf_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  have hall_coord : ∀ᵐ q ∂qMeasure PhysQIdx, ∀ n : ℕ,
      ⟪realFieldL2Basis n, physFieldA Λ R hΛ hR q⟫_ℝ =
        ((qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) : QSpace PhysQIdx → ℂ) q).re :=
    ae_all_iff.mpr fun n => (physFieldChannel Λ R hΛ hR).hA_coord n
  have hall_vN : ∀ᵐ q ∂qMeasure PhysQIdx, ∀ N : ℕ,
      ((qField physRealBasis (smearVecBall Λ R hΛ hR (vN N)) : QSpace PhysQIdx → ℂ) q).re =
        ∑ n ∈ Finset.range N, c n *
          ((qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) : QSpace PhysQIdx → ℂ) q).re := by
    rw [ae_all_iff]
    intro N
    have hlin : qField physRealBasis (smearVecBall Λ R hΛ hR (vN N)) =
        ∑ n ∈ Finset.range N, (c n : ℂ) • qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) := by
      dsimp only [vN, qField]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, ← Complex.coe_smul (c n), map_smul, map_smul]
    have hsum_ae : ∀ s : Finset ℕ,
        ((∑ n ∈ s, (c n : ℂ) • qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) :
          Lp ℂ 2 (qMeasure PhysQIdx)) : QSpace PhysQIdx → ℂ) =ᵐ[qMeasure PhysQIdx]
          fun q => ∑ n ∈ s, (c n : ℂ) *
            (qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n)) : QSpace PhysQIdx → ℂ) q := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure PhysQIdx)] with q hq; rw [hq]; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add
            ((c a : ℂ) • qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis a)))
            (∑ n ∈ s, (c n : ℂ) • qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis n))),
          Lp.coeFn_smul (c a : ℂ) (qField physRealBasis (smearVecBall Λ R hΛ hR (realFieldL2Basis a))),
          ih] with q h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
    filter_upwards [hlin ▸ hsum_ae (Finset.range N)] with q hq
    rw [hq, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => Complex.re_ofReal_mul (c n) _
  filter_upwards [hns_ae, hall_coord, hall_vN,
    qFieldReRep_ae_eq physRealBasis (smearVecBall Λ R hΛ hR v)] with q hq_lim hq_coord hq_vN hq_rep
  have hLimL : Tendsto (fun k => ⟪physFieldA Λ R hΛ hR q, vN (ns k)⟫_ℝ) atTop
      (𝓝 ⟪physFieldA Λ R hΛ hR q, v⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto v).comp (hvN_tend.comp hns_mono.tendsto_atTop)
  have hLimR : Tendsto (fun k =>
      ((qField physRealBasis (smearVecBall Λ R hΛ hR (vN (ns k))) : QSpace PhysQIdx → ℂ) q).re)
      atTop (𝓝 ((qField physRealBasis (smearVecBall Λ R hΛ hR v) : QSpace PhysQIdx → ℂ) q).re) :=
    (Complex.continuous_re.tendsto _).comp hq_lim
  have heq : ∀ k : ℕ, ⟪physFieldA Λ R hΛ hR q, vN (ns k)⟫_ℝ =
      ((qField physRealBasis (smearVecBall Λ R hΛ hR (vN (ns k))) : QSpace PhysQIdx → ℂ) q).re := fun k => by
    rw [hq_vN (ns k)]
    dsimp only [vN]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, real_inner_comm, hq_coord n]
  rw [← hq_rep]
  exact tendsto_nhds_unique hLimL (hLimR.congr fun k => (heq k).symm)

/-! #### Koopman Conjugation for `secondQuantUnitary` and `LocalShiftCompat` -/

section KoopmanLocalShift

variable {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Conjugate a unitary `T : ℌ ≃ₗᵢ[ℂ] ℌ` into `ℓ²(ι; ℂ)` along `b`. -/
private def unitaryToLp (b : HilbertBasis ι ℂ ℌ) (T : ℌ ≃ₗᵢ[ℂ] ℌ) :
    lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2 :=
  b.repr.symm.trans (T.trans b.repr)

omit [CompleteSpace ℌ] in
private lemma repr_J_eq_conjLp (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i) (h : ℌ) :
    b.repr (J.toEquiv h) = conjLp (b.repr h) := by
  ext i
  rw [conjLp_apply, b.repr_apply_apply, b.repr_apply_apply]
  calc ⟪b i, J.toEquiv h⟫_ℂ
      = ⟪J.toEquiv (b i), J.toEquiv h⟫_ℂ := by rw [hb i]
    _ = ⟪h, b i⟫_ℂ := J.inner_map_map (b i) h
    _ = starRingEnd ℂ ⟪b i, h⟫_ℂ := (inner_conj_symm _ _).symm

omit [CompleteSpace ℌ] in
private lemma unitaryToLp_comm_conjLp (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i) {T : ℌ ≃ₗᵢ[ℂ] ℌ}
    (hTJ : ∀ h : ℌ, J.toEquiv (T h) = T (J.toEquiv h)) (z : lp (fun _ : ι => ℂ) 2) :
    (unitaryToLp b T).toLinearIsometry (conjLp z) = conjLp ((unitaryToLp b T).toLinearIsometry z) := by
  change b.repr (T (b.repr.symm (conjLp z))) = conjLp (b.repr (T (b.repr.symm z)))
  have h1 : b.repr.symm (conjLp z) = J.toEquiv (b.repr.symm z) := by
    apply b.repr.injective
    rw [b.repr.apply_symm_apply, repr_J_eq_conjLp J b hb, b.repr.apply_symm_apply]
  rw [h1, ← hTJ, repr_J_eq_conjLp J b hb]

private lemma wisEquiv_secondQuantUnitary_eq_gammaQIsometry
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : ℌ ≃ₗᵢ[ℂ] ℌ) (ψ : FockSpace ℌ) :
    wisEquiv J b hb (secondQuantUnitary T ψ) =
      gammaQIsometry (unitaryToLp b T).toLinearIsometry (wisEquiv J b hb ψ) := by
  have hcl : IsClosed {φ : FockSpace ℌ |
      wisEquiv J b hb (secondQuantUnitary T φ) =
        gammaQIsometry (unitaryToLp b T).toLinearIsometry (wisEquiv J b hb φ)} :=
    isClosed_eq ((wisEquiv J b hb).continuous.comp (secondQuantUnitary T).continuous)
      ((gammaQIsometry _).continuous.comp (wisEquiv J b hb).continuous)
  have hspan : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
      {φ | wisEquiv J b hb (secondQuantUnitary T φ) =
        gammaQIsometry (unitaryToLp b T).toLinearIsometry (wisEquiv J b hb φ)} := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨h, rfl⟩
      change wisEquiv J b hb (secondQuantUnitary T (expVec h)) =
        gammaQIsometry (unitaryToLp b T).toLinearIsometry (wisEquiv J b hb (expVec h))
      rw [expVec_apply_secondQuantUnitary, wisEquiv_expVec, wisEquiv_expVec, gammaQIsometry_wickExp]
      congr 1
      change b.repr (T h) = b.repr (T (b.repr.symm (b.repr h)))
      rw [b.repr.symm_apply_apply]
    · simp
    · intro x y _ _ hx hy; simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
    · intro c x _ hx; simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
    change ψ ∈ (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure
    rw [dense_span_expVec ℌ]; trivial
  exact hcl.closure_subset_iff.2 hspan hmem

/-- **Exact Koopman Conjugation of `fockMulOp` by `secondQuantUnitary T`**:
for any unitary `T` commuting with `J`, `Γ(T) M_f Γ(T)⁻¹ = M_{f ∘ koopmanMap T_lp}`. -/
theorem transConj_secondQuantUnitary_fockMulOp
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {T : ℌ ≃ₗᵢ[ℂ] ℌ} (hTJ : ∀ h : ℌ, J.toEquiv (T h) = T (J.toEquiv h))
    {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι)) :
    let hmp := measurePreserving_koopmanMap (unitaryToLp_comm_conjLp J b hb hTJ)
    transConj (secondQuantUnitary T) (fockMulOp J b hb f hf) =
      fockMulOp J b hb (f ∘ koopmanMap (unitaryToLp b T).toLinearIsometry)
        (hf.comp_measurePreserving hmp) := by
  intro hmp
  have hreal := unitaryToLp_comm_conjLp J b hb hTJ
  ext1 ψ
  apply (wisEquiv J b hb).injective
  rw [transConj_apply, wisEquiv_secondQuantUnitary_eq_gammaQIsometry,
    wisEquiv_fockMulOp, wisEquiv_fockMulOp]
  apply Lp.ext
  let G : Lp ℂ 2 (qMeasure ι) := wisEquiv J b hb ψ
  let G' : Lp ℂ 2 (qMeasure ι) := wisEquiv J b hb ((secondQuantUnitary T).symm ψ)
  have hG'_back : gammaQIsometry (unitaryToLp b T).toLinearIsometry G' = G := by
    dsimp only [G, G']
    rw [← wisEquiv_secondQuantUnitary_eq_gammaQIsometry J b hb T,
      LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [gammaQIsometry_coeFn hreal (qMulOp f hf G'),
    hmp.quasiMeasurePreserving.ae (qMulOp_coeFn f hf G'),
    gammaQIsometry_coeFn hreal G',
    qMulOp_coeFn (f ∘ koopmanMap (unitaryToLp b T).toLinearIsometry) (hf.comp_measurePreserving hmp) G]
    with q h1 h2 h3 h4
  have h3' : (G : QSpace ι → ℂ) q = (G' : QSpace ι → ℂ) (koopmanMap (unitaryToLp b T).toLinearIsometry q) := by
    rw [← hG'_back]; exact h3
  rw [h1, h2, h4, Function.comp_apply, h3']

/-- Every `secondQuantUnitary T` commuting with `J` preserves `InFieldAlgebra J b hb`. -/
theorem transConj_secondQuantUnitary_mem_inFieldAlgebra
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {T : ℌ ≃ₗᵢ[ℂ] ℌ} (hTJ : ∀ h : ℌ, J.toEquiv (T h) = T (J.toEquiv h))
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ} (hX : InFieldAlgebra J b hb X) :
    InFieldAlgebra J b hb (transConj (secondQuantUnitary T) X) := by
  rcases hX with ⟨f, hf, rfl⟩
  have hmp := measurePreserving_koopmanMap (unitaryToLp_comm_conjLp J b hb hTJ)
  exact ⟨f ∘ koopmanMap (unitaryToLp b T).toLinearIsometry, hf.comp_measurePreserving hmp,
    transConj_secondQuantUnitary_fockMulOp J b hb hTJ hf⟩

/-- Exact Koopman action on Gaussian linear fields: `qFieldReRep b h (koopmanMap T_lp q) = qFieldReRep b (T h) q` a.e. -/
theorem qFieldReRep_koopmanMap_ae
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {T : ℌ ≃ₗᵢ[ℂ] ℌ} (hTJ : ∀ h : ℌ, J.toEquiv (T h) = T (J.toEquiv h)) (h : ℌ) :
    (fun q : QSpace ι => qFieldReRep b h (koopmanMap (unitaryToLp b T).toLinearIsometry q)) =ᵐ[qMeasure ι]
      qFieldReRep b (T h) := by
  classical
  have hreal := unitaryToLp_comm_conjLp J b hb hTJ
  have hmp := measurePreserving_koopmanMap hreal
  have hgamma_gauss : ∀ z : lp (fun _ : ι => ℂ) 2,
      gammaQIsometry (unitaryToLp b T).toLinearIsometry (gaussField ι z) =
        gaussField ι ((unitaryToLp b T) z) := by
    let S_cl : Set (lp (fun _ : ι => ℂ) 2) :=
      {z | gammaQIsometry (unitaryToLp b T).toLinearIsometry (gaussField ι z) =
        gaussField ι ((unitaryToLp b T) z)}
    have hcl : IsClosed S_cl :=
      isClosed_eq ((gammaQIsometry _).continuous.comp (gaussField ι).continuous)
        ((gaussField ι).continuous.comp (unitaryToLp b T).continuous)
    have hspan : (Submodule.span ℂ (Set.range (fun i : ι => lp.single 2 i (1 : ℂ))) :
        Set (lp (fun _ : ι => ℂ) 2)) ⊆ S_cl := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        change gammaQIsometry (unitaryToLp b T).toLinearIsometry (gaussField ι (lp.single 2 i (1 : ℂ))) =
          gaussField ι ((unitaryToLp b T) (lp.single 2 i (1 : ℂ)))
        rw [gaussField_single i]
        apply Lp.ext
        filter_upwards [gammaQIsometry_coeFn hreal (coordLp i),
          hmp.quasiMeasurePreserving.ae (coordLp_coeFn i),
          koopmanMap_coord_ae hreal i] with q h1 h2 h3
        rw [h1, h2, h3]
        rfl
      · simp [S_cl]
      · intro x y _ _ hx hy; simp only [S_cl, Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
      · intro c x _ hx; simp only [S_cl, Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
    have hdense : (Submodule.span ℂ (Set.range (fun i : ι => lp.single 2 i (1 : ℂ)))).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro y hy
      ext i
      have h0 : ⟪lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ), y⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ y).1 hy _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [lp.inner_eq_tsum, tsum_eq_single i] at h0
      · simpa [lp.single_apply] using h0
      · intro j hj; simp [lp.single_apply, Pi.single_eq_of_ne hj]
    intro z
    have hmem : z ∈ closure (Submodule.span ℂ (Set.range (fun i : ι => lp.single 2 i (1 : ℂ))) : Set _) := by
      change z ∈ (Submodule.span ℂ (Set.range (fun i : ι => lp.single 2 i (1 : ℂ)))).topologicalClosure
      rw [hdense]; trivial
    exact hcl.closure_subset_iff.2 hspan hmem
  have hqf_eq : gammaQIsometry (unitaryToLp b T).toLinearIsometry (qField b h) = qField b (T h) := by
    dsimp only [qField]
    rw [hgamma_gauss]
    congr 1
    dsimp only [unitaryToLp, LinearIsometryEquiv.trans_apply]
    rw [b.repr.symm_apply_apply]
  filter_upwards [hmp.quasiMeasurePreserving.ae (qFieldReRep_ae_eq b h),
    gammaQIsometry_coeFn hreal (qField b h),
    qFieldReRep_ae_eq b (T h)] with q h1 h2 h3
  have h1' : ((qField b h : QSpace ι → ℂ) (koopmanMap (unitaryToLp b T).toLinearIsometry q)).re =
      qFieldReRep b h (koopmanMap (unitaryToLp b T).toLinearIsometry q) := h1
  rw [← h1', ← h2, hqf_eq, h3]

end KoopmanLocalShift

/-- Momentum phase shift commutes with `reflectionConj 3`. -/
lemma phaseShiftUnitary_comm_reflectionConj (a : Vec3) (f : TransversePhotonSpace 3) :
    (reflectionConj 3).toEquiv (phaseShiftUnitary a f) =
      phaseShiftUnitary a ((reflectionConj 3).toEquiv f) := by
  apply TransversePhotonSpace.ext_ae
  have hneg := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
    (phaseShiftUnitary_coeFn_ae a f)
  filter_upwards [reflectionConj_coeFn_ae (phaseShiftUnitary a f),
    phaseShiftUnitary_coeFn_ae a ((reflectionConj 3).toEquiv f),
    reflectionConj_coeFn_ae f, hneg] with k h1 h2 h3 h4
  have h4' : ((phaseShiftUnitary a f).toLp : Vec3 → VecC 3) (-k) =
      Complex.exp (Complex.I * (⟪-k, a⟫_ℝ : ℂ)) • f.toLp (-k) := h4
  rw [h1, h2, h3, h4', map_smulₛₗ, ← Complex.exp_conj]
  congr 2
  rw [inner_neg_left, map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  ring

/-- **Concrete `LocalShiftCompat` for `physFieldChannel Λ R`**:
whenever `R_loc + 1 ≤ R`, every bounded continuous functional depending only on `closedBall 0 R_loc`
transforms cleanly under `physShiftGroup j t` for all `t ∈ [-1, 1]`. -/
theorem physFieldChannel_localShiftCompat {Λ R R_loc : ℝ} (hΛ : 0 < Λ) (hR : 0 < R)
    (hRad : R_loc + 1 ≤ R) :
    LocalShiftCompat (reflectionConj 3) physRealBasis physRealBasis_isReal
      physShiftGroup (physFieldChannel Λ R hΛ hR).A R_loc where
  trans_alg := fun j t X hX =>
    transConj_secondQuantUnitary_mem_inFieldAlgebra (reflectionConj 3) physRealBasis
      physRealBasis_isReal (phaseShiftUnitary_comm_reflectionConj (t • stdBasis j)) hX
  shift_eq := fun j t ht Θ hΘ _ _ h0 htm => by
    let a : Vec3 := t • stdBasis j
    let T := phaseShiftUnitary a
    have hTJ := phaseShiftUnitary_comm_reflectionConj a
    have hmp := measurePreserving_koopmanMap
      (unitaryToLp_comm_conjLp (reflectionConj 3) physRealBasis physRealBasis_isReal hTJ)
    let φ : QSpace PhysQIdx → QSpace PhysQIdx := koopmanMap (unitaryToLp physRealBasis T).toLinearIsometry
    have ha_norm : ‖a‖ ≤ 1 := by
      dsimp only [a]
      rw [norm_smul, Real.norm_eq_abs, show ‖stdBasis j‖ = 1 by simp [stdBasis], mul_one,
        abs_le]
      exact ht
    have hRad_a : R_loc + ‖a‖ ≤ R := by linarith
    have hall_n : ∀ᵐ q ∂qMeasure PhysQIdx, ∀ n : ℕ,
        ⟪ballIndicatorL2 R_loc (physFieldA Λ R hΛ hR (φ q)), realFieldL2Basis n⟫_ℝ =
          ⟪ballIndicatorL2 R_loc (fieldTranslate a (physFieldA Λ R hΛ hR q)), realFieldL2Basis n⟫_ℝ := by
      rw [ae_all_iff]
      intro n
      let v : RealFieldL2 := ballIndicatorL2 R_loc (realFieldL2Basis n)
      have hv_supp : ∀ᵐ x : Vec3 ∂volume, x ∉ Metric.closedBall (0 : Vec3) R_loc →
          (v : Vec3 → Vec3) x = 0 := by
        filter_upwards [ballIndicatorL2_coeFn_ae R_loc (realFieldL2Basis n)] with x hx hnot
        rw [hx, Set.indicator_of_notMem hnot]
      have htr := smearVecBall_translate hΛ hR hRad_a hv_supp
      filter_upwards [hmp.quasiMeasurePreserving.ae (physFieldChannel_pair_ae Λ R hΛ hR v),
        qFieldReRep_koopmanMap_ae (reflectionConj 3) physRealBasis physRealBasis_isReal hTJ
          (smearVecBall Λ R hΛ hR v),
        physFieldChannel_pair_ae Λ R hΛ hR (fieldTranslate (-a) v)] with q h1 h2 h3
      have h1' : ⟪physFieldA Λ R hΛ hR (φ q), v⟫_ℝ =
          qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR v) (φ q) := h1
      have hadj : ⟪fieldTranslate a (physFieldA Λ R hΛ hR q), v⟫_ℝ =
          ⟪physFieldA Λ R hΛ hR q, fieldTranslate (-a) v⟫_ℝ := by
        calc ⟪fieldTranslate a (physFieldA Λ R hΛ hR q), v⟫_ℝ
            = ⟪(fieldTranslate a).symm (fieldTranslate a (physFieldA Λ R hΛ hR q)),
                (fieldTranslate a).symm v⟫_ℝ :=
              ((fieldTranslate a).symm.inner_map_map _ _).symm
          _ = ⟪physFieldA Λ R hΛ hR q, fieldTranslate (-a) v⟫_ℝ := by
              rw [LinearIsometryEquiv.symm_apply_apply]; rfl
      rw [ballIndicatorL2_symm, ballIndicatorL2_symm, hadj, h1', h2, htr, h3]
    have hΘ_ae : (fun q => (Θ (physFieldA Λ R hΛ hR (φ q)) : ℂ)) =ᵐ[qMeasure PhysQIdx]
        fun q => (Θ (fieldTranslate (t • EuclideanSpace.single j (1 : ℝ)) (physFieldA Λ R hΛ hR q)) : ℂ) := by
      filter_upwards [hall_n] with q hq
      have hball_eq : ballIndicatorL2 R_loc (physFieldA Λ R hΛ hR (φ q)) =
          ballIndicatorL2 R_loc (fieldTranslate a (physFieldA Λ R hΛ hR q)) := by
        apply realFieldL2Basis.repr.injective
        ext n
        rw [realFieldL2Basis.repr_apply_apply, realFieldL2Basis.repr_apply_apply]
        exact (real_inner_comm _ _).trans ((hq n).trans (real_inner_comm _ _))
      have hae_ball := ballIndicatorL2_eq_iff_ae_eq.1 hball_eq
      exact congrArg Complex.ofReal (hΘ _ _ hae_ball)
    have htr_op := transConj_secondQuantUnitary_fockMulOp (reflectionConj 3) physRealBasis
      physRealBasis_isReal hTJ h0
    exact htr_op.trans (fockMulOp_congr_ae (reflectionConj 3) physRealBasis physRealBasis_isReal _ htm hΘ_ae)

end PhysicalFieldChannel

/-! ### 4. Stone Generator for `P_f`, Concrete `partIIVelOp`, Boost/Agmon Calculus, & Full-Space Lifting -/

section VelocityAndFullSpaceBridge

/-- Strong continuity of `t ↦ physShiftGroup j t ψ` for every Fock vector `ψ`. -/
lemma physShiftGroup_continuous (j : Fin 3) (ψ : FockSpace (TransversePhotonSpace 3)) :
    Continuous (fun t : ℝ => physShiftGroup j t ψ) :=
  (continuous_secondQuantUnitary_phaseShift ψ).comp (continuous_id.smul continuous_const)

private lemma hasDerivAt_inner_phaseShift (j : Fin 3) (h : TransversePhotonSpace 3)
    (g : (photonMomentumOp 3 j).toPMap.domain) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪h, phaseShiftUnitary (s • stdBasis j) g.1⟫_ℂ)
      (Complex.I * ⟪h, phaseShiftUnitary (s₀ • stdBasis j) ((photonMomentumOp 3 j).toPMap g)⟫_ℂ) s₀ := by
  have hrew : ∀ s : ℝ, ⟪h, phaseShiftUnitary (s • stdBasis j) g.1⟫_ℂ =
      ∫ k : Vec3, Complex.exp (Complex.I * (s : ℂ) * (k j : ℂ)) * ⟪h.toLp k, g.1.toLp k⟫_ℂ := fun s => by
    rw [← TransversePhotonSpace.inner_toLp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [phaseShiftUnitary_coeFn_ae (s • stdBasis j) g.1] with k hk
    rw [hk, inner_smul_right, inner_smul_right, real_inner_comm,
      show ⟪stdBasis j, k⟫_ℝ = k j from inner_stdBasis_eq_apply j k]
    congr 2; push_cast; ring
  have hrew' : Complex.I * ⟪h, phaseShiftUnitary (s₀ • stdBasis j) ((photonMomentumOp 3 j).toPMap g)⟫_ℂ =
      ∫ k : Vec3, Complex.I * (k j : ℂ) * Complex.exp (Complex.I * (s₀ : ℂ) * (k j : ℂ)) *
        ⟪h.toLp k, g.1.toLp k⟫_ℂ := by
    rw [← TransversePhotonSpace.inner_toLp, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [phaseShiftUnitary_coeFn_ae (s₀ • stdBasis j) ((photonMomentumOp 3 j).toPMap g),
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable g] with k h1 h2
    have h2' : ((photonMomentumOp 3 j).toPMap g).toLp k = ((k j : ℝ) : ℂ) • g.1.toLp k := h2
    rw [h1, h2', inner_smul_right, inner_smul_right, inner_smul_right, real_inner_comm,
      show ⟪stdBasis j, k⟫_ℝ = k j from inner_stdBasis_eq_apply j k]
    have hexp : Complex.exp (Complex.I * ((s₀ * k j : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (s₀ : ℂ) * (k j : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  rw [funext hrew, hrew']
  let F : ℝ → Vec3 → ℂ := fun s k =>
    Complex.exp (Complex.I * (s : ℂ) * (k j : ℂ)) * ⟪h.toLp k, g.1.toLp k⟫_ℂ
  let F' : ℝ → Vec3 → ℂ := fun s k =>
    Complex.I * (k j : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (k j : ℂ)) * ⟪h.toLp k, g.1.toLp k⟫_ℂ
  let bound : Vec3 → ℝ := fun k => ‖h.toLp k‖ * ‖((k j : ℝ) : ℂ) • g.1.toLp k‖
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s =>
    ((Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j)))).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable h.toLp).inner (Lp.aestronglyMeasurable g.1.toLp))
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
    (((continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))))).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable h.toLp).inner (Lp.aestronglyMeasurable g.1.toLp))
  have hF_int : Integrable (F s₀) volume := by
    have hdom : Integrable (fun k : Vec3 => ‖h.toLp k‖ * ‖g.1.toLp k‖) volume :=
      (Lp.memLp h.toLp).norm.integrable_mul (Lp.memLp g.1.toLp).norm
    refine hdom.mono' (hF_meas s₀) (Eventually.of_forall fun k => ?_)
    dsimp only [F]
    rw [norm_mul, show Complex.I * (s₀ : ℂ) * (k j : ℂ) = ((s₀ * k j : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_inner_le_norm _ _
  have hbd_int : Integrable bound volume :=
    (Lp.memLp h.toLp).norm.integrable_mul g.2.norm
  have hF'_bd : ∀ᵐ k ∂(volume : Measure Vec3), ∀ s ∈ (Set.univ : Set ℝ), ‖F' s k‖ ≤ bound k :=
    Eventually.of_forall fun k s _ => by
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        show Complex.I * (s : ℂ) * (k j : ℂ) = ((s * k j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_smul]
      calc ‖(k j : ℂ)‖ * ‖⟪h.toLp k, g.1.toLp k⟫_ℂ‖
          ≤ ‖(k j : ℂ)‖ * (‖h.toLp k‖ * ‖g.1.toLp k‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖h.toLp k‖ * (‖(k j : ℂ)‖ * ‖g.1.toLp k‖) := by ring
  have hderiv : ∀ᵐ k ∂(volume : Measure Vec3), ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun r => F r k) (F' s k) s :=
    Eventually.of_forall fun k s _ => by
      have hlin : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ) * (k j : ℂ))
          (Complex.I * (1 : ℂ) * (k j : ℂ)) s :=
        ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const (k j : ℂ)
      have hexp := hlin.cexp
      have hmul := hexp.mul_const ⟪h.toLp k, g.1.toLp k⟫_ℂ
      convert hmul using 1
      dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := s₀) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bd hbd_int hderiv).2

private lemma inner_expVec_create_expVec {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (h u g : ℌ) :
    ⟪expVec h, create u ⟨expVec g, expVec_mem_createDomain u g⟩⟫_ℂ =
      ⟪h, u⟫_ℂ * Complex.exp ⟪h, g⟫_ℂ := by
  have hadj := inner_create_eq_inner_annihilate u
    ⟨expVec g, expVec_mem_createDomain u g⟩ ⟨expVec h, expVec_mem_createDomain u h⟩
  have h1 : ⟪expVec h, create u ⟨expVec g, expVec_mem_createDomain u g⟩⟫_ℂ =
      ⟪annihilate u ⟨expVec h, expVec_mem_createDomain u h⟩, expVec g⟫_ℂ :=
    (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) hadj).trans (inner_conj_symm _ _))
  rw [h1, annihilate_expVec, inner_smul_left, inner_expVec, inner_conj_symm]

private lemma physShiftGroup_integral_expVec (j : Fin 3)
    (g : (photonMomentumOp 3 j).toPMap.domain) (t : ℝ) :
    physShiftGroup j t (expVec g.1) - expVec g.1 =
      ∫ s in (0 : ℝ)..t, Complex.I •
        physShiftGroup j s ((Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonMomentumOp 3 j) g⟩) := by
  let ψ_rhs : FockSpace (TransversePhotonSpace 3) :=
    ∫ s in (0 : ℝ)..t, Complex.I •
      physShiftGroup j s ((Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonMomentumOp 3 j) g⟩)
  have hint : IntervalIntegrable (fun s : ℝ => Complex.I •
      physShiftGroup j s ((Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonMomentumOp 3 j) g⟩))
      volume 0 t :=
    ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
      (physShiftGroup_continuous j _)).intervalIntegrable 0 t
  have hinner_exp : ∀ h : TransversePhotonSpace 3,
      ⟪expVec h, physShiftGroup j t (expVec g.1) - expVec g.1⟫_ℂ = ⟪expVec h, ψ_rhs⟫_ℂ := fun h => by
    let L : FockSpace (TransversePhotonSpace 3) →L[ℂ] ℂ := innerSL ℂ (expVec h)
    have hcomm : ⟪expVec h, ψ_rhs⟫_ℂ =
        ∫ s in (0 : ℝ)..t, ⟪expVec h, Complex.I •
          physShiftGroup j s ((Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonMomentumOp 3 j) g⟩)⟫_ℂ :=
      (L.intervalIntegral_comp_comm hint).symm
    rw [hcomm]
    let f : ℝ → ℂ := fun s => ⟪expVec h, physShiftGroup j s (expVec g.1)⟫_ℂ
    let f' : ℝ → ℂ := fun s => ⟪expVec h, Complex.I •
      physShiftGroup j s ((Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonMomentumOp 3 j) g⟩)⟫_ℂ
    have hf_eq : ∀ s : ℝ, f s = Complex.exp ⟪h, phaseShiftUnitary (s • stdBasis j) g.1⟫_ℂ := fun s => by
      dsimp only [f, physShiftGroup]
      rw [expVec_apply_secondQuantUnitary, inner_expVec]
    have hf'_eq : ∀ s : ℝ, f' s =
        Complex.exp ⟪h, phaseShiftUnitary (s • stdBasis j) g.1⟫_ℂ *
          (Complex.I * ⟪h, phaseShiftUnitary (s • stdBasis j) ((photonMomentumOp 3 j).toPMap g)⟫_ℂ) := fun s => by
      dsimp only [f']
      rw [inner_smul_right,
        show ⟪expVec h, physShiftGroup j s ((Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma _ g⟩)⟫_ℂ =
          ⟪(physShiftGroup j s).symm (expVec h),
            (Pf 3 j).toPMap ⟨expVec g.1, expVec_mem_dGamma _ g⟩⟫_ℂ by
          rw [← (physShiftGroup j s).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply],
        ← physShiftGroup_neg, physShiftGroup, expVec_apply_secondQuantUnitary]
      change Complex.I * ⟪expVec (phaseShiftUnitary ((-s) • stdBasis j) h),
        (dGamma (photonMomentumOp 3 j)).toPMap ⟨expVec g.1, expVec_mem_dGamma _ g⟩⟫_ℂ = _
      rw [dGamma_expVec (photonMomentumOp 3 j) g, inner_expVec_create_expVec]
      have hsh1 : ⟪phaseShiftUnitary ((-s) • stdBasis j) h, (photonMomentumOp 3 j).toPMap g⟫_ℂ =
          ⟪h, phaseShiftUnitary (s • stdBasis j) ((photonMomentumOp 3 j).toPMap g)⟫_ℂ := by
        rw [neg_smul, ← phaseShiftUnitary_symm,
          ← (phaseShiftUnitary (s • stdBasis j)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      have hsh2 : ⟪phaseShiftUnitary ((-s) • stdBasis j) h, g.1⟫_ℂ =
          ⟪h, phaseShiftUnitary (s • stdBasis j) g.1⟫_ℂ := by
        rw [neg_smul, ← phaseShiftUnitary_symm,
          ← (phaseShiftUnitary (s • stdBasis j)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rw [hsh1, hsh2]; ring
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := fun s _ => by
      rw [funext hf_eq, hf'_eq s]
      exact (hasDerivAt_inner_phaseShift j h g s).cexp
    have hf'_cont : Continuous f' :=
      (continuous_const : Continuous fun _ : ℝ => expVec h).inner
        ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
          (physShiftGroup_continuous j _))
    have hf'_int : IntervalIntegrable f' volume 0 t := hf'_cont.intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_int
    rw [hftc]
    dsimp only [f]
    have h0 : physShiftGroup j 0 (expVec g.1) = expVec g.1 := by rw [physShiftGroup_zero]; rfl
    rw [h0, inner_sub_right]
  have hzero : ⟪physShiftGroup j t (expVec g.1) - expVec g.1 - ψ_rhs,
      physShiftGroup j t (expVec g.1) - expVec g.1 - ψ_rhs⟫_ℂ = 0 := by
    let v : FockSpace (TransversePhotonSpace 3) := physShiftGroup j t (expVec g.1) - expVec g.1 - ψ_rhs
    have hv_orth : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace 3))),
        ⟪φ, v⟫_ℂ = 0 := by
      intro φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨h, rfl⟩
        dsimp only [v]
        rw [inner_sub_right, hinner_exp h, sub_self]
      · exact inner_zero_left _
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have hcl : IsClosed {φ : FockSpace (TransversePhotonSpace 3) | ⟪φ, v⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hmem : v ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace 3))) : Set _) := by
      change v ∈ (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace 3)))).topologicalClosure
      rw [dense_span_expVec]; trivial
    exact hcl.closure_subset_iff.2 hv_orth hmem
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hzero)

private lemma physShiftGroup_integral (j : Fin 3) (φ : (Pf 3 j).toPMap.domain) (t : ℝ) :
    physShiftGroup j t φ.1 - φ.1 =
      ∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s ((Pf 3 j).toPMap φ) := by
  let E : Submodule ℂ (FockSpace (TransversePhotonSpace 3)) :=
    Submodule.span ℂ {ψ | ∃ g : (photonMomentumOp 3 j).toPMap.domain, ψ = expVec g.1}
  have hcore : (Pf 3 j).toPMap.HasCore E := dGamma_hasCore_expVec (photonMomentumOp 3 j)
  have hE : ∀ ψ : E, physShiftGroup j t ψ.1 - ψ.1 =
      ∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨ψ.1, hcore.1 ψ.2⟩) := by
    intro ⟨ψ, hψ⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨g, rfl⟩
      exact physShiftGroup_integral_expVec j g t
    · simp only [map_zero, sub_self]
      have h0 : (Pf 3 j).toPMap ⟨0, hcore.1 E.zero_mem⟩ = 0 := (Pf 3 j).toPMap.map_zero
      simp [h0]
    · intro x y hx hy ihx ihy
      have hadd : (⟨x + y, hcore.1 (E.add_mem hx hy)⟩ : (Pf 3 j).toPMap.domain) =
          ⟨x, hcore.1 hx⟩ + ⟨y, hcore.1 hy⟩ := Subtype.ext rfl
      rw [hadd, (Pf 3 j).toPMap.map_add, map_add]
      have hsplit : (fun s : ℝ => Complex.I • physShiftGroup j s
          ((Pf 3 j).toPMap ⟨x, hcore.1 hx⟩ + (Pf 3 j).toPMap ⟨y, hcore.1 hy⟩)) =
          fun s => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨x, hcore.1 hx⟩) +
            Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨y, hcore.1 hy⟩) := by
        ext s; rw [map_add, smul_add]
      have hint_x : IntervalIntegrable
          (fun s : ℝ => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨x, hcore.1 hx⟩))
          volume 0 t :=
        ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
          (physShiftGroup_continuous j _)).intervalIntegrable 0 t
      have hint_y : IntervalIntegrable
          (fun s : ℝ => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨y, hcore.1 hy⟩))
          volume 0 t :=
        ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
          (physShiftGroup_continuous j _)).intervalIntegrable 0 t
      rw [hsplit, intervalIntegral.integral_add hint_x hint_y, ← ihx, ← ihy]
      dsimp only; abel
    · intro c x hx ihx
      have hsm : (⟨c • x, hcore.1 (E.smul_mem c hx)⟩ : (Pf 3 j).toPMap.domain) =
          c • ⟨x, hcore.1 hx⟩ := Subtype.ext rfl
      rw [hsm, (Pf 3 j).toPMap.map_smul, map_smul]
      have hsplit : (fun s : ℝ => Complex.I • physShiftGroup j s
          (c • (Pf 3 j).toPMap ⟨x, hcore.1 hx⟩)) =
          fun s => c • (Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨x, hcore.1 hx⟩)) := by
        ext s; rw [map_smul, smul_comm]
      rw [hsplit, intervalIntegral.integral_smul, ← ihx, smul_sub]
  have hmem_cl : (φ.1, (Pf 3 j).toPMap φ) ∈
      closure (((Pf 3 j).toPMap.domRestrict E).graph :
        Set (FockSpace (TransversePhotonSpace 3) × FockSpace (TransversePhotonSpace 3))) := by
    have hcl_isCl := (Pf 3 j).isClosed.isClosable.leIsClosable
      (LinearPMap.domRestrict_le : (Pf 3 j).toPMap.domRestrict E ≤ (Pf 3 j).toPMap)
    have hm : (φ.1, (Pf 3 j).toPMap φ) ∈ ((Pf 3 j).toPMap.domRestrict E).closure.graph := by
      rw [hcore.2]; exact (Pf 3 j).toPMap.mem_graph φ
    rwa [← hcl_isCl.graph_closure_eq_closure_graph] at hm
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let δ : ℝ := ε / (2 + |t| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨⟨u, v⟩, huv_graph, huv_dist⟩ := Metric.mem_closure_iff.1 hmem_cl δ hδ
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huv_graph
  obtain ⟨⟨u', hu'⟩, hu_eq, hv_eq⟩ := huv_graph
  dsimp only at hu_eq hv_eq
  subst hu_eq; subst hv_eq
  have hu'_E : u' ∈ E := hu'.1
  have hu'_dom : u' ∈ (Pf 3 j).toPMap.domain := hcore.1 hu'_E
  have hdu : ‖φ.1 - u'‖ < δ := by
    calc ‖φ.1 - u'‖ = dist φ.1 u' := (dist_eq_norm _ _).symm
      _ ≤ dist (φ.1, (Pf 3 j).toPMap φ) (u', (Pf 3 j).toPMap ⟨u', hu'_dom⟩) := by
          rw [Prod.dist_eq]; exact le_max_left _ _
      _ < δ := huv_dist
  have hdv : ‖(Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩‖ < δ := by
    calc ‖(Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩‖
        = dist ((Pf 3 j).toPMap φ) ((Pf 3 j).toPMap ⟨u', hu'_dom⟩) := (dist_eq_norm _ _).symm
      _ ≤ dist (φ.1, (Pf 3 j).toPMap φ) (u', (Pf 3 j).toPMap ⟨u', hu'_dom⟩) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
      _ < δ := huv_dist
  have hdiff : (physShiftGroup j t φ.1 - φ.1) -
      (∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s ((Pf 3 j).toPMap φ)) =
      (physShiftGroup j t (φ.1 - u') - (φ.1 - u')) -
        ∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s
          ((Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩) := by
    have hu_int : physShiftGroup j t u' - u' =
        ∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨u', hu'_dom⟩) :=
      hE ⟨u', hu'_E⟩
    have hint1 : IntervalIntegrable
        (fun s : ℝ => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap φ)) volume 0 t :=
      ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
        (physShiftGroup_continuous j ((Pf 3 j).toPMap φ))).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable
        (fun s : ℝ => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨u', hu'_dom⟩)) volume 0 t :=
      ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
        (physShiftGroup_continuous j ((Pf 3 j).toPMap ⟨u', hu'_dom⟩))).intervalIntegrable 0 t
    have hsub_int := intervalIntegral.integral_sub hint1 hint2
    have hfun : (fun s : ℝ => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap φ) -
        Complex.I • physShiftGroup j s ((Pf 3 j).toPMap ⟨u', hu'_dom⟩)) =
        fun s : ℝ => Complex.I • physShiftGroup j s
          ((Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩) := by
      ext s; rw [map_sub, smul_sub]
    rw [hfun] at hsub_int
    rw [hsub_int, ← hu_int, map_sub]; abel
  rw [hdiff]
  have hint_bd : ‖∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s
      ((Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩)‖ ≤
      δ * |t| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun s _ => ?_).trans_eq (by
      rw [sub_zero])
    rw [norm_smul, Complex.norm_I, one_mul, (physShiftGroup j s).norm_map]
    exact hdv.le
  calc ‖(physShiftGroup j t (φ.1 - u') - (φ.1 - u')) -
        ∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s
          ((Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩)‖
      ≤ ‖physShiftGroup j t (φ.1 - u')‖ + ‖φ.1 - u'‖ +
        ‖∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s
          ((Pf 3 j).toPMap φ - (Pf 3 j).toPMap ⟨u', hu'_dom⟩)‖ := by
        calc _ ≤ ‖physShiftGroup j t (φ.1 - u') - (φ.1 - u')‖ + _ := norm_sub_le _ _
          _ ≤ (‖physShiftGroup j t (φ.1 - u')‖ + ‖φ.1 - u'‖) + _ :=
              add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ δ + δ + δ * |t| := by
        rw [(physShiftGroup j t).norm_map]
        linarith [hdu.le, hint_bd]
    _ ≤ δ * (2 + |t| + 1) := by nlinarith [hδ.le]
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Stone Generator Theorem for `physShiftGroup j t`**:
`t⁻¹ • (physShiftGroup j t φ - φ) → i • (Pf 3 j) φ` as `t → 0` (`t ≠ 0`) for every `φ ∈ D(Pf 3 j)`. -/
theorem physShiftGroup_generator (j : Fin 3) (φ : (Pf 3 j).toPMap.domain) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (physShiftGroup j t φ.1 - φ.1)) (𝓝[≠] 0)
      (𝓝 (Complex.I • (Pf 3 j).toPMap φ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := (physShiftGroup_continuous j ((Pf 3 j).toPMap φ)).continuousAt (x := (0 : ℝ))
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht_ne ht_dist => ?_⟩
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.1 ht_ne
  rw [dist_eq_norm, physShiftGroup_integral j φ t]
  have hconst_int : (t : ℂ) • (Complex.I • (Pf 3 j).toPMap φ) =
      ∫ _s in (0 : ℝ)..t, Complex.I • (Pf 3 j).toPMap φ := by
    rw [intervalIntegral.integral_const, sub_zero, ← Complex.coe_algebraMap, algebraMap_smul]
  have hsub : (t : ℂ)⁻¹ • (∫ s in (0 : ℝ)..t, Complex.I • physShiftGroup j s ((Pf 3 j).toPMap φ)) -
      Complex.I • (Pf 3 j).toPMap φ =
      (t : ℂ)⁻¹ • ∫ s in (0 : ℝ)..t,
        Complex.I • (physShiftGroup j s ((Pf 3 j).toPMap φ) - (Pf 3 j).toPMap φ) := by
    have h1 : Complex.I • (Pf 3 j).toPMap φ =
        (t : ℂ)⁻¹ • ((t : ℂ) • (Complex.I • (Pf 3 j).toPMap φ)) := by
      rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht0), one_smul]
    have hint_s : IntervalIntegrable
        (fun s : ℝ => Complex.I • physShiftGroup j s ((Pf 3 j).toPMap φ)) volume 0 t :=
      ((continuous_const : Continuous fun _ : ℝ => Complex.I).smul
        (physShiftGroup_continuous j _)).intervalIntegrable 0 t
    conv_lhs => rhs; rw [h1, hconst_int]
    rw [← smul_sub, ← intervalIntegral.integral_sub hint_s intervalIntegrable_const]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => (smul_sub _ _ _).symm
  rw [hsub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hbd : ‖∫ s in (0 : ℝ)..t,
      Complex.I • (physShiftGroup j s ((Pf 3 j).toPMap φ) - (Pf 3 j).toPMap φ)‖ ≤
      (ε / 2) * |t| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs => ?_).trans_eq (by
      rw [sub_zero])
    rw [norm_smul, Complex.norm_I, one_mul]
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero] at ht_dist ⊢
      have habs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0'
        · rw [Set.uIoc_of_le h0t] at hs
          rw [abs_of_pos hs.1, abs_of_nonneg h0t]; exact hs.2
        · rw [Set.uIoc_of_ge ht0'] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0']; linarith [hs.1]
      linarith
    have h0 : physShiftGroup j 0 ((Pf 3 j).toPMap φ) = (Pf 3 j).toPMap φ := by
      rw [physShiftGroup_zero]; rfl
    have hcl := hclose hs_dist
    rw [h0, dist_eq_norm] at hcl
    exact hcl.le
  calc |t|⁻¹ * ‖∫ s in (0 : ℝ)..t,
        Complex.I • (physShiftGroup j s ((Pf 3 j).toPMap φ) - (Pf 3 j).toPMap φ)‖
      ≤ |t|⁻¹ * ((ε / 2) * |t|) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 (abs_nonneg t))
    _ = ε / 2 := by field_simp [abs_ne_zero.2 ht0]
    _ < ε := half_lt_self hε

/-- Concrete zero-momentum fiber velocity operator `V_j = P_{f, j} + e A_j(0) = -fiberKinMap 0 j`
on `fiberFormDomain 3`. -/
abbrev partIIVelOp (data : CouplingData 3) (e : ℝ) (j : Fin 3) :
    FockSpace (TransversePhotonSpace 3) →ₗ.[ℂ] FockSpace (TransversePhotonSpace 3) where
  domain := fiberFormDomain 3
  toFun := -(fiberKinMap data e 0 j)

lemma partIIVelOp_apply (data : CouplingData 3) (e : ℝ) (j : Fin 3)
    (φ : (partIIVelOp data e j).domain) :
    partIIVelOp data e j φ =
      (Pf 3 j).toPMap ⟨φ.1, (Submodule.mem_iInf _).1 φ.2.1 j⟩ +
        (e : ℂ) • fieldOp (couplingVec data 0 j)
          ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec data 0 j φ.2.2⟩ := by
  change -(shiftedPfMap (0 : Vec3) j ⟨φ.1, φ.2.1⟩ -
    (e : ℂ) • fieldOp (couplingVec data 0 j)
      ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec data 0 j φ.2.2⟩) = _
  simp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply, Complex.ofReal_zero,
    zero_smul, zero_sub]
  abel

lemma fiberKinMap_eq_sub_partIIVelOp (data : CouplingData 3) (e : ℝ) (P : Vec3) (j : Fin 3)
    (φ : fiberFormDomain 3) :
    fiberKinMap data e P j φ = ((P j : ℝ) : ℂ) • φ.1 - partIIVelOp data e j ⟨φ.1, φ.2⟩ := by
  rw [partIIVelOp_apply]
  change ((((P j : ℝ) : ℂ) • φ.1 - (Pf 3 j).toPMap ⟨φ.1, (Submodule.mem_iInf _).1 φ.2.1 j⟩) -
    (e : ℂ) • fieldOp (couplingVec data 0 j)
      ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec data 0 j φ.2.2⟩) = _
  abel

private lemma fieldOp_couplingVec_fockMulOp_comm (data : CouplingData 3) (j : Fin 3)
    {f : QSpace PhysQIdx → ℂ} (hf : MemLp f ⊤ (qMeasure PhysQIdx))
    {ψ : FockSpace (TransversePhotonSpace 3)}
    (hψ : ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain)
    (hXψ : fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf ψ ∈
      ((Hf 3).form (Hf_bddBelow 3)).domain) :
    fieldOp (couplingVec data 0 j)
        ⟨fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf ψ,
          Hf_form_domain_le_createDomain_couplingVec data 0 j hXψ⟩ =
      fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf
        (fieldOp (couplingVec data 0 j)
          ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 j hψ⟩) := by
  have hreal : (reflectionConj 3).IsReal (couplingVec data 0 j) :=
    reflectionConj_couplingVec data 0 j
  have hle := fieldOp_le_fieldMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal hreal
  have h1 := @hle.2 ⟨fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf ψ,
      Hf_form_domain_le_createDomain_couplingVec data 0 j hXψ⟩
    ⟨fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf ψ,
      fockMulOp_mem_fieldMulOp_domain (reflectionConj 3) physRealBasis physRealBasis_isReal
        (couplingVec data 0 j) hf (hle.1 (Hf_form_domain_le_createDomain_couplingVec data 0 j hψ))⟩ rfl
  have h2 := @hle.2 ⟨ψ, Hf_form_domain_le_createDomain_couplingVec data 0 j hψ⟩
    ⟨ψ, hle.1 (Hf_form_domain_le_createDomain_couplingVec data 0 j hψ)⟩ rfl
  rw [h1, h2]
  exact fieldMulOp_fockMulOp_comm (reflectionConj 3) physRealBasis physRealBasis_isReal
    (couplingVec data 0 j) hf ⟨ψ, hle.1 (Hf_form_domain_le_createDomain_couplingVec data 0 j hψ)⟩

/-- **Concrete `hV_comm` for any `X = fockMulOp f ∈ InClassC`**:
`X` preserves `fiberFormDomain 3` and satisfies `V_j (X φ) = X (V_j φ) - i D_j φ`. -/
theorem partIIVelOp_comm_inClassC (data : CouplingData 3) (e : ℝ)
    {f : QSpace PhysQIdx → ℂ} (hf : MemLp f ⊤ (qMeasure PhysQIdx))
    {G : FockSpace (TransversePhotonSpace 3) →L[ℂ]
      HilbertTensor (TransversePhotonSpace 3) (FockSpace (TransversePhotonSpace 3))}
    {D : Fin 3 → FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3)}
    (hX : InClassC (reflectionConj 3) physRealBasis physRealBasis_isReal sqrtOmegaOp physShiftGroup
      (fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf) G D)
    (j : Fin 3) (φ : (partIIVelOp data e j).domain) :
    let X := fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf
    ∃ hmem : X φ.1 ∈ (partIIVelOp data e j).domain,
      partIIVelOp data e j ⟨X φ.1, hmem⟩ = X (partIIVelOp data e j φ) - Complex.I • D j φ.1 := by
  intro X
  have hPf_all : ∀ μ : Fin 3, ∃ hμ : X φ.1 ∈ (Pf 3 μ).toPMap.domain,
      (Pf 3 μ).toPMap ⟨X φ.1, hμ⟩ =
        X ((Pf 3 μ).toPMap ⟨φ.1, (Submodule.mem_iInf _).1 φ.2.1 μ⟩) - Complex.I • D μ φ.1 := fun μ =>
    lem_multiplier_ii (P := Pf 3 μ) (U := physShiftGroup μ)
      (physShiftGroup_neg μ)
      (fun ψ => by
        have h0 : physShiftGroup μ 0 ψ = ψ := by rw [physShiftGroup_zero]; rfl
        simpa only [h0] using (physShiftGroup_continuous μ ψ).tendsto 0)
      (physShiftGroup_generator μ) (hX.trans_deriv μ)
      ⟨φ.1, (Submodule.mem_iInf _).1 φ.2.1 μ⟩
  have hmem_pfSq : X φ.1 ∈ (pfSqForm 3).domain :=
    (Submodule.mem_iInf _).2 fun μ => (hPf_all μ).1
  have hmem_Hf : X φ.1 ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := by
    rw [← weightedAnnihilate_sqrtOmega_domain_eq_Hf_form]
    exact (hX.malliavin.weightedAnnihilate_apply (reflectionConj 3) physRealBasis physRealBasis_isReal
      ⟨φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ φ.2.2⟩).1
  have hmem_vel : X φ.1 ∈ (partIIVelOp data e j).domain := ⟨hmem_pfSq, hmem_Hf⟩
  refine ⟨hmem_vel, ?_⟩
  rw [partIIVelOp_apply, partIIVelOp_apply, map_add, map_smul,
    (hPf_all j).2, fieldOp_couplingVec_fockMulOp_comm data j hf φ.2.2 hmem_Hf]
  abel

/-- **Concrete `hV_comm` for `exp(f)` of a real `f ∈ InClassC`** (directly matches `SubGaussianBridge`). -/
theorem partIIVelOp_comm_exp_inClassC (data : CouplingData 3) (e : ℝ)
    {f : QSpace PhysQIdx → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure PhysQIdx))
    {G : FockSpace (TransversePhotonSpace 3) →L[ℂ]
      HilbertTensor (TransversePhotonSpace 3) (FockSpace (TransversePhotonSpace 3))}
    {D : Fin 3 → FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3)}
    (hX : InClassC (reflectionConj 3) physRealBasis physRealBasis_isReal sqrtOmegaOp physShiftGroup
      (fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal (fun q => (f q : ℂ)) hf) G D)
    (j : Fin 3) (φ : (partIIVelOp data e j).domain) :
    let X_exp := fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal
      (fun q => (Real.exp (f q) : ℂ)) (memLp_top_comp_real hf Real.continuous_exp)
    ∃ hmem : X_exp φ.1 ∈ (partIIVelOp data e j).domain,
      partIIVelOp data e j ⟨X_exp φ.1, hmem⟩ =
        X_exp (partIIVelOp data e j φ) - Complex.I • X_exp (D j φ.1) :=
  partIIVelOp_comm_inClassC data e (memLp_top_comp_real hf Real.continuous_exp)
    (exp_mem_inClassC (reflectionConj 3) physRealBasis physRealBasis_isReal hf hX) j φ

/-- **Concrete `hV_shift` for `phaseMulOp f p = e^{i p f}` of any real `f ∈ InClassC`**
(directly matches `MultiplierBridge.lem_consumer_inClassC_approx`). -/
theorem partIIVelOp_shift_phaseMulOp (data : CouplingData 3) (e : ℝ)
    {f : QSpace PhysQIdx → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure PhysQIdx))
    {G : FockSpace (TransversePhotonSpace 3) →L[ℂ]
      HilbertTensor (TransversePhotonSpace 3) (FockSpace (TransversePhotonSpace 3))}
    {D : Fin 3 → FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3)}
    (hX : InClassC (reflectionConj 3) physRealBasis physRealBasis_isReal sqrtOmegaOp physShiftGroup
      (fockMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal (fun q => (f q : ℂ)) hf) G D)
    (p : ℝ) (j : Fin 3) (φ : (partIIVelOp data e j).domain) :
    ∃ hmem : phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1 ∈
        (partIIVelOp data e j).domain,
      partIIVelOp data e j ⟨phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1, hmem⟩ =
        phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p
          (partIIVelOp data e j φ + (p : ℂ) • D j φ.1) := by
  have hPf_all : ∀ μ : Fin 3,
      ∃ hμ : phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1 ∈ (Pf 3 μ).toPMap.domain,
        (Pf 3 μ).toPMap ⟨phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1, hμ⟩ =
          phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p
            ((Pf 3 μ).toPMap ⟨φ.1, (Submodule.mem_iInf _).1 φ.2.1 μ⟩ + (p : ℂ) • D μ φ.1) := fun μ =>
    lem_phase_mult_momentum (reflectionConj 3) physRealBasis physRealBasis_isReal
      (P := Pf 3) (U := physShiftGroup)
      physShiftGroup_neg
      (fun k ψ => by
        have h0 : physShiftGroup k 0 ψ = ψ := by rw [physShiftGroup_zero]; rfl
        simpa only [h0] using (physShiftGroup_continuous k ψ).tendsto 0)
      physShiftGroup_generator hf hX p μ ⟨φ.1, (Submodule.mem_iInf _).1 φ.2.1 μ⟩
  have hmem_pfSq : phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1 ∈
      (pfSqForm 3).domain :=
    (Submodule.mem_iInf _).2 fun μ => (hPf_all μ).1
  have hmem_Hf : phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1 ∈
      ((Hf 3).form (Hf_bddBelow 3)).domain := by
    rw [← weightedAnnihilate_sqrtOmega_domain_eq_Hf_form]
    exact (lem_phase_mult_i (reflectionConj 3) physRealBasis physRealBasis_isReal hf hX p
      ⟨φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ φ.2.2⟩).1
  have hmem_vel : phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1 ∈
      (partIIVelOp data e j).domain := ⟨hmem_pfSq, hmem_Hf⟩
  refine ⟨hmem_vel, ?_⟩
  rw [partIIVelOp_apply, partIIVelOp_apply, (hPf_all j).2]
  have hA_comm : fieldOp (couplingVec data 0 j)
      ⟨phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p φ.1,
        Hf_form_domain_le_createDomain_couplingVec data 0 j hmem_Hf⟩ =
      phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p
        (fieldOp (couplingVec data 0 j)
          ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec data 0 j φ.2.2⟩) :=
    fieldOp_couplingVec_fockMulOp_comm data j _ φ.2.2 hmem_Hf
  rw [hA_comm, ← (phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p).map_smul,
    ← (phaseMulOp (reflectionConj 3) physRealBasis physRealBasis_isReal f hf p).map_add]
  congr 1; abel

/-- **Concrete `hH_res` Identity for `fiberHamiltonian data c e 1 hc zero_lt_one 0`**:
for any `ψ ∈ D(H₀)`, `E : ℝ`, and `φ ∈ fiberFormDomain 3`,
`(c / 2) ∑_j Re ⟪V_j φ, V_j ψ⟫ + Re ⟪a_{√ω} φ, a_{√ω} ψ⟫ = Re ⟪φ, E • ψ + (H₀ ψ - E • ψ)⟫`. -/
theorem fiberHamiltonian_zero_hH_res (data : CouplingData 3) (c e : ℝ) (hc : 0 < c)
    (ψ : (fiberHamiltonian data c e 1 hc zero_lt_one 0).toPMap.domain) (E : ℝ)
    (φ : fiberFormDomain 3) :
    let H₀ := fiberHamiltonian data c e 1 hc zero_lt_one 0
    let res : FockSpace (TransversePhotonSpace 3) := H₀.toPMap ψ - (E : ℂ) • ψ.1
    let hψ_f : ψ.1 ∈ fiberFormDomain 3 := ψ.2.1
    (c / 2) * ∑ j : Fin 3, (⟪partIIVelOp data e j ⟨φ.1, φ.2⟩, partIIVelOp data e j ⟨ψ.1, hψ_f⟩⟫_ℂ).re +
      (⟪weightedAnnihilate sqrtOmegaOp ⟨φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ φ.2.2⟩,
        weightedAnnihilate sqrtOmegaOp ⟨ψ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ hψ_f.2⟩⟫_ℂ).re =
      (⟪φ.1, (E : ℂ) • ψ.1 + res⟫_ℂ).re := by
  intro H₀ res hψ_f
  have hinner := SemiboundedForm.associatedPMap_inner
    (fiberForm data c e 1 hc zero_lt_one 0)
    (fiberForm_dense_domain data c e 1 hc zero_lt_one 0) ψ φ
  have hH_eq : (E : ℂ) • ψ.1 + res = H₀.toPMap ψ := by dsimp only [res]; abel
  rw [hH_eq]
  change _ = (⟪φ.1, (fiberForm data c e 1 hc zero_lt_one 0).associatedPMap
    (fiberForm_dense_domain data c e 1 hc zero_lt_one 0) ψ⟫_ℂ).re
  rw [hinner]
  change _ = ((((c / 2 : ℝ) : ℂ) * ∑ j : Fin 3,
      ⟪fiberKinMap data e 0 j φ, fiberKinMap data e 0 j ⟨ψ.1, hψ_f⟩⟫_ℂ) +
    ((((1 : ℝ) ^ 2 : ℝ) : ℂ) * ((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨φ.1, φ.2.2⟩ ⟨ψ.1, hψ_f.2⟩)).re
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, one_pow, one_mul,
    Complex.re_sum]
  have hwf := inner_weightedAnnihilate_sqrtOmega_eq_Hf_form ⟨φ.1, φ.2.2⟩ ⟨ψ.1, hψ_f.2⟩
  refine congrArg₂ (· + ·) ?_ (congrArg Complex.re hwf)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change (⟪-(fiberKinMap data e 0 j φ), -(fiberKinMap data e 0 j ⟨ψ.1, hψ_f⟩)⟫_ℂ).re = _
  rw [inner_neg_left, inner_neg_right, neg_neg]

/-- **Concrete Boost Variational Lower Bound (`hvar` in `MultiplierBridge.lem_consumer_inClassC_approx`)**:
for every `P : Vec3` and every normalized `φ ∈ fiberFormDomain 3`,
`infSpectrum (H(P)) ≤ (c / 2) ∑_j ‖V_j φ - P_j φ‖² + ‖a_{√ω} φ‖²`. -/
theorem fiberHamiltonian_boost_variational_lower (data : CouplingData 3) (c e : ℝ) (hc : 0 < c)
    (P : Vec3) (φ : FockSpace (TransversePhotonSpace 3))
    (hφ_S : φ ∈ (weightedAnnihilate sqrtOmegaOp).domain)
    (hφ_V : ∀ j : Fin 3, φ ∈ (partIIVelOp data e j).domain)
    (hφ_norm : ‖φ‖ = 1) :
    infSpectrum (fiberHamiltonian data c e 1 hc zero_lt_one P).toPMap ≤
      (c / 2) * (∑ j : Fin 3,
        ‖partIIVelOp data e j ⟨φ, hφ_V j⟩ - ((P j : ℝ) : ℂ) • φ‖ ^ 2) +
      ‖weightedAnnihilate sqrtOmegaOp ⟨φ, hφ_S⟩‖ ^ 2 := by
  have hφ_dom : φ ∈ (fiberForm data c e 1 hc zero_lt_one P).domain := hφ_V 0
  have hinf := infSpectrum_fiberHamiltonian_eq_formInf data c e 1 hc zero_lt_one P
  have hle : (fiberForm data c e 1 hc zero_lt_one P).formInf ≤
      (fiberForm data c e 1 hc zero_lt_one P).eval ⟨φ, hφ_dom⟩ := by
    have hmem : (fiberForm data c e 1 hc zero_lt_one P).eval ⟨φ, hφ_dom⟩ ∈
        {r : ℝ | ∃ ψ : (fiberForm data c e 1 hc zero_lt_one P).domain,
          ‖(ψ : FockSpace (TransversePhotonSpace 3))‖ = 1 ∧
            r = (fiberForm data c e 1 hc zero_lt_one P).eval ψ} :=
      ⟨⟨φ, hφ_dom⟩, hφ_norm, rfl⟩
    exact csInf_le ⟨0, fun r ⟨ψ, _, hψ⟩ => hψ.symm ▸ fiberForm_eval_nonneg data c e 1 hc zero_lt_one P ψ⟩ hmem
  rw [hinf]
  refine hle.trans_eq ?_
  rw [fiberForm_eval, one_pow, one_mul,
    ← norm_sq_weightedAnnihilate_sqrtOmega_eq_Hf_form ⟨φ, fiberForm_mem_Hf_form hφ_dom⟩]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fiberKinMap_eq_sub_partIIVelOp, norm_sub_rev]

private lemma tendsto_nat_mul_neg_resolvent {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (B : SelfAdjointOperator K)
    (hB0 : B.toPMap.IsSemiboundedBelow 0) (w : K) :
    Tendsto (fun n : ℕ =>
      (((n + 1 : ℕ) : ℝ) : ℂ) •
        resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) w) atTop (𝓝 w) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n => by positivity
  have hlt : ∀ n : ℕ, -((n + 1 : ℕ) : ℝ) < 0 := fun n => neg_lt_zero.2 (hpos n)
  have hnorm_op : ∀ n : ℕ, ‖(((n + 1 : ℕ) : ℝ) : ℂ) •
      resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ 1 := fun n => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hpos n).le]
    have hbd := (mem_operatorResolventSet_of_lt_lowerBound B.isSelfAdjoint hB0 (hlt n)).2
    rw [zero_sub, neg_neg] at hbd
    calc ((n + 1 : ℕ) : ℝ) * ‖resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖
        ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hbd (hpos n).le
      _ = 1 := mul_inv_cancel₀ (hpos n).ne'
  have hdom_tend : ∀ u : B.toPMap.domain,
      Tendsto (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) : ℂ) •
          resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) u.1) atTop (𝓝 u.1) := fun u => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (‖B.toPMap u‖ / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hz : (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ∈ operatorResolventSet B.toPMap :=
      (mem_operatorResolventSet_of_lt_lowerBound B.isSelfAdjoint hB0 (hlt n)).1
    have hleft := resolvent_subScalar_apply hz u
    have hdiff : (((n + 1 : ℕ) : ℝ) : ℂ) •
        resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) u.1 - u.1 =
        -resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) (B.toPMap u) := by
      have hlin : resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) (B.toPMap u) +
          (((n + 1 : ℕ) : ℝ) : ℂ) •
            resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) u.1 = u.1 := by
        rw [← map_smul, ← map_add]
        simpa only [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] using hleft
      conv_lhs => rhs; rw [← hlin]
      abel
    rw [dist_eq_norm, hdiff, norm_neg]
    have hbd := (mem_operatorResolventSet_of_lt_lowerBound B.isSelfAdjoint hB0 (hlt n)).2
    rw [zero_sub, neg_neg] at hbd
    calc ‖resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) (B.toPMap u)‖
        ≤ ‖resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ * ‖B.toPMap u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ‖B.toPMap u‖ :=
          mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
      _ < ε := by
          rw [inv_mul_eq_div, div_lt_iff₀ (hpos n)]
          have h1 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
          have h2 : ‖B.toPMap u‖ < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
          nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu_dist, hu_dom⟩ := Metric.dense_iff.1 B.isSelfAdjoint.dense_domain w (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hu_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hdom_tend ⟨u, hu_dom⟩) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  let T : K →L[ℂ] K := (((n + 1 : ℕ) : ℝ) : ℂ) •
    resolvent B.toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
  have hT_bd : ‖T (w - u)‖ ≤ ‖w - u‖ := by
    calc ‖T (w - u)‖ ≤ ‖T‖ * ‖w - u‖ := T.le_opNorm _
      _ ≤ 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right (hnorm_op n) (norm_nonneg _)
      _ = ‖w - u‖ := one_mul _
  change dist (T w) w < ε
  rw [dist_eq_norm, show T w - w = T (w - u) + (T u - u) - (w - u) by rw [map_sub]; abel]
  have h1 : ‖T u - u‖ < ε / 3 := by
    have hNn := hN n hn
    rw [dist_eq_norm] at hNn
    exact hNn
  have h2 : ‖w - u‖ < ε / 3 := by simpa only [dist_eq_norm] using hu_dist
  calc ‖T (w - u) + (T u - u) - (w - u)‖
      ≤ ‖T (w - u) + (T u - u)‖ + ‖w - u‖ := norm_sub_le _ _
    _ ≤ (‖T (w - u)‖ + ‖T u - u‖) + ‖w - u‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- **Concrete Paper II Setting 6.5 (`set:full`) Wave-Packet Reduction**:
for `H_full = fullHamiltonian data c e 1 hc zero_lt_one` and any `Φ ∈ fiberFormDomain 3`,
the momentum-ball wave packets `ψ_r = indicatorConstLp 2 (ball 0 r) _ Φ` (`r > 0`) automatically
satisfy `(totalLLPUnitary 3).symm ψ_r ∈ Q(H_full)`, and any uniform full-space lower bound
`vol(B_r) * V_Φ ≤ q_{H_full}[(totalLLPUnitary 3).symm ψ_r] + vol(B_r) * W_Φ` (`∀ r > 0`)
implies the `P = 0` fiber lower bound
`V_Φ ≤ (c / 2) ∑_j ‖partIIVelOp data e j Φ‖² + ‖a_{√ω} Φ‖² + W_Φ`. -/
theorem fullHamiltonian_wavePacket_fiber_lower (data : CouplingData 3) (c e : ℝ) (hc : 0 < c)
    (Φ : fiberFormDomain 3) {V_Φ W_Φ : ℝ}
    (hwave : ∀ (r : ℝ), 0 < r →
      ∀ (hΨ_dom : (totalLLPUnitary 3).symm
        (indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
          measure_ball_lt_top.ne Φ.1) ∈ (fullForm data c e 1 hc zero_lt_one).domain),
      volume.real (Metric.ball (0 : Vec3) r) * V_Φ ≤
        (fullForm data c e 1 hc zero_lt_one).eval
          ⟨(totalLLPUnitary 3).symm
            (indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
              measure_ball_lt_top.ne Φ.1), hΨ_dom⟩ +
        volume.real (Metric.ball (0 : Vec3) r) * W_Φ) :
    V_Φ ≤ (c / 2) * (∑ j : Fin 3, ‖partIIVelOp data e j ⟨Φ.1, Φ.2⟩‖ ^ 2) +
      ‖weightedAnnihilate sqrtOmegaOp ⟨Φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ Φ.2.2⟩‖ ^ 2 +
      W_Φ := by
  let A := fiberHamiltonian data c e 1 hc zero_lt_one
  have hA := fiberHamiltonian_isMeasurableOperatorFamily data c e 1 hc zero_lt_one
  have h0 : ∀ P : Vec3, (A P).toPMap.IsSemiboundedBelow 0 :=
    fiberHamiltonian_isSemiboundedBelow_zero data c e 1 hc zero_lt_one
  have hΦ_dom : ∀ P : Vec3, Φ.1 ∈ ((A P).form ⟨0, h0 P⟩).domain := fun P => by
    have heq := fiberHamiltonian_form_eq data c e 1 hc zero_lt_one P
    have hdom : ((A P).form ⟨0, h0 P⟩).domain = fiberFormDomain 3 :=
      congrArg SemiboundedForm.domain heq
    exact hdom.symm ▸ Φ.2
  have hq_eval : ∀ P : Vec3,
      ((A P).form ⟨0, h0 P⟩).eval ⟨Φ.1, hΦ_dom P⟩ =
        (c / 2) * (∑ j : Fin 3, ‖((P j : ℝ) : ℂ) • Φ.1 - partIIVelOp data e j ⟨Φ.1, Φ.2⟩‖ ^ 2) +
        ‖weightedAnnihilate sqrtOmegaOp ⟨Φ.1, weightedAnnihilate_sqrtOmega_domain_eq_Hf_form.symm ▸ Φ.2.2⟩‖ ^ 2 := fun P => by
    have heq := fiberHamiltonian_form_eq data c e 1 hc zero_lt_one P
    have haux : ∀ (q₁ q₂ : SemiboundedForm (FockSpace (TransversePhotonSpace 3))) (h : q₁ = q₂)
        (x₁ : q₁.domain) (x₂ : q₂.domain), x₁.1 = x₂.1 → q₁.eval x₁ = q₂.eval x₂ := by
      rintro q _ rfl ⟨x, _⟩ ⟨_, _⟩ rfl; rfl
    rw [haux _ _ heq ⟨Φ.1, hΦ_dom P⟩ ⟨Φ.1, Φ.2⟩ rfl, fiberForm_eval, one_pow, one_mul,
      ← norm_sq_weightedAnnihilate_sqrtOmega_eq_Hf_form ⟨Φ.1, Φ.2.2⟩]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fiberKinMap_eq_sub_partIIVelOp]
  have hq_cont_all : Continuous (fun P : Vec3 => ((A P).form ⟨0, h0 P⟩).eval ⟨Φ.1, hΦ_dom P⟩) := by
    simp_rw [hq_eval]
    refine (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ => ?_)).add continuous_const
    exact (((Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j)).smul continuous_const).sub
      continuous_const).norm.pow 2
  have hq_int : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun P : Vec3 => ((A P).form ⟨0, h0 P⟩).eval ⟨Φ.1, hΦ_dom P⟩)
        (Metric.ball (0 : Vec3) r) volume := fun r _ =>
    (hq_cont_all.continuousOn.integrableOn_compact (μ := (volume : Measure Vec3))
      (isCompact_closedBall (0 : Vec3) r)).mono_set Metric.ball_subset_closedBall
  let S_int := directIntegralOp (volume : Measure Vec3) A hA
  have hS0 : S_int.toPMap.IsSemiboundedBelow 0 :=
    directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)
  have hwave_int : ∀ r : ℝ, 0 < r →
      ∃ hψ_dom : indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
          measure_ball_lt_top.ne Φ.1 ∈ (S_int.form ⟨0, hS0⟩).domain,
        volume.real (Metric.ball (0 : Vec3) r) * V_Φ ≤
          (S_int.form ⟨0, hS0⟩).eval
            ⟨indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
              measure_ball_lt_top.ne Φ.1, hψ_dom⟩ +
          volume.real (Metric.ball (0 : Vec3) r) * W_Φ := by
    intro r hr
    let ψ_r := indicatorConstLp 2 (measurableSet_ball (x := (0 : Vec3)) (ε := r))
      (measure_ball_lt_top (μ := (volume : Measure Vec3))).ne Φ.1
    obtain ⟨hsm, hsq_eq⟩ := sqrtOp_directIntegralOp A hA h0
    have hψ_sqrt_dom : ψ_r ∈ (sqrtOp S_int hS0).toPMap.domain := by
      classical
      rw [congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) hsq_eq]
      change (∀ᵐ P ∂volume, (ψ_r : Vec3 → _) P ∈ (sqrtOp (A P) (h0 P)).toPMap.domain) ∧
        MemLp (fun P => if h : (ψ_r : Vec3 → _) P ∈ (sqrtOp (A P) (h0 P)).toPMap.domain
          then (sqrtOp (A P) (h0 P)).toPMap ⟨(ψ_r : Vec3 → _) P, h⟩ else 0) 2 volume
      have hdom_ae : ∀ᵐ P ∂volume, (ψ_r : Vec3 → _) P ∈ (sqrtOp (A P) (h0 P)).toPMap.domain := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
          (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := Φ.1)]
          with P hP
        rw [hP]
        by_cases hPm : P ∈ Metric.ball (0 : Vec3) r
        · rw [Set.indicator_of_mem hPm]
          exact (sqrtOp_domain_eq_form_domain (A P) (h0 P)).symm ▸ hΦ_dom P
        · rw [Set.indicator_of_notMem hPm]
          exact (sqrtOp (A P) (h0 P)).toPMap.domain.zero_mem
      refine ⟨hdom_ae, ?_⟩
      -- Measurability via real Yosida approximation `(n + 1) (v - (n + 1) R(-(n + 1)) v) → B v`
      have hmeas_val : AEStronglyMeasurable
          (fun P : Vec3 => if h : (ψ_r : Vec3 → _) P ∈ (sqrtOp (A P) (h0 P)).toPMap.domain
            then (sqrtOp (A P) (h0 P)).toPMap ⟨(ψ_r : Vec3 → _) P, h⟩ else 0) volume := by
        let yos (n : ℕ) (P : Vec3) : FockSpace (TransversePhotonSpace 3) :=
          (((n + 1 : ℕ) : ℝ) : ℂ) •
            ((Metric.ball (0 : Vec3) r).indicator (fun _ => Φ.1) P -
              (((n + 1 : ℕ) : ℝ) : ℂ) •
                resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
                  ((Metric.ball (0 : Vec3) r).indicator (fun _ => Φ.1) P))
        have hyos_meas : ∀ n : ℕ, AEStronglyMeasurable (yos n) volume := fun n => by
          have hlt : -((n + 1 : ℕ) : ℝ) < 0 := neg_lt_zero.2 (by positivity)
          obtain ⟨hmeas_n, _, _⟩ := resolvent_directIntegralOp_real (fun P => sqrtOp (A P) (h0 P)) hsm
            (Eventually.of_forall fun P => sqrtOp_isSemiboundedBelow_zero (A P) (h0 P)) hlt
          have hres_m : AEStronglyMeasurable
              (fun P : Vec3 => resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Φ.1)
              volume := hmeas_n Φ.1
          have hrew : yos n = (Metric.ball (0 : Vec3) r).indicator (fun P =>
              (((n + 1 : ℕ) : ℝ) : ℂ) •
                (Φ.1 - (((n + 1 : ℕ) : ℝ) : ℂ) •
                  resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Φ.1)) := by
            ext P
            by_cases hPm : P ∈ Metric.ball (0 : Vec3) r
            · simp [yos, Set.indicator_of_mem hPm]
            · simp [yos, Set.indicator_of_notMem hPm]
          rw [hrew]
          have hinner_m : AEStronglyMeasurable
              (fun P : Vec3 => (((n + 1 : ℕ) : ℝ) : ℂ) •
                (Φ.1 - (((n + 1 : ℕ) : ℝ) : ℂ) •
                  resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Φ.1)) volume :=
            ((aestronglyMeasurable_const (b := Φ.1)).sub
              (hres_m.const_smul ((((n + 1 : ℕ) : ℝ) : ℂ)))).const_smul ((((n + 1 : ℕ) : ℝ) : ℂ))
          exact hinner_m.indicator measurableSet_ball
        refine aestronglyMeasurable_of_tendsto_ae atTop hyos_meas ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
          (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := Φ.1),
          hdom_ae] with P hP hPd
        simp only [hPd, ↓reduceDIte]
        by_cases hPm : P ∈ Metric.ball (0 : Vec3) r
        · have hP1 : (ψ_r : Vec3 → _) P = Φ.1 := by rw [hP, Set.indicator_of_mem hPm]
          have hB_eq : (sqrtOp (A P) (h0 P)).toPMap ⟨(ψ_r : Vec3 → _) P, hPd⟩ =
              (sqrtOp (A P) (h0 P)).toPMap ⟨Φ.1, hP1 ▸ hPd⟩ :=
            congrArg (sqrtOp (A P) (h0 P)).toPMap (Subtype.ext hP1)
          rw [hB_eq]
          refine (tendsto_nat_mul_neg_resolvent (sqrtOp (A P) (h0 P))
            (sqrtOp_isSemiboundedBelow_zero (A P) (h0 P))
            ((sqrtOp (A P) (h0 P)).toPMap ⟨Φ.1, hP1 ▸ hPd⟩)).congr fun n => ?_
          have hlt : -((n + 1 : ℕ) : ℝ) < 0 := neg_lt_zero.2 (by positivity)
          have hz : (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ∈ operatorResolventSet (sqrtOp (A P) (h0 P)).toPMap :=
            (mem_operatorResolventSet_of_lt_lowerBound (sqrtOp (A P) (h0 P)).isSelfAdjoint
              (sqrtOp_isSemiboundedBelow_zero (A P) (h0 P)) hlt).1
          have hleft := resolvent_subScalar_apply hz ⟨Φ.1, hP1 ▸ hPd⟩
          have hlin : resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
              ((sqrtOp (A P) (h0 P)).toPMap ⟨Φ.1, hP1 ▸ hPd⟩) =
              Φ.1 - (((n + 1 : ℕ) : ℝ) : ℂ) •
                resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Φ.1 := by
            have h1 : resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
                ((sqrtOp (A P) (h0 P)).toPMap ⟨Φ.1, hP1 ▸ hPd⟩) +
                (((n + 1 : ℕ) : ℝ) : ℂ) •
                  resolvent (sqrtOp (A P) (h0 P)).toPMap (((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Φ.1 = Φ.1 := by
              rw [← map_smul, ← map_add]
              simpa only [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] using hleft
            conv_rhs => lhs; rw [← h1]
            abel
          dsimp only [yos]
          rw [Set.indicator_of_mem hPm, hlin]
        · have hP0 : (ψ_r : Vec3 → _) P = 0 := by rw [hP, Set.indicator_of_notMem hPm]
          have hB0 : (sqrtOp (A P) (h0 P)).toPMap ⟨(ψ_r : Vec3 → _) P, hPd⟩ = 0 := by
            have : (⟨(ψ_r : Vec3 → _) P, hPd⟩ : (sqrtOp (A P) (h0 P)).toPMap.domain) = 0 := Subtype.ext hP0
            rw [this, (sqrtOp (A P) (h0 P)).toPMap.map_zero]
          rw [hB0]
          refine tendsto_const_nhds.congr fun n => ?_
          simp [yos, Set.indicator_of_notMem hPm]
      -- Uniform norm bound on `ball 0 r` gives `MemLp 2`
      rw [memLp_two_iff_integrable_sq_norm hmeas_val]
      refine ((hq_int r hr).integrable_indicator measurableSet_ball).mono' (hmeas_val.norm.pow 2) ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
        (hs := measurableSet_ball (x := (0 : Vec3)) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := Φ.1),
        hdom_ae] with P hP hPd
      rw [Real.norm_of_nonneg (sq_nonneg _), dite_eq_left hPd]
      by_cases hPm : P ∈ Metric.ball (0 : Vec3) r
      · rw [Set.indicator_of_mem hPm]
        have hP1 : (ψ_r : Vec3 → _) P = Φ.1 := by rw [hP, Set.indicator_of_mem hPm]
        have hB_eq : (sqrtOp (A P) (h0 P)).toPMap ⟨(ψ_r : Vec3 → _) P, hPd⟩ =
            (sqrtOp (A P) (h0 P)).toPMap ⟨Φ.1, hP1 ▸ hPd⟩ :=
          congrArg (sqrtOp (A P) (h0 P)).toPMap (Subtype.ext hP1)
        rw [hB_eq, norm_sqrtOp_sq_eq_form_eval (A P) (h0 P) ⟨Φ.1, hP1 ▸ hPd⟩]
      · rw [Set.indicator_of_notMem hPm]
        have hP0 : (ψ_r : Vec3 → _) P = 0 := by rw [hP, Set.indicator_of_notMem hPm]
        have hB0 : (sqrtOp (A P) (h0 P)).toPMap ⟨(ψ_r : Vec3 → _) P, hPd⟩ = 0 := by
          have : (⟨(ψ_r : Vec3 → _) P, hPd⟩ : (sqrtOp (A P) (h0 P)).toPMap.domain) = 0 := Subtype.ext hP0
          rw [this, (sqrtOp (A P) (h0 P)).toPMap.map_zero]
        rw [hB0, norm_zero, zero_pow two_ne_zero]
    have hψ_dom : ψ_r ∈ (S_int.form ⟨0, hS0⟩).domain :=
      (sqrtOp_domain_eq_form_domain S_int hS0) ▸ hψ_sqrt_dom
    have hdecomp : SelfAdjointOperator.conjUnitary (totalLLPUnitary 3)
        (fullHamiltonian data c e 1 hc zero_lt_one) = smulRealSelfAdjoint 1 zero_lt_one S_int := by
      rw [smulRealSelfAdjoint_one]
      exact fullHamiltonian_fiber_decomposition data c e 1 hc zero_lt_one
    have hΨ_dom_full : (totalLLPUnitary 3).symm ψ_r ∈ (fullForm data c e 1 hc zero_lt_one).domain := by
      have hm := (selfAdjoint_form_mem_conjUnitary_smul (totalLLPUnitary 3) zero_lt_one
        (fullHamiltonian_bddBelow data c e 1 hc zero_lt_one) ⟨0, hS0⟩ hdecomp ψ_r).1 hψ_dom
      rwa [fullHamiltonian_form_eq] at hm
    have heval_eq : (fullForm data c e 1 hc zero_lt_one).eval ⟨(totalLLPUnitary 3).symm ψ_r, hΨ_dom_full⟩ =
        (S_int.form ⟨0, hS0⟩).eval ⟨ψ_r, hψ_dom⟩ := by
      have h1 := selfAdjoint_form_eval_conjUnitary_smul (totalLLPUnitary 3) zero_lt_one
        (fullHamiltonian_bddBelow data c e 1 hc zero_lt_one) ⟨0, hS0⟩ hdecomp ⟨ψ_r, hψ_dom⟩
      rw [one_mul] at h1
      have hfeq := fullHamiltonian_form_eq data c e 1 hc zero_lt_one
      have haux : ∀ (q₁ q₂ : SemiboundedForm (Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3)))
          (h : q₁ = q₂) (x₁ : q₁.domain) (x₂ : q₂.domain), x₁.1 = x₂.1 → q₁.eval x₁ = q₂.eval x₂ := by
        rintro q _ rfl ⟨x, _⟩ ⟨_, _⟩ rfl; rfl
      exact (haux _ _ hfeq.symm _ _ rfl).trans h1
    refine ⟨hψ_dom, ?_⟩
    rw [← heval_eq]
    exact hwave r hr hΨ_dom_full
  have hred := directIntegral_form_lower_bound_at_zero A hA h0 Φ.1 hΦ_dom hq_cont_all.continuousAt hq_int
    (V_Φ := V_Φ) (W_Φ := W_Φ) hwave_int
  have h0_eval := hq_eval 0
  simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, zero_sub, norm_neg] at h0_eval
  linarith

end VelocityAndFullSpaceBridge

/-! ### 5. Block-Projection Q-Space Countable-Sum Bridge -/

section BlockProjQSpaceBridge

/-- The centered cube `[-s/2, s/2]³` lies inside the closed Euclidean ball of radius `s`
for every `s ≥ 0`. -/
lemma closedCube_zero_subset_closedBall {s : ℝ} (hs : 0 ≤ s) :
    closedCube (0 : Vec3) s ⊆ Metric.closedBall (0 : Vec3) s := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_closedCube] at hx
  have hsq : ‖x‖ ^ 2 ≤ s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (s / 2) ^ 2 := fun i => by
      have hi := hx i
      rw [PiLp.zero_apply, sub_zero] at hi
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg (x i), sq_abs (x i)]
    calc ∑ i : Fin 3, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin 3, (s / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = 3 * (s / 2) ^ 2 := by simp
      _ ≤ s ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) hs).1 hsq

private theorem exists_padded_onb_of_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ u : ℕ → H,
      (∀ m₁ m₂, m₁ ≠ m₂ → ⟪u m₁, u m₂⟫_ℝ = 0) ∧
      (∀ m, ‖u m‖ ≤ 1) ∧
      (∀ w : H, HasSum (fun m : ℕ => ⟪u m, w⟫_ℝ ^ 2) (‖w‖ ^ 2)) := by
  classical
  obtain ⟨ι₀, b₀, _⟩ := exists_hilbertBasis ℝ H
  have : Countable ι₀ := countable_of_orthonormal_separable b₀.orthonormal
  obtain ⟨f, hf_inj⟩ := exists_injective_nat ι₀
  let u : ℕ → H := fun m => if h : ∃ i : ι₀, f i = m then b₀ h.choose else 0
  have hu_f : ∀ i : ι₀, u (f i) = b₀ i := fun i => by
    have hex : ∃ j : ι₀, f j = f i := ⟨i, rfl⟩
    simp only [u, dite_eq_left hex]
    rw [hf_inj hex.choose_spec]
  have hu_not : ∀ m : ℕ, m ∉ Set.range f → u m = 0 := fun m hm => by
    have hnot : ¬ ∃ i : ι₀, f i = m := hm
    simp only [u, dite_eq_right hnot]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro m₁ m₂ hne
    by_cases h1 : ∃ i : ι₀, f i = m₁
    · by_cases h2 : ∃ j : ι₀, f j = m₂
      · simp only [u, dite_eq_left h1, dite_eq_left h2]
        have hne_ij : h1.choose ≠ h2.choose := fun heq => hne (by rw [← h1.choose_spec, ← h2.choose_spec, heq])
        exact b₀.orthonormal.2 hne_ij
      · simp only [u, dite_eq_right h2, inner_zero_right]
    · simp only [u, dite_eq_right h1, inner_zero_left]
  · intro m
    by_cases h : ∃ i : ι₀, f i = m
    · simp only [u, dite_eq_left h]; exact (b₀.orthonormal.1 h.choose).le
    · simp only [u, dite_eq_right h, norm_zero]; exact zero_le_one
  · intro w
    have hhas_i : HasSum (fun i : ι₀ => ‖b₀.repr w i‖ ^ (2 : ℝ)) (‖b₀.repr w‖ ^ (2 : ℝ)) := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      simpa only [ENNReal.toReal_ofNat] using lp.hasSum_norm hp (b₀.repr w)
    have hhas_w : HasSum (fun i : ι₀ => ⟪b₀ i, w⟫_ℝ ^ 2) (‖w‖ ^ 2) := by
      rw [b₀.repr.norm_map w, Real.rpow_two] at hhas_i
      refine hhas_i.congr_fun fun i => ?_
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, b₀.repr_apply_apply]
    have hg_out : ∀ m : ℕ, m ∉ Set.range f → ⟪u m, w⟫_ℝ ^ 2 = 0 := fun m hm => by
      rw [hu_not m hm, inner_zero_left, zero_pow two_ne_zero]
    have hhas_comp : HasSum ((fun m : ℕ => ⟪u m, w⟫_ℝ ^ 2) ∘ f) (‖w‖ ^ 2) :=
      hhas_w.congr_fun fun i => by change ⟪u (f i), w⟫_ℝ ^ 2 = ⟪b₀ i, w⟫_ℝ ^ 2; rw [hu_f i]
    exact (hf_inj.hasSum_iff hg_out).1 hhas_comp

/-- Any `BlockProj s` carries a `ℕ`-indexed padded orthonormal system `u : ℕ → RealFieldL2`
inside `P.K₀` giving an exact Parseval expansion of `P.blockEnergy z A` for every `z` and `A`. -/
theorem blockProj_exists_countable_onb {s : ℝ} (P : BlockProj s) :
    ∃ u : ℕ → RealFieldL2,
      (∀ m, u m ∈ P.K₀) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ⟪u m₁, u m₂⟫_ℝ = 0) ∧
      (∀ m, ‖u m‖ ≤ 1) ∧
      (∀ z : Vec3, ∀ A : RealFieldL2,
        HasSum (fun m : ℕ => ⟪fieldTranslate z (u m), A⟫_ℝ ^ 2) (P.blockEnergy z A)) := by
  have : SecondCountableTopology RealFieldL2 := UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.SeparableSpace P.K₀ := inferInstance
  obtain ⟨v, hv_orth, hv_norm, hv_sum⟩ := exists_padded_onb_of_separable (H := P.K₀)
  refine ⟨fun m => (v m : RealFieldL2), fun m => (v m).2, hv_orth, hv_norm, fun z A => ?_⟩
  let w : P.K₀ := P.K₀.orthogonalProjectionOnto (fieldTranslate (-z) A)
  have hE_eq : P.blockEnergy z A = ‖w‖ ^ 2 := by
    simp only [BlockProj.blockEnergy, BlockProj.projAt_apply, (fieldTranslate z).norm_map]
    rfl
  rw [hE_eq]
  refine (hv_sum w).congr_fun fun m => ?_
  have hinner : ⟪v m, w⟫_ℝ = ⟪fieldTranslate z (v m : RealFieldL2), A⟫_ℝ := by
    change ⟪(v m : RealFieldL2), P.proj₀ (fieldTranslate (-z) A)⟫_ℝ = _
    rw [← P.proj₀_symmetric, BlockProj.proj₀, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (v m), inner_fieldTranslate_left]
    rfl
  rw [hinner]

/-- **Concrete Q-Space Countable Quadratic Sum for `BlockProj.blockEnergy`**:
given any `u : ℕ → RealFieldL2` expanding `P.blockEnergy z A`, for a.e. `q ∂qMeasure PhysQIdx`,
`P.blockEnergy z (physFieldA Λ R q) = (∑' m, ENNReal.ofReal ((qFieldReRep physRealBasis (smearVecBall Λ R (fieldTranslate z (u m))) q)^2)).toReal`. -/
theorem blockProj_blockEnergy_physFieldA_eq_tsum_ae {s Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 < R)
    (P : BlockProj s) (u : ℕ → RealFieldL2) (z : Vec3)
    (hhas : ∀ A : RealFieldL2,
      HasSum (fun m : ℕ => ⟪fieldTranslate z (u m), A⟫_ℝ ^ 2) (P.blockEnergy z A)) :
    ∀ᵐ q ∂qMeasure PhysQIdx,
      P.blockEnergy z (physFieldA Λ R hΛ hR q) =
        (∑' m : ℕ, ENNReal.ofReal
          ((qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (fieldTranslate z (u m))) q) ^ 2)).toReal := by
  have hall : ∀ᵐ q ∂qMeasure PhysQIdx, ∀ m : ℕ,
      ⟪fieldTranslate z (u m), physFieldA Λ R hΛ hR q⟫_ℝ =
        qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (fieldTranslate z (u m))) q := by
    rw [ae_all_iff]
    intro m
    filter_upwards [physFieldChannel_pair_ae Λ R hΛ hR (fieldTranslate z (u m))] with q hq
    rw [real_inner_comm, hq]
  filter_upwards [hall] with q hq
  have hsum := hhas (physFieldA Λ R hΛ hR q)
  have htsum : P.blockEnergy z (physFieldA Λ R hΛ hR q) =
      ∑' m : ℕ, (qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (fieldTranslate z (u m))) q) ^ 2 := by
    rw [← hsum.tsum_eq]
    congr 1; ext m; rw [hq m]
  have hsbl : Summable (fun m : ℕ =>
      (qFieldReRep physRealBasis (smearVecBall Λ R hΛ hR (fieldTranslate z (u m))) q) ^ 2) :=
    hsum.summable.congr fun m => by rw [hq m]
  rw [htsum, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsbl,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]

/-- **Unitary Translation Property for `BlockProj` Smearing Vectors**:
for any `v ∈ P.K₀` and any `z : Vec3` with `s + ‖z‖ ≤ R`,
`smearVecBall Λ R (fieldTranslate z v) = phaseShiftUnitary (-z) (smearVecBall Λ R v)`. -/
theorem blockProj_smearVecBall_translate_unitary {s Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 < R)
    (P : BlockProj s) {v : RealFieldL2} (hv : v ∈ P.K₀) {z : Vec3} (hz : s + ‖z‖ ≤ R) :
    smearVecBall Λ R hΛ hR (fieldTranslate z v) =
      phaseShiftUnitary (-z) (smearVecBall Λ R hΛ hR v) := by
  have hv_ball : ∀ᵐ x : Vec3, x ∉ Metric.closedBall (0 : Vec3) s → (v : Vec3 → Vec3) x = 0 := by
    filter_upwards [P.supp_K₀ v hv] with x hx hnot
    exact hx fun hcube => hnot (closedCube_zero_subset_closedBall P.hs.le hcube)
  have htr := smearVecBall_translate hΛ hR (R_loc := s) (a := -z)
    (by rwa [norm_neg]) hv_ball
  simpa only [neg_neg] using htr.symm

/-- **Translation-Invariance of Trace and Operator-Norm Bounds for `BlockProj` Smearing**:
whenever `∀ m, u m ∈ P.K₀` and `s + ‖z‖ ≤ R`, both the partial trace sum and the finite-rank
operator-norm quadratic form of `smearVecBall Λ R (fieldTranslate z (u m))` equal those at `z = 0`. -/
theorem blockProj_smearVecBall_trace_opNorm_translate_invariant {s Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 < R)
    (P : BlockProj s) {u : ℕ → RealFieldL2} (hu : ∀ m, u m ∈ P.K₀) {z : Vec3} (hz : s + ‖z‖ ≤ R)
    (K : ℕ) :
    (∑ m : Fin K, ‖smearVecBall Λ R hΛ hR (fieldTranslate z (u m.1))‖ ^ 2 =
      ∑ m : Fin K, ‖smearVecBall Λ R hΛ hR (u m.1)‖ ^ 2) ∧
    (∀ ξ : Fin K → ℝ,
      ‖∑ m : Fin K, (ξ m : ℂ) • smearVecBall Λ R hΛ hR (fieldTranslate z (u m.1))‖ ^ 2 =
        ‖∑ m : Fin K, (ξ m : ℂ) • smearVecBall Λ R hΛ hR (u m.1)‖ ^ 2) := by
  have htr : ∀ m : ℕ, smearVecBall Λ R hΛ hR (fieldTranslate z (u m)) =
      phaseShiftUnitary (-z) (smearVecBall Λ R hΛ hR (u m)) := fun m =>
    blockProj_smearVecBall_translate_unitary hΛ hR P (hu m) hz
  refine ⟨Finset.sum_congr rfl fun m _ => ?_, fun ξ => ?_⟩
  · rw [htr m.1, (phaseShiftUnitary (-z)).norm_map]
  · have hlin : ∑ m : Fin K, (ξ m : ℂ) • smearVecBall Λ R hΛ hR (fieldTranslate z (u m.1)) =
        phaseShiftUnitary (-z) (∑ m : Fin K, (ξ m : ℂ) • smearVecBall Λ R hΛ hR (u m.1)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [htr m.1, map_smul]
    rw [hlin, (phaseShiftUnitary (-z)).norm_map]

end BlockProjQSpaceBridge

end PauliFierzUV.PaperII.PartII
