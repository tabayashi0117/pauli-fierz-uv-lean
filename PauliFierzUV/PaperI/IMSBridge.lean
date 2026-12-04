import PauliFierzUV.PaperI.Localization
import PauliFierzUV.PaperI.QSpaceForm
import PauliFierzUV.PaperI.ModelAndScaling

/-!
# Paper I, Lemma 8.2 (`lem:IMS`): Full-Space Pauli–Fierz IMS Localization Bridge

This module bridges the concrete full-space three-dimensional sharp-cutoff Pauli–Fierz
Hamiltonian `Statements.pfWorkingHamiltonianI` / `PaperI.pfWorkingHamiltonianIOfLam`
(`H^{(λ)} = (λ / 2) (p + e A_π)² + H_f`) to the localized box Q-space quadratic form
`PaperI.bandBoxQSpaceForm` of Lemma 8.1 (`PaperI.QSpaceForm`), proving **Paper I, Lemma 8.2
(`lem:IMS`)** unconditionally on the canonical full-space model:

1. **Sharp-band coincidence (`Section 1`)**:
   the closed-ball sharp cutoff `sharpCutoffFormFactor π` agrees `volume`-a.e. with the
   open-ball band cutoff `bandFormFactor` (differing only on the measure-zero sphere
   `{‖k‖ = π}`), hence `pfWorkingHamiltonianIOfLam lam e hlam = fullHamiltonian bandCouplingData
   lam (-e) 1 hlam one_pos` and `E0_working lam e = (fullForm bandCouplingData lam (-e) 1 hlam
   one_pos).formInf`.
2. **Exponential-vector smooth tensor core (`Section 2`)**:
   `tensorCore 3 expPhotonCore` (where `expPhotonCore = span { expVec f | f ∈ D(ω) }`) is an
   operator core of `fullHamiltonian data c e κ hc hκ`, hence a dense form core of
   `fullForm data c e κ hc hκ`, and every element admits a finite `Fin N` representation
   `∑ k, u_k ⊗ expVec f_k` with `u_k ∈ C_c^∞(ℝ³; ℂ)` and `f_k ∈ D(photonEnergyOp 3)`.
3. **Exact Fock-band factorization and joint translation (`Section 3`)**:
   under `phaseShiftUnitary y` and `fockBandSplitEquiv`, each localized shifted state
   `Ψ_y(x) = J(x) • Γ(phaseShiftUnitary y) Ψ(x + y)` (with `J = imsWindowScaled 3 n_e`)
   coincides identically with a `QSpaceForm.bandTensorState` supported in `closedCenteredCube n_e`,
   and its norm, kinetic form, and field energy reduce by translation invariance and unitarity to
   the exact localized integrals in `PaperI.Localization.paperI_lemma_8_2_ims_hilbert_lower_bound`.
4. **Paper I, Lemma 8.2 (`lem:IMS`, `Section 4`)**:
   - `paperI_lemma_8_2_ims_of_bandTensor_bound`: parametric lower bound
     `E_loc - 3 π² c / n_e² ≤ infSpectrum (fullHamiltonian bandCouplingData c e κ hc hκ)`
     from any lower bound `E_loc` on `bandTensorState`.
   - `paperI_lemma_8_2_ims_band`: concrete `(bandBoxQSpaceForm n_e c e κ hc hκ).formInf -
     3 π² c / n_e² ≤ (fullForm bandCouplingData c e κ hc hκ).formInf`.
   - `paperI_lemma_8_2_ims_working` & `paperI_lemma_8_2_ims_working_of_Lambda`:
     `(bandBoxQSpaceForm n_e lam (-e) 1 hlam one_pos).formInf - 3 π² lam / n_e² ≤ E0_working lam e`
     directly on `pfWorkingHamiltonianIOfLam` and `Statements.pfWorkingHamiltonianI`.
   - `paperI_lemma_8_2_ims_working_of_box_bound`: direct Q-space box-bound bridge for
     `E0_working lam e` and `E0_full 1 e Λ` / `Statements.E0 α Λ`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace BigOperators ENNReal

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Statements

/-! ### 1. Sharp-Band Coincidence (`sharpCutoffData π` ↔ `bandCouplingData`) -/

section SharpBandCoincidence

private lemma rpow_neg_three_halves_eq_inv_sqrt_cube {a : ℝ} (ha : 0 < a) :
    a ^ (-(3 / 2 : ℝ)) = (Real.sqrt a ^ 3)⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast (a ^ ((1 : ℝ) / 2)) 3,
    ← Real.rpow_mul ha.le]
  norm_num

/-- `sharpCutoffFormFactor π` agrees `volume`-a.e. with `bandFormFactor`: they differ only on
the sphere `{‖k‖ = π}`, which has Lebesgue measure zero in `ℝ³`. -/
theorem sharpCutoffFormFactor_pi_ae_eq_bandFormFactor :
    sharpCutoffFormFactor Real.pi =ᵐ[volume] bandFormFactor := by
  have hsphere : ({k : Vec3 | ‖k‖ = Real.pi}ᶜ : Set Vec3) ∈ ae (volume : Measure Vec3) := by
    rw [mem_ae_iff, compl_compl]
    have heq : {k : Vec3 | ‖k‖ = Real.pi} = Metric.sphere (0 : Vec3) Real.pi := by
      ext k; simp
    rw [heq]
    exact Measure.addHaar_sphere volume (0 : Vec3) Real.pi
  filter_upwards [hsphere] with k hk
  have hne : ‖k‖ ≠ Real.pi := hk
  unfold sharpCutoffFormFactor bandFormFactor
  by_cases hlt : ‖k‖ < Real.pi
  · have hle : ‖k‖ ≤ Real.pi := hlt.le
    simp only [hle, hlt, ↓reduceIte]
    exact congrArg ((↑) : ℝ → ℂ) (rpow_neg_three_halves_eq_inv_sqrt_cube (by positivity))
  · have hnotle : ¬ ‖k‖ ≤ Real.pi := fun hle => hlt (lt_of_le_of_ne hle hne)
    simp [hlt, hnotle]

/-- Exact operator equality between the working-unit Hamiltonian `pfWorkingHamiltonianIOfLam`
(`sharpCutoffData π`) and `fullHamiltonian bandCouplingData`. -/
theorem pfWorkingHamiltonianIOfLam_eq_band (lam e : ℝ) (hlam : 0 < lam) :
    pfWorkingHamiltonianIOfLam lam e hlam =
      fullHamiltonian bandCouplingData lam (-e) 1 hlam one_pos :=
  fullHamiltonian_congr_formFactor sharpCutoffFormFactor_pi_ae_eq_bandFormFactor
    lam (-e) 1 hlam one_pos

/-- Exact operator equality for `Statements.pfWorkingHamiltonianI`. -/
theorem pfWorkingHamiltonianI_eq_band (e Λ : ℝ) (hΛ : 0 < Λ) :
    pfWorkingHamiltonianI e Λ hΛ =
      fullHamiltonian bandCouplingData (Λ / Real.pi) (-e) 1 (div_pos hΛ Real.pi_pos) one_pos :=
  pfWorkingHamiltonianIOfLam_eq_band (Λ / Real.pi) e (div_pos hΛ Real.pi_pos)

/-- Helper: nontriviality of the full Pauli–Fierz Hilbert space `PFFullHilbert`. -/
lemma nontrivial_PFFullHilbert : Nontrivial PFFullHilbert := by
  let u : Vec3 → ℂ := fun x => (imsWindowScaled 3 1 x : ℂ)
  have hu_cd : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp (contDiff_imsWindowScaled 3 1)
  have hu_cs : HasCompactSupport u :=
    (hasCompactSupport_imsWindowScaled 3 one_pos).comp_left Complex.ofReal_zero
  have hu2 : MemLp u 2 (volume : Measure Vec3) := hu_cd.continuous.memLp_of_hasCompactSupport hu_cs
  let Φ : PFFullHilbert := lpSmulVec (hu2.toLp u) (vacuum (TransversePhotonSpace 3))
  refine ⟨⟨Φ, 0, fun h0 => ?_⟩⟩
  have hnorm : ‖Φ‖ ^ 2 = 1 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have hae : (fun x : Vec3 => ‖(Φ : Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2) =ᵐ[volume]
        fun x => (imsWindowScaled 3 1 x) ^ 2 := by
      filter_upwards [lpSmulVec_coeFn_ae (hu2.toLp u) (vacuum (TransversePhotonSpace 3)),
        hu2.coeFn_toLp] with x h1 h2
      rw [h1, h2, norm_smul, norm_vacuum, mul_one]
      simp [u, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, integral_imsWindowScaled_sq 3 one_pos]
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
  norm_num at hnorm

/-- Exact ground-state energy identification: `E0_working lam e = infSpectrum (fullHamiltonian bandCouplingData ...)`. -/
theorem E0_working_eq_band_infSpectrum (lam e : ℝ) (hlam : 0 < lam) :
    E0_working lam e =
      infSpectrum (fullHamiltonian bandCouplingData lam (-e) 1 hlam one_pos).toPMap := by
  have hE : E0_working lam e = infSpectrum (pfWorkingHamiltonianIOfLam lam e hlam).toPMap := by
    unfold E0_working E0_full pfWorkingHamiltonianIOfLam
    simp only [hlam, Real.pi_pos, and_self, ↓reduceDIte]
  rw [hE, pfWorkingHamiltonianIOfLam_eq_band lam e hlam]

/-- Exact quadratic-form infimum identification: `E0_working lam e = (fullForm bandCouplingData ...).formInf`. -/
theorem E0_working_eq_band_formInf (lam e : ℝ) (hlam : 0 < lam) :
    E0_working lam e =
      (fullForm bandCouplingData lam (-e) 1 hlam one_pos).formInf := by
  have : Nontrivial PFFullHilbert := nontrivial_PFFullHilbert
  rw [E0_working_eq_band_infSpectrum lam e hlam,
    (fullHamiltonian bandCouplingData lam (-e) 1 hlam one_pos).infSpectrum_eq_formInf
      (fullHamiltonian_bddBelow bandCouplingData lam (-e) 1 hlam one_pos),
    fullHamiltonian_form_eq bandCouplingData lam (-e) 1 hlam one_pos]

end SharpBandCoincidence

/-! ### 2. Exponential-Vector Smooth Tensor Core `expPhotonCore` & Form-Core Equivalence -/

section ExpTensorCore

/-- Exponential-vector photon core `span { expVec f | f ∈ D(photonEnergyOp 3) } ⊆ Fock3`. -/
def expPhotonCore : Submodule ℂ (FockSpace (TransversePhotonSpace 3)) :=
  Submodule.span ℂ {ψ | ∃ h : (photonEnergyOp 3).toPMap.domain, ψ = expVec (h : TransversePhotonSpace 3)}

/-- `tensorCore 3 expPhotonCore` is an operator core of `fullHamiltonian data c e κ hc hκ`. -/
theorem fullHamiltonian_hasCore_expPhotonCore (data : CouplingData 3) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).toPMap.HasCore (tensorCore 3 expPhotonCore) := by
  let H0 := freeCombinedOp 3 (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf 3)
  have hdom : (fullHamiltonian data c e κ hc hκ).toPMap.domain = H0.toPMap.domain :=
    (fullHamiltonian_domain_eq data c e κ hc hκ).trans
      (freeCombinedOp_domain_eq 3 (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
        (Hf_isSemiboundedBelow_zero 3)).symm
  exact (hasCore_iff_of_domain_eq (fullHamiltonian data c e κ hc hκ).isClosed H0.isClosed hdom _).mpr
    (freeCombinedOp_hasCore 3 (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero 3) (dGamma_hasCore_expVec (photonEnergyOp 3)))

/-- Any operator core `D` of a nonnegative self-adjoint operator `T` is a form core of `T.form`. -/
private lemma hasFormCore_of_hasCore_ims {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) {D : Submodule ℂ H} (hcore : T.toPMap.HasCore D) :
    (T.form ⟨0, h0⟩).HasFormCore D := by
  let q := T.form ⟨0, h0⟩
  have hγ : q.IsCoerciveShift 1 := fun Φ => by
    have hnn : 0 ≤ q.eval Φ := by
      simpa only [zero_mul] using selfAdjoint_form_eval_ge T h0 ⟨0, h0⟩ Φ
    linarith
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  have hle : D ≤ q.domain := hcore.1.trans (T.form_hasFormCore_domain ⟨0, h0⟩).le_domain
  refine ⟨hle, ?_⟩
  rw [Metric.dense_iff]
  intro Φ ε hε
  obtain ⟨Ψ, hΨ_dist, hΨ_dom⟩ := Metric.dense_iff.mp ((T.form_hasFormCore_domain ⟨0, h0⟩).2 1 hγ)
    Φ (ε / 2) (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hΨ_dist
  have hcl_T := T.isClosed.isClosable.leIsClosable
    (LinearPMap.domRestrict_le : T.toPMap.domRestrict D ≤ T.toPMap)
  have hmem_gr : (Ψ.val.1, T.toPMap ⟨Ψ.val.1, hΨ_dom⟩) ∈
      closure (((T.toPMap.domRestrict D).graph : Set _)) := by
    rw [← Submodule.topologicalClosure_coe, hcl_T.graph_closure_eq_closure_graph, hcore.2]
    exact T.toPMap.mem_graph ⟨Ψ.val.1, hΨ_dom⟩
  obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hmem_gr
  have hpn_spec : ∀ n, ∃ u : D, (p n).1 = u.1 ∧ (p n).2 = T.toPMap ⟨u.1, hcore.1 u.2⟩ := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, hw2⟩ := hm
    exact ⟨⟨w.1, w.2.1⟩, hw1.symm, hw2.symm⟩
  choose un hun1 hun2 using hpn_spec
  have h1_lim : Tendsto (fun n => (un n).1) atTop (𝓝 Ψ.val.1) :=
    (continuous_fst.continuousAt.tendsto.comp hp_lim).congr hun1
  have h2_lim : Tendsto (fun n => T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩) atTop
      (𝓝 (T.toPMap ⟨Ψ.val.1, hΨ_dom⟩)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_lim).congr hun2
  have hform_lim : Tendsto (fun n => (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ))
      atTop (𝓝 Ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) - Ψ‖ ^ 2 ≤
        ‖(un n).1 - Ψ.val.1‖ * ‖T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩‖ +
        ‖(un n).1 - Ψ.val.1‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
      let dn : T.toPMap.domain := ⟨(un n).1, hcore.1 (un n).2⟩ - ⟨Ψ.val.1, hΨ_dom⟩
      have hev : q.eval ⟨dn.1, q.domain.sub_mem (hle (un n).2) Ψ.val.2⟩ = (⟪dn.1, T.toPMap dn⟫_ℂ).re :=
        T.form_eval_domain ⟨0, h0⟩ dn
      have hdn_eq : dn.1 = (un n).1 - Ψ.val.1 := rfl
      have hTdn_eq : T.toPMap dn = T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩ :=
        T.toPMap.map_sub _ _
      change q.eval ⟨dn.1, _⟩ + ‖dn.1‖ ^ 2 ≤ _
      rw [hev, hdn_eq, hTdn_eq]
      have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm
        ((un n).1 - Ψ.val.1) (T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩))
      linarith
    have hrhs : Tendsto (fun n => ‖(un n).1 - Ψ.val.1‖ *
        ‖T.toPMap ⟨(un n).1, hcore.1 (un n).2⟩ - T.toPMap ⟨Ψ.val.1, hΨ_dom⟩‖ +
        ‖(un n).1 - Ψ.val.1‖ ^ 2) atTop (𝓝 0) := by
      have ha := tendsto_iff_norm_sub_tendsto_zero.mp h1_lim
      have hb := tendsto_iff_norm_sub_tendsto_zero.mp h2_lim
      simpa using (ha.mul hb).add (ha.pow 2)
    have hsq0 : Tendsto (fun n => ‖(⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) - Ψ‖ ^ 2)
        atTop (𝓝 0) := squeeze_zero (fun _ => sq_nonneg _) hbound hrhs
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hform_lim (ε / 2) (by linarith)).exists
  refine ⟨⟨⟨(un n).1, hle (un n).2⟩⟩, ?_, (un n).2⟩
  rw [Metric.mem_ball]
  calc dist (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) Φ
      ≤ dist (⟨⟨(un n).1, hle (un n).2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) Ψ + dist Ψ Φ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn (by rwa [dist_eq_norm])
    _ = ε := add_halves ε

/-- `tensorCore 3 expPhotonCore` is a form core of `fullForm data c e κ hc hκ`. -/
theorem fullForm_hasFormCore_expPhotonCore (data : CouplingData 3) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullForm data c e κ hc hκ).HasFormCore (tensorCore 3 expPhotonCore) := by
  have h := hasFormCore_of_hasCore_ims (fullHamiltonian data c e κ hc hκ)
    (fullHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ)
    (fullHamiltonian_hasCore_expPhotonCore data c e κ hc hκ)
  rwa [fullHamiltonian_form_eq data c e κ hc hκ] at h

/-- `tensorCore 3 expPhotonCore` is dense in `PFFullHilbert = L²(ℝ³; Fock3)`. -/
theorem dense_tensorCore_expPhotonCore :
    Dense (tensorCore 3 expPhotonCore : Set PFFullHilbert) := by
  let T := fullHamiltonian bandCouplingData 1 0 1 one_pos one_pos
  have hcore := fullHamiltonian_hasCore_expPhotonCore bandCouplingData 1 0 1 one_pos one_pos
  have hD_sub : (T.toPMap.domain : Set PFFullHilbert) ⊆
      closure (tensorCore 3 expPhotonCore : Set PFFullHilbert) := by
    intro x hx
    have hcl_T := T.isClosed.isClosable.leIsClosable
      (LinearPMap.domRestrict_le : T.toPMap.domRestrict (tensorCore 3 expPhotonCore) ≤ T.toPMap)
    have hmem_gr : (x, T.toPMap ⟨x, hx⟩) ∈
        closure (((T.toPMap.domRestrict (tensorCore 3 expPhotonCore)).graph : Set _)) := by
      rw [← Submodule.topologicalClosure_coe, hcl_T.graph_closure_eq_closure_graph, hcore.2]
      exact T.toPMap.mem_graph ⟨x, hx⟩
    obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hmem_gr
    refine mem_closure_of_tendsto (continuous_fst.continuousAt.tendsto.comp hp_lim)
      (Eventually.of_forall fun n => ?_)
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, _⟩ := hm
    change (p n).1 ∈ (tensorCore 3 expPhotonCore : Set PFFullHilbert)
    rw [← hw1]
    exact w.2.1
  intro x
  have hTd : Dense (T.toPMap.domain : Set PFFullHilbert) := T.isSelfAdjoint.dense_domain
  exact closure_minimal hD_sub isClosed_closure (hTd x)

/-- Private helper: `L²(ℝ³; ℂ)` class of a compactly supported `C¹` function. -/
private def smoothToLp (u : Vec3 → ℂ) (hu_cd : ContDiff ℝ 1 u) (hu_cs : HasCompactSupport u) :
    Lp ℂ 2 (volume : Measure Vec3) :=
  (hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).toLp u

/-- Private helper: `expVec f ∈ (Hf 3).toPMap.domain` typed directly for `Hf 3`. -/
private lemma expVec_mem_Hf3 (f : (photonEnergyOp 3).toPMap.domain) :
    expVec (f : TransversePhotonSpace 3) ∈ (Hf 3).toPMap.domain :=
  expVec_mem_dGamma (photonEnergyOp 3) f

/-- Private helper: `expVec f ∈ (fieldOp u).domain` typed directly for `fieldOp u`. -/
private lemma expVec_mem_fieldOp_domain (u f : TransversePhotonSpace 3) :
    expVec f ∈ (fieldOp u).domain :=
  expVec_mem_createDomain u f

/-- Finite algebraic exponential-vector tensor sum
`∑_{k : Fin N} lpSmulVec (toLp (u k)) (expVec (f k)) ∈ L²(ℝ³; Fock3)`. -/
def expTensorSum {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) : PFFullHilbert :=
  ∑ k : Fin N,
    lpSmulVec (smoothToLp (u k) (hu_cd k) (hu_cs k))
      (expVec (f k : TransversePhotonSpace 3))

/-- Every element of `tensorCore 3 expPhotonCore` admits an explicit finite `expTensorSum`
representation with `C_c^∞` scalar coefficients and `f k ∈ D(photonEnergyOp 3)`. -/
lemma mem_tensorCore_expPhotonCore_exists_sum {Ψ : PFFullHilbert}
    (hΨ : Ψ ∈ tensorCore 3 expPhotonCore) :
    ∃ (N : ℕ) (u : Fin N → (Vec3 → ℂ))
      (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
      (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
      (f : Fin N → (photonEnergyOp 3).toPMap.domain),
      Ψ = expTensorSum u hu_cd hu_cs f := by
  let P : PFFullHilbert → Prop := fun Φ =>
    ∃ (N : ℕ) (u : Fin N → (Vec3 → ℂ))
      (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
      (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
      (f : Fin N → (photonEnergyOp 3).toPMap.domain),
      Φ = expTensorSum u hu_cd hu_cs f
  have hP_zero : P 0 := ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
    fun k => Fin.elim0 k, by simp [expTensorSum]⟩
  have hP_add : ∀ {Φ₁ Φ₂}, P Φ₁ → P Φ₂ → P (Φ₁ + Φ₂) := by
    rintro _ _ ⟨N₁, u₁, hcd₁, hcs₁, f₁, rfl⟩ ⟨N₂, u₂, hcd₂, hcs₂, f₂, rfl⟩
    let u : Fin (N₁ + N₂) → (Vec3 → ℂ) := fun k =>
      Sum.elim u₁ u₂ (finSumFinEquiv.symm k)
    let f : Fin (N₁ + N₂) → (photonEnergyOp 3).toPMap.domain := fun k =>
      Sum.elim f₁ f₂ (finSumFinEquiv.symm k)
    have hcd : ∀ k, ContDiff ℝ 1 (u k) := fun k => by
      cases h : finSumFinEquiv.symm k with
      | inl i => simpa [u, h] using hcd₁ i
      | inr j => simpa [u, h] using hcd₂ j
    have hcs : ∀ k, HasCompactSupport (u k) := fun k => by
      cases h : finSumFinEquiv.symm k with
      | inl i => simpa [u, h] using hcs₁ i
      | inr j => simpa [u, h] using hcs₂ j
    refine ⟨N₁ + N₂, u, hcd, hcs, f, ?_⟩
    unfold expTensorSum
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hu_eq : u (finSumFinEquiv (Sum.inl i)) = u₁ i := by simp [u]
      have hf_eq : f (finSumFinEquiv (Sum.inl i)) = f₁ i := by simp [f]
      congr 1
      · apply Lp.ext
        filter_upwards [((hcd (finSumFinEquiv (Sum.inl i))).continuous.memLp_of_hasCompactSupport
            (hcs (finSumFinEquiv (Sum.inl i)))).coeFn_toLp,
          ((hcd₁ i).continuous.memLp_of_hasCompactSupport (hcs₁ i)).coeFn_toLp] with x h1 h2
        unfold smoothToLp
        rw [h1, h2, hu_eq]
      · rw [hf_eq]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hu_eq : u (finSumFinEquiv (Sum.inr j)) = u₂ j := by simp [u]
      have hf_eq : f (finSumFinEquiv (Sum.inr j)) = f₂ j := by simp [f]
      congr 1
      · apply Lp.ext
        filter_upwards [((hcd (finSumFinEquiv (Sum.inr j))).continuous.memLp_of_hasCompactSupport
            (hcs (finSumFinEquiv (Sum.inr j)))).coeFn_toLp,
          ((hcd₂ j).continuous.memLp_of_hasCompactSupport (hcs₂ j)).coeFn_toLp] with x h1 h2
        unfold smoothToLp
        rw [h1, h2, hu_eq]
      · rw [hf_eq]
  have hP_smul : ∀ (a : ℂ) {Φ}, P Φ → P (a • Φ) := by
    rintro a _ ⟨N, u, hcd, hcs, f, rfl⟩
    refine ⟨N, fun k x => a * u k x, fun k => contDiff_const.mul (hcd k),
      fun k => (hcs k).mul_left, f, ?_⟩
    unfold expTensorSum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← lpSmulVec_smul_left]
    congr 1
  refine Submodule.span_induction (p := fun Φ _ => P Φ) ?_ hP_zero (fun _ _ _ _ => hP_add)
    (fun a _ _ => hP_smul a) hΨ
  rintro _ ⟨⟨φ, u, hu_cd, hu_cs, rfl⟩, ⟨v, hv⟩, rfl⟩
  have hu1 : ContDiff ℝ 1 u := hu_cd.of_le (by simp)
  change P (lpSmulVec (smoothToLp u hu1 hu_cs) v)
  refine Submodule.span_induction
    (p := fun w _ => P (lpSmulVec (smoothToLp u hu1 hu_cs) w))
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨h, rfl⟩
    refine ⟨1, fun _ => u, fun _ => hu1, fun _ => hu_cs, fun _ => h, ?_⟩
    simp [expTensorSum]
  · rw [lpSmulVec_zero_right]; exact hP_zero
  · intro w₁ w₂ _ _ h1 h2
    rw [lpSmulVec_add_right]; exact hP_add h1 h2
  · intro a w _ hw
    rw [lpSmulVec_smul_right]; exact hP_smul a hw

/-- A form lower bound `c * ‖x‖² ≤ q.eval x` on a dense form core `S` implies `c ≤ q.formInf`. -/
lemma le_formInf_of_hasFormCore {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {q : SemiboundedForm H} {S : Submodule ℂ H}
    (hcore : q.HasFormCore S) (hDS : Dense (S : Set H)) {c : ℝ}
    (hbound : ∀ x : S, c * ‖(x : H)‖ ^ 2 ≤ q.eval ⟨x.1, hcore.1 x.2⟩) :
    c ≤ q.formInf := by
  rw [SemiboundedForm.formInf_eq_of_hasFormCore hcore hDS]
  have hne : {r : ℝ | ∃ x : (q.domRestrict S).domain, ‖(x : H)‖ = 1 ∧ r = (q.domRestrict S).eval x}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hmem := hDS v
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨u, hu, huv⟩ := hmem ‖v‖ (norm_pos_iff.mpr hv)
    have hu0 : u ≠ 0 := fun h0 => lt_irrefl ‖v‖ (by simp [h0] at huv)
    let x : (q.domRestrict S).domain := ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, (q.domRestrict S).domain.smul_mem _ ⟨hu, hcore.1 hu⟩⟩
    have hx1 : ‖(x : H)‖ = 1 := by
      change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    exact ⟨(q.domRestrict S).eval x, x, hx1, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨x, hx1, rfl⟩
  have hb := hbound ⟨x.1, x.2.1⟩
  rw [hx1, one_pow, mul_one] at hb
  exact hb

end ExpTensorCore

/-! ### 3. Fock-Band Factorization, Phase-Shift Covariance, and Pointwise Action on `expTensorSum` -/

section PointwiseExpTensor

/-- `phaseShiftUnitary y` preserves `D(photonEnergyOp 3)`. -/
lemma phaseShiftUnitary_mem_photonEnergyOp_domain (y : Vec3) {f : TransversePhotonSpace 3}
    (hf : f ∈ (photonEnergyOp 3).toPMap.domain) :
    phaseShiftUnitary y f ∈ (photonEnergyOp 3).toPMap.domain := by
  have hmem : phaseShiftUnitary y f ∈
      (SelfAdjointOperator.conjUnitary (phaseShiftUnitary y) (photonEnergyOp 3)).toPMap.domain :=
    conjUnitary_mem (phaseShiftUnitary y) (photonEnergyOp 3).toPMap hf
  rwa [photonEnergyOp, transverseMultOp_phaseShiftUnitary y continuous_norm.measurable] at hmem

/-- `secondQuantUnitary (phaseShiftUnitary y)` commutes with `Hf 3` on `D(Hf 3)`. -/
lemma secondQuantUnitary_phaseShift_Hf (y : Vec3) (v : (Hf 3).toPMap.domain) :
    ∃ hdom : secondQuantUnitary (phaseShiftUnitary y) v.1 ∈ (Hf 3).toPMap.domain,
      (Hf 3).toPMap ⟨secondQuantUnitary (phaseShiftUnitary y) v.1, hdom⟩ =
        secondQuantUnitary (phaseShiftUnitary y) ((Hf 3).toPMap v) := by
  let U := secondQuantUnitary (phaseShiftUnitary y)
  have hconj := Hf_phaseShiftUnitary y
  have hmem_c : U v.1 ∈ ((Hf 3).toPMap.conjUnitary U).domain :=
    conjUnitary_mem U (Hf 3).toPMap v.2
  have hdom : U v.1 ∈ (Hf 3).toPMap.domain := by
    change U v.1 ∈ (SelfAdjointOperator.conjUnitary U (Hf 3)).toPMap.domain at hmem_c
    rwa [hconj] at hmem_c
  refine ⟨hdom, ?_⟩
  have hcongr : ∀ {A B : FockSpace (TransversePhotonSpace 3) →ₗ.[ℂ] FockSpace (TransversePhotonSpace 3)}
      (_ : A = B) {x : FockSpace (TransversePhotonSpace 3)} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain),
      A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by rintro _ _ rfl _ _ _; rfl
  have happ : (Hf 3).toPMap ⟨U v.1, hdom⟩ = ((Hf 3).toPMap.conjUnitary U) ⟨U v.1, hmem_c⟩ :=
    hcongr (congrArg SelfAdjointOperator.toPMap hconj).symm hdom hmem_c
  rw [happ, conjUnitary_apply U (Hf 3).toPMap v]

/-- Exact Fock-band factorization of an exponential vector into a single pure tensor! -/
lemma fockBandSplitEquiv_symm_tmul_expVec (f : TransversePhotonSpace 3) :
    fockBandSplitEquiv.symm
        (tmulHilbert (expVec (transverseSplitEquiv f).ofLp.1)
          (expVec (transverseSplitEquiv f).ofLp.2)) =
      expVec f := by
  apply fockBandSplitEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  unfold fockBandSplitEquiv
  simp only [LinearIsometryEquiv.trans_apply, expVec_apply_secondQuantUnitary]
  exact (fockProdEquiv_expVec (transverseSplitEquiv f).ofLp.1 (transverseSplitEquiv f).ofLp.2).symm

/-- `a.e.` pointwise formula for `expTensorSum`. -/
lemma expTensorSum_coeFn_ae {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    (expTensorSum u hu_cd hu_cs f : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
      fun x => ∑ k : Fin N, u k x • expVec (f k : TransversePhotonSpace 3) := by
  unfold expTensorSum
  have hterm : ∀ k : Fin N,
      (lpSmulVec (smoothToLp (u k) (hu_cd k) (hu_cs k))
          (expVec (f k : TransversePhotonSpace 3)) : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
        fun x => u k x • expVec (f k : TransversePhotonSpace 3) := fun k => by
    filter_upwards [lpSmulVec_coeFn_ae (smoothToLp (u k) (hu_cd k) (hu_cs k))
        (expVec (f k : TransversePhotonSpace 3)),
      ((hu_cd k).continuous.memLp_of_hasCompactSupport (hu_cs k)).coeFn_toLp] with x h1 h2
    rw [h1]
    change (smoothToLp (u k) (hu_cd k) (hu_cs k) : Vec3 → ℂ) x • _ = _
    unfold smoothToLp
    rw [h2]
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin N =>
    lpSmulVec (smoothToLp (u k) (hu_cd k) (hu_cs k))
      (expVec (f k : TransversePhotonSpace 3)))
  filter_upwards [hsum, ae_all_iff.mpr hterm] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- Every `expTensorSum` belongs to `fullFormDomain 3` and `(HfTensor 3).toPMap.domain`. -/
lemma expTensorSum_mem_domains {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    expTensorSum u hu_cd hu_cs f ∈ fullFormDomain 3 ∧
    expTensorSum u hu_cd hu_cs f ∈ (HfTensor 3).toPMap.domain := by
  have hHf : expTensorSum u hu_cd hu_cs f ∈ (HfTensor 3).toPMap.domain := by
    unfold expTensorSum
    refine Submodule.sum_mem _ fun k _ => ?_
    exact (liftConstOp_apply_lpSmulVec (Hf 3)
      (smoothToLp (u k) (hu_cd k) (hu_cs k))
      ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩).1
  have hMom : ∀ μ : Fin 3, expTensorSum u hu_cd hu_cs f ∈ (momOpTensor 3 μ).toPMap.domain := fun μ => by
    unfold expTensorSum
    refine Submodule.sum_mem _ fun k _ => ?_
    exact (momOpVec_apply_lpSmulVec (hu_cd k) (hu_cs k) μ (expVec (f k : TransversePhotonSpace 3))).1
  have hHf_form : expTensorSum u hu_cd hu_cs f ∈ ((HfTensor 3).form (HfTensor_bddBelow 3)).domain :=
    ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain hHf
  exact ⟨⟨(Submodule.mem_iInf _).mpr hMom, hHf_form⟩, hHf⟩

/-- Explicit `a.e.` pointwise action of `fullKinMap data e μ` on `expTensorSum`. -/
lemma fullKinMap_expTensorSum_coeFn_ae (data : CouplingData 3) (e : ℝ) (μ : Fin 3) {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    (fullKinMap data e μ ⟨expTensorSum u hu_cd hu_cs f,
        (expTensorSum_mem_domains u hu_cd hu_cs f).1⟩ :
        Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
      fun x => ∑ k : Fin N,
        ((-Complex.I * fderiv ℝ (u k) x (stdBasis μ)) • expVec (f k : TransversePhotonSpace 3) -
          (e : ℂ) • (u k x • fieldOp (couplingVec data x μ)
            ⟨expVec (f k : TransversePhotonSpace 3),
              expVec_mem_fieldOp_domain _ _⟩)) := by
  let term : Fin N → PFFullHilbert := fun k =>
    lpSmulVec (smoothToLp (u k) (hu_cd k) (hu_cs k))
      (expVec (f k : TransversePhotonSpace 3))
  have hterm_dom : ∀ k : Fin N, term k ∈ fullFormDomain 3 := fun k => by
    have hHf := (liftConstOp_apply_lpSmulVec (Hf 3)
      (smoothToLp (u k) (hu_cd k) (hu_cs k))
      ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩).1
    exact ⟨(Submodule.mem_iInf _).mpr fun ν =>
        (momOpVec_apply_lpSmulVec (hu_cd k) (hu_cs k) ν _).1,
      ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain hHf⟩
  have hkin_sum : fullKinMap data e μ ⟨expTensorSum u hu_cd hu_cs f,
        (expTensorSum_mem_domains u hu_cd hu_cs f).1⟩ =
      ∑ k : Fin N, fullKinMap data e μ ⟨term k, hterm_dom k⟩ := by
    have hsub : (⟨expTensorSum u hu_cd hu_cs f, (expTensorSum_mem_domains u hu_cd hu_cs f).1⟩ :
        fullFormDomain 3) = ∑ k : Fin N, ⟨term k, hterm_dom k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hsub, map_sum]
  have hterm_ae : ∀ k : Fin N,
      (fullKinMap data e μ ⟨term k, hterm_dom k⟩ : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
        fun x =>
          (-Complex.I * fderiv ℝ (u k) x (stdBasis μ)) • expVec (f k : TransversePhotonSpace 3) -
          (e : ℂ) • (u k x • fieldOp (couplingVec data x μ)
            ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_fieldOp_domain _ _⟩) := fun k => by
    rw [fullKinMap_apply]
    have hmom_spec := momOpVec_apply_lpSmulVec (hu_cd k) (hu_cs k) μ
      (expVec (f k : TransversePhotonSpace 3))
    let hdu2 : MemLp (fun x => (-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)) 2 (volume : Measure Vec3) :=
      ((((hu_cd k).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (((hu_cs k).fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp))).const_mul (-Complex.I)
    have hmom_eq : (momOpTensor 3 μ).toPMap ⟨term k, (Submodule.mem_iInf _).mp (hterm_dom k).1 μ⟩ =
        lpSmulVec (hdu2.toLp (fun x => (-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)))
          (expVec (f k : TransversePhotonSpace 3)) := hmom_spec.2
    have hHf_form : expVec (f k : TransversePhotonSpace 3) ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
      ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain (expVec_mem_Hf3 (f k))
    have hA_spec := fullFieldMultOp_lpSmulVec data μ
      (smoothToLp (u k) (hu_cd k) (hu_cs k))
      ⟨expVec (f k : TransversePhotonSpace 3), hHf_form⟩
    have hA_ae : (fullFieldMultOp data μ ⟨term k, (hterm_dom k).2⟩ :
          Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
        fun x => u k x • fieldOp (couplingVec data x μ)
          ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_fieldOp_domain _ _⟩ := by
      filter_upwards [hA_spec.2,
        ((hu_cd k).continuous.memLp_of_hasCompactSupport (hu_cs k)).coeFn_toLp] with x h1 h2
      rw [h1]
      change (smoothToLp (u k) (hu_cd k) (hu_cs k) : Vec3 → ℂ) x • _ = _
      unfold smoothToLp
      rw [h2]
    filter_upwards [Lp.coeFn_sub
        ((momOpTensor 3 μ).toPMap ⟨term k, (Submodule.mem_iInf _).mp (hterm_dom k).1 μ⟩)
        ((e : ℂ) • fullFieldMultOp data μ ⟨term k, (hterm_dom k).2⟩),
      Lp.coeFn_smul (e : ℂ) (fullFieldMultOp data μ ⟨term k, (hterm_dom k).2⟩),
      EventuallyEq.of_eq (congrArg (fun z : PFFullHilbert => (z : Vec3 → FockSpace (TransversePhotonSpace 3))) hmom_eq),
      lpSmulVec_coeFn_ae (hdu2.toLp (fun x => (-Complex.I) * fderiv ℝ (u k) x (stdBasis μ)))
        (expVec (f k : TransversePhotonSpace 3)),
      hdu2.coeFn_toLp,
      hA_ae] with x hsub hsm hmom1 hmom2 hmom3 hA
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hmom1, hmom2, hmom3, hA]
  rw [hkin_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin N => fullKinMap data e μ ⟨term k, hterm_dom k⟩),
    ae_all_iff.mpr hterm_ae] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- Explicit `a.e.` pointwise action of `HfTensor 3` on `expTensorSum`. -/
private lemma HfTensor_apply_expTensorSum_coeFn_ae {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    ((HfTensor 3).toPMap ⟨expTensorSum u hu_cd hu_cs f,
        (expTensorSum_mem_domains u hu_cd hu_cs f).2⟩ :
        Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
      fun x => ∑ k : Fin N, u k x • (Hf 3).toPMap
        ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩ := by
  let term : Fin N → PFFullHilbert := fun k =>
    lpSmulVec (smoothToLp (u k) (hu_cd k) (hu_cs k))
      (expVec (f k : TransversePhotonSpace 3))
  have hdom_k : ∀ k : Fin N, term k ∈ (HfTensor 3).toPMap.domain := fun k =>
    (liftConstOp_apply_lpSmulVec (Hf 3)
      (smoothToLp (u k) (hu_cd k) (hu_cs k))
      ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩).1
  have hsum : (HfTensor 3).toPMap ⟨expTensorSum u hu_cd hu_cs f,
        (expTensorSum_mem_domains u hu_cd hu_cs f).2⟩ =
      ∑ k : Fin N, (HfTensor 3).toPMap ⟨term k, hdom_k k⟩ := by
    have hsub : (⟨expTensorSum u hu_cd hu_cs f,
        (expTensorSum_mem_domains u hu_cd hu_cs f).2⟩ : (HfTensor 3).toPMap.domain) =
        ∑ k : Fin N, ⟨term k, hdom_k k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hsub]
    exact map_sum (HfTensor 3).toPMap.toFun _ _
  have hterm_ae : ∀ k : Fin N,
      ((HfTensor 3).toPMap ⟨term k, hdom_k k⟩ : Vec3 → FockSpace (TransversePhotonSpace 3)) =ᵐ[volume]
        fun x => u k x • (Hf 3).toPMap
          ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩ := fun k => by
    have hact' : (HfTensor 3).toPMap ⟨term k, hdom_k k⟩ =
        lpSmulVec (smoothToLp (u k) (hu_cd k) (hu_cs k))
          ((Hf 3).toPMap ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩) :=
      (liftConstOp_apply_lpSmulVec (Hf 3)
        (smoothToLp (u k) (hu_cd k) (hu_cs k))
        ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩).2
    filter_upwards [EventuallyEq.of_eq (congrArg (fun z : PFFullHilbert =>
        (z : Vec3 → FockSpace (TransversePhotonSpace 3))) hact'),
      lpSmulVec_coeFn_ae (smoothToLp (u k) (hu_cd k) (hu_cs k))
        ((Hf 3).toPMap ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩),
      ((hu_cd k).continuous.memLp_of_hasCompactSupport (hu_cs k)).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2]
    change (smoothToLp (u k) (hu_cd k) (hu_cs k) : Vec3 → ℂ) x • _ = _
    unfold smoothToLp
    rw [h3]
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin N => (HfTensor 3).toPMap ⟨term k, hdom_k k⟩),
    ae_all_iff.mpr hterm_ae] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- Exact integral formula for `((HfTensor 3).form _).eval` on `expTensorSum`. -/
lemma HfTensor_form_eval_expTensorSum {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨expTensorSum u hu_cd hu_cs f, (expTensorSum_mem_domains u hu_cd hu_cs f).1.2⟩ =
      ∫ x : Vec3,
        (⟪∑ k : Fin N, u k x • expVec (f k : TransversePhotonSpace 3),
          ∑ k : Fin N, u k x • (Hf 3).toPMap
            ⟨expVec (f k : TransversePhotonSpace 3),
              expVec_mem_Hf3 (f k)⟩⟫_ℂ).re := by
  have hHf_dom := (expTensorSum_mem_domains u hu_cd hu_cs f).2
  rw [(HfTensor 3).form_eval_domain (HfTensor_bddBelow 3) ⟨expTensorSum u hu_cd hu_cs f, hHf_dom⟩]
  rw [L2.inner_def (𝕜 := ℂ)]
  have hint_in : Integrable (fun x : Vec3 =>
      ⟪(expTensorSum u hu_cd hu_cs f : Vec3 → FockSpace (TransversePhotonSpace 3)) x,
        ((HfTensor 3).toPMap ⟨expTensorSum u hu_cd hu_cs f, hHf_dom⟩ :
          Vec3 → FockSpace (TransversePhotonSpace 3)) x⟫_ℂ) volume :=
    L2.integrable_inner (𝕜 := ℂ) _ _
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_in]
  refine integral_congr_ae ?_
  filter_upwards [expTensorSum_coeFn_ae u hu_cd hu_cs f,
    HfTensor_apply_expTensorSum_coeFn_ae u hu_cd hu_cs f] with x h1 h2
  simp only [Complex.reCLM_apply, h1, h2]

end PointwiseExpTensor

/-! ### 4. Paper I, Lemma 8.2 (`lem:IMS`): Continuous IMS Localization Bridge -/

section Lemma82IMS

/-- Helper: support of `x ↦ (imsWindowScaled 3 n_e x : ℂ) * u (x + y)` lies inside
`closedCenteredCube n_e` whenever `n_e > 0`. -/
private lemma support_imsWindowScaled_mul_subset_cube {n_e : ℝ} (hn : 0 < n_e)
    (u : Vec3 → ℂ) (y : Vec3) :
    Function.support (fun x : Vec3 => (imsWindowScaled 3 n_e x : ℂ) * u (x + y)) ⊆
      closedCenteredCube n_e := by
  intro x hx
  have hj_ne : imsWindowScaled 3 n_e x ≠ 0 := by
    intro h0; exact hx (by simp [h0])
  have hmem_open := tsupport_imsWindowScaled_subset 3 hn (subset_closure hj_ne)
  rw [mem_closedCenteredCube_iff]
  intro r
  have hr : x r ∈ Set.Ioo ((0 : Vec3) r - n_e / 2) ((0 : Vec3) r + n_e / 2) := hmem_open r
  simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hr
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- Helper: `bandTensorState` formed from localized shifted exponential vectors agrees identically
with `expTensorSum`. -/
private lemma bandTensorState_eq_expTensorSum {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (hφ_cs : ∀ k : Fin N, HasCompactSupport (φ k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    bandTensorState φ hφ_cd hφ_supp
        (fun k => ⟨expVec (transverseSplitEquiv (f k).1).ofLp.1,
          expVec_mem_dGamma ballTransverseFreqOp ⟨_, Submodule.mem_top⟩⟩)
        (fun k => ⟨expVec (transverseSplitEquiv (f k).1).ofLp.2,
          expVec_mem_dGamma outerTransverseFreqOp
            ⟨_, (transverseSplitEquiv_photonEnergyOp_mem_iff (f k).1).mp (f k).2⟩⟩) =
      expTensorSum φ hφ_cd hφ_cs f := by
  unfold bandTensorState expTensorSum smoothToLp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fockBandSplitEquiv_symm_tmul_expVec (f k).1]

/-- Pointwise single-term kinetic covariance under simultaneous electron translation `x ↦ x + y`,
smooth cutoff multiplication `J(x)`, and photon phase shift `Γ(phaseShiftUnitary y)`. -/
private lemma expTensorTerm_shift_kin (data : CouplingData 3) (e : ℝ) (μ : Fin 3)
    (J : Vec3 → ℝ) (hJ : ContDiff ℝ 1 J)
    (u : Vec3 → ℂ) (hu : ContDiff ℝ 1 u)
    (f : TransversePhotonSpace 3) (y x : Vec3) :
    (-Complex.I * fderiv ℝ (fun z : Vec3 => (J z : ℂ) * u (z + y)) x (stdBasis μ)) •
        expVec (phaseShiftUnitary y f) -
      (e : ℂ) • (((J x : ℂ) * u (x + y)) •
        fieldOp (couplingVec data x μ)
          ⟨expVec (phaseShiftUnitary y f), expVec_mem_fieldOp_domain _ _⟩) =
    secondQuantUnitary (phaseShiftUnitary y)
      ((J x : ℂ) • ((-Complex.I * fderiv ℝ u (x + y) (stdBasis μ)) • expVec f -
        (e : ℂ) • (u (x + y) •
          fieldOp (couplingVec data (x + y) μ) ⟨expVec f, expVec_mem_fieldOp_domain _ _⟩)) +
      ((-Complex.I) * (fderiv ℝ J x (stdBasis μ) : ℂ)) • (u (x + y) • expVec f)) := by
  let U := secondQuantUnitary (phaseShiftUnitary y)
  have hderiv : fderiv ℝ (fun z : Vec3 => (J z : ℂ) * u (z + y)) x (stdBasis μ) =
      (fderiv ℝ J x (stdBasis μ) : ℂ) * u (x + y) +
        (J x : ℂ) * fderiv ℝ u (x + y) (stdBasis μ) := by
    have hdJ : HasFDerivAt (fun z : Vec3 => (J z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ J x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hJ.differentiable one_ne_zero x).hasFDerivAt
    have hdu : HasFDerivAt (fun z : Vec3 => u (z + y)) (fderiv ℝ u (x + y)) x := by
      have h1 := (hu.differentiable one_ne_zero (x + y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const y)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1
    have hmul := (hdJ.mul hdu).fderiv
    change fderiv ℝ ((fun z : Vec3 => (J z : ℂ)) * fun z => u (z + y)) x (stdBasis μ) = _
    rw [hmul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hfield : fieldOp (couplingVec data x μ)
        ⟨expVec (phaseShiftUnitary y f), expVec_mem_fieldOp_domain _ _⟩ =
      U (fieldOp (couplingVec data (x + y) μ) ⟨expVec f, expVec_mem_fieldOp_domain _ _⟩) := by
    have hcv : couplingVec data x μ = phaseShiftUnitary y (couplingVec data (x + y) μ) := by
      rw [phaseShiftUnitary_couplingVec, add_sub_cancel_right]
    have hexp_eq : expVec (phaseShiftUnitary y f) = U (expVec f) :=
      (expVec_apply_secondQuantUnitary (phaseShiftUnitary y) f).symm
    have hcongr : ∀ {u₁ u₂ : TransversePhotonSpace 3} (_ : u₁ = u₂)
        {v₁ v₂ : FockSpace (TransversePhotonSpace 3)} (_ : v₁ = v₂)
        (h₁ : v₁ ∈ (fieldOp u₁).domain) (h₂ : v₂ ∈ (fieldOp u₂).domain),
        fieldOp u₁ ⟨v₁, h₁⟩ = fieldOp u₂ ⟨v₂, h₂⟩ := by
      rintro _ _ rfl _ _ rfl _ _; rfl
    have hmem2 : U (expVec f) ∈ (fieldOp (phaseShiftUnitary y (couplingVec data (x + y) μ))).domain :=
      secondQuantUnitary_mem_createDomain (phaseShiftUnitary y) (couplingVec data (x + y) μ)
        (expVec_mem_createDomain (couplingVec data (x + y) μ) f)
    exact (hcongr hcv hexp_eq _ hmem2).trans
      (secondQuantUnitary_fieldOp (phaseShiftUnitary y) (couplingVec data (x + y) μ)
        ⟨expVec f, expVec_mem_createDomain (couplingVec data (x + y) μ) f⟩).symm
  let v1 : FockSpace (TransversePhotonSpace 3) := U (expVec f)
  let v2 : FockSpace (TransversePhotonSpace 3) :=
    U (fieldOp (couplingVec data (x + y) μ) ⟨expVec f, expVec_mem_fieldOp_domain _ _⟩)
  have hexp : expVec (phaseShiftUnitary y f) = v1 :=
    (expVec_apply_secondQuantUnitary (phaseShiftUnitary y) f).symm
  rw [hderiv, hfield, hexp]
  change (-Complex.I * ((fderiv ℝ J x (stdBasis μ) : ℂ) * u (x + y) +
      (J x : ℂ) * fderiv ℝ u (x + y) (stdBasis μ))) • v1 -
    (e : ℂ) • (((J x : ℂ) * u (x + y)) • v2) =
    U ((J x : ℂ) • ((-Complex.I * fderiv ℝ u (x + y) (stdBasis μ)) • expVec f -
      (e : ℂ) • (u (x + y) •
        fieldOp (couplingVec data (x + y) μ) ⟨expVec f, expVec_mem_fieldOp_domain _ _⟩)) +
    (-Complex.I * (fderiv ℝ J x (stdBasis μ) : ℂ)) • (u (x + y) • expVec f))
  rw [map_add, map_smul, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul]
  change (-Complex.I * ((fderiv ℝ J x (stdBasis μ) : ℂ) * u (x + y) +
      (J x : ℂ) * fderiv ℝ u (x + y) (stdBasis μ))) • v1 -
    (e : ℂ) • (((J x : ℂ) * u (x + y)) • v2) =
    (J x : ℂ) • ((-Complex.I * fderiv ℝ u (x + y) (stdBasis μ)) • v1 -
      (e : ℂ) • (u (x + y) • v2)) +
    (-Complex.I * (fderiv ℝ J x (stdBasis μ) : ℂ)) • (u (x + y) • v1)
  rw [mul_add, add_smul, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have hc1 : -Complex.I * ((fderiv ℝ J x (stdBasis μ) : ℂ) * u (x + y)) =
      -Complex.I * (fderiv ℝ J x (stdBasis μ) : ℂ) * u (x + y) := by ring
  have hc2 : -Complex.I * ((J x : ℂ) * fderiv ℝ u (x + y) (stdBasis μ)) =
      (J x : ℂ) * (-Complex.I * fderiv ℝ u (x + y) (stdBasis μ)) := by ring
  have hc3 : (e : ℂ) * ((J x : ℂ) * u (x + y)) = (J x : ℂ) * (e : ℂ) * u (x + y) := by ring
  rw [hc1, hc2, hc3]
  abel

/-- Localized IMS step for a single shift `y : Vec3` on an `expTensorSum`. -/
private lemma paperI_lemma_8_2_ims_expTensorSum_loc {n_e c κ : ℝ} (hn : 0 < n_e) (hc : 0 < c)
    (hκ : 0 < κ) (e E_loc : ℝ)
    (hbox : ∀ {N' : ℕ} (φ : Fin N' → (Vec3 → ℂ))
      (hφ_cd : ∀ k : Fin N', ContDiff ℝ 1 (φ k))
      (hφ_supp : ∀ k : Fin N', Function.support (φ k) ⊆ closedCenteredCube n_e)
      (F : Fin N' → (dGamma ballTransverseFreqOp).toPMap.domain)
      (G : Fin N' → (dGamma outerTransverseFreqOp).toPMap.domain),
      E_loc * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
        (fullForm bandCouplingData c e κ hc hκ).eval
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
              (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩)
    {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) (y : Vec3) :
    let ψ : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x =>
      ∑ k : Fin N, u k x • expVec (f k : TransversePhotonSpace 3)
    let K : Vec3 → Fin 3 → FockSpace (TransversePhotonSpace 3) := fun x μ =>
      ∑ k : Fin N,
        ((-Complex.I * fderiv ℝ (u k) x (stdBasis μ)) • expVec (f k : TransversePhotonSpace 3) -
          (e : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
            ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_fieldOp_domain _ _⟩))
    let hfun : Vec3 → ℝ := fun x =>
      κ ^ 2 * (⟪ψ x, ∑ k : Fin N, u k x • (Hf 3).toPMap
        ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩⟫_ℂ).re
    E_loc * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖ψ x‖ ^ 2) ≤
      (c / 2) * (∫ x : Vec3, ∑ μ : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K x μ +
          ((-Complex.I) * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis μ) : ℂ)) • ψ x‖ ^ 2) +
      ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * hfun x := by
  intro ψ K hfun
  let J : Vec3 → ℝ := imsWindowScaled 3 n_e
  have hJ_cd : ContDiff ℝ 1 J := (contDiff_imsWindowScaled 3 n_e).of_le (by simp)
  let φ_y : Fin N → (Vec3 → ℂ) := fun k x => (J x : ℂ) * u k (x + y)
  have hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ_y k) := fun k =>
    (Complex.ofRealCLM.contDiff.comp hJ_cd).mul ((hu_cd k).comp (contDiff_id.add contDiff_const))
  have hφ_supp : ∀ k : Fin N, Function.support (φ_y k) ⊆ closedCenteredCube n_e := fun k =>
    support_imsWindowScaled_mul_subset_cube hn (u k) y
  have hφ_cs : ∀ k : Fin N, HasCompactSupport (φ_y k) := fun k =>
    (isCompact_closedCenteredCube n_e).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (hφ_supp k) (isCompact_closedCenteredCube n_e).isClosed)
  let U_y := secondQuantUnitary (phaseShiftUnitary y)
  let f_y : Fin N → (photonEnergyOp 3).toPMap.domain := fun k =>
    ⟨phaseShiftUnitary y (f k).1, phaseShiftUnitary_mem_photonEnergyOp_domain y (f k).2⟩
  let F_y : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain := fun k =>
    ⟨expVec (transverseSplitEquiv (f_y k).1).ofLp.1,
      expVec_mem_dGamma ballTransverseFreqOp ⟨_, Submodule.mem_top⟩⟩
  let G_y : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain := fun k =>
    ⟨expVec (transverseSplitEquiv (f_y k).1).ofLp.2,
      expVec_mem_dGamma outerTransverseFreqOp
        ⟨_, (transverseSplitEquiv_photonEnergyOp_mem_iff (f_y k).1).mp (f_y k).2⟩⟩
  have hbox_y := hbox φ_y hφ_cd hφ_supp F_y G_y
  have hstate_eq : bandTensorState φ_y hφ_cd hφ_supp F_y G_y = expTensorSum φ_y hφ_cd hφ_cs f_y :=
    bandTensorState_eq_expTensorSum φ_y hφ_cd hφ_supp hφ_cs f_y
  let Ψ_y := expTensorSum φ_y hφ_cd hφ_cs f_y
  have hbox_y' : E_loc * ‖Ψ_y‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨Ψ_y, ⟨(expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1,
          (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1.2⟩⟩ := by
    have hcongr : ∀ {x₁ x₂ : PFFullHilbert} (_ : x₁ = x₂)
        (h₁ : x₁ ∈ (fullForm bandCouplingData c e κ hc hκ).domain)
        (h₂ : x₂ ∈ (fullForm bandCouplingData c e κ hc hκ).domain),
        (fullForm bandCouplingData c e κ hc hκ).eval ⟨x₁, h₁⟩ =
          (fullForm bandCouplingData c e κ hc hκ).eval ⟨x₂, h₂⟩ := by
      rintro _ _ rfl _ _; rfl
    calc E_loc * ‖Ψ_y‖ ^ 2
        = E_loc * ‖bandTensorState φ_y hφ_cd hφ_supp F_y G_y‖ ^ 2 := by rw [hstate_eq]
      _ ≤ (fullForm bandCouplingData c e κ hc hκ).eval
            ⟨bandTensorState φ_y hφ_cd hφ_supp F_y G_y,
              ⟨bandTensorState_mem_fullFormDomain φ_y hφ_cd hφ_supp F_y G_y,
                (bandTensorState_mem_fullFormDomain φ_y hφ_cd hφ_supp F_y G_y).2⟩⟩ := hbox_y
      _ = (fullForm bandCouplingData c e κ hc hκ).eval
            ⟨Ψ_y, ⟨(expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1,
              (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1.2⟩⟩ := hcongr hstate_eq _ _
  rw [fullForm_eval] at hbox_y'
  dsimp only at hbox_y'
  -- Identity 1: `‖Ψ_y‖² = ∫ x, J(x - y)² * ‖ψ x‖²`
  have hnorm_y : ‖Ψ_y‖ ^ 2 = ∫ x : Vec3, (J (x - y)) ^ 2 * ‖ψ x‖ ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    have hae : (fun x : Vec3 => ‖(Ψ_y : Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2) =ᵐ[volume]
        fun x => (J x) ^ 2 * ‖ψ (x + y)‖ ^ 2 := by
      filter_upwards [expTensorSum_coeFn_ae φ_y hφ_cd hφ_cs f_y] with x hx
      rw [hx]
      have hsum_U : ∑ k : Fin N, φ_y k x • expVec (f_y k : TransversePhotonSpace 3) =
          (J x : ℂ) • U_y (ψ (x + y)) := by
        dsimp only [φ_y, ψ, U_y, f_y]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, expVec_apply_secondQuantUnitary, smul_smul]
      rw [hsum_U, norm_smul, U_y.norm_map, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure Vec3))
      (fun z : Vec3 => (J (z - y)) ^ 2 * ‖ψ z‖ ^ 2) y
    simpa only [add_sub_cancel_right] using hshift
  -- Identity 2: `∑ μ, ‖fullKinMap ... μ Ψ_y‖² = ∫ x, ∑ μ, ‖J(x-y) K x μ + (-I ∂_μ J(x-y)) ψ x‖²`
  have hkin_y : ∑ μ : Fin 3, ‖fullKinMap bandCouplingData e μ
        ⟨Ψ_y, (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1⟩‖ ^ 2 =
      ∫ x : Vec3, ∑ μ : Fin 3,
        ‖(J (x - y) : ℂ) • K x μ +
          ((-Complex.I) * (fderiv ℝ J (x - y) (stdBasis μ) : ℂ)) • ψ x‖ ^ 2 := by
    have hae_kin : ∀ μ : Fin 3,
        (fun x : Vec3 => ‖(fullKinMap bandCouplingData e μ
              ⟨Ψ_y, (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1⟩ :
              Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2) =ᵐ[volume]
          fun x => ‖(J x : ℂ) • K (x + y) μ +
            ((-Complex.I) * (fderiv ℝ J x (stdBasis μ) : ℂ)) • ψ (x + y)‖ ^ 2 := fun μ => by
      filter_upwards [fullKinMap_expTensorSum_coeFn_ae bandCouplingData e μ φ_y hφ_cd hφ_cs f_y] with x hx
      rw [hx]
      have hvec : ∑ k : Fin N,
            ((-Complex.I * fderiv ℝ (φ_y k) x (stdBasis μ)) • expVec (f_y k).1 -
              (e : ℂ) • (φ_y k x • fieldOp (couplingVec bandCouplingData x μ)
                ⟨expVec (f_y k).1, expVec_mem_fieldOp_domain _ _⟩)) =
          U_y ((J x : ℂ) • K (x + y) μ +
            ((-Complex.I) * (fderiv ℝ J x (stdBasis μ) : ℂ)) • ψ (x + y)) := by
        dsimp only [K, ψ]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
        refine Finset.sum_congr rfl fun k _ =>
          expTensorTerm_shift_kin bandCouplingData e μ J hJ_cd (u k) (hu_cd k) (f k).1 y x
      rw [hvec, U_y.norm_map]
    have hcoord : ∀ μ : Fin 3,
        ‖fullKinMap bandCouplingData e μ
            ⟨Ψ_y, (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1⟩‖ ^ 2 =
          ∫ x : Vec3, ‖(J (x - y) : ℂ) • K x μ +
            ((-Complex.I) * (fderiv ℝ J (x - y) (stdBasis μ) : ℂ)) • ψ x‖ ^ 2 := fun μ => by
      rw [DirectIntegral.norm_sq_eq_integral, integral_congr_ae (hae_kin μ)]
      have hshift := integral_add_right_eq_self (μ := (volume : Measure Vec3)) (fun z : Vec3 =>
        ‖(J (z - y) : ℂ) • K z μ +
          ((-Complex.I) * (fderiv ℝ J (z - y) (stdBasis μ) : ℂ)) • ψ z‖ ^ 2) y
      simpa only [add_sub_cancel_right] using hshift
    have hint_coord : ∀ μ : Fin 3, Integrable (fun x : Vec3 =>
        ‖(J (x - y) : ℂ) • K x μ +
          ((-Complex.I) * (fderiv ℝ J (x - y) (stdBasis μ) : ℂ)) • ψ x‖ ^ 2) volume := fun μ => by
      have hnorm_memLp := Lp.memLp (fullKinMap bandCouplingData e μ
        ⟨Ψ_y, (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1⟩)
      have h1 : Integrable (fun x : Vec3 => ‖(J x : ℂ) • K (x + y) μ +
          ((-Complex.I) * (fderiv ℝ J x (stdBasis μ) : ℂ)) • ψ (x + y)‖ ^ 2) volume :=
        hnorm_memLp.norm.integrable_sq.congr (hae_kin μ)
      have hcomp := h1.comp_sub_right y
      simpa only [sub_add_cancel] using hcomp
    simp_rw [hcoord]
    exact (integral_finsetSum Finset.univ fun μ _ => hint_coord μ).symm
  -- Identity 3: `κ² * ((HfTensor 3).form _).eval Ψ_y = ∫ x, J(x - y)² * hfun x`
  have hHf_y : κ ^ 2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨Ψ_y, (expTensorSum_mem_domains φ_y hφ_cd hφ_cs f_y).1.2⟩ =
      ∫ x : Vec3, (J (x - y)) ^ 2 * hfun x := by
    rw [HfTensor_form_eval_expTensorSum φ_y hφ_cd hφ_cs f_y, ← integral_const_mul]
    have hpt : ∀ x : Vec3,
        κ ^ 2 * (⟪∑ k : Fin N, φ_y k x • expVec (f_y k : TransversePhotonSpace 3),
          ∑ k : Fin N, φ_y k x • (Hf 3).toPMap
            ⟨expVec (f_y k : TransversePhotonSpace 3), expVec_mem_Hf3 (f_y k)⟩⟫_ℂ).re =
        (J x) ^ 2 * hfun (x + y) := fun x => by
      have hL : ∑ k : Fin N, φ_y k x • expVec (f_y k : TransversePhotonSpace 3) =
          (J x : ℂ) • U_y (ψ (x + y)) := by
        dsimp only [φ_y, ψ, U_y, f_y]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, expVec_apply_secondQuantUnitary, smul_smul]
      have hR : ∑ k : Fin N, φ_y k x • (Hf 3).toPMap
            ⟨expVec (f_y k : TransversePhotonSpace 3), expVec_mem_Hf3 (f_y k)⟩ =
          (J x : ℂ) • U_y (∑ k : Fin N, u k (x + y) • (Hf 3).toPMap
            ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_smul]
        obtain ⟨hdom_k, hact_k⟩ := secondQuantUnitary_phaseShift_Hf y
          ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩
        have heq_v : (Hf 3).toPMap
              ⟨expVec (f_y k : TransversePhotonSpace 3), expVec_mem_Hf3 (f_y k)⟩ =
            U_y ((Hf 3).toPMap ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩) := by
          have hcongr : ∀ {v₁ v₂ : FockSpace (TransversePhotonSpace 3)} (_ : v₁ = v₂)
              (h₁ : v₁ ∈ (Hf 3).toPMap.domain) (h₂ : v₂ ∈ (Hf 3).toPMap.domain),
              (Hf 3).toPMap ⟨v₁, h₁⟩ = (Hf 3).toPMap ⟨v₂, h₂⟩ := by rintro _ _ rfl _ _; rfl
          have hexp_eq : expVec (f_y k : TransversePhotonSpace 3) =
              U_y (expVec (f k : TransversePhotonSpace 3)) :=
            (expVec_apply_secondQuantUnitary (phaseShiftUnitary y) (f k).1).symm
          exact (hcongr hexp_eq (expVec_mem_Hf3 (f_y k)) hdom_k).trans hact_k
        rw [heq_v]
      rw [hL, hR, inner_smul_left, inner_smul_right, U_y.inner_map_map, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      dsimp only [hfun]; ring
    simp_rw [hpt]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure Vec3))
      (fun z : Vec3 => (J (z - y)) ^ 2 * hfun z) y
    simpa only [add_sub_cancel_right] using hshift
  rw [hnorm_y, hkin_y, hHf_y] at hbox_y'
  exact hbox_y'

/-- **Core IMS Inequality on `expTensorSum`**:
if `E_loc` lower-bounds `fullForm bandCouplingData c e κ hc hκ` on every localized
`bandTensorState` supported in `closedCenteredCube n_e`, then
`(E_loc - 3 π² c / n_e²) * ‖Ψ‖² ≤ (fullForm bandCouplingData c e κ hc hκ).eval Ψ`
for every `Ψ = expTensorSum u hu_cd hu_cs f`. -/
theorem paperI_lemma_8_2_ims_expTensorSum {n_e c κ : ℝ} (hn : 0 < n_e) (hc : 0 < c) (hκ : 0 < κ)
    (e E_loc : ℝ)
    (hbox : ∀ {N' : ℕ} (φ : Fin N' → (Vec3 → ℂ))
      (hφ_cd : ∀ k : Fin N', ContDiff ℝ 1 (φ k))
      (hφ_supp : ∀ k : Fin N', Function.support (φ k) ⊆ closedCenteredCube n_e)
      (F : Fin N' → (dGamma ballTransverseFreqOp).toPMap.domain)
      (G : Fin N' → (dGamma outerTransverseFreqOp).toPMap.domain),
      E_loc * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
        (fullForm bandCouplingData c e κ hc hκ).eval
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
              (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩)
    {N : ℕ}
    (u : Fin N → (Vec3 → ℂ))
    (hu_cd : ∀ k : Fin N, ContDiff ℝ 1 (u k))
    (hu_cs : ∀ k : Fin N, HasCompactSupport (u k))
    (f : Fin N → (photonEnergyOp 3).toPMap.domain) :
    let Ψ := expTensorSum u hu_cd hu_cs f
    (E_loc - 3 * Real.pi ^ 2 * c / n_e ^ 2) * ‖Ψ‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨Ψ, ⟨(expTensorSum_mem_domains u hu_cd hu_cs f).1,
          (expTensorSum_mem_domains u hu_cd hu_cs f).1.2⟩⟩ := by
  intro Ψ
  let ψ : Vec3 → FockSpace (TransversePhotonSpace 3) := fun x =>
    ∑ k : Fin N, u k x • expVec (f k : TransversePhotonSpace 3)
  let K : Vec3 → Fin 3 → FockSpace (TransversePhotonSpace 3) := fun x μ =>
    ∑ k : Fin N,
      ((-Complex.I * fderiv ℝ (u k) x (stdBasis μ)) • expVec (f k : TransversePhotonSpace 3) -
        (e : ℂ) • (u k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_fieldOp_domain _ _⟩))
  let hfun : Vec3 → ℝ := fun x =>
    κ ^ 2 * (⟪ψ x, ∑ k : Fin N, u k x • (Hf 3).toPMap
      ⟨expVec (f k : TransversePhotonSpace 3), expVec_mem_Hf3 (f k)⟩⟫_ℂ).re
  have hψ_memLp : MemLp ψ 2 (volume : Measure Vec3) :=
    (Lp.memLp Ψ).ae_eq (expTensorSum_coeFn_ae u hu_cd hu_cs f)
  have hK_memLp : ∀ μ : Fin 3, MemLp (fun x => K x μ) 2 (volume : Measure Vec3) := fun μ =>
    (Lp.memLp (fullKinMap bandCouplingData e μ
      ⟨Ψ, (expTensorSum_mem_domains u hu_cd hu_cs f).1⟩)).ae_eq
      (fullKinMap_expTensorSum_coeFn_ae bandCouplingData e μ u hu_cd hu_cs f)
  have hhfun_int : Integrable hfun (volume : Measure Vec3) := by
    have hHf_dom := (expTensorSum_mem_domains u hu_cd hu_cs f).2
    have hint_in := (L2.integrable_inner (𝕜 := ℂ) Ψ
      ((HfTensor 3).toPMap ⟨Ψ, hHf_dom⟩)).re.const_mul (κ ^ 2)
    refine hint_in.congr ?_
    filter_upwards [expTensorSum_coeFn_ae u hu_cd hu_cs f,
      HfTensor_apply_expTensorSum_coeFn_ae u hu_cd hu_cs f] with x h1 h2
    change κ ^ 2 * (⟪(expTensorSum u hu_cd hu_cs f : Vec3 → FockSpace (TransversePhotonSpace 3)) x,
      ((HfTensor 3).toPMap ⟨expTensorSum u hu_cd hu_cs f, hHf_dom⟩ :
        Vec3 → FockSpace (TransversePhotonSpace 3)) x⟫_ℂ).re = hfun x
    simp only [hfun, ψ, h1, h2]
  have hloc := fun y : Vec3 =>
    paperI_lemma_8_2_ims_expTensorSum_loc hn hc hκ e E_loc hbox u hu_cd f y
  -- Apply `PaperI.Localization.paperI_lemma_8_2_ims_hilbert_lower_bound`!
  have hims := paperI_lemma_8_2_ims_hilbert_lower_bound hn hc.le E_loc
    (phase := -Complex.I) (by simp) hψ_memLp hK_memLp hhfun_int hloc
  -- Rewrite the global integrals back to `‖Ψ‖²` and `(fullForm ...).eval Ψ`!
  have hnorm_tot : ∫ x : Vec3, ‖ψ x‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [expTensorSum_coeFn_ae u hu_cd hu_cs f] with x hx
    change ‖ψ x‖ ^ 2 = ‖(expTensorSum u hu_cd hu_cs f : Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2
    rw [hx]
  have hkin_tot : ∫ x : Vec3, ∑ μ : Fin 3, ‖K x μ‖ ^ 2 =
      ∑ μ : Fin 3, ‖fullKinMap bandCouplingData e μ
        ⟨Ψ, (expTensorSum_mem_domains u hu_cd hu_cs f).1⟩‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ (fun μ _ => (hK_memLp μ).norm.integrable_sq)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [DirectIntegral.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [fullKinMap_expTensorSum_coeFn_ae bandCouplingData e μ u hu_cd hu_cs f] with x hx
    change ‖K x μ‖ ^ 2 = ‖(fullKinMap bandCouplingData e μ
      ⟨expTensorSum u hu_cd hu_cs f, (expTensorSum_mem_domains u hu_cd hu_cs f).1⟩ :
      Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2
    rw [hx]
  have hHf_tot : ∫ x : Vec3, hfun x =
      κ ^ 2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨Ψ, (expTensorSum_mem_domains u hu_cd hu_cs f).1.2⟩ := by
    dsimp only [hfun]
    rw [integral_const_mul, HfTensor_form_eval_expTensorSum u hu_cd hu_cs f]
  rw [hnorm_tot, hkin_tot, hHf_tot] at hims
  rw [fullForm_eval]
  dsimp only
  exact hims

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Parametric Full-Space Bridge**:
if `E_loc : ℝ` lower-bounds `fullForm bandCouplingData c e κ hc hκ` on every localized
`bandTensorState` supported in `closedCenteredCube n_e`, then
`E_loc - 3 π² c / n_e² ≤ (fullForm bandCouplingData c e κ hc hκ).formInf =
  infSpectrum (fullHamiltonian bandCouplingData c e κ hc hκ)`. -/
theorem paperI_lemma_8_2_ims_of_bandTensor_bound {n_e c κ : ℝ} (hn : 0 < n_e) (hc : 0 < c)
    (hκ : 0 < κ) (e E_loc : ℝ)
    (hbox : ∀ {N : ℕ} (φ : Fin N → (Vec3 → ℂ))
      (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
      (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
      (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
      (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain),
      E_loc * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
        (fullForm bandCouplingData c e κ hc hκ).eval
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
              (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩) :
    E_loc - 3 * Real.pi ^ 2 * c / n_e ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).formInf ∧
    E_loc - 3 * Real.pi ^ 2 * c / n_e ^ 2 ≤
      infSpectrum (fullHamiltonian bandCouplingData c e κ hc hκ).toPMap := by
  have : Nontrivial PFFullHilbert := nontrivial_PFFullHilbert
  have hcore := fullForm_hasFormCore_expPhotonCore bandCouplingData c e κ hc hκ
  have hinf : E_loc - 3 * Real.pi ^ 2 * c / n_e ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).formInf := by
    refine le_formInf_of_hasFormCore hcore dense_tensorCore_expPhotonCore fun x => ?_
    obtain ⟨N, u, hu_cd, hu_cs, f, hx⟩ := mem_tensorCore_expPhotonCore_exists_sum x.2
    have hbound := paperI_lemma_8_2_ims_expTensorSum hn hc hκ e E_loc hbox u hu_cd hu_cs f
    have hcongr : ∀ {z₁ z₂ : PFFullHilbert} (_ : z₁ = z₂)
        (h₁ : z₁ ∈ (fullForm bandCouplingData c e κ hc hκ).domain)
        (h₂ : z₂ ∈ (fullForm bandCouplingData c e κ hc hκ).domain),
        (fullForm bandCouplingData c e κ hc hκ).eval ⟨z₁, h₁⟩ =
          (fullForm bandCouplingData c e κ hc hκ).eval ⟨z₂, h₂⟩ := by
      rintro _ _ rfl _ _; rfl
    calc (E_loc - 3 * Real.pi ^ 2 * c / n_e ^ 2) * ‖(x : PFFullHilbert)‖ ^ 2
        = (E_loc - 3 * Real.pi ^ 2 * c / n_e ^ 2) * ‖expTensorSum u hu_cd hu_cs f‖ ^ 2 := by rw [hx]
      _ ≤ (fullForm bandCouplingData c e κ hc hκ).eval
            ⟨expTensorSum u hu_cd hu_cs f, ⟨(expTensorSum_mem_domains u hu_cd hu_cs f).1,
              (expTensorSum_mem_domains u hu_cd hu_cs f).1.2⟩⟩ := hbound
      _ = (fullForm bandCouplingData c e κ hc hκ).eval ⟨x.1, hcore.1 x.2⟩ := hcongr hx.symm _ _
  refine ⟨hinf, ?_⟩
  rw [(fullHamiltonian bandCouplingData c e κ hc hκ).infSpectrum_eq_formInf
    (fullHamiltonian_bddBelow bandCouplingData c e κ hc hκ),
    fullHamiltonian_form_eq bandCouplingData c e κ hc hκ]
  exact hinf

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Concrete `bandBoxQSpaceForm` Lower Bound**
for arbitrary `(c, e, κ)` (`c > 0`, `κ > 0`, `n_e > 0`):
`(bandBoxQSpaceForm n_e c e κ hc hκ).formInf - 3 π² c / n_e² ≤
  (fullForm bandCouplingData c e κ hc hκ).formInf =
  infSpectrum (fullHamiltonian bandCouplingData c e κ hc hκ)`. -/
theorem paperI_lemma_8_2_ims_band {n_e c κ : ℝ} (hn : 0 < n_e) (hc : 0 < c) (hκ : 0 < κ) (e : ℝ) :
    (bandBoxQSpaceForm n_e c e κ hc hκ).formInf - 3 * Real.pi ^ 2 * c / n_e ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).formInf ∧
    (bandBoxQSpaceForm n_e c e κ hc hκ).formInf - 3 * Real.pi ^ 2 * c / n_e ^ 2 ≤
      infSpectrum (fullHamiltonian bandCouplingData c e κ hc hκ).toPMap :=
  paperI_lemma_8_2_ims_of_bandTensor_bound hn hc hκ e (bandBoxQSpaceForm n_e c e κ hc hκ).formInf
    (fun φ hφ_cd hφ_supp F G => paperI_lemma_8_1_qform n_e hn hc hκ e φ hφ_cd hφ_supp F G)

/-- **Paper I, Lemma 8.2 (`lem:IMS`) on Canonical Working-Unit `E0_working lam e` and
`pfWorkingHamiltonianIOfLam`**:
for all `n_e > 0`, `lam > 0`, and `e : ℝ`,
`(bandBoxQSpaceForm n_e lam (-e) 1 hlam one_pos).formInf - 3 π² lam / n_e² ≤ E0_working lam e`. -/
theorem paperI_lemma_8_2_ims_working {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 < lam) (e : ℝ) :
    (bandBoxQSpaceForm n_e lam (-e) 1 hlam one_pos).formInf - 3 * Real.pi ^ 2 * lam / n_e ^ 2 ≤
      E0_working lam e := by
  rw [E0_working_eq_band_infSpectrum lam e hlam]
  exact (paperI_lemma_8_2_ims_band hn hlam one_pos (-e)).2

/-- **Paper I, Lemma 8.2 (`lem:IMS`) directly on `Statements.pfWorkingHamiltonianI`**:
for all `n_e > 0`, `Λ > 0`, and `e : ℝ`,
`(bandBoxQSpaceForm n_e (Λ / π) (-e) 1 _ one_pos).formInf - 3 π² (Λ / π) / n_e² ≤
  infSpectrum (Statements.pfWorkingHamiltonianI e Λ hΛ)`. -/
theorem paperI_lemma_8_2_ims_working_of_Lambda {n_e Λ : ℝ} (hn : 0 < n_e) (hΛ : 0 < Λ) (e : ℝ) :
    (bandBoxQSpaceForm n_e (Λ / Real.pi) (-e) 1 (div_pos hΛ Real.pi_pos) one_pos).formInf -
        3 * Real.pi ^ 2 * (Λ / Real.pi) / n_e ^ 2 ≤
      infSpectrum (Statements.pfWorkingHamiltonianI e Λ hΛ).toPMap := by
  rw [pfWorkingHamiltonianI_eq_band e Λ hΛ]
  exact (paperI_lemma_8_2_ims_band hn (div_pos hΛ Real.pi_pos) one_pos (-e)).2

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Direct Q-Space Scalar Box-Bound Form for `E0_working`**:
given ANY `J`-real orthonormal basis `b` of `BallFieldSpace` and ANY lower bound `E₀ : ℝ` on the
Q-space box quadratic form evaluated on `bandScalarTensorState` (matching
`QSpaceForm.paperI_lemma_8_1_qform_of_box_bound_add`), concludes directly:
`E₀ - 3 π² lam / n_e² ≤ E0_working lam e`. -/
theorem paperI_lemma_8_2_ims_working_of_box_bound {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 < lam) (e E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((lam / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re) :
    E₀ - 3 * Real.pi ^ 2 * lam / n_e ^ 2 ≤ E0_working lam e := by
  rw [E0_working_eq_band_infSpectrum lam e hlam]
  exact (paperI_lemma_8_2_ims_of_bandTensor_bound hn hlam one_pos (-e) E₀
    (fun φ hφ_cd hφ_supp F G =>
      paperI_lemma_8_1_qform_of_box_bound_add b hb n_e hn hlam e E₀ hE₀ φ hφ_cd hφ_supp F G)).2

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Physical-Unit Scaling Corollary on `Statements.E0_full 1 e Λ`**:
`(Λ / π) * ((bandBoxQSpaceForm n_e (Λ / π) (-e) 1 _ one_pos).formInf - 3 π² (Λ / π) / n_e²) ≤
  E0_full 1 e Λ`. -/
theorem paperI_lemma_8_2_ims_physical_full {n_e Λ : ℝ} (hn : 0 < n_e) (hΛ : 0 < Λ) (e : ℝ) :
    (Λ / Real.pi) *
        ((bandBoxQSpaceForm n_e (Λ / Real.pi) (-e) 1 (div_pos hΛ Real.pi_pos) one_pos).formInf -
          3 * Real.pi ^ 2 * (Λ / Real.pi) / n_e ^ 2) ≤
      E0_full 1 e Λ := by
  rw [E0_eq_working_mul hΛ]
  exact mul_le_mul_of_nonneg_left
    (paperI_lemma_8_2_ims_working hn (div_pos hΛ Real.pi_pos) e)
    (div_pos hΛ Real.pi_pos).le

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Physical-Unit Corollary on `Statements.E0 α Λ`**:
for `α ≥ 0`, `Λ > 0`, `n_e > 0`, and `e = √(4 π α)`:
`(Λ / π) * ((bandBoxQSpaceForm n_e (Λ / π) (-e) 1 _ one_pos).formInf - 3 π² (Λ / π) / n_e²) ≤
  Statements.E0 α Λ`. -/
theorem paperI_lemma_8_2_ims_physical {n_e α Λ : ℝ} (hn : 0 < n_e) (hΛ : 0 < Λ) :
    (Λ / Real.pi) *
        ((bandBoxQSpaceForm n_e (Λ / Real.pi) (-Real.sqrt (4 * Real.pi * α)) 1
            (div_pos hΛ Real.pi_pos) one_pos).formInf -
          3 * Real.pi ^ 2 * (Λ / Real.pi) / n_e ^ 2) ≤
      Statements.E0 α Λ :=
  paperI_lemma_8_2_ims_physical_full hn hΛ (Real.sqrt (4 * Real.pi * α))

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Direct Q-Space Scalar Box-Bound Form on `Statements.E0 α Λ`**:
given ANY `J`-real orthonormal basis `b` of `BallFieldSpace` and ANY lower bound `E₀ : ℝ` on the
rescaled (`lam = Λ / π`, `e = √(4 π α)`) box Q-space quadratic form evaluated on
`bandScalarTensorState`, concludes directly:
`(Λ / π) * (E₀ - 3 π² (Λ / π) / n_e²) ≤ Statements.E0 α Λ`. -/
theorem paperI_lemma_8_2_ims_physical_of_box_bound {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e α Λ : ℝ} (hn : 0 < n_e) (hΛ : 0 < Λ) (E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          (((Λ / Real.pi) / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3,
              ‖bandScalarKinFiber b hb n_e hn (-Real.sqrt (4 * Real.pi * α)) μ ψ Fb q x‖ ^ 2 ∂volume)
          ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re) :
    (Λ / Real.pi) * (E₀ - 3 * Real.pi ^ 2 * (Λ / Real.pi) / n_e ^ 2) ≤ Statements.E0 α Λ := by
  change (Λ / Real.pi) * (E₀ - 3 * Real.pi ^ 2 * (Λ / Real.pi) / n_e ^ 2) ≤
    E0_full 1 (Real.sqrt (4 * Real.pi * α)) Λ
  rw [E0_eq_working_mul hΛ]
  exact mul_le_mul_of_nonneg_left
    (paperI_lemma_8_2_ims_working_of_box_bound b hb hn (div_pos hΛ Real.pi_pos)
      (Real.sqrt (4 * Real.pi * α)) E₀ hE₀)
    (div_pos hΛ Real.pi_pos).le

end Lemma82IMS

end PauliFierzUV.PaperI
