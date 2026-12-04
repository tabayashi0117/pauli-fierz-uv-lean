import PauliFierzUV.Statements.Model
import PauliFierzUV.PaperI.IMSBridge
import PauliFierzUV.Foundations.Fock.Bogoliubov.ResolventTools

/-!
# Free-Fiber Witness: `h_ls` Is Not Identically `⊤`

At zero coupling `e = 0`, the Paper II fiber ground-state energy is computed exactly for
`‖P‖ ≤ m`:

* `fiberGroundEnergy_free_zero`: `E_{m,Λ,0}(0) = 0`;
* `fiberGroundEnergy_free_eq`: `E_{m,Λ,0}(P) = ‖P‖² / (2 m)` for `‖P‖ ≤ m`;
* `h_ls_free_eq_one`: `h_ls(m, Λ, 0) = 1`;
* `witness_paperII_h_ls_finite`: `∃ m Λ e, 0 < m ∧ 0 < Λ ∧ h_ls m Λ e < ⊤`.

This shows that the definition of `h_ls` genuinely reads the `P`-dependence of the fiber energy,
so that Paper II, Theorem B (a lower bound on `h_ls`) is not trivially true via `h_ls ≡ ⊤`.

Proof outline. Upper bound: the vacuum trial vector gives `‖P‖² / (2 m)`. Lower bound on the
form core `ballCore 3`: with `v = P / m` (`‖v‖ ≤ 1`) one has the exact sector identity
`H_f = dΓ(‖k‖ - v · k) + ∑_μ v_μ P_{f,μ}` on finite-particle vectors, and `dΓ(‖k‖ - v · k) ≥ 0`,
so `(1/(2m)) ‖(P - P_f) ψ‖² + ⟨ψ, H_f ψ⟩ ≥ ‖P‖² / (2m) ‖ψ‖²`.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ENNReal

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperI
open PauliFierzUV.PaperII

namespace PauliFierzUV.Statements

namespace FreeFiberWitness

/-! ### 1. Vacuum helpers -/

private lemma dGamma_vacuum_eq_zero' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ)
    (hvac : vacuum ℌ ∈ (dGamma T).toPMap.domain) :
    (dGamma T).toPMap ⟨vacuum ℌ, hvac⟩ = 0 := by
  have hexp := dGamma_expVec T ⟨0, Submodule.zero_mem _⟩
  have hsub : (⟨vacuum ℌ, hvac⟩ : (dGamma T).toPMap.domain) =
      ⟨expVec (0 : ℌ), expVec_mem_dGamma T ⟨0, Submodule.zero_mem _⟩⟩ :=
    Subtype.ext (expVec_zero (ℌ := ℌ)).symm
  rw [hsub, hexp]
  have hT0 : T.toPMap ⟨0, Submodule.zero_mem _⟩ = 0 := T.toPMap.map_zero
  ext n
  have hcreate0 : create (T.toPMap ⟨0, Submodule.zero_mem _⟩)
      ⟨expVec (0 : ℌ), expVec_mem_createDomain _ _⟩ n = 0 := by
    rw [hT0]
    cases n with
    | zero => rfl
    | succ k =>
      change createSector k (0 : ℌ) (expVec (0 : ℌ) k) = 0
      have h0 : (0 : ℌ) = (0 : ℂ) • (0 : ℌ) := by simp
      rw [h0, createSector_smul, zero_smul]
      simp
  exact hcreate0

private lemma vacuum_mem_Hf_form_domain' :
    vacuum PFPhotonSpace ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
  ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
    (ballCore_le_Hf_domain 3 (vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)))

private lemma vacuum_mem_fiberFormDomain' : vacuum PFPhotonSpace ∈ fiberFormDomain 3 := by
  have hcore : vacuum PFPhotonSpace ∈ ballCore 3 :=
    vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  exact ballCore_le_fiberFormDomain 3 hcore

/-- `q_{H_f}[ψ] = Re ⟪ψ, H_f ψ⟫` on the operator domain. -/
private lemma Hf_form_eval_of_mem {ψ : PFFockSpace} (hψ : ψ ∈ (Hf 3).toPMap.domain)
    (hq : ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ, hq⟩ = (⟪ψ, (Hf 3).toPMap ⟨ψ, hψ⟩⟫_ℂ).re := by
  have hsub : (⟨ψ, hq⟩ : ((Hf 3).form (Hf_bddBelow 3)).domain) =
      ⟨ψ, ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hψ⟩ := Subtype.ext rfl
  rw [hsub, (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨ψ, hψ⟩]

/-- Zero-coupling fiber form value: `q[ψ] = (1/(2m)) ∑_μ ‖P_μ ψ - P_{f,μ} ψ‖² + q_{H_f}[ψ]`. -/
private lemma pfFiberForm_free_eval (m Λ : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    (ψ : (pfFiberForm m Λ 0 hm hΛ P).domain) :
    (pfFiberForm m Λ 0 hm hΛ P).eval ψ =
      (1 / m) / 2 * ∑ μ : Fin 3, ‖((P μ : ℝ) : ℂ) • (ψ : PFFockSpace) -
          (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩‖ ^ 2 +
        ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ.1, ψ.2.2⟩ := by
  refine (fiberForm_eval (sharpCutoffData Λ hΛ) (1 / m) 0 1 (by positivity) one_pos P ψ).trans ?_
  rw [one_pow, one_mul]
  congr 2
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 2
  change ((P μ : ℝ) : ℂ) • (ψ : PFFockSpace) -
      (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ -
      ((0 : ℝ) : ℂ) • fieldOp (couplingVec (sharpCutoffData Λ hΛ) 0 μ) _ = _
  simp

private lemma pfFiberForm_free_eval' (m Λ : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    (ψ : PFFockSpace) (hψ : ψ ∈ (pfFiberForm m Λ 0 hm hΛ P).domain) :
    (pfFiberForm m Λ 0 hm hΛ P).eval ⟨ψ, hψ⟩ =
      (1 / m) / 2 * ∑ μ : Fin 3, ‖((P μ : ℝ) : ℂ) • ψ -
          (Pf 3 μ).toPMap ⟨ψ, (Submodule.mem_iInf _).mp hψ.1 μ⟩‖ ^ 2 +
        ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ, hψ.2⟩ :=
  pfFiberForm_free_eval m Λ hm hΛ P ⟨ψ, hψ⟩

/-! ### 2. The one-particle symbol `c_v(k) = ‖k‖ - v · k ≥ 0` for `‖v‖ ≤ 1` -/

/-- `c_v(k) = ‖k‖ - (v₀ k₀ + v₁ k₁ + v₂ k₂)`. -/
private def cFun (v : Vec3) (k : Vec3) : ℝ := ‖k‖ - (v 0 * k 0 + v 1 * k 1 + v 2 * k 2)

private lemma cFun_measurable (v : Vec3) : Measurable (cFun v) := by
  unfold cFun
  exact Continuous.measurable (by fun_prop)

private lemma abs_dot_le {v : Vec3} (hv : ‖v‖ ≤ 1) (k : Vec3) :
    |v 0 * k 0 + v 1 * k 1 + v 2 * k 2| ≤ ‖k‖ := by
  have h := abs_real_inner_le_norm v k
  have hinner : ⟪v, k⟫_ℝ = v 0 * k 0 + v 1 * k 1 + v 2 * k 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hinner] at h
  exact h.trans (by nlinarith [norm_nonneg k, norm_nonneg v])

private lemma cFun_nonneg {v : Vec3} (hv : ‖v‖ ≤ 1) (k : Vec3) : 0 ≤ cFun v k := by
  unfold cFun
  linarith [(abs_le.mp (abs_dot_le hv k)).2]

private lemma abs_cFun_le {v : Vec3} (hv : ‖v‖ ≤ 1) (k : Vec3) : |cFun v k| ≤ 2 * ‖k‖ := by
  unfold cFun
  have h := abs_le.mp (abs_dot_le hv k)
  rw [abs_le]; constructor <;> linarith [norm_nonneg k]

/-- The one-particle multiplication operator by `c_v`. -/
private def Tc (v : Vec3) : SelfAdjointOperator PFPhotonSpace :=
  transverseMultOp 3 (cFun_measurable v)

private lemma Tc_nonneg {v : Vec3} (hv : ‖v‖ ≤ 1) : (Tc v).toPMap.IsSemiboundedBelow 0 :=
  transverseMultOp_isSemiboundedBelow 3 (cFun_measurable v)
    (Eventually.of_forall fun k => cFun_nonneg hv k)

private lemma omega_dom_le_Tc {v : Vec3} (hv : ‖v‖ ≤ 1) :
    (photonEnergyOp 3).toPMap.domain ≤ (Tc v).toPMap.domain := by
  intro f hf
  change MemLp (fun k : Vec3 => (cFun v k : ℂ) • f.toLp k) 2 volume
  have hf' : MemLp (fun k : Vec3 => (‖k‖ : ℂ) • f.toLp k) 2 volume := hf
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => (cFun v k : ℂ) • f.toLp k) volume :=
    (Complex.continuous_ofReal.measurable.comp (cFun_measurable v)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)
  refine (hf'.const_smul (2 : ℂ)).mono hmeas (Eventually.of_forall fun k => ?_)
  rw [norm_smul, Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg k)]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_cFun_le hv k) (norm_nonneg _)

private lemma omega_dom_le_k (μ : Fin 3) :
    (photonEnergyOp 3).toPMap.domain ≤ (photonMomentumOp 3 μ).toPMap.domain :=
  PauliFierzUV.PaperII.PartI.photonEnergyOp_domain_le_photonMomentumOp_domain μ

/-- One-particle identity `ω f = c_v f + ∑_μ v_μ k_μ f` on `D(ω)`. -/
private lemma one_particle_eq {v : Vec3} (hv : ‖v‖ ≤ 1) (f : (photonEnergyOp 3).toPMap.domain) :
    (photonEnergyOp 3).toPMap f =
      (Tc v).toPMap ⟨f.1, omega_dom_le_Tc hv f.2⟩ +
      ((v 0 : ℝ) : ℂ) • (photonMomentumOp 3 0).toPMap ⟨f.1, omega_dom_le_k 0 f.2⟩ +
      ((v 1 : ℝ) : ℂ) • (photonMomentumOp 3 1).toPMap ⟨f.1, omega_dom_le_k 1 f.2⟩ +
      ((v 2 : ℝ) : ℂ) • (photonMomentumOp 3 2).toPMap ⟨f.1, omega_dom_le_k 2 f.2⟩ := by
  apply TransversePhotonSpace.ext_ae
  have hω := transverseMultOp_coeFn_ae 3 (m := fun k : Vec3 => ‖k‖) continuous_norm.measurable f
  have hc := transverseMultOp_coeFn_ae 3 (cFun_measurable v) ⟨f.1, omega_dom_le_Tc hv f.2⟩
  have hk : ∀ μ : Fin 3, _ := fun μ => transverseMultOp_coeFn_ae 3
    (m := fun k : Vec3 => k μ) (by fun_prop) ⟨f.1, omega_dom_le_k μ f.2⟩
  simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_smul]
  filter_upwards [hω, hc, hk 0, hk 1, hk 2,
    Lp.coeFn_add (((Tc v).toPMap ⟨f.1, omega_dom_le_Tc hv f.2⟩).toLp +
      ((v 0 : ℝ) : ℂ) • ((photonMomentumOp 3 0).toPMap ⟨f.1, omega_dom_le_k 0 f.2⟩).toLp +
      ((v 1 : ℝ) : ℂ) • ((photonMomentumOp 3 1).toPMap ⟨f.1, omega_dom_le_k 1 f.2⟩).toLp)
      (((v 2 : ℝ) : ℂ) • ((photonMomentumOp 3 2).toPMap ⟨f.1, omega_dom_le_k 2 f.2⟩).toLp),
    Lp.coeFn_add (((Tc v).toPMap ⟨f.1, omega_dom_le_Tc hv f.2⟩).toLp +
      ((v 0 : ℝ) : ℂ) • ((photonMomentumOp 3 0).toPMap ⟨f.1, omega_dom_le_k 0 f.2⟩).toLp)
      (((v 1 : ℝ) : ℂ) • ((photonMomentumOp 3 1).toPMap ⟨f.1, omega_dom_le_k 1 f.2⟩).toLp),
    Lp.coeFn_add (((Tc v).toPMap ⟨f.1, omega_dom_le_Tc hv f.2⟩).toLp)
      (((v 0 : ℝ) : ℂ) • ((photonMomentumOp 3 0).toPMap ⟨f.1, omega_dom_le_k 0 f.2⟩).toLp),
    Lp.coeFn_smul ((v 0 : ℝ) : ℂ) ((photonMomentumOp 3 0).toPMap ⟨f.1, omega_dom_le_k 0 f.2⟩).toLp,
    Lp.coeFn_smul ((v 1 : ℝ) : ℂ) ((photonMomentumOp 3 1).toPMap ⟨f.1, omega_dom_le_k 1 f.2⟩).toLp,
    Lp.coeFn_smul ((v 2 : ℝ) : ℂ) ((photonMomentumOp 3 2).toPMap ⟨f.1, omega_dom_le_k 2 f.2⟩).toLp]
    with k h1 h2 h3 h4 h5 a1 a2 a3 s1 s2 s3
  rw [a1, Pi.add_apply, a2, Pi.add_apply, a3, Pi.add_apply, s1, s2, s3]
  simp only [Pi.smul_apply]
  have e1 : ((photonEnergyOp 3).toPMap f).toLp k = (‖k‖ : ℂ) • f.1.toLp k := h1
  have e2 : ((Tc v).toPMap ⟨f.1, omega_dom_le_Tc hv f.2⟩).toLp k =
      (cFun v k : ℂ) • f.1.toLp k := h2
  have e3 : ((photonMomentumOp 3 0).toPMap ⟨f.1, omega_dom_le_k 0 f.2⟩).toLp k =
      (k 0 : ℂ) • f.1.toLp k := h3
  have e4 : ((photonMomentumOp 3 1).toPMap ⟨f.1, omega_dom_le_k 1 f.2⟩).toLp k =
      (k 1 : ℂ) • f.1.toLp k := h4
  have e5 : ((photonMomentumOp 3 2).toPMap ⟨f.1, omega_dom_le_k 2 f.2⟩).toLp k =
      (k 2 : ℂ) • f.1.toLp k := h5
  rw [e1, e2, e3, e4, e5, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  unfold cFun
  push_cast
  ring

/-! ### 3. The `n`-particle sector identity -/

private lemma symTprod_update_add' {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] {n : ℕ} (x : Fin n → ℌ) (i : Fin n) (u w : ℌ) :
    SymHilbert.symTprod (Function.update x i (u + w)) =
      SymHilbert.symTprod (Function.update x i u) + SymHilbert.symTprod (Function.update x i w) := by
  change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n
      (TensorPowerPre.tprod (Function.update x i (u + w)))) =
    SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i u))) +
    SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i w)))
  rw [MultilinearMap.map_update_add, map_add, map_add]

private lemma symTprod_update_smul' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (x : Fin n → ℌ) (i : Fin n) (c : ℂ) (u : ℌ) :
    SymHilbert.symTprod (Function.update x i (c • u)) =
      c • SymHilbert.symTprod (Function.update x i u) := by
  change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n
      (TensorPowerPre.tprod (Function.update x i (c • u)))) = _
  rw [MultilinearMap.map_update_smul, map_smul, map_smul]; rfl

private lemma dGammaSectorPre_symTprod' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (x : Fin n → ℌ) (hx : ∀ i, x i ∈ T.domain)
    (h : SymHilbert.symTprod x ∈ (dGammaSectorPre n T).domain) :
    dGammaSectorPre n T ⟨SymHilbert.symTprod x, h⟩ =
      ∑ j : Fin n, SymHilbert.symTprod (Function.update x j (T ⟨x j, hx j⟩)) :=
  dGammaSectorPre_symTprod n T (fun i => ⟨x i, hx i⟩)

/-- `dΓ_n(T)` restricted to `symCore n D(ω)`, as a linear map. -/
private def secMap (n : ℕ) (T : PFPhotonSpace →ₗ.[ℂ] PFPhotonSpace)
    (hT : (photonEnergyOp 3).toPMap.domain ≤ T.domain) :
    symCore n (photonEnergyOp 3).toPMap.domain →ₗ[ℂ] SymHilbert n PFPhotonSpace :=
  (dGammaSectorPre n T).toFun.comp (Submodule.inclusion (symCore_mono n hT))

private lemma secMap_apply (n : ℕ) (T : PFPhotonSpace →ₗ.[ℂ] PFPhotonSpace)
    (hT : (photonEnergyOp 3).toPMap.domain ≤ T.domain)
    (u : symCore n (photonEnergyOp 3).toPMap.domain) :
    secMap n T hT u = dGammaSectorPre n T ⟨u.1, symCore_mono n hT u.2⟩ := rfl

private lemma sector_eq_symTprod {v : Vec3} (hv : ‖v‖ ≤ 1) (n : ℕ) (x : Fin n → PFPhotonSpace)
    (hx : ∀ i, x i ∈ (photonEnergyOp 3).toPMap.domain)
    (h0 : SymHilbert.symTprod x ∈ (dGammaSectorPre n (photonEnergyOp 3).toPMap).domain)
    (h1 : SymHilbert.symTprod x ∈ (dGammaSectorPre n (Tc v).toPMap).domain)
    (h2 : SymHilbert.symTprod x ∈ (dGammaSectorPre n (photonMomentumOp 3 0).toPMap).domain)
    (h3 : SymHilbert.symTprod x ∈ (dGammaSectorPre n (photonMomentumOp 3 1).toPMap).domain)
    (h4 : SymHilbert.symTprod x ∈ (dGammaSectorPre n (photonMomentumOp 3 2).toPMap).domain) :
    dGammaSectorPre n (photonEnergyOp 3).toPMap ⟨SymHilbert.symTprod x, h0⟩ =
      dGammaSectorPre n (Tc v).toPMap ⟨SymHilbert.symTprod x, h1⟩ +
      ((v 0 : ℝ) : ℂ) • dGammaSectorPre n (photonMomentumOp 3 0).toPMap
        ⟨SymHilbert.symTprod x, h2⟩ +
      ((v 1 : ℝ) : ℂ) • dGammaSectorPre n (photonMomentumOp 3 1).toPMap
        ⟨SymHilbert.symTprod x, h3⟩ +
      ((v 2 : ℝ) : ℂ) • dGammaSectorPre n (photonMomentumOp 3 2).toPMap
        ⟨SymHilbert.symTprod x, h4⟩ := by
  rw [dGammaSectorPre_symTprod' n _ x hx,
    dGammaSectorPre_symTprod' n _ x (fun i => omega_dom_le_Tc hv (hx i)),
    dGammaSectorPre_symTprod' n _ x (fun i => omega_dom_le_k 0 (hx i)),
    dGammaSectorPre_symTprod' n _ x (fun i => omega_dom_le_k 1 (hx i)),
    dGammaSectorPre_symTprod' n _ x (fun i => omega_dom_le_k 2 (hx i))]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_particle_eq hv ⟨x j, hx j⟩, symTprod_update_add', symTprod_update_add',
    symTprod_update_add', symTprod_update_smul', symTprod_update_smul', symTprod_update_smul']

/-- Sector identity `dΓ_n(ω) = dΓ_n(c_v) + ∑_μ v_μ dΓ_n(k_μ)` on `symCore n D(ω)`. -/
private lemma sector_eq {v : Vec3} (hv : ‖v‖ ≤ 1) (n : ℕ) (u : SymHilbert n PFPhotonSpace)
    (hu : u ∈ symCore n (photonEnergyOp 3).toPMap.domain) :
    dGammaSectorPre n (photonEnergyOp 3).toPMap ⟨u, hu⟩ =
      dGammaSectorPre n (Tc v).toPMap ⟨u, symCore_mono n (omega_dom_le_Tc hv) hu⟩ +
      ((v 0 : ℝ) : ℂ) • dGammaSectorPre n (photonMomentumOp 3 0).toPMap
        ⟨u, symCore_mono n (omega_dom_le_k 0) hu⟩ +
      ((v 1 : ℝ) : ℂ) • dGammaSectorPre n (photonMomentumOp 3 1).toPMap
        ⟨u, symCore_mono n (omega_dom_le_k 1) hu⟩ +
      ((v 2 : ℝ) : ℂ) • dGammaSectorPre n (photonMomentumOp 3 2).toPMap
        ⟨u, symCore_mono n (omega_dom_le_k 2) hu⟩ := by
  let G : Set (SymHilbert n PFPhotonSpace) := {u | ∃ x : Fin n → PFPhotonSpace,
    (∀ i, x i ∈ (photonEnergyOp 3).toPMap.domain) ∧ u = SymHilbert.symTprod x}
  have heq : secMap n (photonEnergyOp 3).toPMap le_rfl =
      secMap n (Tc v).toPMap (omega_dom_le_Tc hv) +
      ((v 0 : ℝ) : ℂ) • secMap n (photonMomentumOp 3 0).toPMap (omega_dom_le_k 0) +
      ((v 1 : ℝ) : ℂ) • secMap n (photonMomentumOp 3 1).toPMap (omega_dom_le_k 1) +
      ((v 2 : ℝ) : ℂ) • secMap n (photonMomentumOp 3 2).toPMap (omega_dom_le_k 2) := by
    have htop : Submodule.span ℂ
        (((↑) : symCore n (photonEnergyOp 3).toPMap.domain → SymHilbert n PFPhotonSpace) ⁻¹' G) =
        ⊤ := Submodule.span_span_coe_preimage
    refine LinearMap.ext_on htop ?_
    rintro ⟨w, hw⟩ hwG
    obtain ⟨x, hx, rfl⟩ := hwG
    simp only [LinearMap.add_apply, LinearMap.smul_apply, secMap_apply]
    exact sector_eq_symTprod hv n x hx _ _ _ _ _
  exact congrArg (fun L => L ⟨u, hu⟩) heq

/-! ### 4. Fock-space identity and the bound `H_f ≥ v · P_f` for `‖v‖ ≤ 1` -/

/-- Shorthand for the finite-particle core over `D(ω)`. -/
abbrev Dω : Submodule ℂ PFFockSpace := finiteParticleCore (photonEnergyOp 3).toPMap.domain

private lemma Dω_le_dGamma (T : SelfAdjointOperator PFPhotonSpace)
    (hT : (photonEnergyOp 3).toPMap.domain ≤ T.toPMap.domain) :
    Dω ≤ (dGamma T).toPMap.domain :=
  (finiteParticleCore_mono hT).trans (finiteParticleCore_le_dGamma_domain T)

private lemma dGamma_apply_Dω (T : SelfAdjointOperator PFPhotonSpace)
    (hT : (photonEnergyOp 3).toPMap.domain ≤ T.toPMap.domain)
    {ψ : PFFockSpace} (hψ : ψ ∈ Dω) (n : ℕ) :
    ((dGamma T).toPMap ⟨ψ, Dω_le_dGamma T hT hψ⟩) n =
      dGammaSectorPre n T.toPMap ⟨ψ n, symCore_mono n hT (mem_finiteParticleCore_coord hψ n)⟩ := by
  rw [dGamma_apply]
  exact ((dGammaSectorPre_le_dGammaSector n T).2 rfl).symm

/-- `H_f ψ = dΓ(c_v) ψ + ∑_μ v_μ P_{f,μ} ψ` on the finite-particle core over `D(ω)`. -/
private lemma fock_eq {v : Vec3} (hv : ‖v‖ ≤ 1) {ψ : PFFockSpace} (hψ : ψ ∈ Dω) :
    (Hf 3).toPMap ⟨ψ, Dω_le_dGamma (photonEnergyOp 3) le_rfl hψ⟩ =
      (dGamma (Tc v)).toPMap ⟨ψ, Dω_le_dGamma (Tc v) (omega_dom_le_Tc hv) hψ⟩ +
      ((v 0 : ℝ) : ℂ) • (Pf 3 0).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 0) hψ⟩ +
      ((v 1 : ℝ) : ℂ) • (Pf 3 1).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 1) hψ⟩ +
      ((v 2 : ℝ) : ℂ) • (Pf 3 2).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 2) hψ⟩ := by
  ext n
  change ((dGamma (photonEnergyOp 3)).toPMap ⟨ψ, Dω_le_dGamma (photonEnergyOp 3) le_rfl hψ⟩) n =
    ((dGamma (Tc v)).toPMap ⟨ψ, Dω_le_dGamma (Tc v) (omega_dom_le_Tc hv) hψ⟩ +
      ((v 0 : ℝ) : ℂ) • (dGamma (photonMomentumOp 3 0)).toPMap
        ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 0) hψ⟩ +
      ((v 1 : ℝ) : ℂ) • (dGamma (photonMomentumOp 3 1)).toPMap
        ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 1) hψ⟩ +
      ((v 2 : ℝ) : ℂ) • (dGamma (photonMomentumOp 3 2)).toPMap
        ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 2) hψ⟩) n
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
  rw [dGamma_apply_Dω _ le_rfl hψ, dGamma_apply_Dω _ (omega_dom_le_Tc hv) hψ,
    dGamma_apply_Dω _ (omega_dom_le_k 0) hψ, dGamma_apply_Dω _ (omega_dom_le_k 1) hψ,
    dGamma_apply_Dω _ (omega_dom_le_k 2) hψ]
  exact sector_eq hv n (ψ n) _

/-- `∑_μ v_μ Re ⟪ψ, P_{f,μ} ψ⟫ ≤ Re ⟪ψ, H_f ψ⟫` for `‖v‖ ≤ 1` on the core over `D(ω)`. -/
private lemma vPf_le_Hf {v : Vec3} (hv : ‖v‖ ≤ 1) {ψ : PFFockSpace} (hψ : ψ ∈ Dω) :
    v 0 * (⟪ψ, (Pf 3 0).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 0) hψ⟩⟫_ℂ).re +
      v 1 * (⟪ψ, (Pf 3 1).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 1) hψ⟩⟫_ℂ).re +
      v 2 * (⟪ψ, (Pf 3 2).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 2) hψ⟩⟫_ℂ).re ≤
    (⟪ψ, (Hf 3).toPMap ⟨ψ, Dω_le_dGamma (photonEnergyOp 3) le_rfl hψ⟩⟫_ℂ).re := by
  rw [fock_eq hv hψ]
  have hpos := (dGamma_isSemiboundedBelow_zero (Tc v) (Tc_nonneg hv)).2
    ⟨ψ, Dω_le_dGamma (Tc v) (omega_dom_le_Tc hv) hψ⟩
  simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  simp only [zero_mul] at hpos
  linarith

/-! ### 5. Form bounds for the zero-coupling fiber form -/

private lemma norm_smul_sub_sq (a : ℝ) (ψ X : PFFockSpace) :
    ‖(a : ℂ) • ψ - X‖ ^ 2 = a ^ 2 * ‖ψ‖ ^ 2 - 2 * a * (⟪ψ, X⟫_ℂ).re + ‖X‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, norm_smul, inner_smul_left, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

private lemma sum_sq_eq_norm_sq (P : Vec3) : P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = ‖P‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dense_ballCore : Dense ((ballCore 3 : Submodule ℂ PFFockSpace) : Set PFFockSpace) := by
  have h1p : Dense ((ballSupportSubmodule 3 : Submodule ℂ PFPhotonSpace) : Set PFPhotonSpace) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro f
    exact mem_closure_of_tendsto (ballCutOp_tendsto f)
      (Eventually.of_forall fun R => Submodule.mem_iSup_of_mem R ⟨f, rfl⟩)
  exact dense_finiteParticleCore h1p

private lemma pfFiberForm_hasFormCore_ballCore (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    (pfFiberForm m Λ e hm hΛ P).HasFormCore (ballCore 3) := by
  have h := selfAdjoint_form_hasFormCore_of_hasCore (pfFiberHamiltonian m Λ e hm hΛ P)
    (pfFiberHamiltonian_bddBelow m Λ e hm hΛ P) (pfFiberHamiltonian_hasCore_ballCore m Λ e hm hΛ P)
  have hform : (pfFiberHamiltonian m Λ e hm hΛ P).form (pfFiberHamiltonian_bddBelow m Λ e hm hΛ P) =
      pfFiberForm m Λ e hm hΛ P :=
    fiberHamiltonian_form_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P
  exact hform ▸ h

/-- Lower bound on the form core: `q[ψ] ≥ ‖P‖² / (2m) ‖ψ‖²` for `ψ ∈ ballCore 3`, `‖P‖ ≤ m`. -/
private lemma form_lower {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) {P : Vec3} (hP : ‖P‖ ≤ m)
    (ψ : PFFockSpace) (hψ : ψ ∈ ballCore 3) (hdom : ψ ∈ (pfFiberForm m Λ 0 hm hΛ P).domain) :
    ‖P‖ ^ 2 / (2 * m) * ‖ψ‖ ^ 2 ≤ (pfFiberForm m Λ 0 hm hΛ P).eval ⟨ψ, hdom⟩ := by
  have hD : ψ ∈ Dω := ballCore_le_Hf_core 3 hψ
  set v : Vec3 := (1 / m) • P with hv_def
  have hv : ‖v‖ ≤ 1 := by
    rw [hv_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hm]; exact hP
  have hvμ : ∀ μ : Fin 3, v μ = P μ / m := fun μ => by
    rw [hv_def, PiLp.smul_apply, smul_eq_mul]; ring
  have hK := vPf_le_Hf hv hD
  rw [hvμ, hvμ, hvμ] at hK
  rw [pfFiberForm_free_eval' m Λ hm hΛ P ψ hdom, Fin.sum_univ_three,
    Hf_form_eval_of_mem (Dω_le_dGamma (photonEnergyOp 3) le_rfl hD),
    norm_smul_sub_sq, norm_smul_sub_sq, norm_smul_sub_sq, ← sum_sq_eq_norm_sq P]
  set r0 := (⟪ψ, (Pf 3 0).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 0) hD⟩⟫_ℂ).re
  set r1 := (⟪ψ, (Pf 3 1).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 1) hD⟩⟫_ℂ).re
  set r2 := (⟪ψ, (Pf 3 2).toPMap ⟨ψ, Dω_le_dGamma _ (omega_dom_le_k 2) hD⟩⟫_ℂ).re
  set h := (⟪ψ, (Hf 3).toPMap ⟨ψ, Dω_le_dGamma (photonEnergyOp 3) le_rfl hD⟩⟫_ℂ).re
  have hK' : P 0 * r0 + P 1 * r1 + P 2 * r2 ≤ m * h := by
    have := mul_le_mul_of_nonneg_left hK hm.le
    have hexp : m * (P 0 / m * r0 + P 1 / m * r1 + P 2 / m * r2) =
        P 0 * r0 + P 1 * r1 + P 2 * r2 := by field_simp
    linarith
  rw [show (1 / m) / 2 = 1 / (2 * m) by ring, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : ∀ A B : ℝ, (1 / (2 * m) * A + B) * (2 * m) = A + 2 * m * B := by
    intro A B; field_simp
  rw [e]
  nlinarith [sq_nonneg ‖(Pf 3 0).toPMap ⟨ψ, (Submodule.mem_iInf _).mp hdom.1 0⟩‖,
    sq_nonneg ‖(Pf 3 1).toPMap ⟨ψ, (Submodule.mem_iInf _).mp hdom.1 1⟩‖,
    sq_nonneg ‖(Pf 3 2).toPMap ⟨ψ, (Submodule.mem_iInf _).mp hdom.1 2⟩‖]

/-- Vacuum value of the zero-coupling fiber form: `q[Ω] = ‖P‖² / (2m)`. -/
private lemma form_vacuum {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    (pfFiberForm m Λ 0 hm hΛ P).eval ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain'⟩ =
      ‖P‖ ^ 2 / (2 * m) := by
  have hcore : vacuum PFPhotonSpace ∈ ballCore 3 :=
    vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  have hPf : ∀ (μ : Fin 3) (h : vacuum PFPhotonSpace ∈ (Pf 3 μ).toPMap.domain),
      (Pf 3 μ).toPMap ⟨vacuum PFPhotonSpace, h⟩ = 0 := fun μ h => dGamma_vacuum_eq_zero' _ h
  have hHf : ∀ (h : vacuum PFPhotonSpace ∈ (Hf 3).toPMap.domain),
      (Hf 3).toPMap ⟨vacuum PFPhotonSpace, h⟩ = 0 := fun h => dGamma_vacuum_eq_zero' _ h
  refine (pfFiberForm_free_eval' m Λ hm hΛ P _ vacuum_mem_fiberFormDomain').trans ?_
  rw [Hf_form_eval_of_mem (ballCore_le_Hf_domain 3 hcore), hHf,
    inner_zero_right, Complex.zero_re, add_zero]
  simp only [hPf, sub_zero, norm_smul, norm_vacuum, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Fin.sum_univ_three]
  rw [sum_sq_eq_norm_sq P]
  field_simp

end FreeFiberWitness

open FreeFiberWitness

/-- Free fiber energy: `E_{m,Λ,0}(P) = ‖P‖² / (2 m)` for `‖P‖ ≤ m`. -/
theorem fiberGroundEnergy_free_eq {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) {P : Vec3} (hP : ‖P‖ ≤ m) :
    fiberGroundEnergy m Λ 0 P = ‖P‖ ^ 2 / (2 * m) := by
  rw [fiberGroundEnergy, dite_eq_left ⟨hm, hΛ⟩, infSpectrum_pfFiberHamiltonian_eq_formInf]
  apply le_antisymm
  · have hbdd : BddBelow { r : ℝ | ∃ x : (pfFiberForm m Λ 0 hm hΛ P).domain,
        ‖(x : PFFockSpace)‖ = 1 ∧ r = (pfFiberForm m Λ 0 hm hΛ P).eval x } :=
      ⟨0, by rintro r ⟨x, _, rfl⟩
             exact fiberForm_eval_nonneg _ (1 / m) 0 1 (by positivity) one_pos P x⟩
    exact csInf_le hbdd ⟨⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain'⟩, norm_vacuum,
      (form_vacuum hm hΛ P).symm⟩
  · exact le_formInf_of_hasFormCore (pfFiberForm_hasFormCore_ballCore m Λ 0 hm hΛ P) dense_ballCore
      fun x => by
        have := form_lower hm hΛ hP x.1 x.2 ((pfFiberForm_hasFormCore_ballCore m Λ 0 hm hΛ P).1 x.2)
        simpa using this

/-- Free fiber energy at zero momentum: `E_{m,Λ,0}(0) = 0`. -/
theorem fiberGroundEnergy_free_zero {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    fiberGroundEnergy m Λ 0 0 = 0 := by
  rw [fiberGroundEnergy_free_eq hm hΛ (by simpa using hm.le)]
  simp

/-- Free effective mass ratio: `h_ls(m, Λ, 0) = 1`. -/
theorem h_ls_free_eq_one {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) : h_ls m Λ 0 = 1 := by
  have hlim : inverseEffectiveMassRatio m Λ 0 = 1 := by
    unfold inverseEffectiveMassRatio invEffMassRatioOf
    have hev : (fun p : ℝ => ((2 * m * (fiberGroundEnergy m Λ 0 (p • stdBasis 2) -
        fiberGroundEnergy m Λ 0 0) / p ^ 2 : ℝ) : EReal)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (1 : EReal) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hm)] with p hp0 hpm
      have hp0' : p ≠ 0 := hp0
      have hnorm : ‖p • stdBasis (2 : Fin 3)‖ = |p| := by
        rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs]
      have hpm' : ‖p • stdBasis (2 : Fin 3)‖ ≤ m := by
        rw [hnorm]
        have := Metric.mem_ball.mp hpm
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
      rw [fiberGroundEnergy_free_eq hm hΛ hpm', fiberGroundEnergy_free_zero hm hΛ, hnorm, sq_abs]
      have : 2 * m * (p ^ 2 / (2 * m) - 0) / p ^ 2 = 1 := by
        rw [sub_zero]; field_simp
      rw [this]
      rfl
    rw [Filter.limsup_congr hev]
    have := nhdsWithin_zero_neBot
    exact limsup_const _
  unfold h_ls
  change hLsOf (fiberGroundEnergy m Λ 0) m = 1
  have hlim' : invEffMassRatioOf (fiberGroundEnergy m Λ 0) m = 1 := hlim
  rw [hLsOf, hlim', ite_eq_left_iff.mpr (fun h => absurd zero_le_one h)]
  have h1 : (1 : EReal).toENNReal = 1 := by
    have := EReal.toENNReal_coe (x := (1 : ℝ≥0∞))
    simpa using this
  rw [h1, inv_one]

/-- Non-vacuousness witness for Paper II, Theorem B: `h_ls` is finite somewhere,
so `h_ls ≡ ⊤` (an `E(P)` independent of `P`) is excluded. -/
theorem witness_paperII_h_ls_finite : ∃ m Λ e : ℝ, 0 < m ∧ 0 < Λ ∧ h_ls m Λ e < ⊤ :=
  ⟨1, 1, 0, one_pos, one_pos, by rw [h_ls_free_eq_one one_pos one_pos]; exact ENNReal.one_lt_top⟩

end PauliFierzUV.Statements

#print axioms PauliFierzUV.Statements.fiberGroundEnergy_free_zero
#print axioms PauliFierzUV.Statements.fiberGroundEnergy_free_eq
#print axioms PauliFierzUV.Statements.h_ls_free_eq_one
#print axioms PauliFierzUV.Statements.witness_paperII_h_ls_finite
