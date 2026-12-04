import PauliFierzUV.PaperII.PartI.PullThrough

/-!
# Paper II Part I: Algebraic Pull-Through Commutator on the Bounded-Momentum Core

This module discharges the smeared weak pull-through hypothesis `hweak` of
`PullThrough.partI_theorem_3_1_of_pf_realFiberSystem` directly from the concrete algebraic
commutation relations on the finite-particle bounded-momentum core
`pfFinCore := finiteParticleCore boundedMomSub`:

1. **Creation & field commutation (`create_comm_finiteParticle`,
   `commutator_fieldOp_create_finiteParticle`)**: `[a*(f), a*(g)] = 0` and
   `[Φ(u), a*(ζ)] = ⟪u, ζ⟫_ℂ • 1` on `finiteParticle ℌ`.
2. **Bounded-momentum core `boundedMomSub ⊆ Phot3` and `pfFinCore ⊆ Fock3`**:
   invariance under `photonEnergyOp 3`, `photonMomentumOp 3 μ`, `Hf 3`, `Pf 3 μ`, `a*(ζ)`,
   `a(ζ)`, `Φ(u_{Λ,0,μ})`, and `pfVelocity hΛ e μ`.
3. **Coulomb-gauge transversality cancellation (`sum_inner_pfCouplingVec_mulCoord_eq_zero`)**:
   `∑_ν ⟪u_{Λ,0,ν}, k_ν ζ⟫_ℂ = 0` for all `ζ ∈ boundedMomSub`.
4. **Exact velocity & kinetic-energy pull-through commutators on `pfFinCore`**:
   - `[V_ν, a*(ζ)] Φ = a*(k_ν ζ) Φ + e ⟪u_ν, ζ⟫ Φ`,
   - `[∑_ν V_ν², a*(ζ)] Φ = 2 ∑_ν a*(k_ν ζ) (V_ν Φ) + a*(‖k‖² ζ) Φ + 2 e ∑_ν ⟪u_ν, ζ⟫ (V_ν Φ)`.
5. **Smeared weak pull-through discharge (`pullthrough_weak_of_pfFinCore`)** and
   **complete core-driven Part I assembly (`partI_theorem_3_1_of_pf_core`)**:
   proving Paper II Theorem 3.1 (`thm:partI`) directly from the core operator formula
   `H(0) χ = (1/(2m)) ∑_ν V_ν² χ + H_f χ` on `pfFinCore`, with no ground-state existence or
   uniqueness hypothesis.
-/

noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace ComplexConjugate BigOperators LinearPMap
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.PaperII

namespace PauliFierzUV.PaperII.PartI

/-! ### 1. Creation & Field Commutation on `finiteParticle` -/

section FockCommutators

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
/-- Creation operators commute on the finite-particle subspace:
`a*(f) (a*(g) ψ) = a*(g) (a*(f) ψ)` for all `f g : ℌ` and `ψ ∈ finiteParticle ℌ`. -/
theorem create_comm_finiteParticle (f g : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    create f ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
        finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩ =
      create g ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_createDomain g (create_mem_finiteParticle f hψ)⟩ := by
  let u : FockSpace ℌ := create f ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
    finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩
  let v : FockSpace ℌ := create g ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
    finiteParticle_le_createDomain g (create_mem_finiteParticle f hψ)⟩
  have hinner_exp : ∀ h : ℌ, ⟪u, expVec h⟫_ℂ = ⟪v, expVec h⟫_ℂ := fun h => by
    have hu : ⟪u, expVec h⟫_ℂ = ⟪f, h⟫_ℂ * (⟪g, h⟫_ℂ * ⟪ψ, expVec h⟫_ℂ) := by
      dsimp only [u]
      have h1 : ⟪create f ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
            finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩,
            (⟨expVec h, expVec_mem_createDomain f h⟩ : createDomain f).1⟫_ℂ =
          ⟪create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
            annihilate f ⟨expVec h, expVec_mem_createDomain f h⟩⟫_ℂ :=
        inner_create_eq_inner_annihilate f _ ⟨expVec h, expVec_mem_createDomain f h⟩
      have h2 : ⟪create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
            (⟨expVec h, expVec_mem_createDomain g h⟩ : createDomain g).1⟫_ℂ =
          ⟪ψ, annihilate g ⟨expVec h, expVec_mem_createDomain g h⟩⟫_ℂ :=
        inner_create_eq_inner_annihilate g _ ⟨expVec h, expVec_mem_createDomain g h⟩
      change ⟪create f ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
          finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩,
          (⟨expVec h, expVec_mem_createDomain f h⟩ : createDomain f).1⟫_ℂ = _
      rw [h1, annihilate_expVec, inner_smul_right]
      change ⟪f, h⟫_ℂ * ⟪create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
          (⟨expVec h, expVec_mem_createDomain g h⟩ : createDomain g).1⟫_ℂ = _
      rw [h2, annihilate_expVec, inner_smul_right]
    have hv : ⟪v, expVec h⟫_ℂ = ⟪g, h⟫_ℂ * (⟪f, h⟫_ℂ * ⟪ψ, expVec h⟫_ℂ) := by
      dsimp only [v]
      have h1 : ⟪create g ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
            finiteParticle_le_createDomain g (create_mem_finiteParticle f hψ)⟩,
            (⟨expVec h, expVec_mem_createDomain g h⟩ : createDomain g).1⟫_ℂ =
          ⟪create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
            annihilate g ⟨expVec h, expVec_mem_createDomain g h⟩⟫_ℂ :=
        inner_create_eq_inner_annihilate g _ ⟨expVec h, expVec_mem_createDomain g h⟩
      have h2 : ⟪create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
            (⟨expVec h, expVec_mem_createDomain f h⟩ : createDomain f).1⟫_ℂ =
          ⟪ψ, annihilate f ⟨expVec h, expVec_mem_createDomain f h⟩⟫_ℂ :=
        inner_create_eq_inner_annihilate f _ ⟨expVec h, expVec_mem_createDomain f h⟩
      change ⟪create g ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
          finiteParticle_le_createDomain g (create_mem_finiteParticle f hψ)⟩,
          (⟨expVec h, expVec_mem_createDomain g h⟩ : createDomain g).1⟫_ℂ = _
      rw [h1, annihilate_expVec, inner_smul_right]
      change ⟪g, h⟫_ℂ * ⟪create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
          (⟨expVec h, expVec_mem_createDomain f h⟩ : createDomain f).1⟫_ℂ = _
      rw [h2, annihilate_expVec, inner_smul_right]
    rw [hu, hv]; ring
  have hspan : ∀ w ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))), ⟪u - v, w⟫_ℂ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨h, rfl⟩
      rw [inner_sub_left, hinner_exp h, sub_self]
    | zero => rw [inner_zero_right]
    | add x y _ _ ihx ihy => rw [inner_add_right, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_right, ihx, mul_zero]
  have hcl : IsClosed {w : FockSpace ℌ | ⟪u - v, w⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hall : ∀ w : FockSpace ℌ, ⟪u - v, w⟫_ℂ = 0 := fun w => by
    have hmem : w ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
      change w ∈ ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure : Set (FockSpace ℌ))
      rw [dense_span_expVec ℌ]
      trivial
    exact hcl.closure_subset_iff.mpr hspan hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (u - v)))

omit [CompleteSpace ℌ] in
/-- `fieldOp u` preserves `finiteParticle ℌ`. -/
lemma fieldOp_mem_finiteParticle (u : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    fieldOp u ⟨ψ, finiteParticle_le_createDomain u hψ⟩ ∈ finiteParticle ℌ := by
  change create u ⟨ψ, finiteParticle_le_createDomain u hψ⟩ +
    annihilate u ⟨ψ, finiteParticle_le_createDomain u hψ⟩ ∈ finiteParticle ℌ
  exact Submodule.add_mem _ (create_mem_finiteParticle u hψ) (annihilate_mem_finiteParticle u hψ)

omit [CompleteSpace ℌ] in
/-- Exact field-creation commutator on `finiteParticle ℌ`:
`Φ(u) (a*(ζ) ψ) - a*(ζ) (Φ(u) ψ) = ⟪u, ζ⟫_ℂ • ψ`. -/
theorem commutator_fieldOp_create_finiteParticle (u ζ : ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticle ℌ) :
    fieldOp u ⟨create ζ ⟨ψ, finiteParticle_le_createDomain ζ hψ⟩,
        finiteParticle_le_createDomain u (create_mem_finiteParticle ζ hψ)⟩ -
      create ζ ⟨fieldOp u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
        finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle u hψ)⟩ =
      ⟪u, ζ⟫_ℂ • ψ := by
  have hcr_add : create ζ ⟨fieldOp u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
        finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle u hψ)⟩ =
      create ζ ⟨create u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (create_mem_finiteParticle u hψ)⟩ +
      create ζ ⟨annihilate u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (annihilate_mem_finiteParticle u hψ)⟩ := by
    have hsub : (⟨fieldOp u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle u hψ)⟩ : createDomain ζ) =
        ⟨create u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (create_mem_finiteParticle u hψ)⟩ +
        ⟨annihilate u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (annihilate_mem_finiteParticle u hψ)⟩ := rfl
    exact (congrArg (create ζ) hsub).trans (LinearPMap.map_add _ _ _)
  change (create u ⟨create ζ ⟨ψ, finiteParticle_le_createDomain ζ hψ⟩,
        finiteParticle_le_createDomain u (create_mem_finiteParticle ζ hψ)⟩ +
      annihilate u ⟨create ζ ⟨ψ, finiteParticle_le_createDomain ζ hψ⟩,
        finiteParticle_le_createDomain u (create_mem_finiteParticle ζ hψ)⟩) -
      create ζ ⟨fieldOp u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
        finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle u hψ)⟩ = _
  rw [hcr_add, create_comm_finiteParticle u ζ hψ]
  have hccr := ccr_finiteParticle u ζ hψ
  calc (create ζ ⟨create u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (create_mem_finiteParticle u hψ)⟩ +
        annihilate u ⟨create ζ ⟨ψ, finiteParticle_le_createDomain ζ hψ⟩,
          finiteParticle_le_createDomain u (create_mem_finiteParticle ζ hψ)⟩) -
        (create ζ ⟨create u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
            finiteParticle_le_createDomain ζ (create_mem_finiteParticle u hψ)⟩ +
          create ζ ⟨annihilate u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
            finiteParticle_le_createDomain ζ (annihilate_mem_finiteParticle u hψ)⟩)
      = annihilate u ⟨create ζ ⟨ψ, finiteParticle_le_createDomain ζ hψ⟩,
          finiteParticle_le_createDomain u (create_mem_finiteParticle ζ hψ)⟩ -
        create ζ ⟨annihilate u ⟨ψ, finiteParticle_le_createDomain u hψ⟩,
          finiteParticle_le_createDomain ζ (annihilate_mem_finiteParticle u hψ)⟩ := by abel
    _ = ⟪u, ζ⟫_ℂ • ψ := hccr

omit [CompleteSpace ℌ] in
/-- Monotonicity of `symCore n`: if `D₁ ≤ D₂`, then `symCore n D₁ ≤ symCore n D₂`. -/
lemma symCore_mono (n : ℕ) {D₁ D₂ : Submodule ℂ ℌ} (h : D₁ ≤ D₂) :
    symCore n D₁ ≤ symCore n D₂ := by
  refine Submodule.span_mono ?_
  rintro u ⟨x, hx, rfl⟩
  exact ⟨x, fun i => h (hx i), rfl⟩

omit [CompleteSpace ℌ] in
/-- Monotonicity of `finiteParticleCore`: if `D₁ ≤ D₂`, then
`finiteParticleCore D₁ ≤ finiteParticleCore D₂`. -/
lemma finiteParticleCore_mono {D₁ D₂ : Submodule ℂ ℌ} (h : D₁ ≤ D₂) :
    finiteParticleCore D₁ ≤ finiteParticleCore D₂ :=
  iSup_mono fun n => Submodule.map_mono (symCore_mono n h)

/-- If `D ≤ D(T)` is `T`-invariant (`∀ f ∈ D, T f ∈ D`), then `dΓ(T)` preserves
`finiteParticleCore D`. -/
theorem dGamma_mem_finiteParticleCore (T : SelfAdjointOperator ℌ) {D : Submodule ℂ ℌ}
    (hD_le : D ≤ T.toPMap.domain)
    (hD_inv : ∀ f (hf : f ∈ D), T.toPMap ⟨f, hD_le hf⟩ ∈ D)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticleCore D) :
    (dGamma T).toPMap ⟨ψ, finiteParticleCore_le_dGamma_domain T (finiteParticleCore_mono hD_le hψ)⟩ ∈
      finiteParticleCore D := by
  have hψ_T : ψ ∈ finiteParticleCore T.toPMap.domain := finiteParticleCore_mono hD_le hψ
  have hdom : ψ ∈ (dGamma T).toPMap.domain := finiteParticleCore_le_dGamma_domain T hψ_T
  have hfin : (dGamma T).toPMap ⟨ψ, hdom⟩ ∈ finiteParticle ℌ := by
    rw [mem_finiteParticle_iff_exists_bound]
    obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp (finiteParticleCore_le_finiteParticle D hψ)
    refine ⟨N, fun n hn => ?_⟩
    rw [dGamma_apply]
    have h0 : (⟨ψ n, hdom.1 n⟩ : (dGammaSector n T).toPMap.domain) = 0 := Subtype.ext (hN n hn)
    rw [h0, LinearPMap.map_zero]
  rw [mem_finiteParticleCore_iff]
  refine ⟨hfin, fun n => ?_⟩
  rw [dGamma_apply]
  have hψn_D : ψ n ∈ symCore n D := mem_finiteParticleCore_coord hψ n
  have hψn_T : ψ n ∈ symCore n T.toPMap.domain := symCore_mono n hD_le hψn_D
  have heq : (dGammaSector n T).toPMap ⟨ψ n, hdom.1 n⟩ = dGammaSectorPre n T.toPMap ⟨ψ n, hψn_T⟩ :=
    ((dGammaSectorPre_le_dGammaSector n T).2 rfl).symm
  rw [heq]
  have hpre : ∀ u (hu : u ∈ symCore n D),
      dGammaSectorPre n T.toPMap ⟨u, symCore_mono n hD_le hu⟩ ∈ symCore n D := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨x, hx, rfl⟩
      let xT : Fin n → T.toPMap.domain := fun i => ⟨x i, hD_le (hx i)⟩
      have hsub : (⟨SymHilbert.symTprod x, symCore_mono n hD_le
            (Submodule.subset_span ⟨x, hx, rfl⟩)⟩ : (dGammaSectorPre n T.toPMap).domain) =
          ⟨SymHilbert.symTprod (fun i => (xT i : ℌ)), symTprod_mem_symCore xT⟩ := rfl
      rw [hsub, dGammaSectorPre_symTprod n T.toPMap xT]
      refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ?_
      refine ⟨Function.update (fun i => (xT i : ℌ)) j (T.toPMap (xT j)), fun i => ?_, rfl⟩
      by_cases hij : i = j
      · subst hij; simpa [xT] using hD_inv (x i) (hx i)
      · simp [Function.update_of_ne hij, xT, hx i]
    | zero =>
      have h0 : (⟨0, symCore_mono n hD_le (Submodule.zero_mem _)⟩ :
          (dGammaSectorPre n T.toPMap).domain) = 0 := rfl
      rw [h0, LinearPMap.map_zero]
      exact Submodule.zero_mem _
    | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      have hadd : (⟨u₁ + u₂, symCore_mono n hD_le (Submodule.add_mem _ hu₁ hu₂)⟩ :
          (dGammaSectorPre n T.toPMap).domain) =
          ⟨u₁, symCore_mono n hD_le hu₁⟩ + ⟨u₂, symCore_mono n hD_le hu₂⟩ := rfl
      rw [hadd, LinearPMap.map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c u₁ hu₁ ih₁ =>
      have hsm : (⟨c • u₁, symCore_mono n hD_le (Submodule.smul_mem _ c hu₁)⟩ :
          (dGammaSectorPre n T.toPMap).domain) = c • ⟨u₁, symCore_mono n hD_le hu₁⟩ := rfl
      rw [hsm, LinearPMap.map_smul]
      exact Submodule.smul_mem _ c ih₁
  exact hpre (ψ n) hψn_D

end FockCommutators

/-! ### 2. Bounded-Momentum Core `boundedMomSub` & `pfFinCore` -/

section BoundedMomCore

/-- Submodule of single-photon states `f : Phot3` with essentially bounded momentum support
(`∃ R ≥ 0, ∀ᵐ k, R < ‖k‖ → f(k) = 0`). -/
def boundedMomSub : Submodule ℂ Phot3 where
  carrier := {f : Phot3 | ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ k ∂(volume : Measure Vec3), R < ‖k‖ → f.toLp k = 0}
  zero_mem' := ⟨0, le_rfl, by
    filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k hk _
    exact hk⟩
  add_mem' := by
    rintro f g ⟨Rf, hRf, hf⟩ ⟨Rg, hRg, hg⟩
    refine ⟨max Rf Rg, le_max_of_le_left hRf, ?_⟩
    filter_upwards [Lp.coeFn_add f.toLp g.toLp, hf, hg] with k hadd2 hfk hgk hgt
    have hgtf : Rf < ‖k‖ := lt_of_le_of_lt (le_max_left Rf Rg) hgt
    have hgtg : Rg < ‖k‖ := lt_of_le_of_lt (le_max_right Rf Rg) hgt
    have h1 : (f + g).toLp = f.toLp + g.toLp := TransversePhotonSpace.toLp_add f g
    rw [h1, hadd2, Pi.add_apply, hfk hgtf, hgk hgtg, add_zero]
  smul_mem' := by
    rintro c f ⟨Rf, hRf, hf⟩
    refine ⟨Rf, hRf, ?_⟩
    filter_upwards [Lp.coeFn_smul c f.toLp, hf] with k hsm hfk hgt
    have h1 : (c • f).toLp = c • f.toLp := TransversePhotonSpace.toLp_smul c f
    rw [h1, hsm, Pi.smul_apply, hfk hgt, smul_zero]

lemma boundedMomSub_le_photonEnergyOp_domain :
    boundedMomSub ≤ (photonEnergyOp 3).toPMap.domain := by
  rintro f ⟨R, hR, hf⟩
  change MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • f.toLp k) 2 volume
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • f.toLp k) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)
  refine ((Lp.memLp f.toLp).norm.const_mul R).mono' hmeas ?_
  filter_upwards [hf] with k hk
  by_cases hgt : R < ‖k‖
  · rw [hk hgt, smul_zero, norm_zero, mul_zero]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hgt) (norm_nonneg _)

lemma boundedMomSub_le_photonMomentumOp_domain (μ : Fin 3) :
    boundedMomSub ≤ (photonMomentumOp 3 μ).toPMap.domain := by
  rintro f ⟨R, hR, hf⟩
  change MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.toLp k) 2 volume
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.toLp k) volume :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)
  refine ((Lp.memLp f.toLp).norm.const_mul R).mono' hmeas ?_
  filter_upwards [hf] with k hk
  by_cases hgt : R < ‖k‖
  · rw [hk hgt, smul_zero, norm_zero, mul_zero]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |k μ| ≤ ‖k‖ := by
      have h := PiLp.norm_apply_le k μ
      rwa [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_right (habs.trans (le_of_not_gt hgt)) (norm_nonneg _)

lemma photonEnergyOp_mem_boundedMomSub (f : Phot3) (hf : f ∈ boundedMomSub) :
    (photonEnergyOp 3).toPMap ⟨f, boundedMomSub_le_photonEnergyOp_domain hf⟩ ∈ boundedMomSub := by
  rcases hf with ⟨R, hR, hsupp⟩
  refine ⟨R, hR, ?_⟩
  filter_upwards [transverseMultOp_coeFn_ae 3 continuous_norm.measurable
    ⟨f, boundedMomSub_le_photonEnergyOp_domain ⟨R, hR, hsupp⟩⟩, hsupp] with k hk hf0 hgt
  dsimp only [photonEnergyOp]
  rw [hk, hf0 hgt, smul_zero]

lemma photonMomentumOp_mem_boundedMomSub (μ : Fin 3) (f : Phot3) (hf : f ∈ boundedMomSub) :
    (photonMomentumOp 3 μ).toPMap ⟨f, boundedMomSub_le_photonMomentumOp_domain μ hf⟩ ∈ boundedMomSub := by
  rcases hf with ⟨R, hR, hsupp⟩
  refine ⟨R, hR, ?_⟩
  filter_upwards [transverseMultOp_coeFn_ae 3
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable
    ⟨f, boundedMomSub_le_photonMomentumOp_domain μ ⟨R, hR, hsupp⟩⟩, hsupp] with k hk hf0 hgt
  dsimp only [photonMomentumOp]
  rw [hk, hf0 hgt, smul_zero]

lemma pfCouplingVec_mem_boundedMomSub {Λ : ℝ} (hΛ : 0 < Λ) (ν : Fin 3) :
    pfCouplingVec hΛ ν ∈ boundedMomSub := by
  refine ⟨Λ, hΛ.le, ?_⟩
  filter_upwards [transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis ν)
    (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)] with k hk hgt
  rw [pfCouplingVec, hk]
  simp [pfCouplingRad, not_le.2 hgt]

lemma annulus_mem_boundedMomSub {δ R : ℝ} (ζ : Phot3)
    (hsupp : ∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) :
    ζ ∈ boundedMomSub := by
  refine ⟨max R 0, le_max_right R 0, ?_⟩
  filter_upwards [hsupp] with k hk hgt
  exact hk fun h => not_lt_of_ge (h.2.trans (le_max_left R 0)) hgt

/-- Finite-particle bounded-momentum Fock core `pfFinCore := finiteParticleCore boundedMomSub`. -/
def pfFinCore : Submodule ℂ Fock3 := finiteParticleCore boundedMomSub

lemma pfFinCore_le_Hf_domain : pfFinCore ≤ (Hf 3).toPMap.domain :=
  (finiteParticleCore_mono boundedMomSub_le_photonEnergyOp_domain).trans
    (finiteParticleCore_le_dGamma_domain (photonEnergyOp 3))

lemma pfFinCore_le_Pf_domain (μ : Fin 3) : pfFinCore ≤ (Pf 3 μ).toPMap.domain :=
  (finiteParticleCore_mono (boundedMomSub_le_photonMomentumOp_domain μ)).trans
    (finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ))

lemma Hf_mem_pfFinCore {φ : Fock3} (hφ : φ ∈ pfFinCore) :
    (Hf 3).toPMap ⟨φ, pfFinCore_le_Hf_domain hφ⟩ ∈ pfFinCore :=
  dGamma_mem_finiteParticleCore (photonEnergyOp 3) boundedMomSub_le_photonEnergyOp_domain
    photonEnergyOp_mem_boundedMomSub hφ

lemma Pf_mem_pfFinCore (μ : Fin 3) {φ : Fock3} (hφ : φ ∈ pfFinCore) :
    (Pf 3 μ).toPMap ⟨φ, pfFinCore_le_Pf_domain μ hφ⟩ ∈ pfFinCore :=
  dGamma_mem_finiteParticleCore (photonMomentumOp 3 μ) (boundedMomSub_le_photonMomentumOp_domain μ)
    (photonMomentumOp_mem_boundedMomSub μ) hφ

lemma fieldOp_mem_pfFinCore {u : Phot3} (hu : u ∈ boundedMomSub) {φ : Fock3} (hφ : φ ∈ pfFinCore) :
    fieldOp u ⟨φ, finiteParticle_le_createDomain u (finiteParticleCore_le_finiteParticle _ hφ)⟩ ∈
      pfFinCore := by
  change create u ⟨φ, finiteParticle_le_createDomain u (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
    annihilate u ⟨φ, finiteParticle_le_createDomain u (finiteParticleCore_le_finiteParticle _ hφ)⟩ ∈
    pfFinCore
  exact Submodule.add_mem _ (create_mem_finiteParticleCore hu hφ) (annihilate_mem_finiteParticleCore u hφ)

lemma pfVelocity_mem_pfFinCore {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3)
    {φ : Fock3} (hφ : φ ∈ pfFinCore) :
    pfVelocity hΛ e μ ⟨φ, pfFinCore_le_Hf_domain hφ⟩ ∈ pfFinCore := by
  unfold pfVelocity
  have h1 : (Pf 3 μ).toPMap ⟨φ, Hf_domain_le_Pf_domain μ (pfFinCore_le_Hf_domain hφ)⟩ =
      (Pf 3 μ).toPMap ⟨φ, pfFinCore_le_Pf_domain μ hφ⟩ := rfl
  have h2 : fieldOp (pfCouplingVec hΛ μ) ⟨φ, Hf_domain_le_createDomain_pfCoupling hΛ μ (pfFinCore_le_Hf_domain hφ)⟩ =
      fieldOp (pfCouplingVec hΛ μ)
        ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ := rfl
  rw [h1, h2]
  exact Submodule.add_mem _ (Pf_mem_pfFinCore μ hφ)
    (Submodule.smul_mem _ (e : ℂ) (fieldOp_mem_pfFinCore (pfCouplingVec_mem_boundedMomSub hΛ μ) hφ))

/-- Formal symmetry of `pfVelocity hΛ e μ` on `D(H_f)`. -/
theorem pfVelocity_isFormalAdjoint {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3)
    (φ ψ : (Hf 3).toPMap.domain) :
    ⟪pfVelocity hΛ e μ φ, ψ.1⟫_ℂ = ⟪φ.1, pfVelocity hΛ e μ ψ⟫_ℂ := by
  unfold pfVelocity
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hPf : ⟪(Pf 3 μ).toPMap ⟨φ.1, Hf_domain_le_Pf_domain μ φ.2⟩, ψ.1⟫_ℂ =
      ⟪φ.1, (Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩⟫_ℂ :=
    (Pf 3 μ).isSymmetric
      (⟨φ.1, Hf_domain_le_Pf_domain μ φ.2⟩ : (Pf 3 μ).toPMap.domain)
      (⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ : (Pf 3 μ).toPMap.domain)
  have hA : ⟪fieldOp (pfCouplingVec hΛ μ) ⟨φ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ φ.2⟩, ψ.1⟫_ℂ =
      ⟪φ.1, fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩⟫_ℂ :=
    fieldOp_isFormalAdjoint (pfCouplingVec hΛ μ)
      ⟨φ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ φ.2⟩
      ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩
  rw [hPf, hA]

end BoundedMomCore

/-! ### 3. Coulomb-Gauge Cancellation & Exact Pull-Through Commutators on `pfFinCore` -/

section PullThroughAlgebra

/-- **Coulomb-gauge transversality cancellation**: for every `ζ ∈ boundedMomSub`,
`∑_ν ⟪u_{Λ,0,ν}, k_ν ζ⟫_ℂ = 0`. -/
theorem sum_inner_pfCouplingVec_mulCoord_eq_zero {Λ : ℝ} (hΛ : 0 < Λ)
    {ζ : Phot3} (hζ : ζ ∈ boundedMomSub) :
    ∑ ν : Fin 3,
      ⟪pfCouplingVec hΛ ν,
        (photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩⟫_ℂ = 0 := by
  have hterm : ∀ ν : Fin 3,
      ⟪pfCouplingVec hΛ ν,
        (photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩⟫_ℂ =
      ∫ k : Vec3, ⟪(pfCouplingVec hΛ ν).toLp k,
        ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩).toLp k⟫_ℂ :=
    fun ν => by rw [← TransversePhotonSpace.inner_toLp, L2.inner_def]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun ν _ => L2.integrable_inner _ _]
  have hzero_ae : (fun k : Vec3 => ∑ ν : Fin 3,
      ⟪(pfCouplingVec hΛ ν).toLp k,
        ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩).toLp k⟫_ℂ) =ᵐ[volume]
      fun _ => (0 : ℂ) := by
    have hu : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
        (pfCouplingVec hΛ ν).toLp k =
          (pfCouplingRad Λ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k (stdBasis ν)) := fun ν =>
      transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis ν)
        (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)
    have hζk : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
        ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩).toLp k =
          (k ν : ℂ) • ζ.toLp k := fun ν =>
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) ν).measurable
        ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩
    filter_upwards [ae_all_iff.mpr hu, ae_all_iff.mpr hζk] with k huk hζkk
    have hexpand : ∑ ν : Fin 3,
          ⟪(pfCouplingVec hΛ ν).toLp k,
            ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩).toLp k⟫_ℂ =
        (pfCouplingRad Λ ‖k‖ : ℂ) * ∑ μ : Fin 3,
          ((∑ ν : Fin 3, (transverseProj k (stdBasis ν) μ : ℝ) * k ν : ℝ) : ℂ) * ζ.toLp k μ := by
      have h1 : ∀ ν : Fin 3,
          ⟪(pfCouplingVec hΛ ν).toLp k,
            ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩).toLp k⟫_ℂ =
          (pfCouplingRad Λ ‖k‖ : ℂ) * ∑ μ : Fin 3,
            (((transverseProj k (stdBasis ν) μ : ℝ) * k ν : ℝ) : ℂ) * ζ.toLp k μ := fun ν => by
        rw [huk ν, hζkk ν, inner_smul_left, inner_smul_right, Complex.conj_ofReal, PiLp.inner_apply,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [RCLike.inner_apply, vecToComplex_apply, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Complex.ofReal_sum]
    rw [hexpand]
    have htr : ∀ μ : Fin 3, ∑ ν : Fin 3, (transverseProj k (stdBasis ν) μ : ℝ) * k ν = 0 := fun μ => by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hproj : ∀ ν : Fin 3,
            transverseProj k (stdBasis ν) μ =
              stdBasis ν μ - (k ν / ‖k‖ ^ 2) * k μ := fun ν => by
          have hk_in : ⟪k, stdBasis (d := 3) ν⟫_ℝ = k ν := by
            rw [PiLp.inner_apply, Finset.sum_eq_single ν]
            · simp [stdBasis_apply]
            · intro i _ hi; simp [stdBasis_apply, hi]
            · intro h; exact absurd (Finset.mem_univ ν) h
          simp [transverseProj, hk0, hk_in, PiLp.sub_apply, PiLp.smul_apply]
        simp_rw [hproj, sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ ν : Fin 3, stdBasis (d := 3) ν μ * k ν = k μ := by
          rw [Finset.sum_eq_single μ]
          · simp [stdBasis_apply]
          · intro ν _ hνμ; simp [stdBasis_apply, hνμ.symm]
          · intro h; exact absurd (Finset.mem_univ μ) h
        have h2 : ∑ ν : Fin 3, k ν / ‖k‖ ^ 2 * k μ * k ν = k μ := by
          have hpull : ∑ ν : Fin 3, k ν / ‖k‖ ^ 2 * k μ * k ν =
              (∑ ν : Fin 3, k ν ^ 2) / ‖k‖ ^ 2 * k μ := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => by ring
          have hnorm2 : ∑ ν : Fin 3, k ν ^ 2 = ‖k‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun ν _ => by rw [Real.norm_eq_abs, sq_abs]
          have hkn0 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk0)
          rw [hpull, hnorm2, div_self hkn0, one_mul]
        rw [h1, h2, sub_self]
    simp [htr]
  rw [integral_congr_ae hzero_ae, integral_zero]

/-- **Single-velocity pull-through commutator on `pfFinCore`**:
`V_ν (a*(ζ) φ) - a*(ζ) (V_ν φ) = a*(k_ν ζ) φ + e ⟪u_ν, ζ⟫_ℂ • φ`. -/
theorem commutator_pfVelocity_create_pfFinCore {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (ν : Fin 3)
    {ζ : Phot3} (hζ : ζ ∈ boundedMomSub) {φ : Fock3} (hφ : φ ∈ pfFinCore) :
    let hφ_c : φ ∈ createDomain ζ :=
      finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hφ)
    let hφ_kc : φ ∈ createDomain ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩) :=
      finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)
    let hVφ_c : pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ ∈ createDomain ζ :=
      finiteParticle_le_createDomain ζ
        (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν hφ))
    let hcφ_Hf : create ζ ⟨φ, hφ_c⟩ ∈ (Hf 3).toPMap.domain :=
      pfFinCore_le_Hf_domain (create_mem_finiteParticleCore hζ hφ)
    pfVelocity hΛ e ν ⟨create ζ ⟨φ, hφ_c⟩, hcφ_Hf⟩ -
        create ζ ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩, hVφ_c⟩ =
      create ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩) ⟨φ, hφ_kc⟩ +
        (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • φ := by
  intro hφ_c hφ_kc hVφ_c hcφ_Hf
  have hφ_fin : φ ∈ finiteParticle Phot3 := finiteParticleCore_le_finiteParticle _ hφ
  have hφ_Pf : φ ∈ finiteParticleCore (photonMomentumOp 3 ν).toPMap.domain :=
    finiteParticleCore_mono (boundedMomSub_le_photonMomentumOp_domain ν) hφ
  have hPf_comm := commutator_dGamma_create_finiteParticleCore (photonMomentumOp 3 ν)
    ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩ hφ_Pf
  have hA_comm := commutator_fieldOp_create_finiteParticle (pfCouplingVec hΛ ν) ζ hφ_fin
  have hcr_split : create ζ ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩, hVφ_c⟩ =
      create ζ ⟨(Pf 3 ν).toPMap ⟨φ, pfFinCore_le_Pf_domain ν hφ⟩,
          finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Pf_mem_pfFinCore ν hφ))⟩ +
      (e : ℂ) • create ζ ⟨fieldOp (pfCouplingVec hΛ ν) ⟨φ, finiteParticle_le_createDomain _ hφ_fin⟩,
          finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle _ hφ_fin)⟩ := by
    have hsub : (⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩, hVφ_c⟩ : (create ζ).domain) =
        ⟨(Pf 3 ν).toPMap ⟨φ, pfFinCore_le_Pf_domain ν hφ⟩,
          finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Pf_mem_pfFinCore ν hφ))⟩ +
        (e : ℂ) • ⟨fieldOp (pfCouplingVec hΛ ν) ⟨φ, finiteParticle_le_createDomain _ hφ_fin⟩,
          finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle _ hφ_fin)⟩ := rfl
    exact (congrArg (create ζ) hsub).trans ((LinearPMap.map_add _ _ _).trans (by rw [LinearPMap.map_smul]))
  rw [hcr_split]
  unfold pfVelocity
  have hPf_l : (Pf 3 ν).toPMap ⟨create ζ ⟨φ, hφ_c⟩, Hf_domain_le_Pf_domain ν hcφ_Hf⟩ -
      create ζ ⟨(Pf 3 ν).toPMap ⟨φ, pfFinCore_le_Pf_domain ν hφ⟩,
        finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Pf_mem_pfFinCore ν hφ))⟩ =
      create ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩) ⟨φ, hφ_kc⟩ :=
    hPf_comm
  have hA_l : fieldOp (pfCouplingVec hΛ ν) ⟨create ζ ⟨φ, hφ_c⟩, Hf_domain_le_createDomain_pfCoupling hΛ ν hcφ_Hf⟩ -
      create ζ ⟨fieldOp (pfCouplingVec hΛ ν) ⟨φ, finiteParticle_le_createDomain _ hφ_fin⟩,
        finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle _ hφ_fin)⟩ =
      ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • φ :=
    hA_comm
  calc ((Pf 3 ν).toPMap ⟨create ζ ⟨φ, hφ_c⟩, Hf_domain_le_Pf_domain ν hcφ_Hf⟩ +
          (e : ℂ) • fieldOp (pfCouplingVec hΛ ν) ⟨create ζ ⟨φ, hφ_c⟩, Hf_domain_le_createDomain_pfCoupling hΛ ν hcφ_Hf⟩) -
        (create ζ ⟨(Pf 3 ν).toPMap ⟨φ, pfFinCore_le_Pf_domain ν hφ⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Pf_mem_pfFinCore ν hφ))⟩ +
          (e : ℂ) • create ζ ⟨fieldOp (pfCouplingVec hΛ ν) ⟨φ, finiteParticle_le_createDomain _ hφ_fin⟩,
            finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle _ hφ_fin)⟩)
      = ((Pf 3 ν).toPMap ⟨create ζ ⟨φ, hφ_c⟩, Hf_domain_le_Pf_domain ν hcφ_Hf⟩ -
          create ζ ⟨(Pf 3 ν).toPMap ⟨φ, pfFinCore_le_Pf_domain ν hφ⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Pf_mem_pfFinCore ν hφ))⟩) +
        (e : ℂ) • (fieldOp (pfCouplingVec hΛ ν) ⟨create ζ ⟨φ, hφ_c⟩, Hf_domain_le_createDomain_pfCoupling hΛ ν hcφ_Hf⟩ -
          create ζ ⟨fieldOp (pfCouplingVec hΛ ν) ⟨φ, finiteParticle_le_createDomain _ hφ_fin⟩,
            finiteParticle_le_createDomain ζ (fieldOp_mem_finiteParticle _ hφ_fin)⟩) := by
          rw [smul_sub]; abel
    _ = create ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩) ⟨φ, hφ_kc⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • φ := by rw [hPf_l, hA_l]

/-- **Exact kinetic-energy pull-through commutator on `pfFinCore`** (using Coulomb transversality
`∑_ν ⟪u_ν, k_ν ζ⟫ = 0` to eliminate the scalar double-commutator term):
`∑_ν V_ν² (a*(ζ) φ) - a*(ζ) (∑_ν V_ν² φ) = 2 ∑_ν a*(k_ν ζ) (V_ν φ) + ∑_ν a*(k_ν² ζ) φ + 2 e ∑_ν ⟪u_ν, ζ⟫ V_ν φ`. -/
theorem commutator_pfVelocity_sq_sum_create_pfFinCore {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ)
    {ζ : Phot3} (hζ : ζ ∈ boundedMomSub) {φ : Fock3} (hφ : φ ∈ pfFinCore) :
    let hφ_c : φ ∈ createDomain ζ :=
      finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hφ)
    let hcφ_core : create ζ ⟨φ, hφ_c⟩ ∈ pfFinCore := create_mem_finiteParticleCore hζ hφ
    let hV_core : ∀ ν : Fin 3, pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ ∈ pfFinCore :=
      fun ν => pfVelocity_mem_pfFinCore hΛ e ν hφ
    let hV2_core : (∑ ν : Fin 3, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
        pfFinCore_le_Hf_domain (hV_core ν)⟩) ∈ pfFinCore :=
      Submodule.sum_mem _ fun ν _ => pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)
    (∑ ν : Fin 3, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨create ζ ⟨φ, hφ_c⟩, pfFinCore_le_Hf_domain hcφ_core⟩,
        pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hcφ_core)⟩) -
      create ζ ⟨∑ ν : Fin 3, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
          pfFinCore_le_Hf_domain (hV_core ν)⟩,
        finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hV2_core)⟩ =
      (2 : ℂ) • (∑ ν : Fin 3,
        create ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩)
          ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩) +
      (∑ ν : Fin 3,
        create ((photonMomentumOp 3 ν).toPMap
          ⟨(photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩,
            boundedMomSub_le_photonMomentumOp_domain ν (photonMomentumOp_mem_boundedMomSub ν ζ hζ)⟩)
          ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩) +
      (2 * e : ℂ) • (∑ ν : Fin 3,
        ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩) := by
  intro hφ_c hcφ_core hV_core hV2_core
  -- Linearity of `pfVelocity` on `D(H_f)`
  have hV_add : ∀ (ν : Fin 3) (u w : (Hf 3).toPMap.domain),
      pfVelocity hΛ e ν (u + w) = pfVelocity hΛ e ν u + pfVelocity hΛ e ν w := fun ν u w => by
    unfold pfVelocity
    have h1 : (⟨(u + w).1, Hf_domain_le_Pf_domain ν (u + w).2⟩ : (Pf 3 ν).toPMap.domain) =
        ⟨u.1, Hf_domain_le_Pf_domain ν u.2⟩ + ⟨w.1, Hf_domain_le_Pf_domain ν w.2⟩ := rfl
    have h2 : (⟨(u + w).1, Hf_domain_le_createDomain_pfCoupling hΛ ν (u + w).2⟩ :
        (fieldOp (pfCouplingVec hΛ ν)).domain) =
        ⟨u.1, Hf_domain_le_createDomain_pfCoupling hΛ ν u.2⟩ +
        ⟨w.1, Hf_domain_le_createDomain_pfCoupling hΛ ν w.2⟩ := rfl
    rw [h1, h2, LinearPMap.map_add, LinearPMap.map_add, smul_add]; abel
  have hV_smul : ∀ (ν : Fin 3) (c : ℂ) (u : (Hf 3).toPMap.domain),
      pfVelocity hΛ e ν (c • u) = c • pfVelocity hΛ e ν u := fun ν c u => by
    unfold pfVelocity
    have h1 : (⟨(c • u).1, Hf_domain_le_Pf_domain ν (c • u).2⟩ : (Pf 3 ν).toPMap.domain) =
        c • ⟨u.1, Hf_domain_le_Pf_domain ν u.2⟩ := rfl
    have h2 : (⟨(c • u).1, Hf_domain_le_createDomain_pfCoupling hΛ ν (c • u).2⟩ :
        (fieldOp (pfCouplingVec hΛ ν)).domain) =
        c • ⟨u.1, Hf_domain_le_createDomain_pfCoupling hΛ ν u.2⟩ := rfl
    rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul, smul_add, smul_comm]
  -- Distribute `create ζ` over the sum of `V_ν² φ`
  have hcr_sum : create ζ ⟨∑ ν : Fin 3, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
          pfFinCore_le_Hf_domain (hV_core ν)⟩,
        finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hV2_core)⟩ =
      ∑ ν : Fin 3, create ζ ⟨pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
          pfFinCore_le_Hf_domain (hV_core ν)⟩,
        finiteParticle_le_createDomain ζ
          (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩ := by
    have hsub : (⟨∑ ν : Fin 3, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            pfFinCore_le_Hf_domain (hV_core ν)⟩,
          finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hV2_core)⟩ :
        (create ζ).domain) =
        ∑ ν : Fin 3, (⟨pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            pfFinCore_le_Hf_domain (hV_core ν)⟩,
          finiteParticle_le_createDomain ζ
            (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩ :
          (create ζ).domain) := by
      apply Subtype.ext; simp only [Submodule.coe_sum]
    exact (congrArg (create ζ) hsub).trans (map_sum (create ζ).toFun _ Finset.univ)
  rw [hcr_sum, ← Finset.sum_sub_distrib]
  -- Compute each coordinate term `[V_ν², a*(ζ)] φ`
  have hcoord : ∀ ν : Fin 3,
      pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨create ζ ⟨φ, hφ_c⟩, pfFinCore_le_Hf_domain hcφ_core⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hcφ_core)⟩ -
        create ζ ⟨pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            pfFinCore_le_Hf_domain (hV_core ν)⟩,
          finiteParticle_le_createDomain ζ
            (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩ =
      (2 : ℂ) • create ((photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩)
          ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
        create ((photonMomentumOp 3 ν).toPMap
          ⟨(photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩,
            boundedMomSub_le_photonMomentumOp_domain ν (photonMomentumOp_mem_boundedMomSub ν ζ hζ)⟩)
          ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
        (2 * e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ +
        (e : ℂ) • ⟪pfCouplingVec hΛ ν,
          (photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩⟫_ℂ • φ := by
    intro ν
    let ζk : Phot3 := (photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩
    have hζk : ζk ∈ boundedMomSub := photonMomentumOp_mem_boundedMomSub ν ζ hζ
    have hc1 := commutator_pfVelocity_create_pfFinCore hΛ e ν hζ hφ
    have hV_cφ_eq : pfVelocity hΛ e ν ⟨create ζ ⟨φ, hφ_c⟩, pfFinCore_le_Hf_domain hcφ_core⟩ =
        create ζ ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
          create ζk ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • φ := by
      have := eq_add_of_sub_eq hc1
      rw [this]; abel
    have hcφ_V : create ζ ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
          finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ ∈ pfFinCore :=
      create_mem_finiteParticleCore hζ (hV_core ν)
    have hck_φ : create ζk ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ ∈
        pfFinCore :=
      create_mem_finiteParticleCore hζk hφ
    have hsub_dom : (⟨pfVelocity hΛ e ν ⟨create ζ ⟨φ, hφ_c⟩, pfFinCore_le_Hf_domain hcφ_core⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hcφ_core)⟩ : (Hf 3).toPMap.domain) =
        ⟨_, pfFinCore_le_Hf_domain hcφ_V⟩ +
        ⟨_, pfFinCore_le_Hf_domain hck_φ⟩ +
        ((e : ℂ) * ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ) • ⟨φ, pfFinCore_le_Hf_domain hφ⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hV_cφ_eq, mul_smul]
    rw [hsub_dom, hV_add, hV_add, hV_smul]
    have hc2 := commutator_pfVelocity_create_pfFinCore hΛ e ν hζ (hV_core ν)
    have hc3 := commutator_pfVelocity_create_pfFinCore hΛ e ν hζk hφ
    have h2 : pfVelocity hΛ e ν ⟨_, pfFinCore_le_Hf_domain hcφ_V⟩ -
          create ζ ⟨pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
              pfFinCore_le_Hf_domain (hV_core ν)⟩,
            finiteParticle_le_createDomain ζ
              (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩ =
        create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ := hc2
    have h3 : pfVelocity hΛ e ν ⟨_, pfFinCore_le_Hf_domain hck_φ⟩ =
        create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
          create ((photonMomentumOp 3 ν).toPMap ⟨ζk, boundedMomSub_le_photonMomentumOp_domain ν hζk⟩)
            ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζk⟫_ℂ • φ := by
      have := eq_add_of_sub_eq hc3
      rw [this]; abel
    rw [h3]
    calc (pfVelocity hΛ e ν ⟨_, pfFinCore_le_Hf_domain hcφ_V⟩ +
            (create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
                finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
              create ((photonMomentumOp 3 ν).toPMap ⟨ζk, boundedMomSub_le_photonMomentumOp_domain ν hζk⟩)
                ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
              (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζk⟫_ℂ • φ) +
            ((e : ℂ) * ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ) • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩) -
          create ζ ⟨pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
              pfFinCore_le_Hf_domain (hV_core ν)⟩,
            finiteParticle_le_createDomain ζ
              (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩
        = (pfVelocity hΛ e ν ⟨_, pfFinCore_le_Hf_domain hcφ_V⟩ -
            create ζ ⟨pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
                pfFinCore_le_Hf_domain (hV_core ν)⟩,
              finiteParticle_le_createDomain ζ
                (finiteParticleCore_le_finiteParticle _ (pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩) +
          create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
              finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
          create ((photonMomentumOp 3 ν).toPMap ⟨ζk, boundedMomSub_le_photonMomentumOp_domain ν hζk⟩)
            ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
          ((e : ℂ) * ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ) • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζk⟫_ℂ • φ := by abel
      _ = (create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
              finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
            (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩) +
          create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
              finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
          create ((photonMomentumOp 3 ν).toPMap ⟨ζk, boundedMomSub_le_photonMomentumOp_domain ν hζk⟩)
            ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
          ((e : ℂ) * ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ) • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζk⟫_ℂ • φ := by rw [h2]
      _ = (2 : ℂ) • create ζk ⟨pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩,
              finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩ +
          create ((photonMomentumOp 3 ν).toPMap ⟨ζk, boundedMomSub_le_photonMomentumOp_domain ν hζk⟩)
            ⟨φ, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ)⟩ +
          (2 * e : ℂ) • ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • pfVelocity hΛ e ν ⟨φ, pfFinCore_le_Hf_domain hφ⟩ +
          (e : ℂ) • ⟪pfCouplingVec hΛ ν, ζk⟫_ℂ • φ := by
          rw [two_smul, show (2 * e : ℂ) = (e : ℂ) + (e : ℂ) by ring, add_smul, mul_smul]
          abel
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.smul_sum]
  have htrans_zero : ∑ ν : Fin 3,
      ⟪pfCouplingVec hΛ ν,
        (photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩⟫_ℂ • φ = 0 := by
    rw [← Finset.sum_smul, sum_inner_pfCouplingVec_mulCoord_eq_zero hΛ hζ, zero_smul]
  rw [htrans_zero, smul_zero, add_zero]

/-! ### 4. Discharge of `hweak` and One-Shot Core Assembly for Paper II Theorem 3.1 -/

private lemma inner_create_eq_integral_pointwise (u : (Hf 3).toPMap.domain) (φ : Fock3)
    {δ : ℝ} (hδ : 0 < δ) {g : Phot3}
    (hg_supp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → g.toLp k = 0) :
    let u_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨u.1, (Hf_domain_le_weightedAnnihilate_sqrt u).1⟩
    ∀ hφ_c : φ ∈ createDomain g,
      ⟪create g ⟨φ, hφ_c⟩, u.1⟫_ℂ =
        ∫ k : Vec3, ∑ μ : Fin 3, conj (g.toLp k μ) * ⟪φ, pointwiseAnnihilate u_a k μ⟫_ℂ := by
  intro u_a hφ_c
  obtain ⟨g₀, hg₀⟩ := exists_preimage_sqrtPhotonEnergyOp_of_ir_cutoff hδ hg_supp
  obtain ⟨hu_c, hint, hboch⟩ := fact_pullthrough_i_bochner u_a g₀ hg₀
  have hcr : ⟪create g ⟨φ, hφ_c⟩, u.1⟫_ℂ = ⟪φ, annihilate g ⟨u.1, hu_c⟩⟫_ℂ :=
    inner_create_eq_inner_annihilate g ⟨φ, hφ_c⟩ ⟨u.1, hu_c⟩
  rw [hcr, hboch]
  change innerSL ℂ φ (∫ k : Vec3, ∑ μ : Fin 3, conj (g.toLp k μ) • pointwiseAnnihilate u_a k μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℂ φ) hint]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change ⟪φ, ∑ μ : Fin 3, conj (g.toLp k μ) • pointwiseAnnihilate u_a k μ⟫_ℂ = _
  rw [inner_sum]
  refine Finset.sum_congr rfl fun μ _ => inner_smul_right _ _ _

/-- **Smeared Weak Pull-Through Discharge (`pullthrough_weak_of_pfFinCore`)**:
given ANY Pauli–Fierz `RealFiberSystem 3 Fock3` whose zero-momentum fiber `H(0)` acts on the
finite-particle bounded-momentum core `pfFinCore` by
`H(0) χ = (1/(2m)) ∑_ν V_ν (V_ν χ) + H_f χ`, proves the EXACT smeared weak pull-through identity
`hweak` of `PullThrough.partI_theorem_3_1_of_pf_realFiberSystem` for EVERY `φ₀ ∈ pfFinCore`,
EVERY `ψ ∈ D(H(0))`, `r = (H(0) - E_0) ψ ∈ D(H_f)`, and EVERY annulus-supported `ζ : Phot3`! -/
theorem pullthrough_weak_of_pfFinCore (S : RealFiberSystem 3 Fock3)
    {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ)
    (hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain)
    (hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1)
    (hcore_dom : pfFinCore ≤ (S.H 0).toPMap.domain)
    (hH0_core : ∀ (χ : Fock3) (hχ : χ ∈ pfFinCore),
      (S.H 0).toPMap ⟨χ, hcore_dom hχ⟩ =
        ((1 / (2 * S.m) : ℝ) : ℂ) • (∑ ν : Fin 3,
          pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
            pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
        (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩)
    (φ₀ : Fock3) (hφ₀ : φ₀ ∈ pfFinCore)
    (ψ : (S.H 0).toPMap.domain) (r : (Hf 3).toPMap.domain)
    (hr_eq : r.1 = (S.H 0).toPMap ψ - (S.E 0 : ℂ) • ψ.1)
    {δ R : ℝ} (hδ : 0 < δ) (ζ : Phot3)
    (hζ_supp : ∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) :
    let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf 0 ψ.2⟩).1⟩
    let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
    ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
      ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀, by rw [hdom_eq k.ofLp]; exact hcore_dom hφ₀⟩ -
          ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀,
        pointwiseAnnihilate ψ_a k μ⟫_ℂ =
    ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
      ⟪φ₀,
        pointwiseAnnihilate r_a k μ -
          ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ := by
  intro ψ_a r_a
  have hζ : ζ ∈ boundedMomSub := annulus_mem_boundedMomSub ζ hζ_supp
  have hζ_ir : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → ζ.toLp k = 0 := by
    filter_upwards [hζ_supp] with k hk hlt
    exact hk fun h => not_lt_of_ge h.1 hlt
  have hφ₀_c : φ₀ ∈ createDomain ζ :=
    finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hφ₀)
  have hcφ₀ : create ζ ⟨φ₀, hφ₀_c⟩ ∈ pfFinCore := create_mem_finiteParticleCore hζ hφ₀
  -- Step 1: By self-adjointness of `H(0)` and `r = (H(0) - E_0) ψ`:
  -- `⟪(H(0) - E_0) (a*(ζ) φ₀), ψ⟫ = ⟪a*(ζ) φ₀, r⟫`.
  have hlhs_sa : ⟪(S.H 0).toPMap ⟨create ζ ⟨φ₀, hφ₀_c⟩, hcore_dom hcφ₀⟩ -
        (S.E 0 : ℂ) • create ζ ⟨φ₀, hφ₀_c⟩, ψ.1⟫_ℂ =
      ⟪create ζ ⟨φ₀, hφ₀_c⟩, r.1⟫_ℂ := by
    rw [hr_eq, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, (S.H 0).isSymmetric ⟨create ζ ⟨φ₀, hφ₀_c⟩, hcore_dom hcφ₀⟩ ψ]
  -- Step 2: Expand `(H(0) - E_0) (a*(ζ) φ₀)` via our exact commutators on `pfFinCore`.
  let ζ_ω : Phot3 := (photonEnergyOp 3).toPMap ⟨ζ, boundedMomSub_le_photonEnergyOp_domain hζ⟩
  let ζ_k : Fin 3 → Phot3 := fun ν =>
    (photonMomentumOp 3 ν).toPMap ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩
  let ζ_k2 : Fin 3 → Phot3 := fun ν =>
    (photonMomentumOp 3 ν).toPMap ⟨ζ_k ν, boundedMomSub_le_photonMomentumOp_domain ν
      (photonMomentumOp_mem_boundedMomSub ν ζ hζ)⟩
  have hV_core : ∀ ν : Fin 3, pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩ ∈ pfFinCore :=
    fun ν => pfVelocity_mem_pfFinCore hΛ e ν hφ₀
  have hH0_core_mem : (S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩ ∈ pfFinCore := by
    rw [hH0_core φ₀ hφ₀]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ν _ =>
      pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν))) (Hf_mem_pfFinCore hφ₀)
  have hcomm_kin := commutator_pfVelocity_sq_sum_create_pfFinCore hΛ e hζ hφ₀
  have hcomm_Hf := commutator_dGamma_create_finiteParticleCore (photonEnergyOp 3)
    ⟨ζ, boundedMomSub_le_photonEnergyOp_domain hζ⟩
    (finiteParticleCore_mono boundedMomSub_le_photonEnergyOp_domain hφ₀)
  have hH0_comm :
      (S.H 0).toPMap ⟨create ζ ⟨φ₀, hφ₀_c⟩, hcore_dom hcφ₀⟩ - (S.E 0 : ℂ) • create ζ ⟨φ₀, hφ₀_c⟩ =
        create ζ ⟨(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem)⟩ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3,
            create (ζ_k ν) ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
              finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩) +
          ((1 / (2 * S.m) : ℝ) : ℂ) • (∑ ν : Fin 3,
            create (ζ_k2 ν) ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩) +
          create ζ_ω ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩ -
          (S.E 0 : ℂ) • create ζ ⟨φ₀, hφ₀_c⟩ +
          ((e / S.m : ℝ) : ℂ) • (∑ ν : Fin 3,
            ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ • pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩) := by
    have hcr_H0 : create ζ ⟨(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem)⟩ =
        ((1 / (2 * S.m) : ℝ) : ℂ) • create ζ ⟨∑ ν : Fin 3,
              pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
                pfFinCore_le_Hf_domain (hV_core ν)⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _
              (Submodule.sum_mem _ fun ν _ => pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩ +
        create ζ ⟨(Hf 3).toPMap ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Hf_mem_pfFinCore hφ₀))⟩ := by
      have hsub : (⟨(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem)⟩ :
          (create ζ).domain) =
          ((1 / (2 * S.m) : ℝ) : ℂ) • ⟨∑ ν : Fin 3,
              pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
                pfFinCore_le_Hf_domain (hV_core ν)⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _
              (Submodule.sum_mem _ fun ν _ => pfVelocity_mem_pfFinCore hΛ e ν (hV_core ν)))⟩ +
          ⟨(Hf 3).toPMap ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Hf_mem_pfFinCore hφ₀))⟩ := by
        apply Subtype.ext; exact hH0_core φ₀ hφ₀
      exact (congrArg (create ζ) hsub).trans ((LinearPMap.map_add _ _ _).trans (by rw [LinearPMap.map_smul]))
    rw [hH0_core _ hcφ₀, hcr_H0]
    have hkin_eq := eq_add_of_sub_eq hcomm_kin
    have hHf_eq := eq_add_of_sub_eq hcomm_Hf
    change ((1 / (2 * S.m) : ℝ) : ℂ) • _ + (Hf 3).toPMap ⟨create ζ ⟨φ₀, hφ₀_c⟩, pfFinCore_le_Hf_domain hcφ₀⟩ - _ = _
    rw [hkin_eq]
    have hHf_eq' : (Hf 3).toPMap ⟨create ζ ⟨φ₀, hφ₀_c⟩, pfFinCore_le_Hf_domain hcφ₀⟩ =
        create ζ_ω ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩ +
        create ζ ⟨(Hf 3).toPMap ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ (Hf_mem_pfFinCore hφ₀))⟩ :=
      hHf_eq
    rw [hHf_eq', smul_add, smul_add, smul_add, smul_smul, smul_smul]
    have hc2 : ((1 / (2 * S.m) : ℝ) : ℂ) * (2 : ℂ) = ((1 / S.m : ℝ) : ℂ) := by
      have hm0 : (S.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 S.hm.ne'
      push_cast; field_simp [hm0]
    have hc2e : ((1 / (2 * S.m) : ℝ) : ℂ) * (2 * e : ℂ) = ((e / S.m : ℝ) : ℂ) := by
      have hm0 : (S.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 S.hm.ne'
      push_cast; field_simp [hm0]
    rw [hc2, hc2e]
    abel
  -- Step 3: Evaluate EVERY inner product with `ψ` (and `r`) as a Bochner integral over `k : Vec3`
  let hψ_Hf : (Hf 3).toPMap.domain := ⟨ψ.1, hdom_Hf 0 ψ.2⟩
  -- Pointwise a.e. formulas for `ζ_ω`, `ζ_k`, `ζ_k2` and their IR support
  have hζω_ae : (ζ_ω.toLp : Vec3 → Vec3C) =ᵐ[volume] fun k => (‖k‖ : ℂ) • ζ.toLp k :=
    transverseMultOp_coeFn_ae 3 continuous_norm.measurable ⟨ζ, boundedMomSub_le_photonEnergyOp_domain hζ⟩
  have hζk_ae : ∀ ν : Fin 3, (ζ_k ν).toLp =ᵐ[volume] fun k => (k ν : ℂ) • ζ.toLp k := fun ν =>
    transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) ν).measurable
      ⟨ζ, boundedMomSub_le_photonMomentumOp_domain ν hζ⟩
  have hζk2_ae : ∀ ν : Fin 3, (ζ_k2 ν).toLp =ᵐ[volume] fun k => ((k ν ^ 2 : ℝ) : ℂ) • ζ.toLp k := fun ν => by
    filter_upwards [transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) ν).measurable
        ⟨ζ_k ν, boundedMomSub_le_photonMomentumOp_domain ν (photonMomentumOp_mem_boundedMomSub ν ζ hζ)⟩,
      hζk_ae ν] with k h1 h2
    dsimp only [ζ_k2, photonMomentumOp]
    rw [h1, h2, smul_smul]
    congr 1; push_cast; ring
  have hζω_ir : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → ζ_ω.toLp k = 0 := by
    filter_upwards [hζω_ae, hζ_ir] with k h1 h2 hlt; rw [h1, h2 hlt, smul_zero]
  have hζk_ir : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → (ζ_k ν).toLp k = 0 := fun ν => by
    filter_upwards [hζk_ae ν, hζ_ir] with k h1 h2 hlt; rw [h1, h2 hlt, smul_zero]
  have hζk2_ir : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → (ζ_k2 ν).toLp k = 0 := fun ν => by
    filter_upwards [hζk2_ae ν, hζ_ir] with k h1 h2 hlt; rw [h1, h2 hlt, smul_zero]
  -- Integrability helper: `k ↦ ∑_μ conj(g(k)_μ) * ⟪χ, a_μ(k) u⟫` is integrable for IR-cutoff `g`
  have hint_pair : ∀ (u : (Hf 3).toPMap.domain) (χ : Fock3) (g : Phot3),
      (∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → g.toLp k = 0) →
      Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (g.toLp k μ) *
        ⟪χ, pointwiseAnnihilate ⟨u.1, (Hf_domain_le_weightedAnnihilate_sqrt u).1⟩ k μ⟫_ℂ) volume := by
    intro u χ g hg_ir
    obtain ⟨g₀, hg₀⟩ := exists_preimage_sqrtPhotonEnergyOp_of_ir_cutoff hδ hg_ir
    have hboch := (fact_pullthrough_i_bochner ⟨u.1, (Hf_domain_le_weightedAnnihilate_sqrt u).1⟩ g₀ hg₀).2.1
    have hcomp := (innerSL ℂ χ).integrable_comp hboch
    refine hcomp.congr (Eventually.of_forall fun k => ?_)
    change ⟪χ, ∑ μ : Fin 3, conj (g.toLp k μ) •
        pointwiseAnnihilate ⟨u.1, (Hf_domain_le_weightedAnnihilate_sqrt u).1⟩ k μ⟫_ℂ = _
    rw [inner_sum]
    exact Finset.sum_congr rfl fun μ _ => inner_smul_right _ _ _
  -- Inner-product identity `⟪LHS_comm, ψ⟫ = ⟪a*(ζ) φ₀, r⟫`
  have hinner_eq :
      ⟪create ζ ⟨(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem)⟩, ψ.1⟫_ℂ +
        ((1 / S.m : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪create (ζ_k ν) ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩, ψ.1⟫_ℂ) +
        ((1 / (2 * S.m) : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪create (ζ_k2 ν) ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ) +
        ⟪create ζ_ω ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ -
        (S.E 0 : ℂ) * ⟪create ζ ⟨φ₀, hφ₀_c⟩, ψ.1⟫_ℂ =
      ⟪create ζ ⟨φ₀, hφ₀_c⟩, r.1⟫_ℂ -
        ((e / S.m : ℝ) : ℂ) * ∑ ν : Fin 3,
          conj ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ * ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ := by
    have h := hlhs_sa
    rw [hH0_comm] at h
    simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal, sum_inner] at h
    have hV_sym : ∀ ν : Fin 3,
        ⟪pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩, ψ.1⟫_ℂ =
        ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ := fun ν =>
      pfVelocity_isFormalAdjoint hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩ ⟨ψ.1, hdom_Hf 0 ψ.2⟩
    simp_rw [hV_sym] at h
    exact eq_sub_of_add_eq h
  -- Rewrite every piece of the LHS as a single Bochner integral
  have hL1 := inner_create_eq_integral_pointwise hψ_Hf ((S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩) hδ hζ_ir
    (finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem))
  have hL2 : ∀ ν : Fin 3,
      ⟪create (ζ_k ν) ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
          finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩, ψ.1⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ((k ν : ℂ) * ⟪pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩, pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
    intro ν
    rw [inner_create_eq_integral_pointwise hψ_Hf _ hδ (hζk_ir ν)]
    refine integral_congr_ae ?_
    filter_upwards [hζk_ae ν] with k hk
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hk, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  have hL3 : ∀ ν : Fin 3,
      ⟪create (ζ_k2 ν) ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        (((k ν ^ 2 : ℝ) : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
    intro ν
    rw [inner_create_eq_integral_pointwise hψ_Hf _ hδ (hζk2_ir ν)]
    refine integral_congr_ae ?_
    filter_upwards [hζk2_ae ν] with k hk
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hk, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  have hL4 :
      ⟪create ζ_ω ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ((‖k‖ : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
    rw [inner_create_eq_integral_pointwise hψ_Hf _ hδ hζω_ir]
    refine integral_congr_ae ?_
    filter_upwards [hζω_ae] with k hk
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hk, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  have hL5 := inner_create_eq_integral_pointwise hψ_Hf φ₀ hδ hζ_ir hφ₀_c
  -- Integrability of each rewritten piece
  let f1 : Vec3 → ℂ := fun k =>
    ∑ μ : Fin 3, conj (ζ.toLp k μ) *
      ⟪(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩, pointwiseAnnihilate ψ_a k μ⟫_ℂ
  let f2_ν : Fin 3 → Vec3 → ℂ := fun ν k =>
    ∑ μ : Fin 3, conj (ζ.toLp k μ) *
      ((k ν : ℂ) * ⟪pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩, pointwiseAnnihilate ψ_a k μ⟫_ℂ)
  let f3_ν : Fin 3 → Vec3 → ℂ := fun ν k =>
    ∑ μ : Fin 3, conj (ζ.toLp k μ) *
      (((k ν ^ 2 : ℝ) : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ)
  let f4 : Vec3 → ℂ := fun k =>
    ∑ μ : Fin 3, conj (ζ.toLp k μ) *
      ((‖k‖ : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ)
  let f5 : Vec3 → ℂ := fun k =>
    ∑ μ : Fin 3, conj (ζ.toLp k μ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ
  have hi1 : Integrable f1 volume :=
    hint_pair hψ_Hf ((S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩) ζ hζ_ir
  have hi2 : ∀ ν : Fin 3, Integrable (f2_ν ν) volume := by
    intro ν
    refine (hint_pair hψ_Hf (pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩)
      (ζ_k ν) (hζk_ir ν)).congr ?_
    filter_upwards [hζk_ae ν] with k hk
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hk, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  have hi3 : ∀ ν : Fin 3, Integrable (f3_ν ν) volume := by
    intro ν
    refine (hint_pair hψ_Hf φ₀ (ζ_k2 ν) (hζk2_ir ν)).congr ?_
    filter_upwards [hζk2_ae ν] with k hk
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hk, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  have hi4 : Integrable f4 volume := by
    refine (hint_pair hψ_Hf φ₀ ζ_ω hζω_ir).congr ?_
    filter_upwards [hζω_ae] with k hk
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hk, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  have hi5 : Integrable f5 volume := hint_pair hψ_Hf φ₀ ζ hζ_ir
  -- Combine LHS integrals into the target LHS
  have hLHS_int :
      ⟪create ζ ⟨(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩,
            finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem)⟩, ψ.1⟫_ℂ +
        ((1 / S.m : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪create (ζ_k ν) ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩, ψ.1⟫_ℂ) +
        ((1 / (2 * S.m) : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪create (ζ_k2 ν) ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ) +
        ⟪create ζ_ω ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ -
        (S.E 0 : ℂ) * ⟪create ζ ⟨φ₀, hφ₀_c⟩, ψ.1⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀, by rw [hdom_eq k.ofLp]; exact hcore_dom hφ₀⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ := by
    let F2 : Vec3 → ℂ := fun k => ((1 / S.m : ℝ) : ℂ) * ∑ ν : Fin 3, f2_ν ν k
    let F3 : Vec3 → ℂ := fun k => ((1 / (2 * S.m) : ℝ) : ℂ) * ∑ ν : Fin 3, f3_ν ν k
    let F5 : Vec3 → ℂ := fun k => (S.E 0 : ℂ) * f5 k
    have hI2 : Integrable F2 volume :=
      (integrable_finsetSum Finset.univ fun ν _ => hi2 ν).const_mul ((1 / S.m : ℝ) : ℂ)
    have hI3 : Integrable F3 volume :=
      (integrable_finsetSum Finset.univ fun ν _ => hi3 ν).const_mul ((1 / (2 * S.m) : ℝ) : ℂ)
    have hI5 : Integrable F5 volume := hi5.const_mul (S.E 0 : ℂ)
    have h12 : Integrable (fun k => f1 k + F2 k) volume := hi1.add hI2
    have h123 : Integrable (fun k => f1 k + F2 k + F3 k) volume := h12.add hI3
    have h1234 : Integrable (fun k => f1 k + F2 k + F3 k + f4 k) volume := h123.add hi4
    have hL2_sum : ((1 / S.m : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪create (ζ_k ν) ⟨pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ (hV_core ν))⟩, ψ.1⟫_ℂ) =
        ∫ k : Vec3, F2 k := by
      simp_rw [hL2]
      rw [← integral_finsetSum Finset.univ fun ν _ => hi2 ν, ← integral_const_mul]
    have hL3_sum : ((1 / (2 * S.m) : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪create (ζ_k2 ν) ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ) =
        ∫ k : Vec3, F3 k := by
      simp_rw [hL3]
      rw [← integral_finsetSum Finset.univ fun ν _ => hi3 ν, ← integral_const_mul]
    have hL5_mul : (S.E 0 : ℂ) * ⟪create ζ ⟨φ₀, hφ₀_c⟩, ψ.1⟫_ℂ = ∫ k : Vec3, F5 k := by
      rw [hL5, ← integral_const_mul]
    have hL1' : ⟪create ζ ⟨(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩,
          finiteParticle_le_createDomain ζ (finiteParticleCore_le_finiteParticle _ hH0_core_mem)⟩, ψ.1⟫_ℂ =
        ∫ k : Vec3, f1 k := hL1
    have hL4' : ⟪create ζ_ω ⟨φ₀, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hφ₀)⟩, ψ.1⟫_ℂ =
        ∫ k : Vec3, f4 k := hL4
    rw [hL1', hL2_sum, hL3_sum, hL4', hL5_mul,
      ← integral_add hi1 hI2, ← integral_add h12 hI3, ← integral_add h123 hi4, ← integral_sub h1234 hI5]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [hH_shift k ⟨φ₀, hcore_dom hφ₀⟩]
    have hnorm2 : ∑ ν : Fin 3, (k ν : ℂ) ^ 2 = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      have h : ∑ ν : Fin 3, k ν ^ 2 = ‖k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun ν _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [← h]; push_cast; rfl
    have hexp : ∀ μ : Fin 3,
        ⟪(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩ +
            ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ₀, hdom_Hf 0 (hcore_dom hφ₀)⟩) +
            ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ₀ - ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ =
        ⟪(S.H 0).toPMap ⟨φ₀, hcore_dom hφ₀⟩, pointwiseAnnihilate ψ_a k μ⟫_ℂ +
          ((1 / S.m : ℝ) : ℂ) * ∑ ν : Fin 3, (k ν : ℂ) *
            ⟪pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩, pointwiseAnnihilate ψ_a k μ⟫_ℂ +
          ((1 / (2 * S.m) : ℝ) : ℂ) * ∑ ν : Fin 3, ((k ν ^ 2 : ℝ) : ℂ) *
            ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ +
          (‖k‖ : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ -
          (S.E 0 : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ := fun μ => by
      simp only [inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal, sum_inner]
      rw [← Finset.sum_mul]
      have hsq : ∑ ν : Fin 3, ((k ν ^ 2 : ℝ) : ℂ) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_pow] using hnorm2
      rw [hsq]
      push_cast; ring
    have hF2_eq : F2 k = ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        (((1 / S.m : ℝ) : ℂ) * ∑ ν : Fin 3, (k ν : ℂ) *
          ⟪pfVelocity hΛ e ν ⟨φ₀, pfFinCore_le_Hf_domain hφ₀⟩, pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
      dsimp only [F2, f2_ν]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    have hF3_eq : F3 k = ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        (((1 / (2 * S.m) : ℝ) : ℂ) * ∑ ν : Fin 3, ((k ν ^ 2 : ℝ) : ℂ) *
          ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
      dsimp only [F3, f3_ν]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    have hF5_eq : F5 k = ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ((S.E 0 : ℂ) * ⟪φ₀, pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
      dsimp only [F5, f5]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hF2_eq, hF3_eq, hF5_eq]
    dsimp only [f1, f4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hexp μ]; ring
  -- Rewrite the RHS as a single Bochner integral
  have hRHS_int :
      ⟪create ζ ⟨φ₀, hφ₀_c⟩, r.1⟫_ℂ -
        ((e / S.m : ℝ) : ℂ) * ∑ ν : Fin 3,
          conj ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ * ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪φ₀, pointwiseAnnihilate r_a k μ -
          ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ := by
    have hR1 := inner_create_eq_integral_pointwise r φ₀ hδ hζ_ir hφ₀_c
    have hiR1 := hint_pair r φ₀ ζ hζ_ir
    have hR2_term : ∀ ν : Fin 3,
        conj ⟪pfCouplingVec hΛ ν, ζ⟫_ℂ * ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ =
        ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
          ((pfCouplingVec hΛ ν).toLp k μ * ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) := by
      intro ν
      rw [inner_conj_symm, ← TransversePhotonSpace.inner_toLp, L2.inner_def, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [RCLike.inner_apply]; ring
    have hiR2 : ∀ ν : Fin 3, Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ((pfCouplingVec hΛ ν).toLp k μ * ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ)) volume := by
      intro ν
      have hbase : Integrable (fun k : Vec3 => ⟪ζ.toLp k, (pfCouplingVec hΛ ν).toLp k⟫_ℂ *
          ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) volume :=
        (L2.integrable_inner ζ.toLp (pfCouplingVec hΛ ν).toLp).mul_const _
      refine hbase.congr (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [RCLike.inner_apply]; ring
    rw [hR1]
    simp_rw [hR2_term]
    rw [← integral_finsetSum Finset.univ fun ν _ => hiR2 ν, ← integral_const_mul,
      ← integral_sub hiR1 ((integrable_finsetSum Finset.univ fun ν _ => hiR2 ν).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have hexp : ∀ μ : Fin 3,
        ⟪φ₀, pointwiseAnnihilate r_a k μ -
          ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ =
        ⟪φ₀, pointwiseAnnihilate r_a k μ⟫_ℂ -
          ((e / S.m : ℝ) : ℂ) * ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ * ⟪φ₀, pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ := fun μ => by
      simp only [inner_sub_right, inner_smul_right, inner_sum]
    simp_rw [hexp, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [← hLHS_int, ← hRHS_int]
  exact hinner_eq

/-- **Complete Core-Driven Unconditional Part I Assembly (Paper II, Theorem 3.1)**:
eliminates `hweak` completely from `PullThrough.partI_theorem_3_1_of_pf_realFiberSystem`!
For ANY Pauli–Fierz `RealFiberSystem 3 Fock3` whose fibers agree with `pfFiberFormOnHf` on
`D(H_f)`, whose zero-momentum fiber `H(0)` is `O`-invariant, acts as
`H(0) χ = (1/(2m)) ∑_ν V_ν² χ + H_f χ` on `pfFinCore`, and has a countable graph-dense
sequence `Φ : ℕ → pfFinCore`, proves BOTH inequalities of Paper II **Theorem 3.1 (`thm:partI`)**
for every `0 < K ≤ Λ` with ZERO ground-state existence or uniqueness assumptions. -/
theorem partI_theorem_3_1_of_pf_core (S : RealFiberSystem 3 Fock3)
    {Λ K : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hKΛ : K ≤ Λ) (e : ℝ)
    (hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hHf_le_Qf : (Hf 3).toPMap.domain ≤ S.Qf)
    (hform_Hf : ∀ (P : Vec3) (ψ : (Hf 3).toPMap.domain),
      S.toFiberFamily.qForm P.ofLp ⟨ψ.1, hHf_le_Qf ψ.2⟩ = pfFiberFormOnHf hΛ S.m e P ψ)
    (hV_eq : ∀ (ψ : (S.H 0).toPMap.domain) (μ : Fin 3),
      S.V μ ⟨ψ.1, S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2⟩ =
        pfVelocity hΛ e μ ⟨ψ.1, hdom_Hf 0 ψ.2⟩)
    (hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain)
    (hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1)
    (hOct_H0 : ∀ g : OctElem,
      SelfAdjointOperator.conjUnitary (secondQuantUnitary (octRotUnitary g)) (S.H 0) = S.H 0)
    (hcore_dom : pfFinCore ≤ (S.H 0).toPMap.domain)
    (hH0_core : ∀ (χ : Fock3) (hχ : χ ∈ pfFinCore),
      (S.H 0).toPMap ⟨χ, hcore_dom hχ⟩ =
        ((1 / (2 * S.m) : ℝ) : ℂ) • (∑ ν : Fin 3,
          pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
            pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
        (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩)
    (Φ : ℕ → pfFinCore)
    (hΦ_dense : ∀ φ : (S.H 0).toPMap.domain,
      (φ.1, (S.H 0).toPMap φ) ∈
        closure (Set.range fun n : ℕ => ((Φ n).1, (S.H 0).toPMap ⟨(Φ n).1, hcore_dom (Φ n).2⟩))) :
    let α := e ^ 2 / (4 * π)
    let σ := K / (2 * S.m)
    (∀ P : Vec3, S.E P.ofLp - S.E 0 ≤ ‖P‖ ^ 2 / (2 * S.m) * (partIBound α σ)⁻¹) ∧
    ENNReal.ofReal (partIBound α σ) ≤ hLsOf (fun P : Vec3 => S.E P.ofLp) S.m :=
  partI_theorem_3_1_of_pf_realFiberSystem S hΛ hK hKΛ e hdom_Hf hHf_le_Qf hform_Hf hV_eq
    hdom_eq hH_shift hOct_H0 (fun n => ⟨(Φ n).1, hcore_dom (Φ n).2⟩) hΦ_dense
    (fun ψ r hr_eq n {_δ _R} hδ ζ hζ_supp =>
      pullthrough_weak_of_pfFinCore S hΛ e hdom_Hf hdom_eq hH_shift hcore_dom hH0_core
        (Φ n).1 (Φ n).2 ψ r hr_eq hδ ζ hζ_supp)

/-- **One-Shot Complete Part I Closure from `pfFinCore` (Paper II, Theorem 3.1,
Theorem A = Cor 3.2 & Cor 3.3, Remark 3.4(ii))**:
for ANY family of Pauli–Fierz `RealFiberSystem 3 Fock3` realizations satisfying the
`pfFinCore` hypotheses for all `m > 0`, `Λ > 0`, `e ∈ ℝ`, yields ALL FOUR Part I main
results unconditionally with zero ground-state existence or uniqueness assumptions. -/
theorem partI_all_corollaries_of_pf_core
    (E : ℝ → ℝ → ℝ → Vec3 → ℝ)
    (hsys : ∀ {m Λ e : ℝ} (_hm : 0 < m) (hΛ : 0 < Λ),
      ∃ S : RealFiberSystem 3 Fock3,
        S.m = m ∧
        (∀ P : Vec3, S.E P.ofLp = E m Λ e P) ∧
        (∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain) ∧
        ((Hf 3).toPMap.domain ≤ S.Qf) ∧
        (∀ (P : Vec3) (ψ : (Hf 3).toPMap.domain) (hHf : (Hf 3).toPMap.domain ≤ S.Qf),
          S.toFiberFamily.qForm P.ofLp ⟨ψ.1, hHf ψ.2⟩ = pfFiberFormOnHf hΛ S.m e P ψ) ∧
        (∀ (ψ : (S.H 0).toPMap.domain) (μ : Fin 3)
          (hdom : (S.H 0).toPMap.domain ≤ (Hf 3).toPMap.domain),
          S.V μ ⟨ψ.1, S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2⟩ =
            pfVelocity hΛ e μ ⟨ψ.1, hdom ψ.2⟩) ∧
        (∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain) ∧
        (∀ (k : Vec3) (φ : (S.H 0).toPMap.domain)
          (hdom_eq : (S.H (-k.ofLp)).toPMap.domain = (S.H 0).toPMap.domain)
          (hdom_Hf : (S.H 0).toPMap.domain ≤ (Hf 3).toPMap.domain),
          (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq]; exact φ.2⟩ =
            (S.H 0).toPMap φ +
              ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf φ.2⟩) +
              ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1) ∧
        (∀ g : OctElem,
          SelfAdjointOperator.conjUnitary (secondQuantUnitary (octRotUnitary g)) (S.H 0) = S.H 0) ∧
        (∃ hcore_dom : pfFinCore ≤ (S.H 0).toPMap.domain,
          (∀ (χ : Fock3) (hχ : χ ∈ pfFinCore),
            (S.H 0).toPMap ⟨χ, hcore_dom hχ⟩ =
              ((1 / (2 * S.m) : ℝ) : ℂ) • (∑ ν : Fin 3,
                pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
                  pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
              (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩) ∧
          ∃ Φ : ℕ → pfFinCore,
            ∀ φ : (S.H 0).toPMap.domain,
              (φ.1, (S.H 0).toPMap φ) ∈
                closure (Set.range fun n : ℕ => ((Φ n).1, (S.H 0).toPMap ⟨(Φ n).1, hcore_dom (Φ n).2⟩)))) :
    (∀ {m Λ e : ℝ}, 0 < m → 0 < Λ → e ≠ 0 →
      (1 : ENNReal) < ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (min Λ m / (2 * m))) ∧
      ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (min Λ m / (2 * m))) ≤ hLsOf (E m Λ e) m) ∧
    (∀ {m Λ e : ℝ}, 0 < m → 0 < Λ → 1 ≤ Λ / m →
      let α := e ^ 2 / (4 * Real.pi)
      ENNReal.ofReal (1 + 0.3441 * α / (1 + 0.2985 * Real.sqrt α + 0.1252 * α)) ≤
        hLsOf (E m Λ e) m) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ENNReal.ofReal (8 / (3 * Real.pi) * Real.log (1 + lam / 2)) ≤
        Filter.liminf
          (fun α => (hLsOf (E 1 lam (Real.sqrt (4 * Real.pi * α))) 1 - 1) / ENNReal.ofReal α)
          (nhdsWithin 0 (Set.Ioi 0))) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ENNReal.ofReal (4 / (3 * Real.pi) * Real.sqrt (6 / Real.pi)) ≤
        Filter.liminf
          (fun α => hLsOf (E 1 lam (Real.sqrt (4 * Real.pi * α))) 1 / ENNReal.ofReal (Real.sqrt α))
          Filter.atTop) := by
  refine partI_all_corollaries_of_thm31 E fun {m Λ e K} hm hΛ hK hKΛ => ?_
  obtain ⟨S, hm_eq, hE_eq, hdom_Hf, hHf_le_Qf, hform_Hf, hV_eq, hdom_eq, hH_shift,
    hOct_H0, hcore_dom, hH0_core, Φ, hΦ_dense⟩ := hsys (e := e) hm hΛ
  have hthm := (partI_theorem_3_1_of_pf_core S hΛ hK hKΛ e hdom_Hf hHf_le_Qf
    (fun P ψ => hform_Hf P ψ hHf_le_Qf) (fun ψ μ => hV_eq ψ μ (hdom_Hf 0))
    hdom_eq (fun k φ => hH_shift k φ (hdom_eq k.ofLp) (hdom_Hf 0))
    hOct_H0 hcore_dom hH0_core Φ hΦ_dense).2
  have hfun : (fun P : Vec3 => S.E P.ofLp) = E m Λ e := funext hE_eq
  simpa only [hm_eq, hfun] using hthm

end PullThroughAlgebra

end PauliFierzUV.PaperII.PartI
