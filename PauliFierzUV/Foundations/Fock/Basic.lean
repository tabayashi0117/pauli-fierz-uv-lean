import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PauliFierzUV.Foundations.Fock.TensorPower

/-!
# Bosonic Fock Space

This module defines the bosonic Fock space `FockSpace ℌ = lp (fun n : ℕ => SymHilbert n ℌ) 2`
over an arbitrary complex inner product space `ℌ`, together with:

* Sector inclusions `sectorIncl n` and projections `sectorProj n`.
* The vacuum vector `vacuum ℌ` (`Ω`).
* The dense finite-particle subspaces `finiteParticle ℌ` and `finiteParticleCore D`.
* Multiplicative second quantization for contractions (`secondQuantContraction`), isometries
  (`secondQuantIsometry`), and unitaries (`secondQuantUnitary`), including the field reflection
  `fieldReflection` (`Γ(-1)`) and Fourier phase unitary `fourierPhaseUnitary` (`Γ(i)`).
* Exponential (coherent) vectors `expVec f`, their inner product `⟪expVec f, expVec g⟫ = exp ⟪f, g⟫`,
  the functorial identity `secondQuantContraction T hT (expVec f) = expVec (T f)`, and density of
  `span (range expVec)` via symmetric tensor polarization.
* Universal isometric/unitary extension from a total family (`linearIsometryOfInner`,
  `unitaryOfInner`), yielding the exponential factorization isomorphism
  `fockProdEquiv : FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) ≃ₗᵢ[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂)`.
-/

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal TensorProduct
open Filter Topology UniformSpace PauliFierzUV.Foundations.Operators

universe u v

namespace PauliFierzUV.Foundations.Fock

/-! ### Universal isometric and unitary extension from a total family -/

section UnitaryExtension

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma linearIsometryOfInner_norm_eq {ι : Type*} (v : ι → E) (w : ι → F)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w c‖ = ‖Finsupp.linearCombination ℂ v c‖ := by
  have hsq : ‖Finsupp.linearCombination ℂ w c‖ ^ 2 = ‖Finsupp.linearCombination ℂ v c‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinner j i]
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ w c),
    norm_nonneg (Finsupp.linearCombination ℂ v c)]

private def linearIsometryOfInnerOnSpan {ι : Type*} (v : ι → E) (w : ι → F)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) :
    Submodule.span ℂ (Set.range v) →ₗᵢ[ℂ] F := by
  classical
  let lv : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ v
  let lw : (ι →₀ ℂ) →ₗ[ℂ] F := Finsupp.linearCombination ℂ w
  have hnorm : ∀ c : ι →₀ ℂ, ‖lw c‖ = ‖lv c‖ := linearIsometryOfInner_norm_eq v w hinner
  have hker : ∀ c : ι →₀ ℂ, lv c = 0 → lw c = 0 := fun c hc => by
    rw [← norm_eq_zero, hnorm c, hc, norm_zero]
  have hmem : ∀ x : Submodule.span ℂ (Set.range v), ∃ c : ι →₀ ℂ, lv c = x := fun x => by
    have hrange : LinearMap.range lv = Submodule.span ℂ (Set.range v) :=
      Finsupp.range_linearCombination ℂ
    exact hrange.symm.le x.2
  let toFunS : Submodule.span ℂ (Set.range v) → F := fun x => lw (Classical.choose (hmem x))
  have htoFunS_eq : ∀ (c : ι →₀ ℂ) (x : Submodule.span ℂ (Set.range v)),
      lv c = x → toFunS x = lw c := fun c x hc => by
    have hch : lv (Classical.choose (hmem x)) = x := Classical.choose_spec (hmem x)
    have hdiff : lv (Classical.choose (hmem x) - c) = 0 := by
      rw [map_sub, hch, hc, sub_self]
    have := hker _ hdiff
    rw [map_sub, sub_eq_zero] at this
    exact this
  exact
    { toFun := toFunS
      map_add' := fun x y => by
        obtain ⟨cx, hcx⟩ := hmem x
        obtain ⟨cy, hcy⟩ := hmem y
        rw [htoFunS_eq (cx + cy) (x + y) (by simp [hcx, hcy]),
          htoFunS_eq cx x hcx, htoFunS_eq cy y hcy, map_add]
      map_smul' := fun r x => by
        obtain ⟨cx, hcx⟩ := hmem x
        rw [htoFunS_eq (r • cx) (r • x) (by simp [hcx]),
          htoFunS_eq cx x hcx, map_smul, RingHom.id_apply]
      norm_map' := fun x => by
        change ‖toFunS x‖ = ‖x‖
        obtain ⟨cx, hcx⟩ := hmem x
        rw [htoFunS_eq cx x hcx, hnorm cx, hcx]
        rfl }

private lemma linearIsometryOfInnerOnSpan_apply {ι : Type*} (v : ι → E) (w : ι → F)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    linearIsometryOfInnerOnSpan v w hinner ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = w i := by
  classical
  have hnorm : ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ w c‖ = ‖Finsupp.linearCombination ℂ v c‖ :=
    linearIsometryOfInner_norm_eq v w hinner
  change Finsupp.linearCombination ℂ w (Classical.choose _) = w i
  have hex : ∃ c : ι →₀ ℂ, Finsupp.linearCombination ℂ v c = v i :=
    (Finsupp.range_linearCombination ℂ (v := v)).symm.le (Submodule.subset_span ⟨i, rfl⟩)
  set c := Classical.choose hex
  have hch : Finsupp.linearCombination ℂ v c = v i := Classical.choose_spec hex
  have hdiff : Finsupp.linearCombination ℂ v (c - Finsupp.single i (1 : ℂ)) = 0 := by
    rw [map_sub, hch, Finsupp.linearCombination_single, one_smul, sub_self]
  have hw0 : Finsupp.linearCombination ℂ w (c - Finsupp.single i (1 : ℂ)) = 0 := by
    rw [← norm_eq_zero, hnorm, hdiff, norm_zero]
  rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw0
  exact hw0

/-- Given a family `v : ι → E` with dense linear span in `E`, and a family `w : ι → F` into a
complete inner product space `F` preserving inner products `⟪w i, w j⟫ = ⟪v i, v j⟫`, there is a
unique linear isometry `E →ₗᵢ[ℂ] F` sending `v i` to `w i`. -/
def linearIsometryOfInner [CompleteSpace F] {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) : E →ₗᵢ[ℂ] F := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  let T0 : S →ₗᵢ[ℂ] F := linearIsometryOfInnerOnSpan v w hinner
  have hdense : DenseRange (S.subtypeL) := by
    change Dense (Set.range ((↑) : S → E))
    rw [Subtype.range_coe, dense_iff_closure_eq]
    have : (S.topologicalClosure : Set E) = Set.univ := by rw [hv]; rfl
    exact this
  have hind : IsUniformInducing (S.subtypeL) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let T : E →L[ℂ] F := T0.toContinuousLinearMap.extend S.subtypeL
  refine
    { toLinearMap := T.toLinearMap
      norm_map' := fun x => ?_ }
  change ‖T x‖ = ‖x‖
  have hcl : IsClosed {y : E | ‖T y‖ = ‖y‖} :=
    isClosed_eq (continuous_norm.comp T.continuous) continuous_norm
  have hsub : (S : Set E) ⊆ {y : E | ‖T y‖ = ‖y‖} := by
    intro y hy
    change ‖T (S.subtypeL ⟨y, hy⟩)‖ = ‖y‖
    rw [ContinuousLinearMap.extend_eq _ hdense hind]
    exact T0.norm_map ⟨y, hy⟩
  have hmem : x ∈ closure (S : Set E) := by
    have : closure (S : Set E) = Set.univ := by
      have h1 : (S.topologicalClosure : Set E) = Set.univ := by rw [hv]; rfl
      exact h1
    rw [this]
    trivial
  exact hcl.closure_subset_iff.mpr hsub hmem

@[simp]
lemma linearIsometryOfInner_apply [CompleteSpace F] {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    linearIsometryOfInner v w hv hinner (v i) = w i := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hdense : DenseRange (S.subtypeL) := by
    change Dense (Set.range ((↑) : S → E))
    rw [Subtype.range_coe, dense_iff_closure_eq]
    have : (S.topologicalClosure : Set E) = Set.univ := by rw [hv]; rfl
    exact this
  have hind : IsUniformInducing (S.subtypeL) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hvi : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  change ((linearIsometryOfInnerOnSpan v w hinner).toContinuousLinearMap.extend S.subtypeL)
      (S.subtypeL ⟨v i, hvi⟩) = w i
  rw [ContinuousLinearMap.extend_eq _ hdense hind]
  exact linearIsometryOfInnerOnSpan_apply v w hinner i

/-- Given two total families `v : ι → E` and `w : ι → F` between complete Hilbert spaces with
identical Gram matrices `⟪w i, w j⟫ = ⟪v i, v j⟫`, there is a unique unitary equivalence
`E ≃ₗᵢ[ℂ] F` mapping `v i` to `w i`. -/
def unitaryOfInner [CompleteSpace E] [CompleteSpace F] {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) : E ≃ₗᵢ[ℂ] F :=
  LinearIsometryEquiv.ofLinearIsometry
    (linearIsometryOfInner v w hv hinner)
    (linearIsometryOfInner w v hw fun i j => (hinner i j).symm)
    (by
      have hcl : IsClosed {y : F |
          linearIsometryOfInner v w hv hinner
            (linearIsometryOfInner w v hw (fun i j => (hinner i j).symm) y) = y} :=
        isClosed_eq
          ((linearIsometryOfInner v w hv hinner).continuous.comp
            (linearIsometryOfInner w v hw fun i j => (hinner i j).symm).continuous)
          continuous_id
      have hsub : (Submodule.span ℂ (Set.range w) : Set F) ⊆
          {y : F | linearIsometryOfInner v w hv hinner
            (linearIsometryOfInner w v hw (fun i j => (hinner i j).symm) y) = y} := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨i, rfl⟩
          simp
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
          rw [ha, hb]
        | smul r a _ ha =>
          simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
          rw [ha]
      ext y
      have hmem : y ∈ closure (Submodule.span ℂ (Set.range w) : Set F) := by
        have : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤ := hw
        have h1 : closure (Submodule.span ℂ (Set.range w) : Set F) = Set.univ := by
          change ((Submodule.span ℂ (Set.range w)).topologicalClosure : Set F) = Set.univ
          rw [this]; rfl
        rw [h1]; trivial
      exact hcl.closure_subset_iff.mpr hsub hmem)
    (by
      have hcl : IsClosed {x : E |
          linearIsometryOfInner w v hw (fun i j => (hinner i j).symm)
            (linearIsometryOfInner v w hv hinner x) = x} :=
        isClosed_eq
          ((linearIsometryOfInner w v hw fun i j => (hinner i j).symm).continuous.comp
            (linearIsometryOfInner v w hv hinner).continuous)
          continuous_id
      have hsub : (Submodule.span ℂ (Set.range v) : Set E) ⊆
          {x : E | linearIsometryOfInner w v hw (fun i j => (hinner i j).symm)
            (linearIsometryOfInner v w hv hinner x) = x} := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨i, rfl⟩
          simp
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
          rw [ha, hb]
        | smul r a _ ha =>
          simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
          rw [ha]
      ext x
      have hmem : x ∈ closure (Submodule.span ℂ (Set.range v) : Set E) := by
        have h1 : closure (Submodule.span ℂ (Set.range v) : Set E) = Set.univ := by
          change ((Submodule.span ℂ (Set.range v)).topologicalClosure : Set E) = Set.univ
          rw [hv]; rfl
        rw [h1]; trivial
      exact hcl.closure_subset_iff.mpr hsub hmem)

@[simp]
lemma unitaryOfInner_apply [CompleteSpace E] [CompleteSpace F] {ι : Type*} (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    unitaryOfInner v w hv hw hinner (v i) = w i :=
  linearIsometryOfInner_apply v w hv hinner i

@[simp]
lemma unitaryOfInner_symm_apply [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (v : ι → E) (w : ι → F)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤)
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    (unitaryOfInner v w hv hw hinner).symm (w i) = v i :=
  linearIsometryOfInner_apply w v hw (fun a b => (hinner a b).symm) i

end UnitaryExtension

/-! ### Bosonic Fock space, vacuum, sectors, and finite-particle cores -/

/-- Bosonic Fock space `𝓕_s(ℌ) = ⨁_{n=0}^∞ ℌ^{⊗_s n}` as the `ℓ²` Hilbert direct sum. -/
abbrev FockSpace (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] : Type u :=
  lp (fun n : ℕ => SymHilbert n ℌ) 2

section FockCore

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Isometric inclusion of the `n`-particle sector `SymHilbert n ℌ` into `FockSpace ℌ`. -/
def sectorIncl (n : ℕ) : SymHilbert n ℌ →ₗᵢ[ℂ] FockSpace ℌ where
  toLinearMap := lp.lsingle (E := fun k : ℕ => SymHilbert k ℌ) (𝕜 := ℂ) 2 n
  norm_map' x := lp.norm_single (E := fun k : ℕ => SymHilbert k ℌ) (p := 2) (by simp) n x

@[simp]
lemma sectorIncl_apply_same (n : ℕ) (x : SymHilbert n ℌ) :
    sectorIncl n x n = x := by
  change (lp.single (E := fun k : ℕ => SymHilbert k ℌ) 2 n x) n = x
  simp [lp.single_apply]

@[simp]
lemma sectorIncl_apply_ne {n m : ℕ} (h : m ≠ n) (x : SymHilbert n ℌ) :
    sectorIncl n x m = 0 := by
  change (lp.single (E := fun k : ℕ => SymHilbert k ℌ) 2 n x) m = 0
  simp [lp.single_apply, Pi.single_eq_of_ne h]

/-- Projection onto the `n`-particle sector `FockSpace ℌ →L[ℂ] SymHilbert n ℌ`. -/
def sectorProj (n : ℕ) : FockSpace ℌ →L[ℂ] SymHilbert n ℌ :=
  lp.evalCLM ℂ (fun k : ℕ => SymHilbert k ℌ) 2 n

@[simp]
lemma sectorProj_apply (n : ℕ) (ψ : FockSpace ℌ) : sectorProj n ψ = ψ n := rfl

lemma norm_sectorProj_apply_le (n : ℕ) (ψ : FockSpace ℌ) : ‖ψ n‖ ≤ ‖ψ‖ :=
  lp.norm_apply_le_norm (by simp) ψ n

lemma inner_sectorIncl_left (n : ℕ) (x : SymHilbert n ℌ) (ψ : FockSpace ℌ) :
    ⟪sectorIncl n x, ψ⟫_ℂ = ⟪x, ψ n⟫_ℂ :=
  lp.inner_single_left (G := fun k : ℕ => SymHilbert k ℌ) (𝕜 := ℂ) n x ψ

lemma inner_sectorIncl_right (n : ℕ) (ψ : FockSpace ℌ) (x : SymHilbert n ℌ) :
    ⟪ψ, sectorIncl n x⟫_ℂ = ⟪ψ n, x⟫_ℂ :=
  lp.inner_single_right (G := fun k : ℕ => SymHilbert k ℌ) (𝕜 := ℂ) n x ψ

lemma norm_sq_eq_tsum (ψ : FockSpace ℌ) :
    ‖ψ‖ ^ 2 = ∑' n : ℕ, ‖ψ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
  simpa using h

lemma hasSum_sectorIncl (ψ : FockSpace ℌ) :
    HasSum (fun n : ℕ => sectorIncl n (ψ n)) ψ :=
  lp.hasSum_single (by simp) ψ

/-- The Fock vacuum vector `Ω ∈ FockSpace ℌ`. -/
def vacuum (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] : FockSpace ℌ :=
  sectorIncl 0 (SymHilbert.vacuumZero ℌ)

@[simp]
lemma vacuum_apply_zero : vacuum ℌ 0 = SymHilbert.vacuumZero ℌ :=
  sectorIncl_apply_same 0 _

@[simp]
lemma vacuum_apply_succ (n : ℕ) : vacuum ℌ (n + 1) = 0 :=
  sectorIncl_apply_ne (Nat.succ_ne_zero n) _

@[simp]
lemma norm_vacuum : ‖vacuum ℌ‖ = 1 := by
  rw [vacuum, (sectorIncl 0).norm_map, SymHilbert.norm_vacuumZero]

lemma vacuum_ne_zero : vacuum ℌ ≠ 0 := by
  intro h
  have := norm_vacuum (ℌ := ℌ)
  rw [h, norm_zero] at this
  norm_num at this

instance : Nontrivial (FockSpace ℌ) :=
  ⟨⟨vacuum ℌ, 0, vacuum_ne_zero⟩⟩

/-- Finite-particle subspace `𝓕_fin(ℌ) = { ψ | ψ_n = 0 for all sufficiently large n }`. -/
def finiteParticle (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    Submodule ℂ (FockSpace ℌ) where
  carrier := {ψ | Set.Finite {n : ℕ | ψ n ≠ 0}}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := by
    refine (hψ.union hφ).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] at hn
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by rw [h.1, h.2, add_zero])
  smul_mem' c {ψ} hψ := by
    refine hψ.subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply] at hn ⊢
    intro h0
    exact hn (by rw [h0, smul_zero])

lemma mem_finiteParticle_iff {ψ : FockSpace ℌ} :
    ψ ∈ finiteParticle ℌ ↔ Set.Finite {n : ℕ | ψ n ≠ 0} :=
  Iff.rfl

lemma mem_finiteParticle_iff_exists_bound {ψ : FockSpace ℌ} :
    ψ ∈ finiteParticle ℌ ↔ ∃ N : ℕ, ∀ n ≥ N, ψ n = 0 := by
  rw [mem_finiteParticle_iff]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h.bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    by_contra hne
    have : n ≤ N := hN hne
    omega
  · rintro ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra hlt
    exact hn (hN n (Nat.le_of_not_lt hlt))

lemma sectorIncl_mem_finiteParticle (n : ℕ) (x : SymHilbert n ℌ) :
    sectorIncl n x ∈ finiteParticle ℌ := by
  rw [mem_finiteParticle_iff]
  refine (Set.finite_singleton n).subset fun m hm => ?_
  by_contra hne
  exact hm (sectorIncl_apply_ne hne x)

lemma vacuum_mem_finiteParticle : vacuum ℌ ∈ finiteParticle ℌ :=
  sectorIncl_mem_finiteParticle 0 _

/-- `𝓕_fin(ℌ)` is dense in `FockSpace ℌ`. -/
theorem dense_finiteParticle (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    Dense (finiteParticle ℌ : Set (FockSpace ℌ)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro ψ
  refine mem_closure_of_tendsto (hasSum_sectorIncl ψ) (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem (finiteParticle ℌ) fun n _ => sectorIncl_mem_finiteParticle n (ψ n)

/-- Algebraic finite-particle core `𝓕_fin(D)` generated by a one-particle submodule `D ≤ ℌ`. -/
def finiteParticleCore (D : Submodule ℂ ℌ) : Submodule ℂ (FockSpace ℌ) :=
  ⨆ n : ℕ, (Submodule.span ℂ {u : SymHilbert n ℌ | ∃ x : Fin n → ℌ,
      (∀ i, x i ∈ D) ∧ u = SymHilbert.symTprod x}).map (sectorIncl n).toLinearMap

lemma finiteParticleCore_le_finiteParticle (D : Submodule ℂ ℌ) :
    finiteParticleCore D ≤ finiteParticle ℌ := by
  refine iSup_le fun n => Submodule.map_le_iff_le_comap.mpr fun u _ => ?_
  exact sectorIncl_mem_finiteParticle n u

lemma vacuum_mem_finiteParticleCore (D : Submodule ℂ ℌ) :
    vacuum ℌ ∈ finiteParticleCore D := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  refine ⟨SymHilbert.vacuumZero ℌ, ?_, rfl⟩
  refine Submodule.subset_span ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  rw [← SymHilbert.symPow_zero_eq_vacuumZero (0 : ℌ), ← SymHilbert.symTprod_const]
  congr 1
  ext i
  exact Fin.elim0 i

/-- Continuity of `x ↦ TensorPowerHilbert.tprodH x` on `Fin n → ℌ`. -/
lemma continuous_tprodH (n : ℕ) :
    Continuous (TensorPowerHilbert.tprodH (ℌ := ℌ) (n := n)) := by
  induction n with
  | zero =>
    have hconst : (TensorPowerHilbert.tprodH (ℌ := ℌ) (n := 0)) =
        fun _ => TensorPowerHilbert.tprodH Fin.elim0 := by
      ext x; congr 1; ext i; exact Fin.elim0 i
    rw [hconst]
    exact continuous_const
  | succ n ih =>
    have hEq : (TensorPowerHilbert.tprodH (ℌ := ℌ) (n := n + 1)) =
        fun x => (TensorPowerHilbert.splitHead n ℌ).symm
          (tmulHilbert (x 0) (TensorPowerHilbert.tprodH (fun i : Fin n => x i.succ))) := by
      ext x
      apply (TensorPowerHilbert.splitHead n ℌ).injective
      rw [LinearIsometryEquiv.apply_symm_apply, TensorPowerHilbert.splitHead_tprodH]
      rfl
    rw [hEq]
    refine (TensorPowerHilbert.splitHead n ℌ).symm.continuous.comp ?_
    refine (Completion.toComplL (S := ℂ)).continuous.comp ?_
    exact ((TensorProduct.mkL ℂ ℌ (TensorPowerHilbert n ℌ)).continuous.comp
      (continuous_apply 0)).clm_apply (ih.comp (continuous_pi fun i => continuous_apply i.succ))

lemma continuous_symTprod (n : ℕ) :
    Continuous (SymHilbert.symTprod (ℌ := ℌ) (n := n)) :=
  (SymHilbert.ofTensor n).continuous.comp (continuous_tprodH n)

/-- If `D` is dense in `ℌ`, then `𝓕_fin(D)` is dense in `FockSpace ℌ`. -/
theorem dense_finiteParticleCore {D : Submodule ℂ ℌ} (hD : Dense (D : Set ℌ)) :
    Dense (finiteParticleCore D : Set (FockSpace ℌ)) := by
  have hcl : (finiteParticleCore D).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    have hfin : finiteParticle ℌ ≤ (finiteParticleCore D).topologicalClosure := by
      intro ψ hψ
      obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hψ
      have hsum : ψ = ∑ n ∈ Finset.range N, sectorIncl n (ψ n) := by
        refine (hasSum_sectorIncl ψ).unique ?_
        refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
        rw [Finset.mem_range, not_lt] at hn
        rw [hN n hn, map_zero]
      rw [hsum]
      refine Submodule.sum_mem _ fun n _ => ?_
      -- Show `sectorIncl n (ψ n)` lies in `(finiteParticleCore D).topologicalClosure`.
      let K : Submodule ℂ (SymHilbert n ℌ) :=
        ((finiteParticleCore D).topologicalClosure).comap (sectorIncl n).toLinearMap
      have hKclosed : IsClosed (K : Set (SymHilbert n ℌ)) :=
        (finiteParticleCore D).isClosed_topologicalClosure.preimage (sectorIncl n).continuous
      have hsymTprod_mem : ∀ x : Fin n → ℌ, SymHilbert.symTprod x ∈ K := fun x => by
        have hDx : x ∈ closure {y : Fin n → ℌ | ∀ i, y i ∈ D} := by
          have : {y : Fin n → ℌ | ∀ i, y i ∈ D} = Set.univ.pi (fun _ : Fin n => (D : Set ℌ)) := by
            ext y; simp
          rw [this, closure_pi_set]
          intro i _
          exact hD (x i)
        have hsub : {y : Fin n → ℌ | ∀ i, y i ∈ D} ⊆
            (SymHilbert.symTprod (ℌ := ℌ) (n := n)) ⁻¹' (K : Set (SymHilbert n ℌ)) := by
          intro y hy
          show sectorIncl n (SymHilbert.symTprod y) ∈ (finiteParticleCore D).topologicalClosure
          refine Submodule.le_topologicalClosure _ ?_
          refine Submodule.mem_iSup_of_mem n ⟨SymHilbert.symTprod y, ?_, rfl⟩
          exact Submodule.subset_span ⟨y, hy, rfl⟩
        exact (hKclosed.preimage (continuous_symTprod n)).closure_subset_iff.mpr hsub hDx
      -- Since `K` is closed and contains all `symTprod x`, `K = ⊤`.
      have hKtop : K = ⊤ := by
        have : CompleteSpace K := hKclosed.completeSpace_coe
        rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
        intro u hu
        rw [Submodule.mem_bot]
        have h0 : innerSL ℂ u = 0 := by
          refine SymHilbert.ext_symTprod fun x => ?_
          rw [innerSL_apply_apply, zero_apply]
          rw [Submodule.mem_orthogonal] at hu
          exact (inner_conj_symm _ _).symm.trans (by rw [hu _ (hsymTprod_mem x), map_zero])
        have := congrArg (fun f => f u) h0
        simpa [inner_self_eq_zero] using this
      have : ψ n ∈ K := by rw [hKtop]; trivial
      exact this
    calc (⊤ : Submodule ℂ (FockSpace ℌ))
        = (finiteParticle ℌ).topologicalClosure := by
          ext ψ
          constructor
          · intro _
            show ψ ∈ closure (finiteParticle ℌ : Set (FockSpace ℌ))
            rw [dense_iff_closure_eq.mp (dense_finiteParticle ℌ)]
            trivial
          · intro _; trivial
      _ ≤ (finiteParticleCore D).topologicalClosure :=
          Submodule.topologicalClosure_minimal (finiteParticle ℌ) hfin
            (finiteParticleCore D).isClosed_topologicalClosure
  rw [dense_iff_closure_eq]
  change ((finiteParticleCore D).topologicalClosure : Set (FockSpace ℌ)) = Set.univ
  rw [hcl]; rfl

end FockCore

/-! ### Multiplicative second quantization `Γ(T)` -/

section SecondQuantMult

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable {ℌ₁ : Type u} {ℌ₂ : Type v} {ℌ₃ : Type*}
variable [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
variable [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
variable [NormedAddCommGroup ℌ₃] [InnerProductSpace ℂ ℌ₃]

/-- Multiplicative second quantization `Γ(T)` of a contraction `T : ℌ₁ →L[ℂ] ℌ₂` (`‖T‖ ≤ 1`). -/
def secondQuantContraction (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) :
    FockSpace ℌ₁ →L[ℂ] FockSpace ℌ₂ :=
  have hbound : ∀ (ψ : FockSpace ℌ₁) (n : ℕ), ‖SymHilbert.map n T (ψ n)‖ ≤ ‖ψ n‖ := fun ψ n => by
    calc ‖SymHilbert.map n T (ψ n)‖
        ≤ ‖SymHilbert.map n T‖ * ‖ψ n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖T‖ ^ n) * ‖ψ n‖ := by gcongr; exact SymHilbert.norm_map_le n T
      _ ≤ 1 * ‖ψ n‖ := by gcongr; exact pow_le_one₀ (norm_nonneg T) hT
      _ = ‖ψ n‖ := one_mul _
  let L : FockSpace ℌ₁ →ₗ[ℂ] FockSpace ℌ₂ :=
    { toFun := fun ψ =>
        ⟨fun n => SymHilbert.map n T (ψ n),
          (lp.memℓp ψ).mono' (hbound ψ)⟩
      map_add' := fun ψ φ => by ext n; exact map_add (SymHilbert.map n T) (ψ n) (φ n)
      map_smul' := fun c ψ => by ext n; exact map_smul (SymHilbert.map n T) c (ψ n) }
  L.mkContinuous 1 fun ψ => by
    rw [one_mul]
    have hsq : ‖L ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      have h1 : Summable fun n : ℕ => ‖L ψ n‖ ^ 2 := by
        simpa using (lp.memℓp (L ψ)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have h2 : Summable fun n : ℕ => ‖ψ n‖ ^ 2 := by
        simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      refine Summable.tsum_le_tsum (fun n => ?_) h1 h2
      have hb : ‖L ψ n‖ ≤ ‖ψ n‖ := hbound ψ n
      nlinarith [norm_nonneg (L ψ n), norm_nonneg (ψ n)]
    nlinarith [norm_nonneg (L ψ), norm_nonneg ψ]

@[simp]
lemma secondQuantContraction_apply (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1)
    (ψ : FockSpace ℌ₁) (n : ℕ) :
    secondQuantContraction T hT ψ n = SymHilbert.map n T (ψ n) :=
  rfl

theorem norm_secondQuantContraction_le (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) :
    ‖secondQuantContraction T hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  have hsq : ‖secondQuantContraction T hT ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    have h1 : Summable fun n : ℕ => ‖secondQuantContraction T hT ψ n‖ ^ 2 := by
      simpa using (lp.memℓp (secondQuantContraction T hT ψ)).summable
        (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : Summable fun n : ℕ => ‖ψ n‖ ^ 2 := by
      simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.tsum_le_tsum (fun n => ?_) h1 h2
    have hb : ‖secondQuantContraction T hT ψ n‖ ≤ ‖ψ n‖ := by
      rw [secondQuantContraction_apply]
      calc ‖SymHilbert.map n T (ψ n)‖
          ≤ ‖SymHilbert.map n T‖ * ‖ψ n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖T‖ ^ n) * ‖ψ n‖ := by gcongr; exact SymHilbert.norm_map_le n T
        _ ≤ 1 * ‖ψ n‖ := by gcongr; exact pow_le_one₀ (norm_nonneg T) hT
        _ = ‖ψ n‖ := one_mul _
    nlinarith [norm_nonneg (secondQuantContraction T hT ψ n), norm_nonneg (ψ n)]
  nlinarith [norm_nonneg (secondQuantContraction T hT ψ), norm_nonneg ψ]

@[simp]
lemma secondQuantContraction_id :
    secondQuantContraction (ContinuousLinearMap.id ℂ ℌ) (ContinuousLinearMap.norm_id_le) =
      ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
  ext ψ n
  simp

lemma secondQuantContraction_comp (S : ℌ₂ →L[ℂ] ℌ₃) (hS : ‖S‖ ≤ 1)
    (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) :
    secondQuantContraction (S.comp T)
      ((ContinuousLinearMap.opNorm_comp_le S T).trans
        ((mul_le_mul hS hT (norm_nonneg T) zero_le_one).trans (by norm_num))) =
      (secondQuantContraction S hS).comp (secondQuantContraction T hT) := by
  ext ψ n
  simp [SymHilbert.map_comp]

lemma secondQuantContraction_adjoint [CompleteSpace ℌ₁] [CompleteSpace ℌ₂]
    (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) :
    ContinuousLinearMap.adjoint (secondQuantContraction T hT) =
      secondQuantContraction (ContinuousLinearMap.adjoint T)
        (by rw [LinearIsometryEquiv.norm_map]; exact hT) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ψ φ
  simp only [lp.inner_eq_tsum, secondQuantContraction_apply]
  refine tsum_congr fun n => ?_
  rw [← SymHilbert.map_adjoint, ContinuousLinearMap.adjoint_inner_left]

@[simp]
lemma secondQuantContraction_vacuum (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) :
    secondQuantContraction T hT (vacuum ℌ₁) = vacuum ℌ₂ := by
  ext n
  cases n with
  | zero =>
    rw [secondQuantContraction_apply, vacuum_apply_zero, vacuum_apply_zero,
      ← SymHilbert.symPow_zero_eq_vacuumZero (0 : ℌ₁), SymHilbert.map_symPow,
      SymHilbert.symPow_zero_eq_vacuumZero]
  | succ n =>
    simp only [secondQuantContraction_apply, vacuum_apply_succ, map_zero]

/-- Multiplicative second quantization `Γ(U)` of a linear isometry `U : ℌ₁ →ₗᵢ[ℂ] ℌ₂`. -/
def secondQuantIsometry (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) :
    FockSpace ℌ₁ →ₗᵢ[ℂ] FockSpace ℌ₂ where
  toLinearMap :=
    (secondQuantContraction U.toContinuousLinearMap U.norm_toContinuousLinearMap_le).toLinearMap
  norm_map' ψ := by
    change ‖secondQuantContraction U.toContinuousLinearMap
      U.norm_toContinuousLinearMap_le ψ‖ = ‖ψ‖
    have hsq : ‖secondQuantContraction U.toContinuousLinearMap
        U.norm_toContinuousLinearMap_le ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine tsum_congr fun n => ?_
      change ‖SymHilbert.mapIsometry n U (ψ n)‖ ^ 2 = ‖ψ n‖ ^ 2
      rw [(SymHilbert.mapIsometry n U).norm_map]
    nlinarith [norm_nonneg (secondQuantContraction U.toContinuousLinearMap
      U.norm_toContinuousLinearMap_le ψ), norm_nonneg ψ]

@[simp]
lemma secondQuantIsometry_apply (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (ψ : FockSpace ℌ₁) (n : ℕ) :
    secondQuantIsometry U ψ n = SymHilbert.map n U.toContinuousLinearMap (ψ n) :=
  rfl

/-- Multiplicative second quantization `Γ(U)` of a unitary `U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂`. -/
def secondQuantUnitary (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) :
    FockSpace ℌ₁ ≃ₗᵢ[ℂ] FockSpace ℌ₂ :=
  LinearIsometryEquiv.ofLinearIsometry
    (secondQuantIsometry U.toLinearIsometry)
    (secondQuantIsometry U.symm.toLinearIsometry)
    (by
      ext ψ n
      change SymHilbert.map n U.toLinearIsometry.toContinuousLinearMap
        (SymHilbert.map n U.symm.toLinearIsometry.toContinuousLinearMap (ψ n)) = ψ n
      rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
      have hU : U.toLinearIsometry.toContinuousLinearMap.comp
          U.symm.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ := by
        ext v; simp
      rw [hU, SymHilbert.map_id, ContinuousLinearMap.id_apply])
    (by
      ext ψ n
      change SymHilbert.map n U.symm.toLinearIsometry.toContinuousLinearMap
        (SymHilbert.map n U.toLinearIsometry.toContinuousLinearMap (ψ n)) = ψ n
      rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
      have hU : U.symm.toLinearIsometry.toContinuousLinearMap.comp
          U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ := by
        ext v; simp
      rw [hU, SymHilbert.map_id, ContinuousLinearMap.id_apply])

@[simp]
lemma secondQuantUnitary_apply (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (ψ : FockSpace ℌ₁) (n : ℕ) :
    secondQuantUnitary U ψ n = SymHilbert.mapUnitary n U (ψ n) :=
  rfl

@[simp]
lemma secondQuantUnitary_symm (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) :
    (secondQuantUnitary U).symm = secondQuantUnitary U.symm :=
  rfl

@[simp]
lemma secondQuantUnitary_vacuum (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) :
    secondQuantUnitary U (vacuum ℌ₁) = vacuum ℌ₂ :=
  secondQuantContraction_vacuum U.toLinearIsometry.toContinuousLinearMap
    U.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Scalar phase unitary `z • id` on `ℌ` for `‖z‖ = 1`. -/
def phaseUnitary (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (z : ℂ) (hz : ‖z‖ = 1) : ℌ ≃ₗᵢ[ℂ] ℌ where
  toFun v := z • v
  invFun v := z⁻¹ • v
  left_inv v := by
    dsimp only
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
  right_inv v := by
    dsimp only
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
  map_add' := smul_add z
  map_smul' c v := smul_comm z c v
  norm_map' v := by change ‖z • v‖ = ‖v‖; rw [norm_smul, hz, one_mul]

@[simp]
lemma phaseUnitary_apply (z : ℂ) (hz : ‖z‖ = 1) (v : ℌ) :
    phaseUnitary ℌ z hz v = z • v :=
  rfl

lemma secondQuantUnitary_phaseUnitary_apply (z : ℂ) (hz : ‖z‖ = 1)
    (ψ : FockSpace ℌ) (n : ℕ) :
    secondQuantUnitary (phaseUnitary ℌ z hz) ψ n = (z ^ n) • ψ n := by
  rw [secondQuantUnitary_apply]
  change SymHilbert.map n (phaseUnitary ℌ z hz).toLinearIsometry.toContinuousLinearMap (ψ n) = _
  have hclm : (phaseUnitary ℌ z hz).toLinearIsometry.toContinuousLinearMap =
      z • ContinuousLinearMap.id ℂ ℌ := by
    ext v; rfl
  rw [hclm, SymHilbert.map_smul, SymHilbert.map_id]
  rfl

/-- Field reflection unitary `Γ(-1)` implementing `A ↦ -A`. -/
def fieldReflection (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  secondQuantUnitary (phaseUnitary ℌ (-1) (by simp))

lemma fieldReflection_apply (ψ : FockSpace ℌ) (n : ℕ) :
    fieldReflection ℌ ψ n = ((-1 : ℂ) ^ n) • ψ n :=
  secondQuantUnitary_phaseUnitary_apply (-1) (by simp) ψ n

@[simp]
lemma fieldReflection_symm : (fieldReflection ℌ).symm = fieldReflection ℌ := by
  apply LinearIsometryEquiv.ext
  intro ψ
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext n
  rw [fieldReflection_apply, fieldReflection_apply, smul_smul, ← mul_pow]
  norm_num

/-- Fourier phase unitary `ϑ = Γ(i) = e^{i (π/2) N}` intertwining `e^{-i Φ(f)}` and `W(f)`. -/
def fourierPhaseUnitary (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  secondQuantUnitary (phaseUnitary ℌ Complex.I (by simp))

lemma fourierPhaseUnitary_apply (ψ : FockSpace ℌ) (n : ℕ) :
    fourierPhaseUnitary ℌ ψ n = (Complex.I ^ n) • ψ n :=
  secondQuantUnitary_phaseUnitary_apply Complex.I (by simp) ψ n

end SecondQuantMult

/-! ### Exponential (coherent) vectors `expVec` and totality -/

section ExponentialVectors

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable {ℌ₁ : Type u} {ℌ₂ : Type v}
variable [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
variable [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]

/-- Exponential (coherent) vector `Exp(f) = (f^{⊗ n} / √(n!))_{n ≥ 0} ∈ FockSpace ℌ`. -/
def expVec (f : ℌ) : FockSpace ℌ :=
  ⟨fun n => ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n f, by
    refine memℓp_gen ?_
    have hsum : Summable fun n : ℕ => (‖f‖ ^ 2) ^ n / (Nat.factorial n : ℝ) :=
      (NormedSpace.expSeries_div_hasSum_exp (‖f‖ ^ 2)).summable
    refine hsum.congr fun n => ?_
    have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [hr, Real.rpow_two, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), SymHilbert.norm_symPow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm 2 n, pow_mul, div_eq_inv_mul]⟩

@[simp]
lemma expVec_apply (f : ℌ) (n : ℕ) :
    expVec f n = ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n f :=
  rfl

@[simp]
lemma expVec_zero : expVec (0 : ℌ) = vacuum ℌ := by
  ext n
  cases n with
  | zero =>
    simp [expVec_apply, SymHilbert.symPow_zero_eq_vacuumZero]
  | succ n =>
    have h0 : SymHilbert.symPow (n + 1) (0 : ℌ) = 0 := by
      rw [← norm_eq_zero, SymHilbert.norm_symPow, norm_zero, zero_pow (Nat.succ_ne_zero n)]
    simp [expVec_apply, h0]

@[simp]
theorem inner_expVec (f g : ℌ) :
    ⟪expVec f, expVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ := by
  rw [lp.inner_eq_tsum, Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.expSeries_div_hasSum_exp ⟪f, g⟫_ℂ).tsum_eq.symm.trans ?_).symm
  refine tsum_congr fun n => ?_
  rw [expVec_apply, expVec_apply, inner_smul_left, inner_smul_right, SymHilbert.inner_symPow]
  have hconj : (starRingEnd ℂ) ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) =
      ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) := by
    simp
  rw [hconj, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), div_eq_inv_mul, Complex.ofReal_natCast]

@[simp]
theorem norm_expVec (f : ℌ) : ‖expVec f‖ = Real.exp (‖f‖ ^ 2 / 2) := by
  have hsq : ‖expVec f‖ ^ 2 = (Real.exp (‖f‖ ^ 2 / 2)) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_expVec]
    have hff : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hff, ← Complex.ofReal_exp, RCLike.re_to_complex, Complex.ofReal_re, ← Real.exp_nat_mul]
    congr 1
    ring
  nlinarith [norm_nonneg (expVec f), Real.exp_pos (‖f‖ ^ 2 / 2)]

/-- `f ↦ expVec f` is continuous on `ℌ`. -/
theorem continuous_expVec : Continuous (expVec (ℌ := ℌ)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont : Continuous (fun g : ℌ =>
      Real.exp (‖g‖ ^ 2) + Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪g, f⟫_ℂ).re) := by
    fun_prop
  have h0 : Real.exp (‖f‖ ^ 2) + Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪f, f⟫_ℂ).re = 0 := by
    have hff : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hff, ← Complex.ofReal_exp, Complex.ofReal_re]
    ring
  have hlim := Metric.continuousAt_iff.mp (hcont.continuousAt (x := f)) (ε ^ 2) (sq_pos_of_pos hε)
  obtain ⟨δ, hδ, hball⟩ := hlim
  refine ⟨δ, hδ, fun g hg => ?_⟩
  have hnorm_sq : ‖expVec g - expVec f‖ ^ 2 =
      Real.exp (‖g‖ ^ 2) + Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪g, f⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_expVec, norm_expVec, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      inner_expVec, RCLike.re_to_complex]
    have h1 : (2 : ℕ) * (‖g‖ ^ 2 / 2) = ‖g‖ ^ 2 := by ring
    have h2 : (2 : ℕ) * (‖f‖ ^ 2 / 2) = ‖f‖ ^ 2 := by ring
    rw [h1, h2]
    ring
  have hd := hball hg
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (hnorm_sq ▸ sq_nonneg _)] at hd
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (expVec g - expVec f), hnorm_sq]

/-- Functorial action of `Γ(T)` on exponential vectors: `Γ(T) Exp(f) = Exp(T f)`. -/
@[simp]
theorem expVec_apply_secondQuantContraction (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) (f : ℌ₁) :
    secondQuantContraction T hT (expVec f) = expVec (T f) := by
  ext n
  simp [secondQuantContraction_apply, expVec_apply, map_smul, SymHilbert.map_symPow]

@[simp]
theorem expVec_apply_secondQuantUnitary (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    secondQuantUnitary U (expVec f) = expVec (U f) :=
  expVec_apply_secondQuantContraction U.toLinearIsometry.toContinuousLinearMap
    U.toLinearIsometry.norm_toContinuousLinearMap_le f

/-! #### Polarization and density of `span (range expVec)` -/

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (d : Finset α) :
    ∑ u ∈ d.powerset, (-1 : ℂ) ^ (d.card - u.card) = if d = ∅ then 1 else 0 := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_powerset] at hu hv
        have hau : a ∉ u := fun h => ha (hu h)
        have hav : a ∉ v := fun h => ha (hv h)
        have := congrArg (fun t => Finset.erase t a) huv
        simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this)]
      have h1 : ∀ u ∈ s.powerset,
          (-1 : ℂ) ^ ((insert a s).card - u.card) = -((-1 : ℂ) ^ (s.card - u.card)) := fun u hu => by
        rw [Finset.card_insert_of_notMem ha]
        have hle : u.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hu)
        rw [Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∀ u ∈ s.powerset,
          (-1 : ℂ) ^ ((insert a s).card - (insert a u).card) = (-1 : ℂ) ^ (s.card - u.card) :=
        fun u hu => by
          have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hau,
            Nat.succ_sub_succ]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib,
        neg_add_cancel]
      simp [Finset.insert_ne_empty a s]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_powerset] at ht1
      rw [Finset.mem_image] at ht2
      obtain ⟨u, _, rfl⟩ := ht2
      exact ha (ht1 (Finset.mem_insert_self a u))

/-- Symmetric tensor polarization identity:
`∑_{s ⊆ Fin n} (-1)^{n - |s|} (∑_{i ∈ s} x_i)^{⊗ n} = n! • symTprod x`. -/
theorem polarization_symTprod {n : ℕ} (x : Fin n → ℌ) :
    ∑ s : Finset (Fin n), ((-1 : ℂ) ^ (n - s.card)) • SymHilbert.symPow n (∑ i ∈ s, x i) =
      (Nat.factorial n : ℂ) • SymHilbert.symTprod x := by
  have hexp : ∀ s : Finset (Fin n),
      SymHilbert.symPow n (∑ i ∈ s, x i) =
        ∑ φ : Fin n → Fin n, if (∀ j, φ j ∈ s) then SymHilbert.symTprod (x ∘ φ) else 0 := fun s => by
    rw [← SymHilbert.symTprod_const]
    change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n
      (TensorPowerPre.tprod (fun _ : Fin n => ∑ i ∈ s, x i))) = _
    rw [MultilinearMap.map_sum_finset, map_sum, map_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun φ _ => rfl
    ext φ
    simp [Fintype.mem_piFinset]
  simp_rw [hexp, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  have hinner : ∀ φ : Fin n → Fin n,
      (∑ s : Finset (Fin n),
        if ∀ j, φ j ∈ s then ((-1 : ℂ) ^ (n - s.card)) • SymHilbert.symTprod (x ∘ φ) else 0) =
      (if Function.Bijective φ then SymHilbert.symTprod x else 0) := fun φ => by
    let t : Finset (Fin n) := Finset.univ.image φ
    have hiff : ∀ s : Finset (Fin n), (∀ j, φ j ∈ s) ↔ t ⊆ s := fun s => by
      simp [t, Finset.image_subset_iff]
    simp_rw [hiff, ← Finset.sum_filter, ← Finset.sum_smul]
    have hcard : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => t ⊆ s),
        (-1 : ℂ) ^ (n - s.card) =
        if Finset.univ \ t = ∅ then 1 else 0 := by
      rw [← sum_powerset_neg_one_pow (Finset.univ \ t)]
      refine (Finset.sum_bij (fun u _ => t ∪ u) ?_ ?_ ?_ ?_).symm
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.subset_union_left
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_powerset] at hu₁ hu₂
        have hd₁ : Disjoint t u₁ := Finset.disjoint_left.mpr fun a ha h1 =>
          (Finset.mem_sdiff.mp (hu₁ h1)).2 ha
        have hd₂ : Disjoint t u₂ := Finset.disjoint_left.mpr fun a ha h2 =>
          (Finset.mem_sdiff.mp (hu₂ h2)).2 ha
        have h1 := congrArg (fun w => w \ t) heq
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using h1
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨s \ t, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ s)
          Finset.Subset.rfl), Finset.union_sdiff_of_subset hs⟩
      · intro u hu
        rw [Finset.mem_powerset] at hu
        have hd : Disjoint t u := Finset.disjoint_left.mpr fun a ha h1 =>
          (Finset.mem_sdiff.mp (hu h1)).2 ha
        have hct : (Finset.univ \ t).card = n - t.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [hct, Finset.card_union_of_disjoint hd, Nat.sub_sub]
    rw [hcard]
    have hbij : Finset.univ \ t = ∅ ↔ Function.Bijective φ := by
      rw [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
      constructor
      · intro h
        have hsurj : Function.Surjective φ := fun y => by
          have : y ∈ t := by rw [h]; exact Finset.mem_univ y
          simpa [t] using this
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro h
        ext y
        simp only [Finset.mem_univ, iff_true, t, Finset.mem_image]
        obtain ⟨a, rfl⟩ := h.2 y
        exact ⟨a, trivial, rfl⟩
    by_cases h : Function.Bijective φ
    · have h' : Finset.univ \ t = ∅ := hbij.mpr h
      simp only [h', h, ↓reduceIte, one_smul]
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective φ h
      exact SymHilbert.symTprod_perm σ x
    · have h' : Finset.univ \ t ≠ ∅ := fun heq => h (hbij.mp heq)
      simp only [h', h, ↓reduceIte, zero_smul]
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const]
  have hcount : (Finset.univ.filter (fun φ : Fin n → Fin n => Function.Bijective φ)).card =
      Nat.factorial n := by
    rw [show Nat.factorial n = Fintype.card (Equiv.Perm (Fin n)) by
      rw [Fintype.card_perm, Fintype.card_fin]]
    refine Finset.card_bij (fun φ hφ => Equiv.ofBijective φ (Finset.mem_filter.mp hφ).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro φ₁ _ φ₂ _ heq
      funext i
      exact congrArg (fun e : Equiv.Perm (Fin n) => e i) heq
    · intro σ _
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext i; rfl⟩
  rw [hcount, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Elementary vanishing of coefficients of a real power series that vanishes identically on `ℝ`. -/
private lemma coeff_eq_zero_of_tsum_pow_eq_zero {a : ℕ → ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ n, ‖a n‖ ≤ C * R ^ n / Real.sqrt (Nat.factorial n))
    (hzero : ∀ t : ℝ, ∑' n : ℕ, ((t : ℂ) ^ n) * a n = 0) :
    ∀ n : ℕ, a n = 0 := by
  have hsum : ∀ t : ℝ, Summable fun n : ℕ => ((t : ℂ) ^ n) * a n := fun t => by
    have hexp : Summable fun n : ℕ => C * ((|t| * R) ^ n / Real.sqrt (Nat.factorial n)) := by
      -- Compare `(|t|*R)^n / √(n!)` via Cauchy-Schwarz against `((|t|*R)^2)^n / n!` or `2^{-n}`
      have hgeom : Summable fun n : ℕ => C * (1 / 2 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
      have hratio : Summable fun n : ℕ =>
          ((2 * (|t| * R)) ^ 2) ^ n / (Nat.factorial n : ℝ) :=
        (NormedSpace.expSeries_div_hasSum_exp ((2 * (|t| * R)) ^ 2)).summable
      have htend : Tendsto (fun n : ℕ => ((2 * (|t| * R)) ^ 2) ^ n / (Nat.factorial n : ℝ))
          atTop (𝓝 0) := hratio.tendsto_atTop_zero
      have hev : ∀ᶠ n : ℕ in atTop,
          C * ((|t| * R) ^ n / Real.sqrt (Nat.factorial n)) ≤ C * (1 / 2 : ℝ) ^ n := by
        filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn
        gcongr
        have h1 : ((2 * (|t| * R)) ^ n) ^ 2 ≤ (Nat.factorial n : ℝ) := by
          have hpos : (0 : ℝ) < (Nat.factorial n : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos n)
          have hlt := (div_lt_one hpos).mp hn
          rw [← pow_mul, mul_comm 2 n, pow_mul] at hlt
          exact hlt.le
        have h2 : (2 * (|t| * R)) ^ n ≤ Real.sqrt (Nat.factorial n) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (|t| * R)) ^ n)]
          exact Real.sqrt_le_sqrt h1
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
        calc (|t| * R) ^ n = (1 / 2 : ℝ) ^ n * (2 * (|t| * R)) ^ n := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ n * Real.sqrt (Nat.factorial n) := by gcongr
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      exact (summable_nat_add_iff N).mp
        (Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun k => hN (k + N) (Nat.le_add_left N k))
          ((summable_nat_add_iff N).mpr hgeom))
    refine Summable.of_norm_bounded hexp fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |t| ^ n * ‖a n‖
        ≤ |t| ^ n * (C * R ^ n / Real.sqrt (Nat.factorial n)) := by gcongr; exact hbound n
      _ = C * ((|t| * R) ^ n / Real.sqrt (Nat.factorial n)) := by rw [mul_pow]; ring
  -- Strong induction on `n`.
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    -- Shift the sum to start at `n`.
    have hshift : ∀ t : ℝ, t ≠ 0 →
        a n + (t : ℂ) * ∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m) = 0 := fun t ht => by
      have hs := hsum t
      have htail : ∑' k : ℕ, ((t : ℂ) ^ (k + n)) * a (k + n) = 0 := by
        have hdecomp := Summable.sum_add_tsum_nat_add n hs
        have hpre : ∑ k ∈ Finset.range n, ((t : ℂ) ^ k) * a k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rw [ih k (Finset.mem_range.mp hk), mul_zero]
        rw [hpre, zero_add, hzero t] at hdecomp
        exact hdecomp
      have hdecomp1 := Summable.sum_add_tsum_nat_add 1
        ((summable_nat_add_iff n).mpr hs)
      rw [htail, Finset.sum_range_one, zero_add] at hdecomp1
      have hfactor : ∀ m : ℕ, ((t : ℂ) ^ (m + 1 + n)) * a (m + 1 + n) =
          ((t : ℂ) ^ n) * ((t : ℂ) * (((t : ℂ) ^ m) * a (n + 1 + m))) := fun m => by
        have hidx : m + 1 + n = n + 1 + m := by omega
        rw [hidx, pow_add, pow_add, pow_one]
        ring
      simp_rw [hfactor, tsum_mul_left] at hdecomp1
      rw [← mul_add] at hdecomp1
      have htn : ((t : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht)
      exact (mul_eq_zero.mp hdecomp1).resolve_left htn
    -- Bound the tail uniformly for `|t| ≤ 1`.
    have htail_sum : Summable fun m : ℕ => ‖a (n + 1 + m)‖ := by
      have h1 := ((summable_nat_add_iff (n + 1)).mpr (hsum 1)).norm
      refine h1.congr fun m => ?_
      simp [add_comm]
    let M : ℝ := ∑' m : ℕ, ‖a (n + 1 + m)‖
    have hM : ∀ t : ℝ, |t| ≤ 1 →
        ‖∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)‖ ≤ M := fun t ht => by
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · refine htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
      · refine Summable.tsum_le_tsum (fun m => ?_) ?_ htail_sum
        · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
        · refine htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
    -- Show `‖a n‖ ≤ ε` for every `ε > 0`.
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let t : ℝ := min 1 (ε / (M + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by
      have : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
      linarith))
    have ht_le1 : |t| ≤ 1 := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
    have hEq := hshift t ht_pos.ne'
    have haneq : a n = -((t : ℂ) * ∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)) :=
      eq_neg_of_add_eq_zero_left hEq
    calc ‖a n‖
        = ‖(t : ℂ) * ∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)‖ := by rw [haneq, norm_neg]
      _ = |t| * ‖∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ t * M := by
          rw [abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left (hM t ht_le1) ht_pos.le
      _ ≤ (ε / (M + 1)) * (M + 1) := by
          have hM0 : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
          have ht2 : t ≤ ε / (M + 1) := min_le_right _ _
          nlinarith
      _ = ε := by
          have hM0 : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
          field_simp

/-- The linear span of `{expVec f | f : ℌ}` is dense in `FockSpace ℌ`. -/
theorem dense_span_expVec (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices hbot : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))))ᗮ = ⊥ by
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  rw [eq_bot_iff]
  intro ψ hψ
  rw [Submodule.mem_bot]
  have hortho : ∀ f : ℌ, ⟪expVec f, ψ⟫_ℂ = 0 := fun f => by
    rw [Submodule.mem_orthogonal] at hψ
    exact hψ (expVec f) (Submodule.subset_span ⟨f, rfl⟩)
  -- For every `f : ℌ` and `n : ℕ`, `⟪symPow n f, ψ n⟫_ℂ = 0`.
  have hpow : ∀ (f : ℌ) (n : ℕ), ⟪SymHilbert.symPow n f, ψ n⟫_ℂ = 0 := fun f => by
    let a : ℕ → ℂ := fun n => ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) * ⟪SymHilbert.symPow n f, ψ n⟫_ℂ
    have ha0 : ∀ n, a n = 0 := by
      refine coeff_eq_zero_of_tsum_pow_eq_zero (C := ‖ψ‖) (R := ‖f‖)
        (norm_nonneg ψ) (norm_nonneg f) ?_ ?_
      · intro n
        simp only [a, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hcs : ‖⟪SymHilbert.symPow n f, ψ n⟫_ℂ‖ ≤ ‖f‖ ^ n * ‖ψ‖ := by
          calc ‖⟪SymHilbert.symPow n f, ψ n⟫_ℂ‖
              ≤ ‖SymHilbert.symPow n f‖ * ‖ψ n‖ := norm_inner_le_norm _ _
            _ = ‖f‖ ^ n * ‖ψ n‖ := by rw [SymHilbert.norm_symPow]
            _ ≤ ‖f‖ ^ n * ‖ψ‖ := by gcongr; exact norm_sectorProj_apply_le n ψ
        calc (Real.sqrt (Nat.factorial n))⁻¹ * ‖⟪SymHilbert.symPow n f, ψ n⟫_ℂ‖
            ≤ (Real.sqrt (Nat.factorial n))⁻¹ * (‖f‖ ^ n * ‖ψ‖) := by gcongr
          _ = ‖ψ‖ * ‖f‖ ^ n / Real.sqrt (Nat.factorial n) := by ring
      · intro t
        have h := hortho ((t : ℂ) • f)
        rw [lp.inner_eq_tsum] at h
        refine (tsum_congr fun n => ?_).trans h
        rw [expVec_apply, SymHilbert.symPow_smul, smul_smul, inner_smul_left]
        simp only [a, map_mul, map_inv₀, Complex.conj_ofReal, map_pow]
        ring
    intro n
    have h := ha0 n
    have hne : ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')
    exact (mul_eq_zero.mp h).resolve_left hne
  -- By polarization, `⟪symTprod x, ψ n⟫_ℂ = 0` for all `x : Fin n → ℌ`.
  ext n
  have h0 : innerSL ℂ (ψ n) = 0 := by
    refine SymHilbert.ext_symTprod fun x => ?_
    rw [innerSL_apply_apply, zero_apply]
    have hpol := congrArg (fun u => ⟪u, ψ n⟫_ℂ) (polarization_symTprod x)
    simp only [sum_inner, inner_smul_left, hpow, mul_zero, Finset.sum_const_zero] at hpol
    have hne : (starRingEnd ℂ) (Nat.factorial n : ℂ) ≠ 0 := by
      simp [Nat.factorial_ne_zero]
    have hsym := (mul_eq_zero.mp hpol.symm).resolve_left hne
    exact (inner_conj_symm _ _).symm.trans (by rw [hsym, map_zero])
  have := congrArg (fun f => f (ψ n)) h0
  simpa [inner_self_eq_zero] using this

end ExponentialVectors

/-! ### Exponential factorization law `𝓕_s(ℌ₁ ⊕ ℌ₂) ≃ₗᵢ 𝓕_s(ℌ₁) ⊗̂ 𝓕_s(ℌ₂)` -/

section Factorization

variable {ℌ₁ : Type u} {ℌ₂ : Type v}
variable [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
variable [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]

/-- Density of `span { tmulHilbert (expVec f₁) (expVec f₂) }` in
`HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂)`. -/
lemma dense_span_tmulHilbert_expVec :
    (Submodule.span ℂ (Set.range fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
      tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices hbot : (Submodule.span ℂ (Set.range fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
      tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2)))ᗮ = ⊥ by
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  have hpair : ∀ (f₁ : ℌ₁) (f₂ : ℌ₂), ⟪tmulHilbert (expVec f₁) (expVec f₂), z⟫_ℂ = 0 := fun f₁ f₂ => by
    rw [Submodule.mem_orthogonal] at hz
    have hmem : tmulHilbert (expVec f₁) (expVec f₂) ∈
        Submodule.span ℂ (Set.range fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
          tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2)) :=
      Submodule.subset_span ⟨WithLp.toLp 2 (f₁, f₂), rfl⟩
    exact hz _ hmem
  -- Extend to arbitrary `ψ₁ ∈ FockSpace ℌ₁`, `ψ₂ ∈ FockSpace ℌ₂` using `dense_span_expVec`.
  have h1 : ∀ (f₁ : ℌ₁) (ψ₂ : FockSpace ℌ₂), ⟪tmulHilbert (expVec f₁) ψ₂, z⟫_ℂ = 0 := fun f₁ => by
    let g : FockSpace ℌ₂ →L[ℂ] ℂ :=
      (innerSL ℂ z).comp ((Completion.toComplL (S := ℂ)).comp
        (TensorProduct.mkL ℂ (FockSpace ℌ₁) (FockSpace ℌ₂) (expVec f₁)))
    have hg0 : g = 0 := by
      have hcl : IsClosed (LinearMap.ker g.toLinearMap : Set (FockSpace ℌ₂)) :=
        isClosed_eq g.continuous continuous_const
      have hsub : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₂))) : Set (FockSpace ℌ₂)) ⊆
          (LinearMap.ker g.toLinearMap : Set (FockSpace ℌ₂)) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem v hv =>
          rcases hv with ⟨f₂, rfl⟩
          change ⟪z, tmulHilbert (expVec f₁) (expVec f₂)⟫_ℂ = 0
          rw [← inner_conj_symm, hpair f₁ f₂, map_zero]
        | zero => simp
        | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
        | smul r a _ ha => exact Submodule.smul_mem _ r ha
      ext ψ₂
      have hmem : ψ₂ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₂))) : Set _) := by
        have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₂)))).topologicalClosure :
            Set (FockSpace ℌ₂)) = Set.univ := by rw [dense_span_expVec]; rfl
        rw [Submodule.topologicalClosure_coe] at htop
        rw [htop]; trivial
      exact hcl.closure_subset_iff.mpr hsub hmem
    intro ψ₂
    have := congrArg (fun k => k ψ₂) hg0
    change ⟪z, tmulHilbert (expVec f₁) ψ₂⟫_ℂ = 0 at this
    exact (inner_conj_symm _ _).symm.trans (by rw [this, map_zero])
  have h2 : ∀ (ψ₁ : FockSpace ℌ₁) (ψ₂ : FockSpace ℌ₂), ⟪tmulHilbert ψ₁ ψ₂, z⟫_ℂ = 0 := fun ψ₁ ψ₂ => by
    let g : FockSpace ℌ₁ →L[ℂ] ℂ :=
      (innerSL ℂ z).comp ((Completion.toComplL (S := ℂ)).comp
        ((TensorProduct.mkL ℂ (FockSpace ℌ₁) (FockSpace ℌ₂)).flip ψ₂))
    have hg0 : g = 0 := by
      have hcl : IsClosed (LinearMap.ker g.toLinearMap : Set (FockSpace ℌ₁)) :=
        isClosed_eq g.continuous continuous_const
      have hsub : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₁))) : Set (FockSpace ℌ₁)) ⊆
          (LinearMap.ker g.toLinearMap : Set (FockSpace ℌ₁)) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem v hv =>
          rcases hv with ⟨f₁, rfl⟩
          change ⟪z, tmulHilbert (expVec f₁) ψ₂⟫_ℂ = 0
          rw [← inner_conj_symm, h1 f₁ ψ₂, map_zero]
        | zero => simp
        | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
        | smul r a _ ha => exact Submodule.smul_mem _ r ha
      ext φ₁
      have hmem : φ₁ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₁))) : Set _) := by
        have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₁)))).topologicalClosure :
            Set (FockSpace ℌ₁)) = Set.univ := by rw [dense_span_expVec]; rfl
        rw [Submodule.topologicalClosure_coe] at htop
        rw [htop]; trivial
      exact hcl.closure_subset_iff.mpr hsub hmem
    have := congrArg (fun k => k ψ₁) hg0
    change ⟪z, tmulHilbert ψ₁ ψ₂⟫_ℂ = 0 at this
    exact (inner_conj_symm _ _).symm.trans (by rw [this, map_zero])
  have hz0 : innerSL ℂ z = 0 := by
    ext w
    induction w using Completion.induction_on with
    | hp => exact isClosed_eq (innerSL ℂ z).continuous continuous_const
    | ih t =>
      induction t using TensorProduct.inductionOn with
      | tmul ψ₁ ψ₂ =>
        change ⟪z, tmulHilbert ψ₁ ψ₂⟫_ℂ = 0
        rw [← inner_conj_symm, h2 ψ₁ ψ₂, map_zero]
      | add a b ha hb =>
        change ⟪z, ((a + b : FockSpace ℌ₁ ⊗[ℂ] FockSpace ℌ₂) :
          HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂))⟫_ℂ = 0
        rw [Completion.coe_add, inner_add_right]
        change (innerSL ℂ z) (a : HilbertTensor _ _) + (innerSL ℂ z) (b : HilbertTensor _ _) = 0
        rw [ha, hb, zero_apply, zero_apply, add_zero]
  have := congrArg (fun k => k z) hz0
  simpa [inner_self_eq_zero] using this

/-- The exponential factorization isomorphism of bosonic Fock spaces:
`FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) ≃ₗᵢ[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂)`
mapping `expVec (f₁, f₂)` to `expVec f₁ ⊗̂ expVec f₂`. -/
def fockProdEquiv :
    FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) ≃ₗᵢ[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
  unitaryOfInner
    (fun p : WithLp 2 (ℌ₁ × ℌ₂) => expVec p)
    (fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
      tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2))
    (dense_span_expVec (WithLp 2 (ℌ₁ × ℌ₂)))
    dense_span_tmulHilbert_expVec
    (fun p q => by
      rw [inner_tmulHilbert, inner_expVec, inner_expVec, inner_expVec, ← Complex.exp_add,
        WithLp.prod_inner_apply])

@[simp]
lemma fockProdEquiv_expVec (f₁ : ℌ₁) (f₂ : ℌ₂) :
    fockProdEquiv (expVec (WithLp.toLp 2 (f₁, f₂))) = tmulHilbert (expVec f₁) (expVec f₂) :=
  unitaryOfInner_apply _ _ _ _ _ (WithLp.toLp 2 (f₁, f₂))

@[simp]
lemma fockProdEquiv_vacuum :
    fockProdEquiv (vacuum (WithLp 2 (ℌ₁ × ℌ₂))) = tmulHilbert (vacuum ℌ₁) (vacuum ℌ₂) := by
  have h0 : (0 : WithLp 2 (ℌ₁ × ℌ₂)) = WithLp.toLp 2 ((0 : ℌ₁), (0 : ℌ₂)) := rfl
  rw [← expVec_zero, h0, fockProdEquiv_expVec, expVec_zero, expVec_zero]

end Factorization

end PauliFierzUV.Foundations.Fock
