import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import PauliFierzUV.PaperII.MassRenormalization
import PauliFierzUV.PaperII.TheoremBAssembly
import Mathlib.Data.EReal.Operations
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Paper II, Section 2: Effective Mass Ratio, Scaling Law, and Unit Conversions

This module formalizes the model-level definitions and scaling identities of Paper II
(arXiv:2610.34125, Section 2.2):
- Definition 2.2 (`def:masses`): the extended-valued effective mass ratio `hLsOf E m ∈ [0, ∞]`
  defined via the `EReal` `limsup` along the punctured neighborhood `𝓝[≠] 0`, with the
  nonnegativity guard ensuring that negative curvature cannot vacuously satisfy lower bounds.
- Curvature-to-mass bridge theorems connecting quadratic upper bounds on `E(p e_z) - E(0)`
  (both exact and via approximate-ground-state limits) to `ENNReal` lower bounds on `hLsOf E m`,
  including `1 ≤ hLsOf E m` (Definition 2.2), Theorem 3.1's `h_ls ≥ C`, Lemma 7.2's
  `h_ls ≥ c / B`, and Theorem B's `CurvatureBoundENN`.
- Lemma 2.3 (`lem:scaling`): unitary scaling `U_a H₁ U_a* = a⁻¹ H₂` transfers ground-state
  energies, existence and uniqueness of ground states up to a phase, and leaves `hLsOf`
  invariant (`hLsOf E₁ m = hLsOf E₂ (a * m)`).
- Charge-sign invariance and the physical-to-computational unit conversion
  (`h_ls m Λ e = h_ratio α (Λ / m)` and `h_ratio α λ = h_ls (π / λ) π (-√(4 π α))`).
-/

noncomputable section

open scoped InnerProductSpace Topology ENNReal
open Filter Topology
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.PaperII

/-! ### 1. Definition 2.2 (`def:masses`): Extended-valued effective mass ratio -/

/-- Inverse effective mass ratio
`2 m limsup_{p → 0, p ≠ 0} (E(p e_z) - E(0)) / p²` in `EReal`
(Paper II, Definition 2.2, `def:masses`). -/
def invEffMassRatioOf (E : Vec3 → ℝ) (m : ℝ) : EReal :=
  Filter.limsup
    (fun p : ℝ => ((2 * m * (E (p • stdBasis 2) - E 0) / p ^ 2 : ℝ) : EReal))
    (𝓝[≠] (0 : ℝ))

/-- Extended-valued effective mass ratio `h_ls ∈ [0, ∞]` (Paper II, Definition 2.2, `def:masses`).
When `0 ≤ invEffMassRatioOf E m` (guaranteed by the diamagnetic inequality `E(P) ≥ E(0)`),
this equals `(invEffMassRatioOf E m).toENNReal⁻¹`, taking the value `⊤` when the `limsup`
vanishes and `0` when the `limsup` is `⊤`. The guard returns `0` if the `limsup` were negative. -/
def hLsOf (E : Vec3 → ℝ) (m : ℝ) : ENNReal :=
  if 0 ≤ invEffMassRatioOf E m then
    (invEffMassRatioOf E m).toENNReal⁻¹
  else
    0

/-- Effective mass `m_eff = m · h_ls ∈ [0, ∞]` (Paper II, Definition 2.2). -/
def mEffOf (E : Vec3 → ℝ) (m : ℝ) : ENNReal :=
  ENNReal.ofReal m * hLsOf E m

/-- The punctured neighborhood `𝓝[≠] (0 : ℝ)` is nontrivial (`NeBot`). -/
lemma nhdsWithin_zero_neBot : (𝓝[≠] (0 : ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  exact ⟨ε / 2, ne_of_gt (half_pos hε),
    by simpa [Real.dist_eq, abs_of_pos (half_pos hε)] using half_lt_self hε⟩

/-- If `E(p e_z) ≥ E(0)` for all `p` (diamagnetic inequality) and `m > 0`, then
`0 ≤ invEffMassRatioOf E m`, so `hLsOf E m = (invEffMassRatioOf E m).toENNReal⁻¹`. -/
theorem invEffMassRatioOf_nonneg_of_diamagnetic {E : Vec3 → ℝ} {m : ℝ}
    (hm : 0 < m) (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2)) :
    0 ≤ invEffMassRatioOf E m := by
  have : (𝓝[≠] (0 : ℝ)).NeBot := nhdsWithin_zero_neBot
  unfold invEffMassRatioOf
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun p => ?_)
  have hnn : (0 : ℝ) ≤ 2 * m * (E (p • stdBasis 2) - E 0) / p ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (hdiam p))) (sq_nonneg p)
  exact_mod_cast hnn

/-- Under the diamagnetic inequality, `hLsOf E m` simplifies directly to the reciprocal of
`invEffMassRatioOf E m` in `ENNReal`. -/
theorem hLsOf_eq_inv_of_diamagnetic {E : Vec3 → ℝ} {m : ℝ}
    (hm : 0 < m) (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2)) :
    hLsOf E m = (invEffMassRatioOf E m).toENNReal⁻¹ := by
  simp [hLsOf, invEffMassRatioOf_nonneg_of_diamagnetic hm hdiam]

/-- A quadratic upper bound `E(p e_z) - E(0) ≤ (p² / (2m)) B` near `p = 0` bounds
`invEffMassRatioOf E m ≤ B` in `EReal`. -/
theorem invEffMassRatioOf_le_of_quad_upper {E : Vec3 → ℝ} {m B : ℝ}
    (hm : 0 < m)
    (hquad : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * m) * B) :
    invEffMassRatioOf E m ≤ (B : EReal) := by
  unfold invEffMassRatioOf
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hquad, self_mem_nhdsWithin] with p hp hp0
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero (Set.mem_compl_singleton_iff.1 hp0)
  have hreal : 2 * m * (E (p • stdBasis 2) - E 0) / p ^ 2 ≤ B := by
    rw [div_le_iff₀ hp2]
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * m by positivity)
    have hrew : 2 * m * (p ^ 2 / (2 * m) * B) = B * p ^ 2 := by
      field_simp [hm.ne']
    linarith
  exact_mod_cast hreal

/-- Curvature-to-mass lower bound in `ENNReal`: if `E(p e_z) ≥ E(0)` everywhere and
`E(p e_z) - E(0) ≤ (p² / (2m)) B` near `0` with `0 ≤ B`, then `(ENNReal.ofReal B)⁻¹ ≤ hLsOf E m`.
When `B = 0`, this gives `hLsOf E m = ⊤`. -/
theorem hLsOf_ge_of_quad_upper {E : Vec3 → ℝ} {m B : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hquad : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * m) * B) :
    (ENNReal.ofReal B)⁻¹ ≤ hLsOf E m := by
  rw [hLsOf_eq_inv_of_diamagnetic hm hdiam]
  have hle : invEffMassRatioOf E m ≤ (B : EReal) :=
    invEffMassRatioOf_le_of_quad_upper hm hquad
  have hBcoe : ((B : ℝ) : EReal) = ((ENNReal.ofReal B : ENNReal) : EReal) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hB]; rfl
  have hto : (invEffMassRatioOf E m).toENNReal ≤ ENNReal.ofReal B := by
    calc
      (invEffMassRatioOf E m).toENNReal ≤ ((B : EReal)).toENNReal :=
        EReal.toENNReal_le_toENNReal hle
      _ = ((ENNReal.ofReal B : ENNReal) : EReal).toENNReal := by rw [hBcoe]
      _ = ENNReal.ofReal B := EReal.toENNReal_coe
  exact ENNReal.inv_le_inv.2 hto

/-- If `E(p e_z) ≥ E(0)` and `E(p e_z) - E(0) ≤ (p² / (2m)) C⁻¹` near `0` with `0 < C`,
then `ENNReal.ofReal C ≤ hLsOf E m` (used in Paper II, Theorem 3.1). -/
theorem hLsOf_ge_of_inv_quad_upper {E : Vec3 → ℝ} {m C : ℝ}
    (hm : 0 < m) (hC : 0 < C)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hquad : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * m) * C⁻¹) :
    ENNReal.ofReal C ≤ hLsOf E m := by
  have h := hLsOf_ge_of_quad_upper hm (inv_nonneg.2 hC.le) hdiam hquad
  rwa [ENNReal.ofReal_inv_of_pos hC, inv_inv] at h

/-- **Paper II, Definition 2.2 (`h_ls ≥ 1`)**: if `E(p e_z) ≥ E(0)` and
`E(p e_z) - E(0) ≤ p² / (2m)` near `0`, then `1 ≤ hLsOf E m`. -/
theorem one_le_hLsOf_of_quad_one {E : Vec3 → ℝ} {m : ℝ}
    (hm : 0 < m)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hquad : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * m)) :
    (1 : ENNReal) ≤ hLsOf E m := by
  have h := hLsOf_ge_of_inv_quad_upper hm one_pos hdiam (by simpa using hquad)
  simpa using h

/-- **Paper II, Lemma 7.2 (`lem:consumer`) curvature-to-mass conversion in computational units**:
for `c = 1/m > 0`, `B ≥ 0`, if `E(p e_z) ≥ E(0)` and `E(p e_z) - E(0) ≤ (p² / 2) B` near `0`,
then `ENNReal.ofReal c / ENNReal.ofReal B ≤ hLsOf E (1 / c)`. -/
theorem hLsOf_ge_of_comp_quad {E : Vec3 → ℝ} {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hquad : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B) :
    ENNReal.ofReal c / ENNReal.ofReal B ≤ hLsOf E (1 / c) := by
  have hm : 0 < 1 / c := by positivity
  have hquad' : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * (1 / c)) * (B / c) := by
    filter_upwards [hquad] with p hp
    have heq : p ^ 2 / (2 * (1 / c)) * (B / c) = p ^ 2 / 2 * B := by
      field_simp [hc.ne']
    linarith
  have h := hLsOf_ge_of_quad_upper hm (div_nonneg hB hc.le) hdiam hquad'
  have hrew : (ENNReal.ofReal (B / c))⁻¹ = ENNReal.ofReal c / ENNReal.ofReal B := by
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.inv_div (Or.inr (ENNReal.ofReal_ne_top))
      (Or.inl (ENNReal.ofReal_pos.2 hc).ne')]
  rwa [hrew] at h

/-- Computational-unit curvature bound in the `ENNReal` form `ENNReal.ofReal c / hLsOf E (1/c) ≤ ENNReal.ofReal B`. -/
theorem comp_div_hLsOf_le_of_quad {E : Vec3 → ℝ} {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hquad : ∀ᶠ p : ℝ in 𝓝[≠] (0 : ℝ), E (p • stdBasis 2) - E 0 ≤ p ^ 2 / 2 * B) :
    ENNReal.ofReal c / hLsOf E (1 / c) ≤ ENNReal.ofReal B := by
  have h := hLsOf_ge_of_comp_quad hc hB hdiam hquad
  by_cases hB0 : B = 0
  · subst hB0
    simp only [ENNReal.ofReal_zero] at h ⊢
    have htop : hLsOf E (1 / c) = ⊤ := by
      rw [ENNReal.div_zero (ENNReal.ofReal_pos.2 hc).ne'] at h
      exact top_le_iff.1 h
    rw [htop, ENNReal.div_top]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hBne0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hBpos).ne'
    have hBnetop : ENNReal.ofReal B ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    have hpos : 0 < hLsOf E (1 / c) :=
      lt_of_lt_of_le (ENNReal.div_pos hcne0 hBnetop) h
    by_cases htop : hLsOf E (1 / c) = ⊤
    · rw [htop, ENNReal.div_top]; exact zero_le
    · rw [ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl htop)]
      have hmul := mul_le_mul_left h (ENNReal.ofReal B)
      rw [ENNReal.div_mul_cancel hBne0 hBnetop, mul_comm] at hmul
      exact hmul

/-- Passing from an approximate-ground-state quadratic bound (valid up to any `ε > 0` at each
fixed `p`) to the exact global quadratic bound `E(p e_z) - E(0) ≤ (p² / (2m)) B`. -/
theorem quad_upper_of_forall_eps {E : Vec3 → ℝ} {m B : ℝ}
    (happrox : ∀ p : ℝ, ∀ ε : ℝ, 0 < ε → E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * m) * B + ε) :
    ∀ p : ℝ, E (p • stdBasis 2) - E 0 ≤ p ^ 2 / (2 * m) * B := by
  intro p
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (E (p • stdBasis 2) - E 0 - p ^ 2 / (2 * m) * B) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h1 := happrox p ε hε
  dsimp only [ε] at h1
  linarith

/-! ### 2. Lemma 2.3 (`lem:scaling`): Operator scaling and ground-state transfer -/

section OperatorScaling

variable {ℋ ℋ₁ ℋ₂ : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  [NormedAddCommGroup ℋ₁] [InnerProductSpace ℂ ℋ₁] [CompleteSpace ℋ₁]
  [NormedAddCommGroup ℋ₂] [InnerProductSpace ℂ ℋ₂] [CompleteSpace ℋ₂]

/-- A vector `ψ` is a normalized ground state of a self-adjoint operator `T` if `ψ ∈ D(T)`,
`‖ψ‖ = 1`, and `T ψ = (inf σ(T)) • ψ`. -/
def IsNormalizedGroundState (T : SelfAdjointOperator ℋ) (ψ : ℋ) : Prop :=
  ∃ h : ψ ∈ T.toPMap.domain, ‖ψ‖ = 1 ∧ T.toPMap ⟨ψ, h⟩ = (infSpectrum T.toPMap : ℂ) • ψ

/-- A self-adjoint operator `T` has a ground state that is unique up to a phase. -/
def HasUniqueGroundState (T : SelfAdjointOperator ℋ) : Prop :=
  ∃ ψ : ℋ, IsNormalizedGroundState T ψ ∧
    ∀ φ : ℋ, IsNormalizedGroundState T φ → ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ

/-- **Paper II, Lemma 2.3(i) (`lem:scaling`), spectrum and ground-state transfer**:
if a unitary `U : ℋ₁ ≃ₗᵢ[ℂ] ℋ₂` satisfies `U T₁ U* = a⁻¹ T₂` with `a > 0` and `T₂` semibounded
below, then:
1. `infSpectrum T₁ = a⁻¹ * infSpectrum T₂`;
2. `ψ` is a normalized ground state of `T₁` iff `U ψ` is a normalized ground state of `T₂`;
3. existence and uniqueness (up to a phase) of ground states hold simultaneously for `T₁` and `T₂`. -/
theorem lemma_scaling_operator [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    (U : ℋ₁ ≃ₗᵢ[ℂ] ℋ₂) (T₁ : SelfAdjointOperator ℋ₁) (T₂ : SelfAdjointOperator ℋ₂)
    (hB₂ : T₂.toPMap.BddBelow) {a : ℝ} (ha : 0 < a)
    (hconj : T₁.toPMap.conjUnitary U = ((a⁻¹ : ℝ) : ℂ) • T₂.toPMap) :
    infSpectrum T₁.toPMap = a⁻¹ * infSpectrum T₂.toPMap ∧
    (∀ ψ : ℋ₁, IsNormalizedGroundState T₁ ψ ↔ IsNormalizedGroundState T₂ (U ψ)) ∧
    ((∃ ψ : ℋ₁, IsNormalizedGroundState T₁ ψ) ↔ (∃ φ : ℋ₂, IsNormalizedGroundState T₂ φ)) ∧
    (HasUniqueGroundState T₁ ↔ HasUniqueGroundState T₂) := by
  have hinf : infSpectrum T₁.toPMap = a⁻¹ * infSpectrum T₂.toPMap := by
    calc
      infSpectrum T₁.toPMap = infSpectrum (T₁.toPMap.conjUnitary U) :=
        (infSpectrum_conjUnitary U T₁.toPMap).symm
      _ = infSpectrum (((a⁻¹ : ℝ) : ℂ) • T₂.toPMap) := by rw [hconj]
      _ = a⁻¹ * infSpectrum T₂.toPMap :=
        infSpectrum_smul_pos T₂.isSelfAdjoint hB₂ (inv_pos.2 ha)
  have hdom_iff : ∀ ψ : ℋ₁, ψ ∈ T₁.toPMap.domain ↔ U ψ ∈ T₂.toPMap.domain := fun ψ => by
    have hdom_eq : (T₁.toPMap.conjUnitary U).domain = T₂.toPMap.domain := by
      rw [hconj]; rfl
    rw [← hdom_eq, conjUnitary_domain]
    constructor
    · intro hψ; exact Submodule.mem_map.2 ⟨ψ, hψ, rfl⟩
    · rintro ⟨x, hx, hUx⟩
      have : x = ψ := U.injective hUx
      rwa [← this]
  have happly : ∀ (ψ : ℋ₁) (h₁ : ψ ∈ T₁.toPMap.domain) (h₂ : U ψ ∈ T₂.toPMap.domain),
      U (T₁.toPMap ⟨ψ, h₁⟩) = ((a⁻¹ : ℝ) : ℂ) • T₂.toPMap ⟨U ψ, h₂⟩ := fun ψ h₁ h₂ => by
    have h1 := conjUnitary_apply U T₁.toPMap ⟨ψ, h₁⟩
    have h2 : (T₁.toPMap.conjUnitary U) ⟨U ψ, conjUnitary_mem U T₁.toPMap h₁⟩ =
        (((a⁻¹ : ℝ) : ℂ) • T₂.toPMap) ⟨U ψ, h₂⟩ := by
      have aux : ∀ (S : ℋ₂ →ₗ.[ℂ] ℋ₂), S = ((a⁻¹ : ℝ) : ℂ) • T₂.toPMap →
          ∀ h' : U ψ ∈ S.domain, S ⟨U ψ, h'⟩ = (((a⁻¹ : ℝ) : ℂ) • T₂.toPMap) ⟨U ψ, h₂⟩ := by
        rintro _ rfl _; rfl
      exact aux _ hconj _
    rw [← h1, h2]
    rfl
  have haC : ((a⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 ha).ne'
  have hgs_iff : ∀ ψ : ℋ₁, IsNormalizedGroundState T₁ ψ ↔ IsNormalizedGroundState T₂ (U ψ) := by
    intro ψ
    constructor
    · rintro ⟨h₁, hnorm, heig⟩
      have h₂ : U ψ ∈ T₂.toPMap.domain := (hdom_iff ψ).1 h₁
      refine ⟨h₂, by rw [U.norm_map, hnorm], ?_⟩
      have hU := happly ψ h₁ h₂
      rw [heig, map_smul, hinf, Complex.ofReal_mul, mul_smul] at hU
      exact smul_right_injective ℋ₂ haC hU.symm
    · rintro ⟨h₂, hnorm, heig⟩
      have h₁ : ψ ∈ T₁.toPMap.domain := (hdom_iff ψ).2 h₂
      refine ⟨h₁, by rwa [U.norm_map] at hnorm, ?_⟩
      have hU := happly ψ h₁ h₂
      rw [heig, ← mul_smul, ← Complex.ofReal_mul, ← hinf, ← map_smul U] at hU
      exact U.injective hU
  have hex_iff : (∃ ψ : ℋ₁, IsNormalizedGroundState T₁ ψ) ↔
      (∃ φ : ℋ₂, IsNormalizedGroundState T₂ φ) := by
    constructor
    · rintro ⟨ψ, hψ⟩; exact ⟨U ψ, (hgs_iff ψ).1 hψ⟩
    · rintro ⟨φ, hφ⟩
      refine ⟨U.symm φ, (hgs_iff (U.symm φ)).2 ?_⟩
      simpa using hφ
  have huniq_iff : HasUniqueGroundState T₁ ↔ HasUniqueGroundState T₂ := by
    constructor
    · rintro ⟨ψ, hψ, huniq⟩
      refine ⟨U ψ, (hgs_iff ψ).1 hψ, fun φ hφ => ?_⟩
      have hφ' : IsNormalizedGroundState T₁ (U.symm φ) :=
        (hgs_iff (U.symm φ)).2 (by simpa using hφ)
      obtain ⟨c, hc, heq⟩ := huniq (U.symm φ) hφ'
      refine ⟨c, hc, ?_⟩
      have := congrArg U heq
      simpa [map_smul] using this
    · rintro ⟨φ, hφ, huniq⟩
      refine ⟨U.symm φ, (hgs_iff (U.symm φ)).2 (by simpa using hφ), fun ψ hψ => ?_⟩
      obtain ⟨c, hc, heq⟩ := huniq (U ψ) ((hgs_iff ψ).1 hψ)
      refine ⟨c, hc, ?_⟩
      have := congrArg U.symm heq
      simpa [map_smul] using this
  exact ⟨hinf, hgs_iff, hex_iff, huniq_iff⟩

/-- Unitary equivalence (`a = 1`, e.g., charge-sign reflection `Γ(-1)` or rotation `U_𝒪`)
preserves `infSpectrum` and ground states. -/
theorem lemma_unitary_equiv_operator [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    (U : ℋ₁ ≃ₗᵢ[ℂ] ℋ₂) (T₁ : SelfAdjointOperator ℋ₁) (T₂ : SelfAdjointOperator ℋ₂)
    (hB₂ : T₂.toPMap.BddBelow)
    (hconj : T₁.toPMap.conjUnitary U = T₂.toPMap) :
    infSpectrum T₁.toPMap = infSpectrum T₂.toPMap ∧
    (∀ ψ : ℋ₁, IsNormalizedGroundState T₁ ψ ↔ IsNormalizedGroundState T₂ (U ψ)) ∧
    (HasUniqueGroundState T₁ ↔ HasUniqueGroundState T₂) := by
  have h := lemma_scaling_operator U T₁ T₂ hB₂ one_pos (by simpa using hconj)
  refine ⟨by simpa using h.1, h.2.1, h.2.2.2⟩

end OperatorScaling

/-! ### 3. Lemma 2.3(ii) (`lem:scaling`): Exact `EReal`/`ENNReal` invariance of `hLsOf` -/

/-- Rescaling the punctured neighborhood `𝓝[≠] 0` by `p ↦ a * p` (`a ≠ 0`) preserves `𝓝[≠] 0`. -/
lemma map_mul_nhdsWithin_zero {a : ℝ} (ha : a ≠ 0) :
    Filter.map (fun p : ℝ => a * p) (𝓝[≠] (0 : ℝ)) = 𝓝[≠] (0 : ℝ) := by
  let h : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ a ha
  have h0 : h 0 = 0 := by change a * 0 = 0; ring
  have hmap : Filter.map h (𝓝[≠] (0 : ℝ)) = 𝓝[≠] (h 0) := by
    rw [nhdsWithin, nhdsWithin, Filter.map_inf h.injective, h.map_nhds_eq 0, Filter.map_principal]
    congr 2
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact fun heq => hy (h.injective heq)
    · intro hx; exact ⟨h.symm x, fun heq => hx (by rw [← heq, h.apply_symm_apply]), h.apply_symm_apply x⟩
  rw [h0] at hmap
  exact hmap

/-- **Paper II, Lemma 2.3(ii) (`lem:scaling`) in `EReal`**:
if `E₁(p e_z) = a⁻¹ E₂((a p) e_z)` for all `p ∈ ℝ` (`a > 0`), then
`invEffMassRatioOf E₁ m = invEffMassRatioOf E₂ (a * m)` identically in `EReal`. -/
theorem lemma_scaling_invEffMassRatio {E₁ E₂ : Vec3 → ℝ} {m a : ℝ}
    (ha : 0 < a)
    (hE : ∀ p : ℝ, E₁ (p • stdBasis 2) = a⁻¹ * E₂ ((a * p) • stdBasis 2)) :
    invEffMassRatioOf E₁ m = invEffMassRatioOf E₂ (a * m) := by
  have hE0 : E₁ 0 = a⁻¹ * E₂ 0 := by
    have h0 := hE 0
    simpa using h0
  let g : ℝ → EReal :=
    fun q => ((2 * (a * m) * (E₂ (q • stdBasis 2) - E₂ 0) / q ^ 2 : ℝ) : EReal)
  have hfeq : (fun p : ℝ => ((2 * m * (E₁ (p • stdBasis 2) - E₁ 0) / p ^ 2 : ℝ) : EReal)) =
      fun p => g (a * p) := by
    ext p
    dsimp only [g]
    congr 1
    rw [hE p, hE0]
    by_cases hp : p = 0
    · simp [hp]
    · field_simp [ha.ne', hp]
  unfold invEffMassRatioOf
  rw [hfeq]
  have hmap_limsup : Filter.limsup (fun p : ℝ => g (a * p)) (𝓝[≠] (0 : ℝ)) =
      Filter.limsup g (Filter.map (fun p : ℝ => a * p) (𝓝[≠] (0 : ℝ))) := by
    simp only [Filter.limsup_eq, Filter.eventually_map]
  rw [hmap_limsup, map_mul_nhdsWithin_zero ha.ne']

/-- **Paper II, Lemma 2.3(ii) (`lem:scaling`) in `ENNReal`**:
`hLsOf E₁ m = hLsOf E₂ (a * m)` whenever `E₁(p e_z) = a⁻¹ E₂((a p) e_z)` (`a > 0`). -/
theorem lemma_scaling_hLs {E₁ E₂ : Vec3 → ℝ} {m a : ℝ}
    (ha : 0 < a)
    (hE : ∀ p : ℝ, E₁ (p • stdBasis 2) = a⁻¹ * E₂ ((a * p) • stdBasis 2)) :
    hLsOf E₁ m = hLsOf E₂ (a * m) := by
  simp only [hLsOf, lemma_scaling_invEffMassRatio ha hE]

/-- Charge-sign (or any energy-preserving unitary) invariance of `hLsOf`. -/
theorem hLsOf_congr {E₁ E₂ : Vec3 → ℝ} {m : ℝ}
    (hE : ∀ p : ℝ, E₁ (p • stdBasis 2) = E₂ (p • stdBasis 2)) :
    hLsOf E₁ m = hLsOf E₂ m := by
  have h := lemma_scaling_hLs (E₁ := E₁) (E₂ := E₂) (m := m) one_pos (by simpa using hE)
  simpa using h

/-! ### 4. Physical ↔ Computational Unit Conversions (Paper II, Section 2.2) -/

/-- **Paper II, Section 2.2 unit identities**: for any energy family `E m Λ e P` satisfying the
scaling law `E m Λ e P = a⁻¹ E (a m) (a Λ) e (a • P)` and charge-sign symmetry
`E m Λ (-e) P = E m Λ e P`:
1. `hLsOf (E m Λ e) m = hLsOf (E 1 (Λ / m) √(4 π α)) 1` (`h_ls(m, Λ, e) = h(α, Λ/m)`),
2. `mEffOf (E m Λ e) m = ENNReal.ofReal m * hLsOf (E 1 (Λ / m) √(4 π α)) 1`,
3. `hLsOf (E 1 lam √(4 π α)) 1 = hLsOf (E (π / lam) π (-√(4 π α))) (π / lam)`
   (computational units `c = lam / π`, band `|k| ≤ π`, charge sign `-e`). -/
theorem paperII_unit_conversions_of_scaling
    (E : ℝ → ℝ → ℝ → Vec3 → ℝ)
    (hscale : ∀ m Λ e a : ℝ, 0 < m → 0 < Λ → 0 < a → ∀ P : Vec3,
      E m Λ e P = a⁻¹ * E (a * m) (a * Λ) e (a • P))
    (hsign : ∀ m Λ e : ℝ, 0 < m → 0 < Λ → ∀ P : Vec3, E m Λ (-e) P = E m Λ e P) :
    (∀ m Λ e : ℝ, 0 < m → 0 < Λ →
      let α := e ^ 2 / (4 * Real.pi)
      hLsOf (E m Λ e) m = hLsOf (E 1 (Λ / m) (Real.sqrt (4 * Real.pi * α))) 1 ∧
      mEffOf (E m Λ e) m =
        ENNReal.ofReal m * hLsOf (E 1 (Λ / m) (Real.sqrt (4 * Real.pi * α))) 1) ∧
    (∀ α lam : ℝ, 0 < α → 0 < lam →
      hLsOf (E 1 lam (Real.sqrt (4 * Real.pi * α))) 1 =
        hLsOf (E (Real.pi / lam) Real.pi (-Real.sqrt (4 * Real.pi * α))) (Real.pi / lam)) := by
  constructor
  · intro m Λ e hm hΛ α
    have hsqrt : Real.sqrt (4 * Real.pi * α) = |e| := by
      dsimp only [α]
      rw [mul_div_cancel₀ (e ^ 2) (by positivity)]
      exact Real.sqrt_sq_eq_abs e
    have h1 : hLsOf (E m Λ e) m = hLsOf (E 1 (Λ / m) e) 1 := by
      have hs := lemma_scaling_hLs (E₁ := E m Λ e) (E₂ := E (m⁻¹ * m) (m⁻¹ * Λ) e)
        (m := m) (inv_pos.2 hm) (fun p => by
          simpa [smul_smul] using hscale m Λ e m⁻¹ hm hΛ (inv_pos.2 hm) (p • stdBasis 2))
      simpa [inv_mul_cancel₀ hm.ne', inv_mul_eq_div] using hs
    have h2 : hLsOf (E 1 (Λ / m) e) 1 = hLsOf (E 1 (Λ / m) (Real.sqrt (4 * Real.pi * α))) 1 := by
      rw [hsqrt]
      rcases le_or_gt 0 e with he | he
      · rw [abs_of_nonneg he]
      · rw [abs_of_neg he]
        exact hLsOf_congr fun p => (hsign 1 (Λ / m) e one_pos (div_pos hΛ hm) (p • stdBasis 2)).symm
    have heq : hLsOf (E m Λ e) m = hLsOf (E 1 (Λ / m) (Real.sqrt (4 * Real.pi * α))) 1 :=
      h1.trans h2
    exact ⟨heq, by simp [mEffOf, heq]⟩
  · intro α lam hα hlam
    set e : ℝ := Real.sqrt (4 * Real.pi * α)
    set a : ℝ := Real.pi / lam
    have ha : 0 < a := div_pos Real.pi_pos hlam
    have h1 : hLsOf (E 1 lam e) 1 = hLsOf (E (a * 1) (a * lam) e) (a * 1) :=
      lemma_scaling_hLs ha fun p => by
        simpa [smul_smul] using hscale 1 lam e a one_pos hlam ha (p • stdBasis 2)
    have ha_lam : a * lam = Real.pi := div_mul_cancel₀ Real.pi hlam.ne'
    rw [mul_one, ha_lam] at h1
    have h2 : hLsOf (E a Real.pi e) a = hLsOf (E a Real.pi (-e)) a :=
      hLsOf_congr fun p => (hsign a Real.pi e ha Real.pi_pos (p • stdBasis 2)).symm
    exact h1.trans h2

end PauliFierzUV.PaperII
