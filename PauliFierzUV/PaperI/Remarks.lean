import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Statements.Model
import PauliFierzUV.PaperI.ModelAndScaling
import PauliFierzUV.PaperI.RemarksAlg
import PauliFierzUV.PaperI.AppendixBH
import PauliFierzUV.PaperI.CoherentBound
import PauliFierzUV.PaperI.QSpaceForm
import PauliFierzUV.PaperI.UpperBound
import PauliFierzUV.Foundations.Fock.Bogoliubov.ResolventTools

/-!
# Paper I: Concrete Remarks and Appendix A Instantiations (`rem:fibers`, `rem:smooth`, `rem:fiberP`, `rem:BHF`, `prop:A1`, `prop:A2`)

Paper I is arXiv:2610.34122. This module provides the concrete model-level formalizations of the
mathematical remarks and Appendix A propositions of Paper I directly on the canonical
`PauliFierzUV.Statements` Pauli–Fierz model and continuum Hilbert-space operators:

1. **Remark 3.3 (`rem:fibers`)**: exact identification `E0 α Λ = fiberGroundEnergy 1 Λ (√(4π α)) 0`
   (and full-parameter / polarized-frame counterparts) reading full-space energy bounds as statements
   about the zero-momentum fiber Hamiltonian `H(0)`.
2. **Remark 9.1 / 9.3 (`rem:fiberP`)**: unconditional quadratic upper bound
   `E_{m,Λ,e}(P) ≤ E_{m,Λ,e}(0) + ‖P‖² / (2 m)` (proved via the parallelogram law on `fiberForm`
   and spatial inversion `-I ∈ O(3)`), combined with `fiberGroundEnergy_diamagnetic` to yield
   `1 ≤ E(P) / E₀ ≤ 1 + ‖P‖² / (2 E₀)` and uniform convergence `E(P) / E₀ → 1` for
   `‖P‖ = o(α^{1/7} Λ^{6/7})`.
3. **Proposition A.1 (`prop:A1`)**: concrete Bach–Hach normalization `E_LL_BH α_BH Λ = E_LL (α_BH / (2π)) Λ`
   and unconditional `limsup_{Λ → ∞} E_LL_BH(α_BH, Λ) / (F₁ α_BH^{2/7} Λ^{12/7}) ≤ (√2 / (6π²))^{4/7} < (4 / (9π))^{2/7}`
   (combining `paperI_proposition_A_1_concrete` with `paperI_remark_4_5_upper_rate_mul`).
4. **Remark 9.2 (`rem:BHF`)**: concrete infrared-cutoff model `H^σ` (`σ < Λ`), trial-state
   comparison `E_0(Λ) ≤ E_0^σ(Λ) + e² σ² / (8 π²)`, factor-`½` comparison chain
   `E_0^σ = E^σ(0) ≤ E^σ(P) ≤ E^σ_{c=2}(P)`, [BBM26] normalization `e = √2 (2π)^{3/2} g_BBM`,
   `α = 4 π² g_BBM²`, and asymptotic BHF lower bound.
5. **Remark 3.4 (`rem:smooth`)**: arbitrary-order `C^j(B̄)` (`∀ j : ℕ`) smooth versions of
   band-limited Gaussian fields via the exact `H^{j+2}(B) ↪ C^j(B̄)` Fourier–Sobolev embedding,
   yielding everywhere `ContDiff ℝ j` sample paths, a.e. `C^j(B̄)` jet agreement and subsequence
   convergence, and concrete instantiation for Paper I's band-limited vector potential `A_q(x)`.
6. **Proposition A.2 (`prop:A2`)**: infinite-dimensional continuum operators on `L²(ℝ³; ℂ³)` —
   operator monotonicity of `opSqrt`, Part (1) `Tr(√(K + A) - √K) ≤ Tr(√A)`, Part (2) smooth
   majorant + unitary dilation + Proposition 4.3(a) giving continuum failure of [BH22, (7.8)] as
   `α → ∞`, and Part (3) exact spherical-shell trace `((Λ³ - σ³)/(3π²)) ‖φ‖₁`, compactness and
   eigenvector `HilbertBasis`, and the continuum non-commuting spherical-shell lower bound.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Statements

namespace PauliFierzUV.PaperI

/-! ### Section 1: Remark 3.3 (`rem:fibers`) — Full Space Equals Zero-Momentum Fiber -/

section RemarkFibers

/-- **Paper I, Remark 3.3 (`rem:fibers`) — general parameters**:
`E0_full c e Λ = fiberGroundEnergy (1 / c) Λ e 0` for all `c > 0`, `Λ > 0`, `e ∈ ℝ`. -/
theorem paperI_remark_3_3_fibers_full {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) :
    E0_full c e Λ = fiberGroundEnergy (1 / c) Λ e 0 := by
  have hm : 0 < 1 / c := by positivity
  have h1 := E0_full_eq_fiberGroundEnergy_zero (m := 1 / c) (Λ := Λ) (e := e) hm hΛ
  rw [one_div_one_div, E0_full_charge_sign] at h1
  exact h1

/-- **Paper I, Remark 3.3 (`rem:fibers`) — physical units**:
`E0 α Λ = fiberGroundEnergy 1 Λ (√(4π α)) 0` for every `α : ℝ` and `Λ > 0`. -/
theorem paperI_remark_3_3_fibers (α : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    E0 α Λ = fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) 0 := by
  unfold E0
  simpa only [one_div_one] using paperI_remark_3_3_fibers_full (c := 1) (e := Real.sqrt (4 * Real.pi * α))
    one_pos hΛ

/-- **Paper I, Remark 3.3 (`rem:fibers`) — explicit polarization frame**:
`E0_pol pol α Λ = fiberGroundEnergyPol pol 1 Λ (√(4π α)) 0`. -/
theorem paperI_remark_3_3_fibers_pol (pol : PolarizationFrame 3) (α : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    E0_pol pol α Λ = fiberGroundEnergyPol pol 1 Λ (Real.sqrt (4 * Real.pi * α)) 0 := by
  rw [E0_pol_eq, fiberGroundEnergy_pol_eq]
  exact paperI_remark_3_3_fibers α hΛ

end RemarkFibers

/-! ### Section 2: Remark 9.1 (`rem:fiberP`) — Non-Zero Total Momentum Fibers -/

section RemarkFiberP

private lemma fiberKinMap_add_shift {d : ℕ} (data : CouplingData d) (e : ℝ) (P : Vec d) (μ : Fin d)
    (ψ : fiberFormDomain d) :
    fiberKinMap data e P μ ψ = ((P μ : ℝ) : ℂ) • ψ.1 + fiberKinMap data e 0 μ ψ := by
  simp only [fiberKinMap, LinearMap.coe_mk, AddHom.coe_mk, shiftedPfMap, PiLp.zero_apply,
    Complex.ofReal_zero, zero_smul, zero_sub]
  abel

private lemma fiberForm_eval_add_neg {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) (ψ : fiberFormDomain d) :
    (fiberForm data c e κ hc hκ P).eval ⟨ψ.1, ψ.2⟩ +
      (fiberForm data c e κ hc hκ (-P)).eval ⟨ψ.1, ψ.2⟩ =
      2 * (fiberForm data c e κ hc hκ 0).eval ⟨ψ.1, ψ.2⟩ + c * ‖P‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  rw [fiberForm_eval, fiberForm_eval, fiberForm_eval]
  have hkin_sum :
      (∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2) +
        (∑ μ : Fin d, ‖fiberKinMap data e (-P) μ ψ‖ ^ 2) =
      2 * (∑ μ : Fin d, ‖fiberKinMap data e 0 μ ψ‖ ^ 2) + 2 * ‖P‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hP := fiberKinMap_add_shift data e P μ ψ
    have hnegP : fiberKinMap data e (-P) μ ψ =
        fiberKinMap data e 0 μ ψ - ((P μ : ℝ) : ℂ) • ψ.1 := by
      rw [fiberKinMap_add_shift]
      simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_smul]
      abel
    have hpar := parallelogram_law_with_norm ℂ
      (fiberKinMap data e 0 μ ψ) (((P μ : ℝ) : ℂ) • ψ.1)
    have hcomm : fiberKinMap data e P μ ψ =
        fiberKinMap data e 0 μ ψ + ((P μ : ℝ) : ℂ) • ψ.1 := by
      rw [hP, add_comm]
    rw [hcomm, hnegP]
    have hnorm_smul : ‖((P μ : ℝ) : ℂ) • ψ.1‖ ^ 2 = ‖P μ‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, mul_pow]
    nlinarith [hpar, hnorm_smul]
  rcases ψ with ⟨ψv, hψ⟩
  dsimp only at hkin_sum ⊢
  have hmul := congrArg (fun t : ℝ => (c / 2) * t) hkin_sum
  linarith

/-- Spatial inversion symmetry `E_{m,Λ,e}(-P) = E_{m,Λ,e}(P)` via `-I ∈ O(3)`. -/
theorem fiberGroundEnergy_neg (m Λ e : ℝ) (P : Vec3) :
    fiberGroundEnergy m Λ e (-P) = fiberGroundEnergy m Λ e P := by
  let R : Matrix.orthogonalGroup (Fin 3) ℝ :=
    ⟨-(1 : Matrix (Fin 3) (Fin 3) ℝ), by simp [Matrix.mem_orthogonalGroup_iff]⟩
  have hneg_eq : orthVecEquiv R P = -P := by
    ext i
    simp [R, orthVecEquiv]
  rw [← hneg_eq]
  exact fiberGroundEnergy_rot m Λ e R P

/-- **Unconditional fiber kinetic upper bound (`LMS07, Theorem 4.1(ii)`, Paper I `rem:fiberP`)**:
`E_{m,Λ,e}(P) ≤ E_{m,Λ,e}(0) + ‖P‖² / (2 m)` for all `m > 0`, `Λ > 0`, `e ∈ ℝ`, `P ∈ ℝ³`. -/
theorem fiberGroundEnergy_le_zero_add {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    fiberGroundEnergy m Λ e P ≤ fiberGroundEnergy m Λ e 0 + ‖P‖ ^ 2 / (2 * m) := by
  have hneg := fiberGroundEnergy_neg m Λ e P
  simp only [fiberGroundEnergy, hm, hΛ, and_self, ↓reduceDIte,
    infSpectrum_pfFiberHamiltonian_eq_formInf] at hneg ⊢
  have hbdd_P : BddBelow { r : ℝ | ∃ x : (pfFiberForm m Λ e hm hΛ P).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧ r = (pfFiberForm m Λ e hm hΛ P).eval x } :=
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact fiberForm_eval_nonneg _ _ _ _ _ _ _ x⟩
  have hbdd_negP : BddBelow { r : ℝ | ∃ x : (pfFiberForm m Λ e hm hΛ (-P)).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧ r = (pfFiberForm m Λ e hm hΛ (-P)).eval x } :=
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact fiberForm_eval_nonneg _ _ _ _ _ _ _ x⟩
  have hne0 : { r : ℝ | ∃ x : (pfFiberForm m Λ e hm hΛ 0).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧ r = (pfFiberForm m Λ e hm hΛ 0).eval x }.Nonempty := by
    have hvac_core : vacuum PFPhotonSpace ∈ ballCore 3 :=
      vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
    have hdom_sa := (pfFiberHamiltonian_hasCore_ballCore m Λ e hm hΛ 0).le_domain hvac_core
    have hform := ((pfFiberHamiltonian m Λ e hm hΛ 0).form_hasFormCore_domain
      (pfFiberHamiltonian_bddBelow m Λ e hm hΛ 0)).le_domain hdom_sa
    have hvac_dom : vacuum PFPhotonSpace ∈ (pfFiberForm m Λ e hm hΛ 0).domain :=
      (congrArg SemiboundedForm.domain
        (fiberHamiltonian_form_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0)) ▸ hform
    exact ⟨(pfFiberForm m Λ e hm hΛ 0).eval ⟨vacuum PFPhotonSpace, hvac_dom⟩,
      ⟨vacuum PFPhotonSpace, hvac_dom⟩, norm_vacuum, rfl⟩
  suffices hsub : (pfFiberForm m Λ e hm hΛ P).formInf - ‖P‖ ^ 2 / (2 * m) ≤
      (pfFiberForm m Λ e hm hΛ 0).formInf by linarith
  refine le_csInf hne0 ?_
  rintro r ⟨ψ, hψ_norm, rfl⟩
  have hle_P : (pfFiberForm m Λ e hm hΛ P).formInf ≤ (pfFiberForm m Λ e hm hΛ P).eval ψ :=
    csInf_le hbdd_P ⟨ψ, hψ_norm, rfl⟩
  have hle_negP : (pfFiberForm m Λ e hm hΛ (-P)).formInf ≤ (pfFiberForm m Λ e hm hΛ (-P)).eval ψ :=
    csInf_le hbdd_negP ⟨ψ, hψ_norm, rfl⟩
  have hpar := fiberForm_eval_add_neg (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P ψ
  change (pfFiberForm m Λ e hm hΛ P).eval ψ + (pfFiberForm m Λ e hm hΛ (-P)).eval ψ =
    2 * (pfFiberForm m Λ e hm hΛ 0).eval ψ + (1 / m) * ‖P‖ ^ 2 * ‖(ψ : PFFockSpace)‖ ^ 2 at hpar
  rw [hψ_norm, one_pow, mul_one] at hpar
  have hdiv : (1 / m) * ‖P‖ ^ 2 = 2 * (‖P‖ ^ 2 / (2 * m)) := by field_simp [hm.ne']
  linarith

/-- **Paper I, Remark 9.1 (`rem:fiberP`) — two-sided energy enclosure**:
for all `α : ℝ`, `Λ > 0`, and `P : Vec3`,
`E0 α Λ ≤ fiberGroundEnergy 1 Λ (√(4π α)) P ≤ E0 α Λ + ‖P‖² / 2`. -/
theorem paperI_remark_9_1_fiberP_bounds (α : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (P : Vec3) :
    E0 α Λ ≤ fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) P ∧
    fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) P ≤ E0 α Λ + ‖P‖ ^ 2 / 2 := by
  rw [paperI_remark_3_3_fibers α hΛ]
  refine ⟨fiberGroundEnergy_diamagnetic one_pos hΛ P, ?_⟩
  simpa only [mul_one] using fiberGroundEnergy_le_zero_add (m := 1) (Λ := Λ)
    (e := Real.sqrt (4 * Real.pi * α)) one_pos hΛ P

/-- **Paper I, Remark 9.1 (`rem:fiberP`) — ratio enclosure when `E0 α Λ > 0`**:
`1 ≤ E(P) / E0 ≤ 1 + ‖P‖² / (2 E0)`. -/
theorem paperI_remark_9_1_fiberP_ratio_bounds {α Λ : ℝ} (hΛ : 0 < Λ) (hE0 : 0 < E0 α Λ) (P : Vec3) :
    1 ≤ fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) P / E0 α Λ ∧
    fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) P / E0 α Λ ≤ 1 + ‖P‖ ^ 2 / (2 * E0 α Λ) := by
  obtain ⟨hlo, hhi⟩ := paperI_remark_9_1_fiberP_bounds α hΛ P
  refine ⟨(one_le_div hE0).2 hlo, ?_⟩
  have h1 := div_le_div_of_nonneg_right hhi hE0.le
  have h2 : (E0 α Λ + ‖P‖ ^ 2 / 2) / E0 α Λ = 1 + ‖P‖ ^ 2 / (2 * E0 α Λ) := by
    field_simp [hE0.ne']
  linarith

/-- **Paper I, Remark 9.1 (`rem:fiberP`) — concrete asymptotic convergence**:
for any sequence `(α_k, Λ_k, P_k)` with `E0(α_k, Λ_k) / (c_α α_k^{2/7} Λ_k^{12/7}) → 1`
(Paper I Theorem 1.1) and `‖P_k‖ = o(α_k^{1/7} Λ_k^{6/7})`,
`E(P_k) / E0(α_k, Λ_k) → 1`. -/
theorem paperI_remark_9_1_fiberP_tendsto_one
    {α Λ : ℕ → ℝ} {P : ℕ → Vec3}
    (hα : ∀ k, 0 < α k) (hΛ : ∀ k, 0 < Λ k)
    (hE0_asymp : Tendsto (fun k => E0 (α k) (Λ k) / (c_alpha * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)))
      atTop (nhds 1))
    (hP_small : Tendsto (fun k => ‖P k‖ / (α k ^ (1 / 7 : ℝ) * Λ k ^ (6 / 7 : ℝ)))
      atTop (nhds 0)) :
    Tendsto (fun k => fiberGroundEnergy 1 (Λ k) (Real.sqrt (4 * Real.pi * α k)) (P k) / E0 (α k) (Λ k))
      atTop (nhds 1) := by
  have hev_pos : ∀ᶠ k in atTop, 0 < E0 (α k) (Λ k) := by
    have hgt : ∀ᶠ k in atTop, (0 : ℝ) < E0 (α k) (Λ k) / (c_alpha * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ)) :=
      (tendsto_order.1 hE0_asymp).1 0 zero_lt_one
    filter_upwards [hgt] with k hk
    have hden : 0 < c_alpha * α k ^ (2 / 7 : ℝ) * Λ k ^ (12 / 7 : ℝ) := by
      have := c_alpha_pos; have := hα k; have := hΛ k; positivity
    exact (div_pos_iff_of_pos_right hden).1 hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_pos
  have hshift := rem_fiberP_tendsto_one (c_α := c_alpha) c_alpha_pos
    (α := fun k => α (k + N)) (Λ := fun k => Λ (k + N))
    (P := fun k => ‖P (k + N)‖)
    (E0 := fun k => E0 (α (k + N)) (Λ (k + N)))
    (EP := fun k => fiberGroundEnergy 1 (Λ (k + N)) (Real.sqrt (4 * Real.pi * α (k + N))) (P (k + N)))
    (fun k => hα (k + N)) (fun k => hΛ (k + N))
    (fun k => hN (k + N) (Nat.le_add_left N k))
    (fun k => (paperI_remark_9_1_fiberP_bounds (α (k + N)) (hΛ (k + N)) (P (k + N))).1)
    (fun k => (paperI_remark_9_1_fiberP_bounds (α (k + N)) (hΛ (k + N)) (P (k + N))).2)
    (hE0_asymp.comp (tendsto_add_atTop_nat N))
    (by
      have hcomp := hP_small.comp (tendsto_add_atTop_nat N)
      simpa only [Function.comp_def, abs_norm] using hcomp)
  exact (tendsto_add_atTop_iff_nat N).1 hshift

/-- **Paper I, Remark 9.1 (`rem:fiberP`) — uniform convergence on `‖P‖ ≤ δ α^{1/7} Λ^{6/7}`**:
for any `ε > 0`, if `E0(α, Λ) ≥ (1 / 2) c_α α^{2/7} Λ^{12/7}` and `‖P‖ ≤ √(c_α ε) α^{1/7} Λ^{6/7}`,
then `1 ≤ E(P) / E0(α, Λ) ≤ 1 + ε`. -/
theorem paperI_remark_9_1_fiberP_uniform {α Λ ε : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) (hε : 0 < ε)
    (hE0_ge : (1 / 2 : ℝ) * (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤ E0 α Λ)
    {P : Vec3} (hP : ‖P‖ ≤ Real.sqrt (c_alpha * ε) * (α ^ (1 / 7 : ℝ) * Λ ^ (6 / 7 : ℝ))) :
    1 ≤ fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) P / E0 α Λ ∧
    fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) P / E0 α Λ ≤ 1 + ε := by
  have hcα := c_alpha_pos
  have hE0_pos : 0 < E0 α Λ := lt_of_lt_of_le (by positivity) hE0_ge
  obtain ⟨hlo, hhi⟩ := paperI_remark_9_1_fiberP_ratio_bounds hΛ hE0_pos P
  refine ⟨hlo, hhi.trans ?_⟩
  have hPsq : ‖P‖ ^ 2 ≤ (c_alpha * ε) * (α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg P) hP 2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
      ← Real.rpow_natCast (α ^ _) 2, ← Real.rpow_mul hα.le,
      ← Real.rpow_natCast (Λ ^ _) 2, ← Real.rpow_mul hΛ.le,
      show (1 / 7 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 7 by norm_num,
      show (6 / 7 : ℝ) * ((2 : ℕ) : ℝ) = 12 / 7 by norm_num] at h1
    exact h1
  have hdiv : ‖P‖ ^ 2 / (2 * E0 α Λ) ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * E0 α Λ)]
    nlinarith
  linarith

end RemarkFiberP

/-! ### Section 3: Proposition A.1 (`prop:A1`) — Concrete Bach–Hach Energy Comparison -/

section PropositionA1Concrete

/-- Bach–Hach Lieb–Loss product-state energy `E_LL^{BH}(α_BH, Λ) := E_LL|_{e² = 2 α_BH}`
(`appA_BH.tex`, Subsection "Normalization"). -/
def E_LL_BH (α_BH Λ : ℝ) : ℝ :=
  E_LL_full 1 (Real.sqrt (2 * α_BH)) Λ

/-- Bach–Hach ground-state energy `E_0^{BH}(α_BH, Λ) := E_0|_{e² = 2 α_BH}`
(`appA_BH.tex`, Subsection "Normalization"). -/
def E0_BH (α_BH Λ : ℝ) : ℝ :=
  E0_full 1 (Real.sqrt (2 * α_BH)) Λ

lemma E_LL_BH_eq_E_LL {α_BH : ℝ} (hα : 0 ≤ α_BH) (Λ : ℝ) :
    E_LL_BH α_BH Λ = E_LL (α_BH / (2 * Real.pi)) Λ := by
  unfold E_LL_BH
  refine E_LL_full_eq_E_LL ?_
  have hpi := Real.pi_pos
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne']
  ring

lemma E0_BH_eq_E0 {α_BH : ℝ} (hα : 0 ≤ α_BH) (Λ : ℝ) :
    E0_BH α_BH Λ = E0 (α_BH / (2 * Real.pi)) Λ := by
  unfold E0_BH
  refine E0_full_eq_E0 ?_
  have hpi := Real.pi_pos
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne']
  ring

lemma E_LL_BH_nonneg (α_BH : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : 0 ≤ E_LL_BH α_BH Λ :=
  (E0_full_nonneg one_pos hΛ).trans (E0_full_le_E_LL_full one_pos hΛ)

lemma c_alpha_BH_eq_F1_betaStarBH {α_BH Λ : ℝ} (hα : 0 < α_BH) (hΛ : 0 < Λ) :
    c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) =
      F1 * (betaStarBH α_BH Λ) ^ (4 / 7 : ℝ) := by
  have hpi := Real.pi_pos
  rw [betaStarBH_rpow_four_sevenths hα hΛ, c_alpha_eq]
  unfold bhPaperICoeff
  have hpow : (Real.sqrt 2 / (6 * Real.pi ^ 2)) ^ (4 / 7 : ℝ) =
      (6 * Real.pi ^ 2) ^ (-(4 / 7 : ℝ)) * (4 * Real.pi) ^ (2 / 7 : ℝ) * (2 * Real.pi) ^ (-(2 / 7 : ℝ)) := by
    have h2 : (4 * Real.pi) ^ (2 / 7 : ℝ) * (2 * Real.pi) ^ (-(2 / 7 : ℝ)) = 2 ^ (2 / 7 : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hpi.ne']
      ring
    have hsq2 : (Real.sqrt 2) ^ (4 / 7 : ℝ) = 2 ^ (2 / 7 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), hsq2, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), mul_assoc, h2, mul_comm]
  rw [hpow, Real.div_rpow hα.le (by positivity), div_eq_mul_inv (α_BH ^ (2 / 7 : ℝ)),
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring

/-- **Paper I, Proposition A.1 (`prop:A1`) — concrete `Statements.Model` instantiation**:
Fix `α_BH > 0`. Given the Paper I Theorem 1.1(a) upper bound for `E_LL(α_BH / (2π), Λ)` as
`Λ → ∞`, the Bach–Hach energy `E_LL_BH α_BH Λ` satisfies:
1. `limsup_{Λ → ∞} E_LL_BH(α_BH, Λ) / (F₁ α_BH^{2/7} Λ^{12/7}) ≤ (√2 / (6π²))^{4/7} < (4 / (9π))^{2/7}`,
2. `0.11835 < (√2 / (6π²))^{4/7} < 0.11836` and `0.57191 < (4 / (9π))^{2/7} < 0.57192`,
3. eventually `E_LL_BH(α_BH, Λ) / (F₁ α_BH^{2/7} Λ^{12/7}) < 0.20695 * (4 / (9π))^{2/7} < (4 / (9π))^{2/7}`. -/
theorem paperI_proposition_A_1_concrete {α_BH : ℝ} (hα : 0 < α_BH)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ Λ in atTop,
      E_LL (α_BH / (2 * Real.pi)) Λ ≤
        (1 + ε) * c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) :
    let q : ℝ → ℝ := fun Λ => E_LL_BH α_BH Λ / (F1 * α_BH ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    Filter.limsup q atTop ≤ bhPaperICoeff ∧
    (∀ᶠ Λ in atTop, q Λ < (20695 / 100000 : ℝ) * bhPrintedCoeff) ∧
    (11835 / 100000 : ℝ) < bhPaperICoeff ∧ bhPaperICoeff < (11836 / 100000 : ℝ) ∧
    (57191 / 100000 : ℝ) < bhPrintedCoeff ∧ bhPrintedCoeff < (57192 / 100000 : ℝ) ∧
    bhPaperICoeff < (20695 / 100000 : ℝ) * bhPrintedCoeff ∧
    bhPaperICoeff < bhPrintedCoeff := by
  intro q
  have hup_BH : ∀ ε : ℝ, 0 < ε → ∀ᶠ Λ in atTop,
      E_LL_BH α_BH Λ ≤ (1 + ε) * F1 * (betaStarBH α_BH Λ) ^ (4 / 7 : ℝ) := by
    intro ε hε
    filter_upwards [hupper ε hε, eventually_gt_atTop (0 : ℝ)] with Λ hΛ hΛpos
    rw [E_LL_BH_eq_E_LL hα.le Λ]
    have hcoeff := c_alpha_BH_eq_F1_betaStarBH hα hΛpos
    linarith [show (1 + ε) * c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) =
      (1 + ε) * F1 * (betaStarBH α_BH Λ) ^ (4 / 7 : ℝ) by
        calc (1 + ε) * c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)
            = (1 + ε) * (c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by ring
          _ = (1 + ε) * (F1 * (betaStarBH α_BH Λ) ^ (4 / 7 : ℝ)) := by rw [hcoeff]
          _ = (1 + ε) * F1 * (betaStarBH α_BH Λ) ^ (4 / 7 : ℝ) := by ring]
  have hnn : ∀ᶠ Λ in atTop, 0 ≤ E_LL_BH α_BH Λ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact E_LL_BH_nonneg α_BH hΛ
  have hA1 := paperI_proposition_A_1 hα F1_pos (E_LL_BH α_BH) hup_BH hnn
  exact ⟨hA1.2.2.1, hA1.2.1, bhPaperICoeff_bounds.1, bhPaperICoeff_bounds.2,
    bhPrintedCoeff_bounds.1, bhPrintedCoeff_bounds.2, hA1.2.2.2.1, hA1.2.2.2.2⟩

/-- **Paper I, Proposition A.1 (`prop:A1`) — Fully Unconditional Concrete Instantiation**:
combines `paperI_proposition_A_1_concrete` with Paper I Theorem 1.1(a) / Remark 4.5
(`paperI_remark_4_5_upper_rate_mul`), proving unconditionally for every `α_BH > 0` that:
1. `limsup_{Λ → ∞} E_LL_BH(α_BH, Λ) / (F₁ α_BH^{2/7} Λ^{12/7}) ≤ (√2 / (6π²))^{4/7} < (4 / (9π))^{2/7}`,
2. `0.11835 < (√2 / (6π²))^{4/7} < 0.11836` and `0.57191 < (4 / (9π))^{2/7} < 0.57192`,
3. eventually `E_LL_BH(α_BH, Λ) / (F₁ α_BH^{2/7} Λ^{12/7}) < 0.20695 * (4 / (9π))^{2/7} < (4 / (9π))^{2/7}`. -/
theorem paperI_proposition_A_1_unconditional {α_BH : ℝ} (hα : 0 < α_BH) :
    let q : ℝ → ℝ := fun Λ => E_LL_BH α_BH Λ / (F1 * α_BH ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ))
    Filter.limsup q atTop ≤ bhPaperICoeff ∧
    (∀ᶠ Λ in atTop, q Λ < (20695 / 100000 : ℝ) * bhPrintedCoeff) ∧
    (11835 / 100000 : ℝ) < bhPaperICoeff ∧ bhPaperICoeff < (11836 / 100000 : ℝ) ∧
    (57191 / 100000 : ℝ) < bhPrintedCoeff ∧ bhPrintedCoeff < (57192 / 100000 : ℝ) ∧
    bhPaperICoeff < (20695 / 100000 : ℝ) * bhPrintedCoeff ∧
    bhPaperICoeff < bhPrintedCoeff := by
  refine paperI_proposition_A_1_concrete hα fun ε hε => ?_
  have hpi := Real.pi_pos
  have hα' : 0 < α_BH / (2 * Real.pi) := by positivity
  have hC : 0 < upperRateConst := upperRateConst_pos
  set M : ℝ := max 1 ((upperRateConst / ε) ^ 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_ge : (upperRateConst / ε) ^ 2 ≤ M := le_max_right _ _
  set Λ₀ : ℝ := max 1 ((4 * Real.pi ^ 2 * (α_BH / (2 * Real.pi))) * M ^ 7)
  filter_upwards [eventually_ge_atTop Λ₀] with Λ hΛ
  have hΛpos : 0 < Λ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hΛ)
  have hden_pos : 0 < 4 * Real.pi ^ 2 * (α_BH / (2 * Real.pi)) := by positivity
  have hdiv_ge : M ^ 7 ≤ Λ / (4 * Real.pi ^ 2 * (α_BH / (2 * Real.pi))) :=
    (le_div_iff₀ hden_pos).2 (by
      have h1 := (le_max_right _ _).trans hΛ
      linarith only [h1])
  have hell_ge_M : M ≤ ell_I (α_BH / (2 * Real.pi)) Λ := by
    unfold ell_I
    have h1 := Real.rpow_le_rpow (pow_nonneg hM_pos.le 7) hdiv_ge (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rwa [← Real.rpow_natCast M 7, ← Real.rpow_mul hM_pos.le,
      show ((7 : ℕ) : ℝ) * (1 / 7 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hell1 : 1 ≤ ell_I (α_BH / (2 * Real.pi)) Λ := hM1.trans hell_ge_M
  have hell_neg : (ell_I (α_BH / (2 * Real.pi)) Λ) ^ (-(1 / 2 : ℝ)) ≤ ε / upperRateConst := by
    have h1 : (ell_I (α_BH / (2 * Real.pi)) Λ) ^ (-(1 / 2 : ℝ)) ≤ M ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hell_ge_M (by norm_num)
    have h2 : M ^ (-(1 / 2 : ℝ)) ≤ ((upperRateConst / ε) ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by norm_num)
    have h3 : ((upperRateConst / ε) ^ 2) ^ (-(1 / 2 : ℝ)) = ε / upperRateConst := by
      rw [← Real.rpow_natCast (upperRateConst / ε) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = (-1 : ℝ) by norm_num,
        Real.rpow_neg_one, inv_div]
    exact (h1.trans h2).trans_eq h3
  have hrate : upperRateConst * (ell_I (α_BH / (2 * Real.pi)) Λ) ^ (-(1 / 2 : ℝ)) ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hell_neg hC.le
    rwa [mul_div_cancel₀ ε hC.ne'] at h1
  have hub := (paperI_remark_4_5_upper_rate_mul hα' hΛpos hell1).2
  have hfac_nn : 0 ≤ c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
    have := c_alpha_pos; positivity
  calc E_LL (α_BH / (2 * Real.pi)) Λ
      ≤ (1 + upperRateConst * (ell_I (α_BH / (2 * Real.pi)) Λ) ^ (-(1 / 2 : ℝ))) *
          (c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := hub
    _ ≤ (1 + ε) * (c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hrate]) hfac_nn
    _ = (1 + ε) * c_alpha * (α_BH / (2 * Real.pi)) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by ring

end PropositionA1Concrete

/-! ### Section 4: Remark 9.2 (`rem:BHF`) — IR-Cutoff Trial State and BHF Energy Lower Bounds -/

section RemarkBHF

/-- Infrared-and-ultraviolet sharp-cutoff form factor `1_{σ ≤ |k| ≤ Λ} (2π)^{-3/2}` on `ℝ³`
(Paper I, Remark 9.2 `rem:BHF`). -/
def irCutoffFormFactor (σ Λ : ℝ) (k : Vec3) : ℂ :=
  if σ ≤ ‖k‖ ∧ ‖k‖ ≤ Λ then (((2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) else 0

/-- Complementary low-momentum form factor `1_{|k| < σ} (2π)^{-3/2}` on `ℝ³`. -/
def lowCutoffFormFactor (σ : ℝ) (k : Vec3) : ℂ :=
  if ‖k‖ < σ then (((2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) else 0

private lemma measurable_irCutoffFormFactor (σ Λ : ℝ) : Measurable (irCutoffFormFactor σ Λ) := by
  unfold irCutoffFormFactor
  exact Measurable.ite
    ((isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet)
    measurable_const measurable_const

private lemma measurable_lowCutoffFormFactor (σ : ℝ) : Measurable (lowCutoffFormFactor σ) := by
  unfold lowCutoffFormFactor
  exact Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
    measurable_const measurable_const

private lemma norm_irCutoffFormFactor_le (σ Λ : ℝ) (k : Vec3) :
    ‖irCutoffFormFactor σ Λ k‖ ≤ ‖sharpCutoffFormFactor Λ k‖ := by
  unfold irCutoffFormFactor sharpCutoffFormFactor
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · simp
  · simp

private lemma norm_lowCutoffFormFactor_le {σ Λ : ℝ} (hσΛ : σ ≤ Λ) (k : Vec3) :
    ‖lowCutoffFormFactor σ k‖ ≤ ‖sharpCutoffFormFactor Λ k‖ := by
  unfold lowCutoffFormFactor sharpCutoffFormFactor
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans h1.le hσΛ) h2
  · simp
  · simp

/-- Concrete IR-and-UV sharp-cutoff coupling data `1_{σ ≤ |k| ≤ Λ} (2π)^{-3/2}` (`0 ≤ σ ≤ Λ`, `Λ > 0`). -/
def irCutoffData (σ Λ : ℝ) (_hσ : 0 ≤ σ) (_hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) : CouplingData 3 where
  formFactor := irCutoffFormFactor σ Λ
  meas := (measurable_irCutoffFormFactor σ Λ).aestronglyMeasurable
  sqrtOmega_memLp := by
    refine (sharpCutoffData Λ hΛ).sqrtOmega_memLp.mono ?_ (Eventually.of_forall fun k => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul
        (measurable_irCutoffFormFactor σ Λ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_irCutoffFormFactor_le σ Λ k) (norm_nonneg _)
  invSqrtOmega_memLp := by
    refine (sharpCutoffData Λ hΛ).invSqrtOmega_memLp.mono ?_ (Eventually.of_forall fun k => ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).inv).mul
        (measurable_irCutoffFormFactor σ Λ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_irCutoffFormFactor_le σ Λ k) (norm_nonneg _)
  invOmega_memLp := by
    refine (sharpCutoffData Λ hΛ).invOmega_memLp.mono ?_ (Eventually.of_forall fun k => ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).inv).mul
        (measurable_irCutoffFormFactor σ Λ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_irCutoffFormFactor_le σ Λ k) (norm_nonneg _)
  conj_neg := Eventually.of_forall fun k => by
    unfold irCutoffFormFactor; rw [norm_neg]; split_ifs <;> simp

/-- Complementary low-momentum coupling data `1_{|k| < σ} (2π)^{-3/2}` (`0 ≤ σ ≤ Λ`, `Λ > 0`). -/
def lowCutoffData (σ Λ : ℝ) (_hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) : CouplingData 3 where
  formFactor := lowCutoffFormFactor σ
  meas := (measurable_lowCutoffFormFactor σ).aestronglyMeasurable
  sqrtOmega_memLp := by
    refine (sharpCutoffData Λ hΛ).sqrtOmega_memLp.mono ?_ (Eventually.of_forall fun k => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul
        (measurable_lowCutoffFormFactor σ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_lowCutoffFormFactor_le hσΛ k) (norm_nonneg _)
  invSqrtOmega_memLp := by
    refine (sharpCutoffData Λ hΛ).invSqrtOmega_memLp.mono ?_ (Eventually.of_forall fun k => ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).inv).mul
        (measurable_lowCutoffFormFactor σ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_lowCutoffFormFactor_le hσΛ k) (norm_nonneg _)
  invOmega_memLp := by
    refine (sharpCutoffData Λ hΛ).invOmega_memLp.mono ?_ (Eventually.of_forall fun k => ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).inv).mul
        (measurable_lowCutoffFormFactor σ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_lowCutoffFormFactor_le hσΛ k) (norm_nonneg _)
  conj_neg := Eventually.of_forall fun k => by
    unfold lowCutoffFormFactor; rw [norm_neg]; split_ifs <;> simp

/-- Full-space IR-cutoff Pauli–Fierz Hamiltonian `H^σ = ½ (p + e A_{[σ,Λ]})² + H_f`
(Paper I, Remark 9.2 `rem:BHF`). -/
def pfIRFullHamiltonian (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) :
    SelfAdjointOperator PFFullHilbert :=
  fullHamiltonian (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos

/-- Fiber IR-cutoff Pauli–Fierz Hamiltonian `H^σ(P) = ½ (P - P_f + e A_{[σ,Λ]}(0))² + H_f`
(Paper I, Remark 9.2 `rem:BHF`). -/
def pfIRFiberHamiltonian (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator PFFockSpace :=
  fiberHamiltonian (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos P

/-- Fiber IR-cutoff Hamiltonian without the `½` kinetic factor:
`(P - P_f + e A_{[σ,Λ]}(0))² + H_f` (`c = 2`, matching [BBM26, (1.40), (1.54)]). -/
def pfIRFiberHamiltonianNoHalf (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator PFFockSpace :=
  fiberHamiltonian (irCutoffData σ Λ hσ hσΛ hΛ) 2 (-e) 1 two_pos one_pos P

/-- Full-space IR-cutoff ground energy `inf σ(H^σ)`. -/
def E0_IR (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) : ℝ :=
  infSpectrum (pfIRFullHamiltonian σ Λ e hσ hσΛ hΛ).toPMap

/-- Fiber IR-cutoff ground energy `E^σ(P) = inf σ(H^σ(P))`. -/
def fiberGroundEnergy_IR (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (P : Vec3) : ℝ :=
  infSpectrum (pfIRFiberHamiltonian σ Λ e hσ hσΛ hΛ P).toPMap

/-- Fiber IR-cutoff ground energy without the `½` kinetic factor. -/
def fiberGroundEnergy_IR_noHalf (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (P : Vec3) : ℝ :=
  infSpectrum (pfIRFiberHamiltonianNoHalf σ Λ e hσ hσΛ hΛ P).toPMap

/-- **Remark 9.2 (`rem:BHF`) — full-space = zero-momentum fiber for `H^σ`**:
`inf σ(H^σ) = inf σ(H^σ(0))` and `inf σ(H^σ(0)) ≤ inf σ(H^σ(P))` for every `P : Vec3`. -/
theorem E0_IR_eq_fiberGroundEnergy_IR_zero (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) :
    E0_IR σ Λ e hσ hσΛ hΛ = fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ 0 :=
  PauliFierzUV.PaperII.PartI.infSpectrum_fullHamiltonian_eq_fiber_zero
    (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos

theorem fiberGroundEnergy_IR_diamagnetic (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (P : Vec3) :
    fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ 0 ≤ fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ P :=
  PauliFierzUV.PaperII.PartI.fiberHamiltonian_diamagnetic
    (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos P

/-- **Remark 9.2 (`rem:BHF`) — `½`-factor comparison** ([BBM26, (1.40), (1.54)]):
`(P - P_f + e A^σ(0))² + H_f ≥ ½ (P - P_f + e A^σ(0))² + H_f`, hence
`inf σ(H^σ(P)) ≤ inf σ(H^σ_{c=2}(P))`. -/
theorem fiberGroundEnergy_IR_le_noHalf (σ Λ e : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (P : Vec3) :
    fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ P ≤ fiberGroundEnergy_IR_noHalf σ Λ e hσ hσΛ hΛ P := by
  unfold fiberGroundEnergy_IR fiberGroundEnergy_IR_noHalf
    pfIRFiberHamiltonian pfIRFiberHamiltonianNoHalf
  rw [infSpectrum_fiberHamiltonian_eq_formInf, infSpectrum_fiberHamiltonian_eq_formInf]
  have hne : { r : ℝ | ∃ x : (fiberForm (irCutoffData σ Λ hσ hσΛ hΛ) 2 (-e) 1 two_pos one_pos P).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧
      r = (fiberForm (irCutoffData σ Λ hσ hσΛ hΛ) 2 (-e) 1 two_pos one_pos P).eval x }.Nonempty := by
    have hvac_core : vacuum PFPhotonSpace ∈ ballCore 3 :=
      vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
    have hdom_sa := (fiberHamiltonian_hasCore_ballCore (irCutoffData σ Λ hσ hσΛ hΛ)
      2 (-e) 1 two_pos one_pos P).le_domain hvac_core
    have hform := ((fiberHamiltonian (irCutoffData σ Λ hσ hσΛ hΛ) 2 (-e) 1 two_pos one_pos P).form_hasFormCore_domain
      (fiberHamiltonian_bddBelow _ _ _ _ _ _ _)).le_domain hdom_sa
    have hvac_dom : vacuum PFPhotonSpace ∈
        (fiberForm (irCutoffData σ Λ hσ hσΛ hΛ) 2 (-e) 1 two_pos one_pos P).domain :=
      (congrArg SemiboundedForm.domain
        (fiberHamiltonian_form_eq (irCutoffData σ Λ hσ hσΛ hΛ) 2 (-e) 1 two_pos one_pos P)) ▸ hform
    exact ⟨_, ⟨vacuum PFPhotonSpace, hvac_dom⟩, norm_vacuum, rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ x : (fiberForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos P).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧
      r = (fiberForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos P).eval x } :=
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact fiberForm_eval_nonneg _ _ _ _ _ _ _ x⟩
  refine le_csInf hne ?_
  rintro r ⟨x, hx1, rfl⟩
  refine le_trans (csInf_le hbdd ⟨⟨x.1, x.2⟩, hx1, rfl⟩) ?_
  rw [fiberForm_eval _ 1 (-e) 1 one_pos one_pos P ⟨x.1, x.2⟩, fiberForm_eval]
  have hsum_nn : 0 ≤ ∑ μ : Fin 3, ‖fiberKinMap (irCutoffData σ Λ hσ hσΛ hΛ) (-e) P μ ⟨x.1, x.2⟩‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! #### 4.1. Orthogonal High/Low Frequency Split and Exponential-Vector Identities -/

private def splitPhotonLp (σ : ℝ) (hi : Bool) (f : PFPhotonSpace) :
    Lp Vec3C 2 (volume : Measure Vec3) :=
  let S : Set Vec3 := if hi then {k : Vec3 | σ ≤ ‖k‖} else {k : Vec3 | ‖k‖ < σ}
  have hS : MeasurableSet S := by
    dsimp only [S]
    cases hi
    · exact (isOpen_lt continuous_norm continuous_const).measurableSet
    · exact (isClosed_le continuous_const continuous_norm).measurableSet
  have hmem : MemLp (S.indicator f.toLp) 2 (volume : Measure Vec3) :=
    (Lp.memLp f.toLp).mono ((Lp.aestronglyMeasurable f.toLp).indicator hS)
      (Eventually.of_forall fun k => by by_cases h : k ∈ S <;> simp [h])
  hmem.toLp (S.indicator f.toLp)

private lemma splitPhotonLp_coeFn_ae (σ : ℝ) (hi : Bool) (f : PFPhotonSpace) :
    (splitPhotonLp σ hi f : Vec3 → Vec3C) =ᵐ[volume]
      (if hi then {k : Vec3 | σ ≤ ‖k‖} else {k : Vec3 | ‖k‖ < σ}).indicator f.toLp := by
  unfold splitPhotonLp
  exact MemLp.coeFn_toLp _

private def splitPhoton (σ : ℝ) (hi : Bool) (f : PFPhotonSpace) : PFPhotonSpace :=
  ⟨splitPhotonLp σ hi f, by
    filter_upwards [splitPhotonLp_coeFn_ae σ hi f, f.2] with k hk htr
    rw [hk]
    by_cases hmem : k ∈ (if hi then {k : Vec3 | σ ≤ ‖k‖} else {k : Vec3 | ‖k‖ < σ})
    · rw [Set.indicator_of_mem hmem]; exact htr
    · simp [Set.indicator_of_notMem hmem]⟩

private lemma splitPhoton_toLp (σ : ℝ) (hi : Bool) (f : PFPhotonSpace) :
    (splitPhoton σ hi f).toLp = splitPhotonLp σ hi f := rfl

private lemma splitPhoton_add (σ : ℝ) (f : PFPhotonSpace) :
    f = splitPhoton σ true f + splitPhoton σ false f := by
  apply TransversePhotonSpace.ext_ae
  rw [TransversePhotonSpace.toLp_add]
  filter_upwards [Lp.coeFn_add (splitPhoton σ true f).toLp (splitPhoton σ false f).toLp,
    splitPhotonLp_coeFn_ae σ true f, splitPhotonLp_coeFn_ae σ false f] with k hadd h1 h2
  rw [hadd, Pi.add_apply, splitPhoton_toLp, splitPhoton_toLp, h1, h2]
  by_cases hge : σ ≤ ‖k‖
  · have hnot : ¬ ‖k‖ < σ := not_lt.mpr hge
    simp [Set.indicator, hge, hnot]
  · have hlt : ‖k‖ < σ := lt_of_not_ge hge
    simp [Set.indicator, hge, hlt]

private lemma splitPhoton_mem_photonEnergyOp (σ : ℝ) (hi : Bool)
    (h : (photonEnergyOp 3).toPMap.domain) :
    splitPhoton σ hi h.1 ∈ (photonEnergyOp 3).toPMap.domain := by
  have hmem : MemLp (fun k : Vec3 => (‖k‖ : ℂ) • (h.1.toLp : Vec3 → Vec3C) k) 2 volume := h.2
  refine hmem.mono ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (splitPhoton σ hi h.1).toLp))
  · filter_upwards [splitPhotonLp_coeFn_ae σ hi h.1] with k hk
    change ‖(‖k‖ : ℂ) • (splitPhotonLp σ hi h.1 : Vec3 → Vec3C) k‖ ≤ ‖(‖k‖ : ℂ) • h.1.toLp k‖
    rw [hk]
    by_cases hmem' : k ∈ (if hi then {k : Vec3 | σ ≤ ‖k‖} else {k : Vec3 | ‖k‖ < σ})
    · rw [Set.indicator_of_mem hmem']
    · rw [Set.indicator_of_notMem hmem', smul_zero, norm_zero]; exact norm_nonneg _

private lemma inner_splitPhoton_true_false (σ : ℝ) (f g : PFPhotonSpace) :
    ⟪splitPhoton σ true f, splitPhoton σ false g⟫_ℂ = 0 := by
  change ⟪(splitPhoton σ true f).toLp, (splitPhoton σ false g).toLp⟫_ℂ = 0
  rw [L2.inner_def, splitPhoton_toLp, splitPhoton_toLp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [splitPhotonLp_coeFn_ae σ true f, splitPhotonLp_coeFn_ae σ false g] with k h1 h2
  rw [h1, h2]
  by_cases hge : σ ≤ ‖k‖
  · have hnot : ¬ ‖k‖ < σ := not_lt.mpr hge
    simp [Set.indicator, hge, hnot]
  · simp [Set.indicator, hge]

private lemma inner_splitPhoton_photonEnergyOp_false (σ : ℝ)
    (h₁ h₂ : (photonEnergyOp 3).toPMap.domain) :
    ⟪splitPhoton σ true h₁.1,
      (photonEnergyOp 3).toPMap ⟨splitPhoton σ false h₂.1, splitPhoton_mem_photonEnergyOp σ false h₂⟩⟫_ℂ = 0 := by
  change ⟪(splitPhoton σ true h₁.1).toLp,
    ((transverseMultOp 3 continuous_norm.measurable).toPMap
      ⟨splitPhoton σ false h₂.1, splitPhoton_mem_photonEnergyOp σ false h₂⟩).toLp⟫_ℂ = 0
  rw [L2.inner_def, splitPhoton_toLp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [splitPhotonLp_coeFn_ae σ true h₁.1,
    transverseMultOp_coeFn_ae 3 continuous_norm.measurable
      ⟨splitPhoton σ false h₂.1, splitPhoton_mem_photonEnergyOp σ false h₂⟩,
    splitPhotonLp_coeFn_ae σ false h₂.1] with k h1 h2 h3
  rw [h1, h2, splitPhoton_toLp, h3]
  by_cases hge : σ ≤ ‖k‖
  · have hnot : ¬ ‖k‖ < σ := not_lt.mpr hge
    simp [Set.indicator, hge, hnot]
  · simp [Set.indicator, hge]

private lemma inner_splitPhoton_false_photonEnergyOp_true (σ : ℝ)
    (h₁ h₂ : (photonEnergyOp 3).toPMap.domain) :
    ⟪splitPhoton σ false h₁.1,
      (photonEnergyOp 3).toPMap ⟨splitPhoton σ true h₂.1, splitPhoton_mem_photonEnergyOp σ true h₂⟩⟫_ℂ = 0 := by
  change ⟪(splitPhoton σ false h₁.1).toLp,
    ((transverseMultOp 3 continuous_norm.measurable).toPMap
      ⟨splitPhoton σ true h₂.1, splitPhoton_mem_photonEnergyOp σ true h₂⟩).toLp⟫_ℂ = 0
  rw [L2.inner_def, splitPhoton_toLp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [splitPhotonLp_coeFn_ae σ false h₁.1,
    transverseMultOp_coeFn_ae 3 continuous_norm.measurable
      ⟨splitPhoton σ true h₂.1, splitPhoton_mem_photonEnergyOp σ true h₂⟩,
    splitPhotonLp_coeFn_ae σ true h₂.1] with k h1 h2 h3
  rw [h1, h2, splitPhoton_toLp, h3]
  by_cases hge : σ ≤ ‖k‖
  · have hnot : ¬ ‖k‖ < σ := not_lt.mpr hge
    simp [Set.indicator, hge, hnot]
  · simp [Set.indicator, hge]

private lemma photonEnergyOp_split_add (σ : ℝ) (h : (photonEnergyOp 3).toPMap.domain) :
    (photonEnergyOp 3).toPMap h =
      (photonEnergyOp 3).toPMap ⟨splitPhoton σ true h.1, splitPhoton_mem_photonEnergyOp σ true h⟩ +
      (photonEnergyOp 3).toPMap ⟨splitPhoton σ false h.1, splitPhoton_mem_photonEnergyOp σ false h⟩ := by
  have heq : h = ⟨splitPhoton σ true h.1, splitPhoton_mem_photonEnergyOp σ true h⟩ +
      ⟨splitPhoton σ false h.1, splitPhoton_mem_photonEnergyOp σ false h⟩ :=
    Subtype.ext (splitPhoton_add σ h.1)
  conv_lhs => rw [heq]
  exact (photonEnergyOp 3).toPMap.map_add _ _

private lemma inner_splitPhoton_false_couplingVec_ir (σ Λ : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (f : PFPhotonSpace) (x : Vec3) (μ : Fin 3) :
    ⟪splitPhoton σ false f, couplingVec (irCutoffData σ Λ hσ hσΛ hΛ) x μ⟫_ℂ = 0 := by
  change ⟪(splitPhoton σ false f).toLp, (couplingVec (irCutoffData σ Λ hσ hσΛ hΛ) x μ).toLp⟫_ℂ = 0
  rw [L2.inner_def, splitPhoton_toLp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [splitPhotonLp_coeFn_ae σ false f,
    couplingVec_coeFn_ae (irCutoffData σ Λ hσ hσΛ hΛ) x μ] with k h1 h2
  rw [h1, h2]
  unfold couplingVecFun irCutoffData irCutoffFormFactor
  by_cases hlt : ‖k‖ < σ
  · have hnot : ¬ (σ ≤ ‖k‖ ∧ ‖k‖ ≤ Λ) := fun h => not_le.mpr hlt h.1
    simp [Set.indicator, hlt, hnot]
  · simp [Set.indicator, hlt]

private lemma inner_splitPhoton_true_couplingVec_low (σ Λ : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (f : PFPhotonSpace) (x : Vec3) (μ : Fin 3) :
    ⟪splitPhoton σ true f, couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ⟫_ℂ = 0 := by
  change ⟪(splitPhoton σ true f).toLp, (couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ).toLp⟫_ℂ = 0
  rw [L2.inner_def, splitPhoton_toLp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [splitPhotonLp_coeFn_ae σ true f,
    couplingVec_coeFn_ae (lowCutoffData σ Λ hσ hσΛ hΛ) x μ] with k h1 h2
  rw [h1, h2]
  unfold couplingVecFun lowCutoffData lowCutoffFormFactor
  by_cases hge : σ ≤ ‖k‖
  · have hnot : ¬ ‖k‖ < σ := not_lt.mpr hge
    simp [Set.indicator, hge, hnot]
  · simp [Set.indicator, hge]

private lemma inner_couplingVec_ir_low (σ Λ : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (x : Vec3) (μ : Fin 3) :
    ⟪couplingVec (irCutoffData σ Λ hσ hσΛ hΛ) x μ,
      couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ⟫_ℂ = 0 := by
  change ⟪(couplingVec (irCutoffData σ Λ hσ hσΛ hΛ) x μ).toLp,
    (couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ).toLp⟫_ℂ = 0
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [couplingVec_coeFn_ae (irCutoffData σ Λ hσ hσΛ hΛ) x μ,
    couplingVec_coeFn_ae (lowCutoffData σ Λ hσ hσΛ hΛ) x μ] with k h1 h2
  rw [h1, h2]
  unfold couplingVecFun irCutoffData lowCutoffData irCutoffFormFactor lowCutoffFormFactor
  by_cases hlt : ‖k‖ < σ
  · have hnot : ¬ (σ ≤ ‖k‖ ∧ ‖k‖ ≤ Λ) := fun h => not_le.mpr hlt h.1
    simp [hlt, hnot]
  · simp [hlt]

private lemma couplingVec_sharpCutoff_eq_ir_add_low (σ Λ : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (x : Vec3) (μ : Fin 3) :
    couplingVec (sharpCutoffData Λ hΛ) x μ =
      couplingVec (irCutoffData σ Λ hσ hσΛ hΛ) x μ +
      couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ := by
  apply TransversePhotonSpace.ext_ae
  rw [TransversePhotonSpace.toLp_add]
  filter_upwards [couplingVec_coeFn_ae (sharpCutoffData Λ hΛ) x μ,
    Lp.coeFn_add (couplingVec (irCutoffData σ Λ hσ hσΛ hΛ) x μ).toLp
      (couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ).toLp,
    couplingVec_coeFn_ae (irCutoffData σ Λ hσ hσΛ hΛ) x μ,
    couplingVec_coeFn_ae (lowCutoffData σ Λ hσ hσΛ hΛ) x μ] with k h0 hadd h1 h2
  rw [h0, hadd, Pi.add_apply, h1, h2]
  unfold couplingVecFun sharpCutoffData irCutoffData lowCutoffData
    sharpCutoffFormFactor irCutoffFormFactor lowCutoffFormFactor
  by_cases hlt : ‖k‖ < σ
  · have hleΛ : ‖k‖ ≤ Λ := le_trans hlt.le hσΛ
    simp [hlt, hleΛ]
  · have hge : σ ≤ ‖k‖ := not_lt.mp hlt
    by_cases hleΛ : ‖k‖ ≤ Λ
    · simp [hlt, hge, hleΛ]
    · simp [hlt, hge, hleΛ]

private lemma sum_norm_sq_couplingVec_low (σ Λ : ℝ) (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (x : Vec3) :
    ∑ μ : Fin 3, ‖couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ‖ ^ 2 = σ ^ 2 / (4 * Real.pi ^ 2) := by
  rcases hσ.eq_or_lt with rfl | hσpos
  · have hzero : ∀ μ : Fin 3, couplingVec (lowCutoffData 0 Λ le_rfl hσΛ hΛ) x μ = 0 := fun μ => by
      apply TransversePhotonSpace.ext_ae
      filter_upwards [couplingVec_coeFn_ae (lowCutoffData 0 Λ le_rfl hσΛ hΛ) x μ,
        Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k h1 h2
      change (couplingVec (lowCutoffData 0 Λ le_rfl hσΛ hΛ) x μ).toLp k = (0 : Lp Vec3C 2 volume) k
      rw [h1, h2]
      unfold couplingVecFun lowCutoffData lowCutoffFormFactor
      simp [not_lt.mpr (norm_nonneg k)]
    simp [hzero]
  · have hae_ff : (lowCutoffData σ Λ hσ hσΛ hΛ).formFactor =ᵐ[volume]
        (sharpCutoffData σ hσpos).formFactor := by
      have hsphere : volume (Metric.sphere (0 : Vec3) σ) = 0 :=
        Measure.addHaar_sphere volume (0 : Vec3) σ
      have hne_ae : ∀ᵐ k : Vec3 ∂volume, ‖k‖ ≠ σ := by
        rw [ae_iff]
        simpa [Metric.sphere, dist_zero_right] using hsphere
      filter_upwards [hne_ae] with k hk
      change lowCutoffFormFactor σ k = sharpCutoffFormFactor σ k
      unfold lowCutoffFormFactor sharpCutoffFormFactor
      by_cases hlt : ‖k‖ < σ
      · simp [hlt, hlt.le]
      · have hnotle : ¬ ‖k‖ ≤ σ := fun h => hlt (lt_of_le_of_ne h hk)
        simp [hlt, hnotle]
    have hvec : ∀ μ : Fin 3,
        couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) x μ = couplingVec (sharpCutoffData σ hσpos) x μ :=
      fun μ => couplingVec_congr_formFactor hae_ff x μ
    simp_rw [hvec]
    exact sum_norm_sq_couplingVec_sharpCutoffData σ hσpos x

private lemma expVec_mem_createOp_domain {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w g : ℌ) : expVec g ∈ (create w).domain :=
  expVec_mem_createDomain w g

private lemma expVec_mem_annihilateOp_domain {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w g : ℌ) : expVec g ∈ (annihilate w).domain :=
  expVec_mem_createDomain w g

private lemma expVec_mem_fieldOp_domain {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w g : ℌ) : expVec g ∈ (fieldOp w).domain :=
  expVec_mem_createDomain w g

private lemma inner_create_eq_inner_annihilate' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w : ℌ) (x y : FockSpace ℌ)
    (hx : x ∈ (create w).domain) (hy : y ∈ (annihilate w).domain) :
    ⟪create w ⟨x, hx⟩, y⟫_ℂ = ⟪x, annihilate w ⟨y, hy⟩⟫_ℂ :=
  inner_create_eq_inner_annihilate w ⟨x, hx⟩ ⟨y, hy⟩

private lemma fieldOp_apply' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w : ℌ) (x : FockSpace ℌ)
    (hx : x ∈ (fieldOp w).domain) (hxc : x ∈ (create w).domain) (hxa : x ∈ (annihilate w).domain) :
    fieldOp w ⟨x, hx⟩ = create w ⟨x, hxc⟩ + annihilate w ⟨x, hxa⟩ :=
  fieldOp_apply w ⟨x, hx⟩

private lemma annihilate_expVec' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w g : ℌ) (h : expVec g ∈ (annihilate w).domain) :
    annihilate w ⟨expVec g, h⟩ = ⟪w, g⟫_ℂ • expVec g :=
  annihilate_expVec w g

private lemma norm_create_sq_eq' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w : ℌ) (x : FockSpace ℌ)
    (hx : x ∈ (create w).domain) (ha : x ∈ (annihilate w).domain) :
    ‖create w ⟨x, hx⟩‖ ^ 2 = ‖annihilate w ⟨x, ha⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖x‖ ^ 2 :=
  norm_create_sq_eq w ⟨x, hx⟩

private lemma inner_create_create {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w : ℌ) (x y : FockSpace ℌ)
    (hx : x ∈ (create w).domain) (hy : y ∈ (create w).domain)
    (hxa : x ∈ (annihilate w).domain) (hya : y ∈ (annihilate w).domain) :
    ⟪create w ⟨x, hx⟩, create w ⟨y, hy⟩⟫_ℂ =
      ⟪annihilate w ⟨x, hxa⟩, annihilate w ⟨y, hya⟩⟫_ℂ + ((‖w‖ ^ 2 : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, ← map_pow]
  have h1 : ‖create w ⟨x, hx⟩ + create w ⟨y, hy⟩‖ ^ 2 =
      ‖annihilate w ⟨x, hxa⟩ + annihilate w ⟨y, hya⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖x + y‖ ^ 2 := by
    have hc : create w ⟨x, hx⟩ + create w ⟨y, hy⟩ = create w ⟨x + y, (create w).domain.add_mem hx hy⟩ :=
      (LinearPMap.map_add (create w) ⟨x, hx⟩ ⟨y, hy⟩).symm
    have ha : annihilate w ⟨x, hxa⟩ + annihilate w ⟨y, hya⟩ =
        annihilate w ⟨x + y, (annihilate w).domain.add_mem hxa hya⟩ :=
      (LinearPMap.map_add (annihilate w) ⟨x, hxa⟩ ⟨y, hya⟩).symm
    rw [hc, ha]
    exact norm_create_sq_eq' w (x + y) _ _
  have h2 : ‖create w ⟨x, hx⟩ - create w ⟨y, hy⟩‖ ^ 2 =
      ‖annihilate w ⟨x, hxa⟩ - annihilate w ⟨y, hya⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖x - y‖ ^ 2 := by
    have hc : create w ⟨x, hx⟩ - create w ⟨y, hy⟩ = create w ⟨x - y, (create w).domain.sub_mem hx hy⟩ :=
      (LinearPMap.map_sub (create w) ⟨x, hx⟩ ⟨y, hy⟩).symm
    have ha : annihilate w ⟨x, hxa⟩ - annihilate w ⟨y, hya⟩ =
        annihilate w ⟨x - y, (annihilate w).domain.sub_mem hxa hya⟩ :=
      (LinearPMap.map_sub (annihilate w) ⟨x, hxa⟩ ⟨y, hya⟩).symm
    rw [hc, ha]
    exact norm_create_sq_eq' w (x - y) _ _
  have h3 : ‖create w ⟨x, hx⟩ - Complex.I • create w ⟨y, hy⟩‖ ^ 2 =
      ‖annihilate w ⟨x, hxa⟩ - Complex.I • annihilate w ⟨y, hya⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖x - Complex.I • y‖ ^ 2 := by
    have hc : create w ⟨x, hx⟩ - Complex.I • create w ⟨y, hy⟩ =
        create w ⟨x - Complex.I • y, (create w).domain.sub_mem hx ((create w).domain.smul_mem Complex.I hy)⟩ := by
      rw [← LinearPMap.map_smul (create w) Complex.I ⟨y, hy⟩]
      exact (LinearPMap.map_sub (create w) ⟨x, hx⟩ (Complex.I • (⟨y, hy⟩ : (create w).domain))).symm
    have ha : annihilate w ⟨x, hxa⟩ - Complex.I • annihilate w ⟨y, hya⟩ =
        annihilate w ⟨x - Complex.I • y,
          (annihilate w).domain.sub_mem hxa ((annihilate w).domain.smul_mem Complex.I hya)⟩ := by
      rw [← LinearPMap.map_smul (annihilate w) Complex.I ⟨y, hya⟩]
      exact (LinearPMap.map_sub (annihilate w) ⟨x, hxa⟩ (Complex.I • (⟨y, hya⟩ : (annihilate w).domain))).symm
    rw [hc, ha]
    exact norm_create_sq_eq' w (x - Complex.I • y) _ _
  have h4 : ‖create w ⟨x, hx⟩ + Complex.I • create w ⟨y, hy⟩‖ ^ 2 =
      ‖annihilate w ⟨x, hxa⟩ + Complex.I • annihilate w ⟨y, hya⟩‖ ^ 2 + ‖w‖ ^ 2 * ‖x + Complex.I • y‖ ^ 2 := by
    have hc : create w ⟨x, hx⟩ + Complex.I • create w ⟨y, hy⟩ =
        create w ⟨x + Complex.I • y, (create w).domain.add_mem hx ((create w).domain.smul_mem Complex.I hy)⟩ := by
      rw [← LinearPMap.map_smul (create w) Complex.I ⟨y, hy⟩]
      exact (LinearPMap.map_add (create w) ⟨x, hx⟩ (Complex.I • (⟨y, hy⟩ : (create w).domain))).symm
    have ha : annihilate w ⟨x, hxa⟩ + Complex.I • annihilate w ⟨y, hya⟩ =
        annihilate w ⟨x + Complex.I • y,
          (annihilate w).domain.add_mem hxa ((annihilate w).domain.smul_mem Complex.I hya)⟩ := by
      rw [← LinearPMap.map_smul (annihilate w) Complex.I ⟨y, hya⟩]
      exact (LinearPMap.map_add (annihilate w) ⟨x, hxa⟩ (Complex.I • (⟨y, hya⟩ : (annihilate w).domain))).symm
    rw [hc, ha]
    exact norm_create_sq_eq' w (x + Complex.I • y) _ _
  rw [h1, h2, h3, h4]
  simp only [map_add, map_mul, RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

private lemma inner_expVec_fieldOp_expVec {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w g₁ g₂ : ℌ) (h2 : expVec g₂ ∈ (fieldOp w).domain) :
    ⟪expVec g₁, fieldOp w ⟨expVec g₂, h2⟩⟫_ℂ = (⟪g₁, w⟫_ℂ + ⟪w, g₂⟫_ℂ) * ⟪expVec g₁, expVec g₂⟫_ℂ := by
  have h2c : expVec g₂ ∈ (create w).domain := expVec_mem_createOp_domain w g₂
  have h2a : expVec g₂ ∈ (annihilate w).domain := expVec_mem_annihilateOp_domain w g₂
  have h1a : expVec g₁ ∈ (annihilate w).domain := expVec_mem_annihilateOp_domain w g₁
  rw [fieldOp_apply' w (expVec g₂) h2 h2c h2a, inner_add_right]
  have hcr : ⟪expVec g₁, create w ⟨expVec g₂, h2c⟩⟫_ℂ = ⟪g₁, w⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [← inner_conj_symm,
      inner_create_eq_inner_annihilate' w (expVec g₂) (expVec g₁) h2c h1a,
      inner_conj_symm, annihilate_expVec' w g₁ h1a, inner_smul_left, inner_conj_symm]
  have hann : ⟪expVec g₁, annihilate w ⟨expVec g₂, h2a⟩⟫_ℂ = ⟪w, g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [annihilate_expVec' w g₂ h2a, inner_smul_right]
  rw [hcr, hann]; ring

private lemma inner_fieldOp_expVec_expVec {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (w g₁ g₂ : ℌ)
    (h1 : expVec g₁ ∈ (fieldOp w).domain) (h2 : expVec g₂ ∈ (fieldOp w).domain) :
    ⟪fieldOp w ⟨expVec g₁, h1⟩, fieldOp w ⟨expVec g₂, h2⟩⟫_ℂ =
      ((2 : ℂ) * ⟪g₁, w⟫_ℂ * ⟪w, g₂⟫_ℂ + ⟪w, g₂⟫_ℂ ^ 2 + ⟪g₁, w⟫_ℂ ^ 2 + ((‖w‖ ^ 2 : ℝ) : ℂ)) *
        ⟪expVec g₁, expVec g₂⟫_ℂ := by
  have h1c : expVec g₁ ∈ (create w).domain := expVec_mem_createOp_domain w g₁
  have h2c : expVec g₂ ∈ (create w).domain := expVec_mem_createOp_domain w g₂
  have h1a : expVec g₁ ∈ (annihilate w).domain := expVec_mem_annihilateOp_domain w g₁
  have h2a : expVec g₂ ∈ (annihilate w).domain := expVec_mem_annihilateOp_domain w g₂
  rw [fieldOp_apply' w (expVec g₁) h1 h1c h1a, fieldOp_apply' w (expVec g₂) h2 h2c h2a,
    inner_add_left, inner_add_right, inner_add_right]
  have hcc : ⟪create w ⟨expVec g₁, h1c⟩, create w ⟨expVec g₂, h2c⟩⟫_ℂ =
      (⟪g₁, w⟫_ℂ * ⟪w, g₂⟫_ℂ + ((‖w‖ ^ 2 : ℝ) : ℂ)) * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [inner_create_create w (expVec g₁) (expVec g₂) h1c h2c h1a h2a,
      annihilate_expVec' w g₁ h1a, annihilate_expVec' w g₂ h2a,
      inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have hca : ⟪create w ⟨expVec g₁, h1c⟩, annihilate w ⟨expVec g₂, h2a⟩⟫_ℂ =
      ⟪w, g₂⟫_ℂ ^ 2 * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [annihilate_expVec' w g₂ h2a, inner_smul_right,
      inner_create_eq_inner_annihilate' w (expVec g₁) (expVec g₂) h1c h2a,
      annihilate_expVec' w g₂ h2a, inner_smul_right]
    ring
  have hac : ⟪annihilate w ⟨expVec g₁, h1a⟩, create w ⟨expVec g₂, h2c⟩⟫_ℂ =
      ⟪g₁, w⟫_ℂ ^ 2 * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [annihilate_expVec' w g₁ h1a, inner_smul_left, inner_conj_symm,
      ← inner_conj_symm (expVec g₁) (create w ⟨expVec g₂, h2c⟩),
      inner_create_eq_inner_annihilate' w (expVec g₂) (expVec g₁) h2c h1a,
      inner_conj_symm, annihilate_expVec' w g₁ h1a, inner_smul_left, inner_conj_symm]
    ring
  have haa : ⟪annihilate w ⟨expVec g₁, h1a⟩, annihilate w ⟨expVec g₂, h2a⟩⟫_ℂ =
      ⟪g₁, w⟫_ℂ * ⟪w, g₂⟫_ℂ * ⟪expVec g₁, expVec g₂⟫_ℂ := by
    rw [annihilate_expVec' w g₁ h1a, annihilate_expVec' w g₂ h2a,
      inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  rw [hcc, hca, hac, haa]; ring

private lemma inner_expVec_Hf_expVec (h₁ h₂ : (photonEnergyOp 3).toPMap.domain) :
    ⟪expVec h₁.1, (Hf 3).toPMap ⟨expVec h₂.1, expVec_mem_dGamma (photonEnergyOp 3) h₂⟩⟫_ℂ =
      ⟪h₁.1, (photonEnergyOp 3).toPMap h₂⟫_ℂ * ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
  change ⟪expVec h₁.1, (dGamma (photonEnergyOp 3)).toPMap
      ⟨expVec h₂.1, expVec_mem_dGamma (photonEnergyOp 3) h₂⟩⟫_ℂ = _
  rw [dGamma_expVec (photonEnergyOp 3) h₂]
  have hcr := inner_create_eq_inner_annihilate' ((photonEnergyOp 3).toPMap h₂)
    (expVec h₂.1) (expVec h₁.1) (expVec_mem_createOp_domain _ _) (expVec_mem_annihilateOp_domain _ _)
  rw [← inner_conj_symm, hcr, inner_conj_symm, annihilate_expVec', inner_smul_left, inner_conj_symm]

private lemma inner_expVec_split (σ : ℝ) (g₁ g₂ : PFPhotonSpace) :
    ⟪expVec g₁, expVec g₂⟫_ℂ =
      ⟪expVec (splitPhoton σ true g₁), expVec (splitPhoton σ true g₂)⟫_ℂ *
      ⟪expVec (splitPhoton σ false g₁), expVec (splitPhoton σ false g₂)⟫_ℂ := by
  rw [inner_expVec, inner_expVec, inner_expVec, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [splitPhoton_add σ g₁, splitPhoton_add σ g₂]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_splitPhoton_true_false,
    ← inner_conj_symm (splitPhoton σ false g₁) (splitPhoton σ true g₂),
    inner_splitPhoton_true_false, map_zero, add_zero, zero_add]

/-! #### 4.2. Exponential-Vector Form Core and Exact High/Low Decomposition -/

private def expVecCore : Submodule ℂ PFFockSpace :=
  Submodule.span ℂ {ψ : PFFockSpace | ∃ h : (photonEnergyOp 3).toPMap.domain, ψ = expVec h.1}

private lemma expVecCore_le_Hf_domain : expVecCore ≤ (Hf 3).toPMap.domain := by
  rw [expVecCore, Submodule.span_le]
  rintro ψ ⟨h, rfl⟩
  exact expVec_mem_dGamma (photonEnergyOp 3) h

private lemma fullHamiltonian_hasCore_expVec (data : CouplingData 3) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullHamiltonian data c e κ hc hκ).toPMap.HasCore (tensorCore 3 expVecCore) := by
  let H0 := freeCombinedOp 3 (a := c / 2) (b := κ ^ 2) (sq_pos_of_pos hκ) (Hf 3)
  have hdom : (fullHamiltonian data c e κ hc hκ).toPMap.domain = H0.toPMap.domain :=
    (fullHamiltonian_domain_eq data c e κ hc hκ).trans
      (freeCombinedOp_domain_eq 3 (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
        (Hf_isSemiboundedBelow_zero 3)).symm
  exact (hasCore_iff_of_domain_eq (fullHamiltonian data c e κ hc hκ).isClosed H0.isClosed hdom _).mpr
    (freeCombinedOp_hasCore 3 (by positivity : 0 < c / 2) (sq_pos_of_pos hκ)
      (Hf_isSemiboundedBelow_zero 3) (dGamma_hasCore_expVec (photonEnergyOp 3)))

private lemma fullForm_hasFormCore_expVec (data : CouplingData 3) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    (fullForm data c e κ hc hκ).HasFormCore (tensorCore 3 expVecCore) := by
  have hfc := selfAdjoint_form_hasFormCore_of_hasCore (fullHamiltonian data c e κ hc hκ)
    (fullHamiltonian_bddBelow data c e κ hc hκ)
    (fullHamiltonian_hasCore_expVec data c e κ hc hκ)
  rwa [fullHamiltonian_form_eq data c e κ hc hκ] at hfc

private lemma tensorCore_expVec_le_fullFormDomain : tensorCore 3 expVecCore ≤ fullFormDomain 3 := by
  have h := (fullForm_hasFormCore_expVec (sharpCutoffData 1 one_pos) 1 0 1 one_pos one_pos).le_domain
  rwa [fullForm_domain_eq] at h

private lemma exists_fin_smooth_expVec_rep {Φ : PFFullHilbert} (hΦ : Φ ∈ tensorCore 3 expVecCore) :
    ∃ (N : ℕ) (u : Fin N → Vec3 → ℂ) (h : Fin N → (photonEnergyOp 3).toPMap.domain)
      (hu_cd : ∀ a, ContDiff ℝ ∞ (u a)) (hu_cs : ∀ a, HasCompactSupport (u a)),
      Φ = ∑ a : Fin N, lpSmulVec
        (((hu_cd a).continuous.memLp_of_hasCompactSupport (hu_cs a)).toLp (u a))
        (expVec (h a).1) := by
  let S : Set PFFullHilbert :=
    { Ψ | ∃ (u : Vec3 → ℂ) (h : (photonEnergyOp 3).toPMap.domain)
        (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u),
        Ψ = lpSmulVec ((hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).toLp u) (expVec h.1) }
  have hmem_span : Φ ∈ Submodule.span ℂ S := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
      (fun c _ _ hx => Submodule.smul_mem _ c hx) hΦ
    rintro Ψ ⟨⟨φ, u, hu_cd, hu_cs, rfl⟩, ⟨v, hv⟩, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro w ⟨h, rfl⟩
      exact Submodule.subset_span ⟨u, h, hu_cd, hu_cs, rfl⟩
    · rw [lpSmulVec_zero_right]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [lpSmulVec_add_right]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [lpSmulVec_smul_right]; exact Submodule.smul_mem _ c hx
  rw [Finsupp.mem_span_iff_linearCombination] at hmem_span
  rcases hmem_span with ⟨f, rfl⟩
  let e : Fin f.support.card ≃ f.support := (Fintype.equivFinOfCardEq (Fintype.card_coe f.support)).symm
  have hterm : ∀ i : Fin f.support.card,
      ∃ (u : Vec3 → ℂ) (h : (photonEnergyOp 3).toPMap.domain)
        (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u),
        f (e i).1 • ((e i).1 : PFFullHilbert) =
          lpSmulVec ((hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).toLp u) (expVec h.1) := by
    intro i
    rcases (e i).1.2 with ⟨u0, h0, hu0_cd, hu0_cs, hEq⟩
    let c := f (e i).1
    have hcu_cd : ContDiff ℝ ∞ (fun x => c * u0 x) := contDiff_const.mul hu0_cd
    have hcu_cs : HasCompactSupport (fun x => c * u0 x) := hu0_cs.mul_left
    refine ⟨fun x => c * u0 x, h0, hcu_cd, hcu_cs, ?_⟩
    rw [hEq, ← lpSmulVec_smul_left]
    refine congrArg (fun φ => lpSmulVec φ (expVec h0.1)) ?_
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c ((hu0_cd.continuous.memLp_of_hasCompactSupport hu0_cs).toLp u0),
      (hu0_cd.continuous.memLp_of_hasCompactSupport hu0_cs).coeFn_toLp,
      (hcu_cd.continuous.memLp_of_hasCompactSupport hcu_cs).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  choose u h hu_cd hu_cs hrep using hterm
  refine ⟨f.support.card, u, h, hu_cd, hu_cs, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort f.support]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => hrep i

private lemma lpSmulVec_expVec_mem_fullFormDomain {u : Vec3 → ℂ} (hu_cd : ContDiff ℝ ∞ u)
    (hu_cs : HasCompactSupport u) (h : (photonEnergyOp 3).toPMap.domain) :
    lpSmulVec ((hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).toLp u) (expVec h.1) ∈
      fullFormDomain 3 := by
  refine tensorCore_expVec_le_fullFormDomain (Submodule.subset_span ?_)
  exact ⟨⟨_, u, hu_cd, hu_cs, rfl⟩, ⟨expVec h.1, Submodule.subset_span ⟨h, rfl⟩⟩, rfl⟩

private lemma fullKinMap_lpSmulVec_expVec_ae (data : CouplingData 3) (e : ℝ) (μ : Fin 3)
    {u : Vec3 → ℂ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (h : (photonEnergyOp 3).toPMap.domain) :
    let φLp := (hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).toLp u
    let dφ : Vec3 → ℂ := fun x => (-Complex.I) * fderiv ℝ u x (stdBasis μ)
    (fullKinMap data (-e) μ ⟨lpSmulVec φLp (expVec h.1),
        lpSmulVec_expVec_mem_fullFormDomain hu_cd hu_cs h⟩ : Vec3 → PFFockSpace) =ᵐ[volume]
      fun x => dφ x • expVec h.1 +
        ((e : ℂ) * u x) • fieldOp (couplingVec data x μ)
          ⟨expVec h.1, expVec_mem_fieldOp_domain _ _⟩ := by
  intro φLp dφ
  have hdu_mem : MemLp dφ 2 (volume : Measure Vec3) :=
    ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hu_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp))
      |>.const_mul (-Complex.I)
  have h1 : (momOpTensor 3 μ).toPMap
      ⟨lpSmulVec φLp (expVec h.1),
        (Submodule.mem_iInf _).mp (lpSmulVec_expVec_mem_fullFormDomain hu_cd hu_cs h).1 μ⟩ =
      lpSmulVec (hdu_mem.toLp dφ) (expVec h.1) :=
    (momOpVec_apply_lpSmulVec (hu_cd.of_le (by simp)) hu_cs μ (expVec h.1)).2
  have hv_mem : expVec h.1 ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain (expVec_mem_dGamma (photonEnergyOp 3) h)
  obtain ⟨hdomF, hF_ae⟩ := fullFieldMultOp_lpSmulVec data μ φLp ⟨expVec h.1, hv_mem⟩
  have hkin : fullKinMap data (-e) μ ⟨lpSmulVec φLp (expVec h.1),
      lpSmulVec_expVec_mem_fullFormDomain hu_cd hu_cs h⟩ =
      (momOpTensor 3 μ).toPMap
        ⟨lpSmulVec φLp (expVec h.1),
          (Submodule.mem_iInf _).mp (lpSmulVec_expVec_mem_fullFormDomain hu_cd hu_cs h).1 μ⟩ -
      ((-e : ℝ) : ℂ) • fullFieldMultOp data μ ⟨lpSmulVec φLp (expVec h.1), hdomF⟩ := rfl
  rw [hkin, h1]
  filter_upwards [Lp.coeFn_sub (lpSmulVec (hdu_mem.toLp dφ) (expVec h.1))
      (((-e : ℝ) : ℂ) • fullFieldMultOp data μ ⟨lpSmulVec φLp (expVec h.1), hdomF⟩),
    Lp.coeFn_smul ((-e : ℝ) : ℂ) (fullFieldMultOp data μ ⟨lpSmulVec φLp (expVec h.1), hdomF⟩),
    lpSmulVec_coeFn_ae (hdu_mem.toLp dφ) (expVec h.1), hdu_mem.coeFn_toLp,
    hF_ae, (hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).coeFn_toLp]
    with x hsub hsm hlp hd hF hφ
  rw [hsub, Pi.sub_apply, hlp, hd, hsm, Pi.smul_apply, hF, hφ]
  rw [Complex.ofReal_neg, smul_smul, neg_mul, neg_smul, sub_neg_eq_add]

private lemma inner_fullKinMap_lpSmulVec_expVec (data : CouplingData 3) (e : ℝ) (μ : Fin 3)
    {u₁ u₂ : Vec3 → ℂ} (hu₁_cd : ContDiff ℝ ∞ u₁) (hu₁_cs : HasCompactSupport u₁)
    (hu₂_cd : ContDiff ℝ ∞ u₂) (hu₂_cs : HasCompactSupport u₂)
    (h₁ h₂ : (photonEnergyOp 3).toPMap.domain) :
    let φ₁ := (hu₁_cd.continuous.memLp_of_hasCompactSupport hu₁_cs).toLp u₁
    let φ₂ := (hu₂_cd.continuous.memLp_of_hasCompactSupport hu₂_cs).toLp u₂
    let d₁ : Vec3 → ℂ := fun x => (-Complex.I) * fderiv ℝ u₁ x (stdBasis μ)
    let d₂ : Vec3 → ℂ := fun x => (-Complex.I) * fderiv ℝ u₂ x (stdBasis μ)
    ⟪fullKinMap data (-e) μ ⟨lpSmulVec φ₁ (expVec h₁.1), lpSmulVec_expVec_mem_fullFormDomain hu₁_cd hu₁_cs h₁⟩,
      fullKinMap data (-e) μ ⟨lpSmulVec φ₂ (expVec h₂.1), lpSmulVec_expVec_mem_fullFormDomain hu₂_cd hu₂_cs h₂⟩⟫_ℂ =
      (∫ x : Vec3,
        (conj (d₁ x) * d₂ x +
         (e : ℂ) * conj (d₁ x) * u₂ x * (⟪h₁.1, couplingVec data x μ⟫_ℂ + ⟪couplingVec data x μ, h₂.1⟫_ℂ) +
         (e : ℂ) * conj (u₁ x) * d₂ x * (⟪h₁.1, couplingVec data x μ⟫_ℂ + ⟪couplingVec data x μ, h₂.1⟫_ℂ) +
         ((e : ℂ) ^ 2) * conj (u₁ x) * u₂ x *
           ((2 : ℂ) * ⟪h₁.1, couplingVec data x μ⟫_ℂ * ⟪couplingVec data x μ, h₂.1⟫_ℂ +
            ⟪couplingVec data x μ, h₂.1⟫_ℂ ^ 2 + ⟪h₁.1, couplingVec data x μ⟫_ℂ ^ 2 +
            ((‖couplingVec data x μ‖ ^ 2 : ℝ) : ℂ)))) *
        ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
  intro φ₁ φ₂ d₁ d₂
  rw [L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [fullKinMap_lpSmulVec_expVec_ae data e μ hu₁_cd hu₁_cs h₁,
    fullKinMap_lpSmulVec_expVec_ae data e μ hu₂_cd hu₂_cs h₂] with x hx1 hx2
  rw [hx1, hx2, inner_add_left, inner_add_right, inner_add_right]
  have h11 : ⟪d₁ x • expVec h₁.1, d₂ x • expVec h₂.1⟫_ℂ =
      conj (d₁ x) * d₂ x * ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right]; ring
  have h12 : ⟪d₁ x • expVec h₁.1, ((e : ℂ) * u₂ x) • fieldOp (couplingVec data x μ)
        ⟨expVec h₂.1, expVec_mem_fieldOp_domain _ _⟩⟫_ℂ =
      (e : ℂ) * conj (d₁ x) * u₂ x * (⟪h₁.1, couplingVec data x μ⟫_ℂ + ⟪couplingVec data x μ, h₂.1⟫_ℂ) *
        ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, inner_expVec_fieldOp_expVec]; ring
  have h21 : ⟪((e : ℂ) * u₁ x) • fieldOp (couplingVec data x μ)
        ⟨expVec h₁.1, expVec_mem_fieldOp_domain _ _⟩, d₂ x • expVec h₂.1⟫_ℂ =
      (e : ℂ) * conj (u₁ x) * d₂ x * (⟪h₁.1, couplingVec data x μ⟫_ℂ + ⟪couplingVec data x μ, h₂.1⟫_ℂ) *
        ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right,
      ← inner_conj_symm (fieldOp (couplingVec data x μ) ⟨expVec h₁.1, expVec_mem_fieldOp_domain _ _⟩) (expVec h₂.1),
      inner_expVec_fieldOp_expVec, map_mul, map_mul, map_add, inner_conj_symm, inner_conj_symm,
      inner_conj_symm, Complex.conj_ofReal]
    ring
  have h22 : ⟪((e : ℂ) * u₁ x) • fieldOp (couplingVec data x μ)
        ⟨expVec h₁.1, expVec_mem_fieldOp_domain _ _⟩,
      ((e : ℂ) * u₂ x) • fieldOp (couplingVec data x μ)
        ⟨expVec h₂.1, expVec_mem_fieldOp_domain _ _⟩⟫_ℂ =
      ((e : ℂ) ^ 2) * conj (u₁ x) * u₂ x *
        ((2 : ℂ) * ⟪h₁.1, couplingVec data x μ⟫_ℂ * ⟪couplingVec data x μ, h₂.1⟫_ℂ +
         ⟪couplingVec data x μ, h₂.1⟫_ℂ ^ 2 + ⟪h₁.1, couplingVec data x μ⟫_ℂ ^ 2 +
         ((‖couplingVec data x μ‖ ^ 2 : ℝ) : ℂ)) *
        ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, inner_fieldOp_expVec_expVec, map_mul, Complex.conj_ofReal]
    ring
  rw [h11, h12, h21, h22]
  ring

private lemma inner_HfTensor_lpSmulVec_expVec
    {u₁ u₂ : Vec3 → ℂ} (hu₁_cd : ContDiff ℝ ∞ u₁) (hu₁_cs : HasCompactSupport u₁)
    (hu₂_cd : ContDiff ℝ ∞ u₂) (hu₂_cs : HasCompactSupport u₂)
    (h₁ h₂ : (photonEnergyOp 3).toPMap.domain) :
    let φ₁ := (hu₁_cd.continuous.memLp_of_hasCompactSupport hu₁_cs).toLp u₁
    let φ₂ := (hu₂_cd.continuous.memLp_of_hasCompactSupport hu₂_cs).toLp u₂
    let hdom₂ := (liftConstOp_apply_lpSmulVec (Hf 3) φ₂ ⟨expVec h₂.1, expVec_mem_dGamma (photonEnergyOp 3) h₂⟩).1
    ⟪lpSmulVec φ₁ (expVec h₁.1), (HfTensor 3).toPMap ⟨lpSmulVec φ₂ (expVec h₂.1), hdom₂⟩⟫_ℂ =
      ⟪φ₁, φ₂⟫_ℂ * ⟪h₁.1, (photonEnergyOp 3).toPMap h₂⟫_ℂ * ⟪expVec h₁.1, expVec h₂.1⟫_ℂ := by
  intro φ₁ φ₂ hdom₂
  have hact := (liftConstOp_apply_lpSmulVec (Hf 3) φ₂ ⟨expVec h₂.1, expVec_mem_dGamma (photonEnergyOp 3) h₂⟩).2
  change ⟪lpSmulVec φ₁ (expVec h₁.1), (liftConstOp 3 (Hf 3)).toPMap ⟨lpSmulVec φ₂ (expVec h₂.1), hdom₂⟩⟫_ℂ = _
  rw [hact, inner_lpSmulVec, inner_expVec_Hf_expVec]
  ring

private lemma dense_of_hasFormCore_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {q : SemiboundedForm H} {S : Submodule ℂ H}
    (hcore : q.HasFormCore S) (hq_nn : ∀ x : q.domain, 0 ≤ q.eval x)
    (hdom_d : Dense (q.domain : Set H)) :
    Dense (S : Set H) := by
  have hγ : q.IsCoerciveShift 1 := fun x => by linarith [hq_nn x]
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨w, hw_dist, hw_dom⟩ := Metric.dense_iff.mp hdom_d v (ε / 2) (half_pos hε)
  let w_dom : q.domain := ⟨w, hw_dom⟩
  obtain ⟨z, hz_dist, hz_mem⟩ := Metric.dense_iff.mp (hcore.2 1 hγ) ⟨w_dom⟩ (ε / 2) (half_pos hε)
  refine ⟨z.val.1, ?_, hz_mem⟩
  have hzw : ‖z.val.1 - w‖ ≤ dist z ⟨w_dom⟩ := by
    have hsq : ‖z.val.1 - w‖ ^ 2 ≤ dist z ⟨w_dom⟩ ^ 2 := by
      rw [dist_eq_norm, SemiboundedForm.FormSpace.norm_sq_eq (q := q) (γ := 1) (hγ := hγ) (z - ⟨w_dom⟩),
        one_mul]
      have hnn := hq_nn (z.val - w_dom)
      change ‖z.val.1 - w‖ ^ 2 ≤ q.eval (z.val - w_dom) + ‖z.val.1 - w‖ ^ 2
      linarith
    nlinarith [norm_nonneg (z.val.1 - w), dist_nonneg (x := z) (y := ⟨w_dom⟩)]
  have hdist_zv : dist z.val.1 v ≤ dist z.val.1 w + dist w v := dist_triangle _ _ _
  rw [dist_eq_norm z.val.1 w] at hdist_zv
  rw [Metric.mem_ball] at hw_dist hz_dist ⊢
  linarith

private lemma ir_trial_core_nonempty {σ Λ : ℝ} (e : ℝ)
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) :
    let qIR := fullForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos
    { r : ℝ | ∃ x : (qIR.domRestrict (tensorCore 3 expVecCore)).domain,
        ‖(x : PFFullHilbert)‖ = 1 ∧ r = (qIR.domRestrict (tensorCore 3 expVecCore)).eval x }.Nonempty := by
  intro qIR
  obtain ⟨u0, hu0_cd, hu0_cs, _, hu0_norm⟩ := exists_normalized_smooth_nonneg 3
  let u0C : Vec3 → ℂ := fun x => (u0 x : ℂ)
  have hu0C_cd : ContDiff ℝ ∞ u0C := Complex.ofRealCLM.contDiff.comp hu0_cd
  have hu0C_cs : HasCompactSupport u0C := hu0_cs.comp_left Complex.ofReal_zero
  have hu0C_mem : MemLp u0C 2 (volume : Measure Vec3) :=
    hu0C_cd.continuous.memLp_of_hasCompactSupport hu0C_cs
  let φ0 : Lp ℂ 2 (volume : Measure Vec3) := hu0C_mem.toLp u0C
  have hφ0_norm : ‖φ0‖ = 1 := by
    have hsq : ‖φ0‖ ^ 2 = 1 := by
      rw [DirectIntegral.norm_sq_eq_integral]
      have hae : (fun x : Vec3 => ‖(φ0 : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => u0 x ^ 2 := by
        filter_upwards [hu0C_mem.coeFn_toLp] with x hx
        rw [hx]; simp [u0C, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]; exact hu0_norm
    nlinarith [norm_nonneg φ0]
  have htc : lpSmulVec φ0 (expVec (0 : PFPhotonSpace)) ∈ tensorCore 3 expVecCore :=
    Submodule.subset_span ⟨⟨φ0, u0C, hu0C_cd, hu0C_cs, rfl⟩,
      ⟨expVec (0 : PFPhotonSpace), Submodule.subset_span ⟨⟨0, (photonEnergyOp 3).toPMap.domain.zero_mem⟩, rfl⟩⟩, rfl⟩
  have hvac_mem : lpSmulVec φ0 (expVec (0 : PFPhotonSpace)) ∈
      (qIR.domRestrict (tensorCore 3 expVecCore)).domain :=
    ⟨htc, (fullForm_hasFormCore_expVec (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos).le_domain htc⟩
  let x0 : (qIR.domRestrict (tensorCore 3 expVecCore)).domain :=
    ⟨lpSmulVec φ0 (expVec (0 : PFPhotonSpace)), hvac_mem⟩
  have hx0_norm : ‖(x0 : PFFullHilbert)‖ = 1 := by
    change ‖lpSmulVec φ0 (expVec (0 : PFPhotonSpace))‖ = 1
    rw [norm_lpSmulVec, expVec_zero, norm_vacuum, hφ0_norm, mul_one]
  exact ⟨(qIR.domRestrict (tensorCore 3 expVecCore)).eval x0, x0, hx0_norm, rfl⟩

private def hiPhoton (σ : ℝ) (h : (photonEnergyOp 3).toPMap.domain) : (photonEnergyOp 3).toPMap.domain :=
  ⟨splitPhoton σ true h.1, splitPhoton_mem_photonEnergyOp σ true h⟩

private def loPhoton (σ : ℝ) (h : (photonEnergyOp 3).toPMap.domain) : (photonEnergyOp 3).toPMap.domain :=
  ⟨splitPhoton σ false h.1, splitPhoton_mem_photonEnergyOp σ false h⟩

private lemma hiPhoton_val (σ : ℝ) (h : (photonEnergyOp 3).toPMap.domain) :
    (hiPhoton σ h).1 = splitPhoton σ true h.1 := rfl

private lemma loPhoton_val (σ : ℝ) (h : (photonEnergyOp 3).toPMap.domain) :
    (loPhoton σ h).1 = splitPhoton σ false h.1 := rfl

private def expTerm (u : Vec3 → ℂ) (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (h : (photonEnergyOp 3).toPMap.domain) : PFFullHilbert :=
  lpSmulVec ((hu_cd.continuous.memLp_of_hasCompactSupport hu_cs).toLp u) (expVec h.1)

private lemma expTerm_mem_fullFormDomain {u : Vec3 → ℂ} (hu_cd : ContDiff ℝ ∞ u)
    (hu_cs : HasCompactSupport u) (h : (photonEnergyOp 3).toPMap.domain) :
    expTerm u hu_cd hu_cs h ∈ fullFormDomain 3 :=
  lpSmulVec_expVec_mem_fullFormDomain hu_cd hu_cs h

private lemma inner_HfTensor_expTerm {u₁ u₂ : Vec3 → ℂ}
    (hu₁_cd : ContDiff ℝ ∞ u₁) (hu₁_cs : HasCompactSupport u₁)
    (hu₂_cd : ContDiff ℝ ∞ u₂) (hu₂_cs : HasCompactSupport u₂)
    (h₁ h₂ : (photonEnergyOp 3).toPMap.domain)
    (hdom : expTerm u₂ hu₂_cd hu₂_cs h₂ ∈ (HfTensor 3).toPMap.domain) :
    ⟪expTerm u₁ hu₁_cd hu₁_cs h₁, (HfTensor 3).toPMap ⟨expTerm u₂ hu₂_cd hu₂_cs h₂, hdom⟩⟫_ℂ =
      ⟪(hu₁_cd.continuous.memLp_of_hasCompactSupport hu₁_cs (p := 2) (μ := volume)).toLp u₁,
        (hu₂_cd.continuous.memLp_of_hasCompactSupport hu₂_cs (p := 2) (μ := volume)).toLp u₂⟫_ℂ *
      ⟪h₁.1, (photonEnergyOp 3).toPMap h₂⟫_ℂ *
      ⟪expVec h₁.1, expVec h₂.1⟫_ℂ :=
  inner_HfTensor_lpSmulVec_expVec hu₁_cd hu₁_cs hu₂_cd hu₂_cs h₁ h₂

private lemma E0_full_mul_norm_sq_le {Λ : ℝ} (e : ℝ) (hΛ : 0 < Λ)
    (ψ : (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).domain) :
    E0_full 1 e Λ * ‖(ψ : PFFullHilbert)‖ ^ 2 ≤
      (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval ψ := by
  by_cases h0 : (ψ : PFFullHilbert) = 0
  · have hzn : ‖(ψ : PFFullHilbert)‖ = 0 := by rw [h0, norm_zero]
    rw [hzn, zero_pow two_ne_zero, mul_zero]
    exact fullForm_eval_nonneg _ _ _ _ _ _ ψ
  · have hpos : 0 < ‖(ψ : PFFullHilbert)‖ := norm_pos_iff.2 h0
    let c : ℂ := ((‖(ψ : PFFullHilbert)‖⁻¹ : ℝ) : ℂ)
    let uvec : (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).domain := c • ψ
    have hu1 : ‖(uvec : PFFullHilbert)‖ = 1 := by
      change ‖c • (ψ : PFFullHilbert)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hbdd : BddBelow { r : ℝ | ∃ x : (pfFullForm 1 e Λ one_pos hΛ).domain,
        ‖(x : PFFullHilbert)‖ = 1 ∧ r = (pfFullForm 1 e Λ one_pos hΛ).eval x } :=
      ⟨0, by rintro r ⟨x, _, rfl⟩; exact fullForm_eval_nonneg _ _ _ _ _ _ x⟩
    have hinf : E0_full 1 e Λ ≤ (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval uvec := by
      rw [E0_full, dite_eq_left ⟨one_pos, hΛ⟩, infSpectrum_pfFullHamiltonian_eq_formInf]
      exact csInf_le hbdd ⟨uvec, hu1, rfl⟩
    have hsc : (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval uvec =
        (‖(ψ : PFFullHilbert)‖⁻¹) ^ 2 * (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval ψ := by
      have hsm := (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval_smul c ψ
      simpa only [uvec, c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)] using hsm
    rw [hsc] at hinf
    have hmul := mul_le_mul_of_nonneg_right hinf (sq_nonneg ‖(ψ : PFFullHilbert)‖)
    have hinv : (‖(ψ : PFFullHilbert)‖⁻¹) ^ 2 *
        (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval ψ *
        ‖(ψ : PFFullHilbert)‖ ^ 2 =
        (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval ψ := by
      field_simp [hpos.ne']
    linarith

private lemma ir_trial_inner_kin_high_diff {σ Λ : ℝ} (e : ℝ)
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (μ : Fin 3)
    {u₁ u₂ : Vec3 → ℂ} (hu₁_cd : ContDiff ℝ ∞ u₁) (hu₁_cs : HasCompactSupport u₁)
    (hu₂_cd : ContDiff ℝ ∞ u₂) (hu₂_cs : HasCompactSupport u₂)
    (h₁ h₂ : (photonEnergyOp 3).toPMap.domain) :
    ⟪fullKinMap (sharpCutoffData Λ hΛ) (-e) μ
        ⟨expTerm u₁ hu₁_cd hu₁_cs (hiPhoton σ h₁), expTerm_mem_fullFormDomain hu₁_cd hu₁_cs _⟩,
      fullKinMap (sharpCutoffData Λ hΛ) (-e) μ
        ⟨expTerm u₂ hu₂_cd hu₂_cs (hiPhoton σ h₂), expTerm_mem_fullFormDomain hu₂_cd hu₂_cs _⟩⟫_ℂ =
    ⟪fullKinMap (irCutoffData σ Λ hσ hσΛ hΛ) (-e) μ
        ⟨expTerm u₁ hu₁_cd hu₁_cs (hiPhoton σ h₁), expTerm_mem_fullFormDomain hu₁_cd hu₁_cs _⟩,
      fullKinMap (irCutoffData σ Λ hσ hσΛ hΛ) (-e) μ
        ⟨expTerm u₂ hu₂_cd hu₂_cs (hiPhoton σ h₂), expTerm_mem_fullFormDomain hu₂_cd hu₂_cs _⟩⟫_ℂ +
    ((e ^ 2 * ‖couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) 0 μ‖ ^ 2 : ℝ) : ℂ) *
      ⟪expTerm u₁ hu₁_cd hu₁_cs (hiPhoton σ h₁), expTerm u₂ hu₂_cd hu₂_cs (hiPhoton σ h₂)⟫_ℂ := by
  let dIR := irCutoffData σ Λ hσ hσΛ hΛ
  let dLo := lowCutoffData σ Λ hσ hσΛ hΛ
  let φ₁ : Lp ℂ 2 (volume : Measure Vec3) :=
    (hu₁_cd.continuous.memLp_of_hasCompactSupport hu₁_cs).toLp u₁
  let φ₂ : Lp ℂ 2 (volume : Measure Vec3) :=
    (hu₂_cd.continuous.memLp_of_hasCompactSupport hu₂_cs).toLp u₂
  let hHi₁ := hiPhoton σ h₁
  let hHi₂ := hiPhoton σ h₂
  change ⟪fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨lpSmulVec φ₁ (expVec hHi₁.1), _⟩,
      fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨lpSmulVec φ₂ (expVec hHi₂.1), _⟩⟫_ℂ =
    ⟪fullKinMap dIR (-e) μ ⟨lpSmulVec φ₁ (expVec hHi₁.1), _⟩,
      fullKinMap dIR (-e) μ ⟨lpSmulVec φ₂ (expVec hHi₂.1), _⟩⟫_ℂ +
    ((e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 : ℝ) : ℂ) * ⟪lpSmulVec φ₁ (expVec hHi₁.1), lpSmulVec φ₂ (expVec hHi₂.1)⟫_ℂ
  rw [inner_fullKinMap_lpSmulVec_expVec (sharpCutoffData Λ hΛ) e μ hu₁_cd hu₁_cs hu₂_cd hu₂_cs hHi₁ hHi₂,
    inner_fullKinMap_lpSmulVec_expVec dIR e μ hu₁_cd hu₁_cs hu₂_cd hu₂_cs hHi₁ hHi₂]
  have hpair_l : ∀ x : Vec3,
      ⟪hHi₁.1, couplingVec (sharpCutoffData Λ hΛ) x μ⟫_ℂ =
        ⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ := fun x => by
    change ⟪(hiPhoton σ h₁).1, couplingVec (sharpCutoffData Λ hΛ) x μ⟫_ℂ =
      ⟪(hiPhoton σ h₁).1, couplingVec dIR x μ⟫_ℂ
    rw [hiPhoton_val, couplingVec_sharpCutoff_eq_ir_add_low σ Λ hσ hσΛ hΛ x μ, inner_add_right,
      inner_splitPhoton_true_couplingVec_low σ Λ hσ hσΛ hΛ h₁.1 x μ, add_zero]
  have hpair_r : ∀ x : Vec3,
      ⟪couplingVec (sharpCutoffData Λ hΛ) x μ, hHi₂.1⟫_ℂ =
        ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ := fun x => by
    rw [← inner_conj_symm]
    have h2 : ⟪hHi₂.1, couplingVec (sharpCutoffData Λ hΛ) x μ⟫_ℂ =
        ⟪hHi₂.1, couplingVec dIR x μ⟫_ℂ := by
      change ⟪(hiPhoton σ h₂).1, couplingVec (sharpCutoffData Λ hΛ) x μ⟫_ℂ =
        ⟪(hiPhoton σ h₂).1, couplingVec dIR x μ⟫_ℂ
      rw [hiPhoton_val, couplingVec_sharpCutoff_eq_ir_add_low σ Λ hσ hσΛ hΛ x μ, inner_add_right,
        inner_splitPhoton_true_couplingVec_low σ Λ hσ hσΛ hΛ h₂.1 x μ, add_zero]
    rw [h2, inner_conj_symm]
  have hnorm_w : ∀ x : Vec3,
      ‖couplingVec (sharpCutoffData Λ hΛ) x μ‖ ^ 2 =
        ‖couplingVec dIR x μ‖ ^ 2 + ‖couplingVec dLo 0 μ‖ ^ 2 := fun x => by
    rw [couplingVec_sharpCutoff_eq_ir_add_low σ Λ hσ hσΛ hΛ x μ,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
      inner_couplingVec_ir_low σ Λ hσ hσΛ hΛ x μ,
      ← inner_conj_symm (couplingVec dLo x μ) (couplingVec dIR x μ),
      inner_couplingVec_ir_low σ Λ hσ hσΛ hΛ x μ, map_zero, add_zero, zero_add, map_add]
    congr 1
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ),
      norm_couplingVec_eq_zero dLo x μ]
  simp_rw [hpair_l, hpair_r, hnorm_w]
  let d₁ : Vec3 → ℂ := fun x => (-Complex.I) * fderiv ℝ u₁ x (stdBasis μ)
  let d₂ : Vec3 → ℂ := fun x => (-Complex.I) * fderiv ℝ u₂ x (stdBasis μ)
  let mainFn : Vec3 → ℂ := fun x =>
    conj (d₁ x) * d₂ x +
    (e : ℂ) * conj (d₁ x) * u₂ x * (⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ + ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ) +
    (e : ℂ) * conj (u₁ x) * d₂ x * (⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ + ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ) +
    (e : ℂ) ^ 2 * conj (u₁ x) * u₂ x *
      ((2 : ℂ) * ⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ * ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ +
       ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ ^ 2 + ⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ ^ 2 +
       ((‖couplingVec dIR x μ‖ ^ 2 : ℝ) : ℂ))
  let extraFn : Vec3 → ℂ := fun x =>
    ((e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 : ℝ) : ℂ) * (conj (u₁ x) * u₂ x)
  have hint_extra : Integrable extraFn volume := by
    have hprod : Integrable (fun x : Vec3 => conj (u₁ x) * u₂ x) volume := by
      refine (L2.integrable_inner (𝕜 := ℂ) φ₁ φ₂).congr ?_
      filter_upwards [(hu₁_cd.continuous.memLp_of_hasCompactSupport hu₁_cs).coeFn_toLp,
        (hu₂_cd.continuous.memLp_of_hasCompactSupport hu₂_cs).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
    exact hprod.const_mul _
  have hint_main : Integrable mainFn volume := by
    have hne : ⟪expVec hHi₁.1, expVec hHi₂.1⟫_ℂ ≠ 0 := by
      rw [inner_expVec]; exact Complex.exp_ne_zero _
    have hint_L2 := (L2.integrable_inner (𝕜 := ℂ)
      (fullKinMap dIR (-e) μ ⟨lpSmulVec φ₁ (expVec hHi₁.1), lpSmulVec_expVec_mem_fullFormDomain hu₁_cd hu₁_cs hHi₁⟩)
      (fullKinMap dIR (-e) μ ⟨lpSmulVec φ₂ (expVec hHi₂.1), lpSmulVec_expVec_mem_fullFormDomain hu₂_cd hu₂_cs hHi₂⟩)).div_const
      (⟪expVec hHi₁.1, expVec hHi₂.1⟫_ℂ)
    refine hint_L2.congr ?_
    filter_upwards [fullKinMap_lpSmulVec_expVec_ae dIR e μ hu₁_cd hu₁_cs hHi₁,
      fullKinMap_lpSmulVec_expVec_ae dIR e μ hu₂_cd hu₂_cs hHi₂] with x hx1 hx2
    dsimp only [mainFn, d₁, d₂]
    rw [hx1, hx2, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_expVec_fieldOp_expVec,
      ← inner_conj_symm (fieldOp (couplingVec dIR x μ) ⟨expVec hHi₁.1, expVec_mem_fieldOp_domain _ _⟩) (expVec hHi₂.1),
      inner_expVec_fieldOp_expVec, inner_fieldOp_expVec_expVec]
    simp only [map_mul, map_add, Complex.conj_ofReal, inner_conj_symm]
    field_simp [hne]
    ring
  have hsplit_fn : (fun x : Vec3 =>
      conj (d₁ x) * d₂ x +
       (e : ℂ) * conj (d₁ x) * u₂ x * (⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ + ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ) +
       (e : ℂ) * conj (u₁ x) * d₂ x * (⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ + ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ) +
       (e : ℂ) ^ 2 * conj (u₁ x) * u₂ x *
         ((2 : ℂ) * ⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ * ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ +
          ⟪couplingVec dIR x μ, hHi₂.1⟫_ℂ ^ 2 + ⟪hHi₁.1, couplingVec dIR x μ⟫_ℂ ^ 2 +
          (((‖couplingVec dIR x μ‖ ^ 2 + ‖couplingVec dLo 0 μ‖ ^ 2 : ℝ)) : ℂ))) =
      fun x => mainFn x + extraFn x := by
    ext x; dsimp only [mainFn, extraFn]; push_cast; ring
  have hint_eq : ∫ x : Vec3, (mainFn x + extraFn x) =
      (∫ x : Vec3, mainFn x) + ((e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 : ℝ) : ℂ) * ⟪φ₁, φ₂⟫_ℂ := by
    rw [integral_add hint_main hint_extra]
    congr 1
    dsimp only [extraFn]
    rw [integral_const_mul]
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hu₁_cd.continuous.memLp_of_hasCompactSupport hu₁_cs).coeFn_toLp,
      (hu₂_cd.continuous.memLp_of_hasCompactSupport hu₂_cs).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  change (∫ x : Vec3, _) * ⟪expVec hHi₁.1, expVec hHi₂.1⟫_ℂ = _
  rw [hsplit_fn, hint_eq, add_mul, mul_assoc, inner_lpSmulVec]

private lemma ir_trial_high_slice_kin_eq {σ Λ : ℝ} (e : ℝ)
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (μ : Fin 3)
    {N : ℕ} (u : Fin N → Vec3 → ℂ) (h : Fin N → (photonEnergyOp 3).toPMap.domain)
    (hu_cd : ∀ a, ContDiff ℝ ∞ (u a)) (hu_cs : ∀ a, HasCompactSupport (u a))
    (c : Fin N → ℂ)
    {ψ : PFFullHilbert}
    (hψ_eq : ψ = ∑ a : Fin N, c a • expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)))
    (hdom : ψ ∈ fullFormDomain 3) :
    ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨ψ, hdom⟩‖ ^ 2 =
      ‖fullKinMap (irCutoffData σ Λ hσ hσΛ hΛ) (-e) μ ⟨ψ, hdom⟩‖ ^ 2 +
        e ^ 2 * ‖couplingVec (lowCutoffData σ Λ hσ hσΛ hΛ) 0 μ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  let dIR := irCutoffData σ Λ hσ hσΛ hΛ
  let dLo := lowCutoffData σ Λ hσ hσΛ hΛ
  let vSh : Fin N → PFFullHilbert := fun a =>
    fullKinMap (sharpCutoffData Λ hΛ) (-e) μ
      ⟨expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)),
        expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩
  let vIr : Fin N → PFFullHilbert := fun a =>
    fullKinMap dIR (-e) μ
      ⟨expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)),
        expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩
  let w : Fin N → PFFullHilbert := fun a =>
    expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a))
  have hK_sh : fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨ψ, hdom⟩ =
      ∑ a : Fin N, c a • vSh a := by
    have hsub : (⟨ψ, hdom⟩ : fullFormDomain 3) =
        ∑ a : Fin N, c a • (⟨w a, expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩ :
          fullFormDomain 3) := by
      apply Subtype.ext; simpa [w] using hψ_eq
    rw [hsub, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hK_ir : fullKinMap dIR (-e) μ ⟨ψ, hdom⟩ = ∑ a : Fin N, c a • vIr a := by
    have hsub : (⟨ψ, hdom⟩ : fullFormDomain 3) =
        ∑ a : Fin N, c a • (⟨w a, expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩ :
          fullFormDomain 3) := by
      apply Subtype.ext; simpa [w] using hψ_eq
    rw [hsub, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hdiff : ∀ a b : Fin N,
      ⟪vSh a, vSh b⟫_ℂ =
        ⟪vIr a, vIr b⟫_ℂ + ((e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 : ℝ) : ℂ) * ⟪w a, w b⟫_ℂ := fun a b =>
    ir_trial_inner_kin_high_diff e hσ hσΛ hΛ μ (hu_cd a) (hu_cs a) (hu_cd b) (hu_cs b) (h a) (h b)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨ψ, hdom⟩),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (fullKinMap dIR (-e) μ ⟨ψ, hdom⟩),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) ψ, hK_sh, hK_ir]
  simp only [RCLike.re_to_complex]
  have hre_id :
      ⟪∑ a : Fin N, c a • vSh a, ∑ b : Fin N, c b • vSh b⟫_ℂ =
      ⟪∑ a : Fin N, c a • vIr a, ∑ b : Fin N, c b • vIr b⟫_ℂ +
      ((e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 : ℝ) : ℂ) * ⟪ψ, ψ⟫_ℂ := by
    have hψ_w : ψ = ∑ a : Fin N, c a • w a := hψ_eq
    rw [hψ_w, sum_inner, sum_inner, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum, inner_sum, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hdiff a b]
    ring
  rw [hre_id, Complex.add_re, Complex.re_ofReal_mul]

private lemma ir_trial_high_slice_eq {σ Λ : ℝ} (e : ℝ)
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    {N : ℕ} (u : Fin N → Vec3 → ℂ) (h : Fin N → (photonEnergyOp 3).toPMap.domain)
    (hu_cd : ∀ a, ContDiff ℝ ∞ (u a)) (hu_cs : ∀ a, HasCompactSupport (u a))
    (c : Fin N → ℂ)
    {ψ : PFFullHilbert}
    (hψ_eq : ψ = ∑ a : Fin N, c a • expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)))
    (hdom_sh : ψ ∈ (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).domain)
    (hdom_ir : ψ ∈ (fullForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos).domain) :
    (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval ⟨ψ, hdom_sh⟩ =
      (fullForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos).eval ⟨ψ, hdom_ir⟩ +
        (e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2)) * ‖ψ‖ ^ 2 := by
  let dIR := irCutoffData σ Λ hσ hσΛ hΛ
  let dLo := lowCutoffData σ Λ hσ hσΛ hΛ
  have hdom : ψ ∈ fullFormDomain 3 := (fullForm_domain_eq dIR 1 (-e) 1 one_pos one_pos) ▸ hdom_ir
  have hev1 : (fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).eval ⟨ψ, hdom_sh⟩ =
      (1 / 2 : ℝ) * (∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨ψ, hdom⟩‖ ^ 2) +
        ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨ψ, hdom.2⟩ := by
    simpa only [one_pow, one_mul] using fullForm_eval (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos ⟨ψ, hdom_sh⟩
  have hev2 : (fullForm dIR 1 (-e) 1 one_pos one_pos).eval ⟨ψ, hdom_ir⟩ =
      (1 / 2 : ℝ) * (∑ μ : Fin 3, ‖fullKinMap dIR (-e) μ ⟨ψ, hdom⟩‖ ^ 2) +
        ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨ψ, hdom.2⟩ := by
    simpa only [one_pow, one_mul] using fullForm_eval dIR 1 (-e) 1 one_pos one_pos ⟨ψ, hdom_ir⟩
  rw [hev1, hev2]
  have hsum_kin : ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨ψ, hdom⟩‖ ^ 2 =
      (∑ μ : Fin 3, ‖fullKinMap dIR (-e) μ ⟨ψ, hdom⟩‖ ^ 2) +
        e ^ 2 * (σ ^ 2 / (4 * Real.pi ^ 2)) * ‖ψ‖ ^ 2 := by
    calc ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨ψ, hdom⟩‖ ^ 2
        = ∑ μ : Fin 3, (‖fullKinMap dIR (-e) μ ⟨ψ, hdom⟩‖ ^ 2 +
            e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 * ‖ψ‖ ^ 2) :=
          Finset.sum_congr rfl fun μ _ =>
            ir_trial_high_slice_kin_eq e hσ hσΛ hΛ μ u h hu_cd hu_cs c hψ_eq hdom
      _ = (∑ μ : Fin 3, ‖fullKinMap dIR (-e) μ ⟨ψ, hdom⟩‖ ^ 2) +
            ∑ μ : Fin 3, e ^ 2 * ‖couplingVec dLo 0 μ‖ ^ 2 * ‖ψ‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = (∑ μ : Fin 3, ‖fullKinMap dIR (-e) μ ⟨ψ, hdom⟩‖ ^ 2) +
            e ^ 2 * (∑ μ : Fin 3, ‖couplingVec dLo 0 μ‖ ^ 2) * ‖ψ‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (∑ μ : Fin 3, ‖fullKinMap dIR (-e) μ ⟨ψ, hdom⟩‖ ^ 2) +
            e ^ 2 * (σ ^ 2 / (4 * Real.pi ^ 2)) * ‖ψ‖ ^ 2 := by
          rw [sum_norm_sq_couplingVec_low σ Λ hσ hσΛ hΛ 0]
  rw [hsum_kin]
  have hpi := Real.pi_pos
  have hconst : (1 / 2 : ℝ) * (e ^ 2 * (σ ^ 2 / (4 * Real.pi ^ 2)) * ‖ψ‖ ^ 2) =
      (e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2)) * ‖ψ‖ ^ 2 := by
    field_simp [hpi.ne']; ring
  linarith

private lemma ir_trial_Hf_sum_le (σ : ℝ)
    {N M : ℕ} (u : Fin N → Vec3 → ℂ) (h : Fin N → (photonEnergyOp 3).toPMap.domain)
    (hu_cd : ∀ a, ContDiff ℝ ∞ (u a)) (hu_cs : ∀ a, HasCompactSupport (u a))
    (coeff : Fin M → Fin N → ℂ)
    (hparseval_lo : ∀ a b : Fin N,
      ∑ j : Fin M, conj (coeff j a) * coeff j b =
        ⟪expVec (loPhoton σ (h a)).1, expVec (loPhoton σ (h b)).1⟫_ℂ)
    {Φ : PFFullHilbert}
    (hΦ_eq : Φ = ∑ a : Fin N, expTerm (u a) (hu_cd a) (hu_cs a) (h a))
    (hΦ_dom : Φ ∈ ((HfTensor 3).form (HfTensor_bddBelow 3)).domain)
    (Φslice : Fin M → PFFullHilbert)
    (hΦslice_eq : ∀ j, Φslice j = ∑ a : Fin N, coeff j a • expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)))
    (hΦslice_dom : ∀ j, Φslice j ∈ ((HfTensor 3).form (HfTensor_bddBelow 3)).domain) :
    ∑ j : Fin M, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φslice j, hΦslice_dom j⟩ ≤
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φ, hΦ_dom⟩ := by
  let φ : Fin N → Lp ℂ 2 (volume : Measure Vec3) := fun a =>
    ((hu_cd a).continuous.memLp_of_hasCompactSupport (hu_cs a)).toLp (u a)
  let tFull : Fin N → PFFullHilbert := fun a => expTerm (u a) (hu_cd a) (hu_cs a) (h a)
  let tHi : Fin N → PFFullHilbert := fun a => expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a))
  have htermFull_Hf : ∀ a, tFull a ∈ (HfTensor 3).toPMap.domain := fun a =>
    (liftConstOp_apply_lpSmulVec (Hf 3) (φ a) ⟨expVec (h a).1, expVec_mem_dGamma (photonEnergyOp 3) (h a)⟩).1
  have htermHi_Hf : ∀ a, tHi a ∈ (HfTensor 3).toPMap.domain := fun a =>
    (liftConstOp_apply_lpSmulVec (Hf 3) (φ a) ⟨expVec (hiPhoton σ (h a)).1, expVec_mem_dGamma (photonEnergyOp 3) (hiPhoton σ (h a))⟩).1
  have hPhi_Hf : Φ ∈ (HfTensor 3).toPMap.domain := by
    rw [hΦ_eq]; exact (HfTensor 3).toPMap.domain.sum_mem fun a _ => htermFull_Hf a
  have hslice_Hf : ∀ j, Φslice j ∈ (HfTensor 3).toPMap.domain := fun j => by
    rw [hΦslice_eq j]; exact (HfTensor 3).toPMap.domain.sum_mem fun a _ => (HfTensor 3).toPMap.domain.smul_mem _ (htermHi_Hf a)
  have heval_Phi : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φ, hΦ_dom⟩ =
      (∑ a : Fin N, ∑ b : Fin N,
        ⟪φ a, φ b⟫_ℂ * ⟪(h a).1, (photonEnergyOp 3).toPMap (h b)⟫_ℂ *
          ⟪expVec (h a).1, expVec (h b).1⟫_ℂ).re := by
    rw [SelfAdjointOperator.form_eval_domain (HfTensor 3) (HfTensor_bddBelow 3) ⟨Φ, hPhi_Hf⟩]
    congr 1
    have hsub : (⟨Φ, hPhi_Hf⟩ : (HfTensor 3).toPMap.domain) =
        ∑ a : Fin N, (⟨tFull a, htermFull_Hf a⟩ : (HfTensor 3).toPMap.domain) := by
      apply Subtype.ext; simpa [tFull] using hΦ_eq
    have hmap : (HfTensor 3).toPMap ⟨Φ, hPhi_Hf⟩ =
        ∑ a : Fin N, (HfTensor 3).toPMap ⟨tFull a, htermFull_Hf a⟩ := by
      rw [hsub]; exact map_sum (HfTensor 3).toPMap.toFun _ _
    change ⟪Φ, (HfTensor 3).toPMap ⟨Φ, hPhi_Hf⟩⟫_ℂ = _
    rw [hmap, hΦ_eq, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact inner_HfTensor_expTerm (hu_cd a) (hu_cs a) (hu_cd b) (hu_cs b) (h a) (h b) (htermFull_Hf b)
  have heval_slice : ∀ j : Fin M,
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φslice j, hΦslice_dom j⟩ =
      (∑ a : Fin N, ∑ b : Fin N,
        conj (coeff j a) * coeff j b *
          (⟪φ a, φ b⟫_ℂ * ⟪(hiPhoton σ (h a)).1, (photonEnergyOp 3).toPMap (hiPhoton σ (h b))⟫_ℂ *
            ⟪expVec (hiPhoton σ (h a)).1, expVec (hiPhoton σ (h b)).1⟫_ℂ)).re := fun j => by
    rw [SelfAdjointOperator.form_eval_domain (HfTensor 3) (HfTensor_bddBelow 3) ⟨Φslice j, hslice_Hf j⟩]
    congr 1
    have hsub : (⟨Φslice j, hslice_Hf j⟩ : (HfTensor 3).toPMap.domain) =
        ∑ a : Fin N, coeff j a • (⟨tHi a, htermHi_Hf a⟩ : (HfTensor 3).toPMap.domain) := by
      apply Subtype.ext; simpa [tHi] using hΦslice_eq j
    have hmap : (HfTensor 3).toPMap ⟨Φslice j, hslice_Hf j⟩ =
        ∑ a : Fin N, coeff j a • (HfTensor 3).toPMap ⟨tHi a, htermHi_Hf a⟩ := by
      rw [hsub]
      change (HfTensor 3).toPMap.toFun (∑ a : Fin N, coeff j a • (⟨tHi a, htermHi_Hf a⟩ : (HfTensor 3).toPMap.domain)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul (HfTensor 3).toPMap.toFun _ _
    change ⟪Φslice j, (HfTensor 3).toPMap ⟨Φslice j, hslice_Hf j⟩⟫_ℂ = _
    rw [hmap, hΦslice_eq j, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right,
      inner_HfTensor_expTerm (hu_cd a) (hu_cs a) (hu_cd b) (hu_cs b)
        (hiPhoton σ (h a)) (hiPhoton σ (h b)) (htermHi_Hf b)]
    ring
  have hsum_slice : ∑ j : Fin M, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φslice j, hΦslice_dom j⟩ =
      (∑ a : Fin N, ∑ b : Fin N,
        ⟪φ a, φ b⟫_ℂ * ⟪(hiPhoton σ (h a)).1, (photonEnergyOp 3).toPMap (hiPhoton σ (h b))⟫_ℂ *
          ⟪expVec (h a).1, expVec (h b).1⟫_ℂ).re := by
    simp_rw [heval_slice, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hparseval_lo a b, inner_expVec_split σ (h a).1 (h b).1,
      hiPhoton_val, hiPhoton_val, loPhoton_val, loPhoton_val]
    ring
  let WHi : Submodule ℂ PFFockSpace :=
    Submodule.span ℂ (Set.range fun a : Fin N => expVec (hiPhoton σ (h a)).1)
  have hWHi_fd : FiniteDimensional ℂ WHi :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let ξ := stdOrthonormalBasis ℂ WHi
  let K := Module.finrank ℂ WHi
  let cHi : Fin K → Fin N → ℂ := fun r a => ⟪(ξ r : PFFockSpace), expVec (hiPhoton σ (h a)).1⟫_ℂ
  have hparseval_hi : ∀ a b : Fin N,
      ∑ r : Fin K, conj (cHi r a) * cHi r b =
        ⟪expVec (hiPhoton σ (h a)).1, expVec (hiPhoton σ (h b)).1⟫_ℂ := fun a b => by
    have ha : expVec (hiPhoton σ (h a)).1 ∈ WHi := Submodule.subset_span ⟨a, rfl⟩
    have hb : expVec (hiPhoton σ (h b)).1 ∈ WHi := Submodule.subset_span ⟨b, rfl⟩
    have h1 := ξ.sum_inner_mul_inner ⟨expVec (hiPhoton σ (h a)).1, ha⟩ ⟨expVec (hiPhoton σ (h b)).1, hb⟩
    change ∑ r : Fin K, ⟪expVec (hiPhoton σ (h a)).1, (ξ r : PFFockSpace)⟫_ℂ *
        ⟪(ξ r : PFFockSpace), expVec (hiPhoton σ (h b)).1⟫_ℂ =
      ⟪expVec (hiPhoton σ (h a)).1, expVec (hiPhoton σ (h b)).1⟫_ℂ at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_conj_symm]
  let tLo : Fin N → PFFullHilbert := fun a => expTerm (u a) (hu_cd a) (hu_cs a) (loPhoton σ (h a))
  have htermLo_Hf : ∀ a, tLo a ∈ (HfTensor 3).toPMap.domain := fun a =>
    (liftConstOp_apply_lpSmulVec (Hf 3) (φ a) ⟨expVec (loPhoton σ (h a)).1, expVec_mem_dGamma (photonEnergyOp 3) (loPhoton σ (h a))⟩).1
  let Ψlo : Fin K → PFFullHilbert := fun r => ∑ a : Fin N, cHi r a • tLo a
  have hΨlo_Hf : ∀ r, Ψlo r ∈ (HfTensor 3).toPMap.domain := fun r =>
    (HfTensor 3).toPMap.domain.sum_mem fun a _ => (HfTensor 3).toPMap.domain.smul_mem _ (htermLo_Hf a)
  have hdiff_eq :
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φ, hΦ_dom⟩ -
        ∑ j : Fin M, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φslice j, hΦslice_dom j⟩ =
      ∑ r : Fin K, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨Ψlo r, ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain (hΨlo_Hf r)⟩ := by
    have heval_lo : ∀ r : Fin K,
        ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
          ⟨Ψlo r, ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain (hΨlo_Hf r)⟩ =
        (∑ a : Fin N, ∑ b : Fin N,
          conj (cHi r a) * cHi r b *
            (⟪φ a, φ b⟫_ℂ * ⟪(loPhoton σ (h a)).1, (photonEnergyOp 3).toPMap (loPhoton σ (h b))⟫_ℂ *
              ⟪expVec (loPhoton σ (h a)).1, expVec (loPhoton σ (h b)).1⟫_ℂ)).re := fun r => by
      rw [SelfAdjointOperator.form_eval_domain (HfTensor 3) (HfTensor_bddBelow 3) ⟨Ψlo r, hΨlo_Hf r⟩]
      congr 1
      have hsub : (⟨Ψlo r, hΨlo_Hf r⟩ : (HfTensor 3).toPMap.domain) =
          ∑ a : Fin N, cHi r a • (⟨tLo a, htermLo_Hf a⟩ : (HfTensor 3).toPMap.domain) := by
        apply Subtype.ext; simp [Ψlo]
      have hmap : (HfTensor 3).toPMap ⟨Ψlo r, hΨlo_Hf r⟩ =
          ∑ a : Fin N, cHi r a • (HfTensor 3).toPMap ⟨tLo a, htermLo_Hf a⟩ := by
        rw [hsub]
        change (HfTensor 3).toPMap.toFun (∑ a : Fin N, cHi r a • (⟨tLo a, htermLo_Hf a⟩ : (HfTensor 3).toPMap.domain)) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => map_smul (HfTensor 3).toPMap.toFun _ _
      change ⟪Ψlo r, (HfTensor 3).toPMap ⟨Ψlo r, hΨlo_Hf r⟩⟫_ℂ = _
      rw [hmap]
      dsimp only [Ψlo]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right,
        inner_HfTensor_expTerm (hu_cd a) (hu_cs a) (hu_cd b) (hu_cs b)
          (loPhoton σ (h a)) (loPhoton σ (h b)) (htermLo_Hf b)]
      ring
    have hsum_lo : ∑ r : Fin K, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
          ⟨Ψlo r, ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain (hΨlo_Hf r)⟩ =
        (∑ a : Fin N, ∑ b : Fin N,
          ⟪φ a, φ b⟫_ℂ * ⟪(loPhoton σ (h a)).1, (photonEnergyOp 3).toPMap (loPhoton σ (h b))⟫_ℂ *
            ⟪expVec (h a).1, expVec (h b).1⟫_ℂ).re := by
      simp_rw [heval_lo, ← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, hparseval_hi a b, inner_expVec_split σ (h a).1 (h b).1,
        hiPhoton_val, hiPhoton_val, loPhoton_val, loPhoton_val]
      ring
    rw [heval_Phi, hsum_slice, hsum_lo, ← Complex.sub_re]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hω_split : ⟪(h a).1, (photonEnergyOp 3).toPMap (h b)⟫_ℂ =
        ⟪(hiPhoton σ (h a)).1, (photonEnergyOp 3).toPMap (hiPhoton σ (h b))⟫_ℂ +
        ⟪(loPhoton σ (h a)).1, (photonEnergyOp 3).toPMap (loPhoton σ (h b))⟫_ℂ := by
      conv_lhs => rw [splitPhoton_add σ (h a).1, photonEnergyOp_split_add σ (h b)]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_splitPhoton_photonEnergyOp_false σ (h a) (h b),
        inner_splitPhoton_false_photonEnergyOp_true σ (h a) (h b), add_zero, zero_add]
      rfl
    rw [hω_split]
    ring
  have hnn : 0 ≤ ∑ r : Fin K, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
      ⟨Ψlo r, ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain (hΨlo_Hf r)⟩ := by
    refine Finset.sum_nonneg fun r _ => ?_
    have h0 := (HfTensor 3).form_eval_nonneg (HfTensor_isSemiboundedBelow_zero 3)
      ⟨Ψlo r, ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain (hΨlo_Hf r)⟩
    simpa only [zero_mul] using h0
  linarith

private lemma ir_trial_kin_sum (dIR : CouplingData 3) (e σ : ℝ) (μ : Fin 3)
    (hlo_orth : ∀ (f : PFPhotonSpace) (x : Vec3),
      ⟪splitPhoton σ false f, couplingVec dIR x μ⟫_ℂ = 0)
    {N M : ℕ} (u : Fin N → Vec3 → ℂ) (h : Fin N → (photonEnergyOp 3).toPMap.domain)
    (hu_cd : ∀ a, ContDiff ℝ ∞ (u a)) (hu_cs : ∀ a, HasCompactSupport (u a))
    (coeff : Fin M → Fin N → ℂ)
    (hparseval_lo : ∀ a b : Fin N,
      ∑ j : Fin M, conj (coeff j a) * coeff j b =
        ⟪expVec (loPhoton σ (h a)).1, expVec (loPhoton σ (h b)).1⟫_ℂ)
    {Φ : PFFullHilbert}
    (hΦ_eq : Φ = ∑ a : Fin N, expTerm (u a) (hu_cd a) (hu_cs a) (h a))
    (hΦ_dom : Φ ∈ fullFormDomain 3)
    (Φslice : Fin M → PFFullHilbert)
    (hΦslice_eq : ∀ j, Φslice j = ∑ a : Fin N, coeff j a • expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)))
    (hΦslice_dom : ∀ j, Φslice j ∈ fullFormDomain 3) :
    ∑ j : Fin M, ‖fullKinMap dIR (-e) μ ⟨Φslice j, hΦslice_dom j⟩‖ ^ 2 =
      ‖fullKinMap dIR (-e) μ ⟨Φ, hΦ_dom⟩‖ ^ 2 := by
  let vHi : Fin N → PFFullHilbert := fun a =>
    fullKinMap dIR (-e) μ
      ⟨expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)),
        expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩
  let vFull : Fin N → PFFullHilbert := fun a =>
    fullKinMap dIR (-e) μ
      ⟨expTerm (u a) (hu_cd a) (hu_cs a) (h a),
        expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩
  have hK_slice : ∀ j : Fin M,
      fullKinMap dIR (-e) μ ⟨Φslice j, hΦslice_dom j⟩ = ∑ a : Fin N, coeff j a • vHi a := fun j => by
    have hsub : (⟨Φslice j, hΦslice_dom j⟩ : fullFormDomain 3) =
        ∑ a : Fin N, coeff j a • (⟨expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)),
          expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩ : fullFormDomain 3) := by
      apply Subtype.ext; simpa using hΦslice_eq j
    rw [hsub, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hK_Phi : fullKinMap dIR (-e) μ ⟨Φ, hΦ_dom⟩ = ∑ a : Fin N, vFull a := by
    have hsub : (⟨Φ, hΦ_dom⟩ : fullFormDomain 3) =
        ∑ a : Fin N, (⟨expTerm (u a) (hu_cd a) (hu_cs a) (h a),
          expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _⟩ : fullFormDomain 3) := by
      apply Subtype.ext; simpa using hΦ_eq
    rw [hsub, map_sum]
  have hterm_fac : ∀ a b : Fin N,
      ⟪vFull a, vFull b⟫_ℂ =
        ⟪vHi a, vHi b⟫_ℂ * ⟪expVec (loPhoton σ (h a)).1, expVec (loPhoton σ (h b)).1⟫_ℂ := fun a b => by
    change ⟪fullKinMap dIR (-e) μ ⟨lpSmulVec _ (expVec (h a).1), _⟩,
        fullKinMap dIR (-e) μ ⟨lpSmulVec _ (expVec (h b).1), _⟩⟫_ℂ =
      ⟪fullKinMap dIR (-e) μ ⟨lpSmulVec _ (expVec (hiPhoton σ (h a)).1), _⟩,
        fullKinMap dIR (-e) μ ⟨lpSmulVec _ (expVec (hiPhoton σ (h b)).1), _⟩⟫_ℂ * _
    rw [inner_fullKinMap_lpSmulVec_expVec dIR e μ (hu_cd a) (hu_cs a) (hu_cd b) (hu_cs b) (h a) (h b),
      inner_fullKinMap_lpSmulVec_expVec dIR e μ (hu_cd a) (hu_cs a) (hu_cd b) (hu_cs b)
        (hiPhoton σ (h a)) (hiPhoton σ (h b)),
      inner_expVec_split σ (h a).1 (h b).1]
    have hpair_l : ∀ (a' : Fin N) (x : Vec3),
        ⟪(h a').1, couplingVec dIR x μ⟫_ℂ = ⟪(hiPhoton σ (h a')).1, couplingVec dIR x μ⟫_ℂ := fun a' x => by
      conv_lhs => rw [splitPhoton_add σ (h a').1]
      rw [inner_add_left, hlo_orth (h a').1 x, add_zero, hiPhoton_val]
    have hpair_r : ∀ (b' : Fin N) (x : Vec3),
        ⟪couplingVec dIR x μ, (h b').1⟫_ℂ = ⟪couplingVec dIR x μ, (hiPhoton σ (h b')).1⟫_ℂ := fun b' x => by
      rw [← inner_conj_symm, hpair_l b' x, inner_conj_symm]
    simp_rw [hpair_l, hpair_r, hiPhoton_val, loPhoton_val]
    ring
  have h1 : ∀ j : Fin M, ‖fullKinMap dIR (-e) μ ⟨Φslice j, hΦslice_dom j⟩‖ ^ 2 =
      (∑ a : Fin N, ∑ b : Fin N, conj (coeff j a) * coeff j b * ⟪vHi a, vHi b⟫_ℂ).re := fun j => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hK_slice j, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right]; ring
  simp_rw [h1, ← Complex.re_sum]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hK_Phi, sum_inner]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, hparseval_lo a b, hterm_fac a b]
  ring

private lemma ir_trial_core_bound {σ Λ : ℝ} (e : ℝ)
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ)
    (Φ : ((fullForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos).domRestrict
      (tensorCore 3 expVecCore)).domain) :
    (E0_full 1 e Λ - e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2)) * ‖(Φ : PFFullHilbert)‖ ^ 2 ≤
      ((fullForm (irCutoffData σ Λ hσ hσΛ hΛ) 1 (-e) 1 one_pos one_pos).domRestrict
        (tensorCore 3 expVecCore)).eval Φ := by
  let dIR := irCutoffData σ Λ hσ hσΛ hΛ
  let qIR := fullForm dIR 1 (-e) 1 one_pos one_pos
  let qFull := fullForm (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos
  obtain ⟨N, u, h, hu_cd, hu_cs, hΦ_eq⟩ := exists_fin_smooth_expVec_rep Φ.2.1
  let WLo : Submodule ℂ PFFockSpace :=
    Submodule.span ℂ (Set.range fun a : Fin N => expVec (loPhoton σ (h a)).1)
  have hWLo_fd : FiniteDimensional ℂ WLo :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let η := stdOrthonormalBasis ℂ WLo
  let M := Module.finrank ℂ WLo
  let coeff : Fin M → Fin N → ℂ := fun j a => ⟪(η j : PFFockSpace), expVec (loPhoton σ (h a)).1⟫_ℂ
  have hparseval_lo : ∀ a b : Fin N,
      ∑ j : Fin M, conj (coeff j a) * coeff j b =
        ⟪expVec (loPhoton σ (h a)).1, expVec (loPhoton σ (h b)).1⟫_ℂ := fun a b => by
    have ha : expVec (loPhoton σ (h a)).1 ∈ WLo := Submodule.subset_span ⟨a, rfl⟩
    have hb : expVec (loPhoton σ (h b)).1 ∈ WLo := Submodule.subset_span ⟨b, rfl⟩
    have h1 := η.sum_inner_mul_inner ⟨expVec (loPhoton σ (h a)).1, ha⟩ ⟨expVec (loPhoton σ (h b)).1, hb⟩
    change ∑ j : Fin M, ⟪expVec (loPhoton σ (h a)).1, (η j : PFFockSpace)⟫_ℂ *
        ⟪(η j : PFFockSpace), expVec (loPhoton σ (h b)).1⟫_ℂ =
      ⟪expVec (loPhoton σ (h a)).1, expVec (loPhoton σ (h b)).1⟫_ℂ at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_conj_symm]
  let Φslice : Fin M → PFFullHilbert := fun j =>
    ∑ a : Fin N, coeff j a • expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a))
  have hΦslice_dom : ∀ j, Φslice j ∈ fullFormDomain 3 := fun j =>
    (fullFormDomain 3).sum_mem fun a _ =>
      (fullFormDomain 3).smul_mem _ (expTerm_mem_fullFormDomain (hu_cd a) (hu_cs a) _)
  have hΦ_dom : Φ.1 ∈ fullFormDomain 3 := (fullForm_domain_eq dIR 1 (-e) 1 one_pos one_pos) ▸ Φ.2.2
  have hnorm_sum : ∑ j : Fin M, ‖Φslice j‖ ^ 2 = ‖(Φ : PFFullHilbert)‖ ^ 2 := by
    have h1 : ∀ j : Fin M, (‖Φslice j‖ ^ 2 : ℝ) =
        (∑ a : Fin N, ∑ b : Fin N,
          conj (coeff j a) * coeff j b *
            ⟪expTerm (u a) (hu_cd a) (hu_cs a) (hiPhoton σ (h a)),
              expTerm (u b) (hu_cd b) (hu_cs b) (hiPhoton σ (h b))⟫_ℂ).re := fun j => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
      dsimp only [Φslice]
      rw [sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; ring
    simp_rw [h1, ← Complex.re_sum]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hΦ_eq, sum_inner]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hparseval_lo a b]
    dsimp only [expTerm]
    rw [inner_lpSmulVec, inner_lpSmulVec, inner_expVec_split σ (h a).1 (h b).1,
      hiPhoton_val, hiPhoton_val, loPhoton_val, loPhoton_val]
    ring
  have hkin_sum : ∀ μ : Fin 3,
      ∑ j : Fin M, ‖fullKinMap dIR (-e) μ ⟨Φslice j, hΦslice_dom j⟩‖ ^ 2 =
        ‖fullKinMap dIR (-e) μ ⟨Φ.1, hΦ_dom⟩‖ ^ 2 := fun μ =>
    ir_trial_kin_sum dIR e σ μ
      (fun f x => inner_splitPhoton_false_couplingVec_ir σ Λ hσ hσΛ hΛ f x μ)
      u h hu_cd hu_cs coeff hparseval_lo hΦ_eq hΦ_dom Φslice (fun _ => rfl) hΦslice_dom
  have hHf_sum :
      ∑ j : Fin M, ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φslice j, (hΦslice_dom j).2⟩ ≤
        ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φ.1, hΦ_dom.2⟩ :=
    ir_trial_Hf_sum_le σ u h hu_cd hu_cs coeff hparseval_lo hΦ_eq hΦ_dom.2 Φslice (fun _ => rfl)
      (fun j => (hΦslice_dom j).2)
  have hslice_lb : ∀ j : Fin M,
      (E0_full 1 e Λ - e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2)) * ‖Φslice j‖ ^ 2 ≤
        qIR.eval ⟨Φslice j, (fullForm_domain_eq dIR 1 (-e) 1 one_pos one_pos).symm ▸ hΦslice_dom j⟩ := fun j => by
    have hdom_sh : Φslice j ∈ qFull.domain :=
      (fullForm_domain_eq (sharpCutoffData Λ hΛ) 1 (-e) 1 one_pos one_pos).symm ▸ hΦslice_dom j
    have hdom_ir : Φslice j ∈ qIR.domain :=
      (fullForm_domain_eq dIR 1 (-e) 1 one_pos one_pos).symm ▸ hΦslice_dom j
    have hE0 := E0_full_mul_norm_sq_le e hΛ ⟨Φslice j, hdom_sh⟩
    have heq := ir_trial_high_slice_eq e hσ hσΛ hΛ u h hu_cd hu_cs (coeff j) rfl hdom_sh hdom_ir
    linarith
  have hsum_lb := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hslice_lb j
  rw [← Finset.mul_sum, hnorm_sum] at hsum_lb
  refine hsum_lb.trans ?_
  change ∑ j : Fin M, (fullForm dIR 1 (-e) 1 one_pos one_pos).eval _ ≤
    (fullForm dIR 1 (-e) 1 one_pos one_pos).eval ⟨Φ.1, Φ.2.2⟩
  have hev_phi := fullForm_eval dIR 1 (-e) 1 one_pos one_pos ⟨Φ.1, Φ.2.2⟩
  have hev_sl : ∀ j : Fin M,
      (fullForm dIR 1 (-e) 1 one_pos one_pos).eval
        ⟨Φslice j, (fullForm_domain_eq dIR 1 (-e) 1 one_pos one_pos).symm ▸ hΦslice_dom j⟩ =
      (1 / 2 : ℝ) * (∑ μ : Fin 3, ‖fullKinMap dIR (-e) μ ⟨Φslice j, hΦslice_dom j⟩‖ ^ 2) +
        ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φslice j, (hΦslice_dom j).2⟩ := fun j => by
    simpa only [one_pow, one_mul] using fullForm_eval dIR 1 (-e) 1 one_pos one_pos
      ⟨Φslice j, (fullForm_domain_eq dIR 1 (-e) 1 one_pos one_pos).symm ▸ hΦslice_dom j⟩
  rw [hev_phi]
  simp_rw [hev_sl, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hkin_sum]
  linarith [hHf_sum]

/-- **Paper I, Remark 9.2 (`rem:BHF`) — IR-cutoff trial-state energy bound**:
For every `e : ℝ`, `Λ > 0`, and `0 ≤ σ ≤ Λ`,
`E0_full 1 e Λ ≤ E0_IR σ Λ e + e² σ² / (8 π²)`. -/
theorem paperI_remark_9_2_BHF_ir_trial {σ Λ : ℝ} (e : ℝ)
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) :
    E0_full 1 e Λ ≤ E0_IR σ Λ e hσ hσΛ hΛ + e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2) := by
  let dIR := irCutoffData σ Λ hσ hσΛ hΛ
  let qIR := fullForm dIR 1 (-e) 1 one_pos one_pos
  have hEIR : E0_IR σ Λ e hσ hσΛ hΛ = (qIR.domRestrict (tensorCore 3 expVecCore)).formInf := by
    unfold E0_IR pfIRFullHamiltonian
    rw [infSpectrum_fullHamiltonian_eq_formInf]
    have hcore := fullForm_hasFormCore_expVec dIR 1 (-e) 1 one_pos one_pos
    have hdom_d : Dense (qIR.domain : Set PFFullHilbert) := by
      dsimp only [qIR]; rw [fullForm_domain_eq]; exact fullFormDomain_dense 3
    exact SemiboundedForm.formInf_eq_of_hasFormCore hcore
      (dense_of_hasFormCore_nonneg hcore (fullForm_eval_nonneg dIR 1 (-e) 1 one_pos one_pos) hdom_d)
  rw [hEIR]
  have hle : E0_full 1 e Λ - e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2) ≤
      (qIR.domRestrict (tensorCore 3 expVecCore)).formInf := by
    refine le_csInf (ir_trial_core_nonempty e hσ hσΛ hΛ) ?_
    rintro r ⟨x, hx1, rfl⟩
    have hb := ir_trial_core_bound e hσ hσΛ hΛ x
    rwa [hx1, one_pow, mul_one] at hb
  linarith

/-- **Paper I, Remark 9.2 (`rem:BHF`) — complete chain of inequalities** for both the `c = 1`
and factor-`½`-omitted (`c = 2`, [BBM26, (1.40), (1.54)]) IR-cutoff fiber Hamiltonians:
for every `g_BBM : ℝ`, `e = √2 (2π)^{3/2} g_BBM`, `α = 4π² g_BBM²`, `0 ≤ σ ≤ Λ` (`Λ > 0`),
and `P : Vec3`:
`E0 α Λ - e² σ² / (8 π²) ≤ E0_IR σ Λ e = E^σ(0) ≤ E^σ(P) ≤ E^σ_{c=2}(P)`. -/
theorem paperI_remark_9_2_BHF_chain (g_BBM : ℝ) {σ Λ : ℝ}
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ) (P : Vec3) :
    let e := Real.sqrt 2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * g_BBM
    let α := 4 * Real.pi ^ 2 * g_BBM ^ 2
    e ^ 2 = 16 * Real.pi ^ 3 * g_BBM ^ 2 ∧
    e ^ 2 / (4 * Real.pi) = α ∧
    E0 α Λ - e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2) ≤ E0_IR σ Λ e hσ hσΛ hΛ ∧
    E0_IR σ Λ e hσ hσΛ hΛ = fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ 0 ∧
    fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ 0 ≤ fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ P ∧
    fiberGroundEnergy_IR σ Λ e hσ hσΛ hΛ P ≤ fiberGroundEnergy_IR_noHalf σ Λ e hσ hσΛ hΛ P := by
  intro e α
  obtain ⟨he2, hα_eq⟩ := rem_BHF_BBM_normalization g_BBM
  have hpi := Real.pi_pos
  have he4pi : e ^ 2 = 4 * Real.pi * α := by
    dsimp only [e, α]
    rw [← hα_eq]
    field_simp [hpi.ne']
  have hE0_eq : E0 α Λ = E0_full 1 e Λ := (E0_full_eq_E0 he4pi).symm
  refine ⟨he2, hα_eq, ?_, E0_IR_eq_fiberGroundEnergy_IR_zero σ Λ e hσ hσΛ hΛ,
    fiberGroundEnergy_IR_diamagnetic σ Λ e hσ hσΛ hΛ P,
    fiberGroundEnergy_IR_le_noHalf σ Λ e hσ hσΛ hΛ P⟩
  rw [hE0_eq]
  linarith [paperI_remark_9_2_BHF_ir_trial e hσ hσΛ hΛ]

/-- **Paper I, Remark 9.2 (`rem:BHF`) — asymptotic BHF lower bound** for fixed `g_BBM ≠ 0`
and fixed IR cutoff `σ ≥ 0` as `Λ → ∞`: given any variational energy `E_BHF Λ` bounded below
by `E^σ(0)` (which holds for both `E^σ(P)` and `E^σ_{c=2}(P)`), and the Paper I Corollary 1.2(i)
lower bound on `E0 (4π² g_BBM²) Λ`, we have for every `ε > 0`, eventually as `Λ → ∞`:
`(1 - ε) c_α α^{2/7} Λ^{12/7} - e² σ² / (8 π²) ≤ E_BHF Λ`. -/
theorem paperI_remark_9_2_BHF_asymp {g_BBM σ : ℝ} (hσ : 0 ≤ σ)
    (E_BHF : ℝ → ℝ)
    (hBHF_ge : ∀ {Λ : ℝ} (hσΛ : σ ≤ Λ) (hΛ : 0 < Λ),
      fiberGroundEnergy_IR σ Λ (Real.sqrt 2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * g_BBM) hσ hσΛ hΛ 0 ≤ E_BHF Λ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ Λ in atTop,
      (1 - ε) * c_alpha * (4 * Real.pi ^ 2 * g_BBM ^ 2) ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) ≤
        E0 (4 * Real.pi ^ 2 * g_BBM ^ 2) Λ) :
    let e := Real.sqrt 2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * g_BBM
    let α := 4 * Real.pi ^ 2 * g_BBM ^ 2
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Λ in atTop,
      (1 - ε) * c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) - e ^ 2 * σ ^ 2 / (8 * Real.pi ^ 2) ≤
        E_BHF Λ := by
  intro e α ε hε
  filter_upwards [hlower ε hε, eventually_ge_atTop (max σ 1)] with Λ hlo hΛmax
  have hσΛ : σ ≤ Λ := (le_max_left σ 1).trans hΛmax
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one ((le_max_right σ 1).trans hΛmax)
  have hch := paperI_remark_9_2_BHF_chain g_BBM hσ hσΛ hΛ 0
  have hge := hBHF_ge hσΛ hΛ
  linarith [hch.2.2.1, hch.2.2.2.1]

end RemarkBHF

/-! ### Section 5: Remark 3.4 (`rem:smooth`) — Arbitrary `C^j(B̄)` Smooth Versions of Band-Limited Gaussian Fields -/

section RemarkSmooth

open PauliFierzUV.Foundations.Gaussian

/-! #### 5.1 Multi-indices, iterated directional derivatives, and `C^j(B̄)` Banach jet space -/

/-- Multi-indices `γ = (γ₀, γ₁, γ₂) ∈ ℕ³` of total order `|γ| = γ₀ + γ₁ + γ₂ ≤ j`. -/
abbrev MultiIdx3 (j : ℕ) :=
  { γ : Fin 3 → Fin (j + 1) // (γ 0 : ℕ) + (γ 1 : ℕ) + (γ 2 : ℕ) ≤ j }

/-- Total order `|γ| = γ₀ + γ₁ + γ₂` of a multi-index `γ : MultiIdx3 j`. -/
def multiIdxOrder {j : ℕ} (γ : MultiIdx3 j) : ℕ :=
  (γ.1 0 : ℕ) + (γ.1 1 : ℕ) + (γ.1 2 : ℕ)

lemma multiIdxOrder_le {j : ℕ} (γ : MultiIdx3 j) : multiIdxOrder γ ≤ j := γ.2

/-- The zero multi-index `(0, 0, 0) : MultiIdx3 j`. -/
def multiIdxZero (j : ℕ) : MultiIdx3 j :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ j⟩, by simp⟩

lemma multiIdxOrder_zero (j : ℕ) : multiIdxOrder (multiIdxZero j) = 0 := rfl

/-- Ordered list of coordinate axes `(0,…,0, 1,…,1, 2,…,2)` corresponding to `γ : MultiIdx3 j`. -/
def multiIdxDirs {j : ℕ} (γ : MultiIdx3 j) (t : Fin (multiIdxOrder γ)) : Fin 3 :=
  if (t : ℕ) < (γ.1 0 : ℕ) then 0
  else if (t : ℕ) < (γ.1 0 : ℕ) + (γ.1 1 : ℕ) then 1
  else 2

lemma prod_multiIdxDirs {M : Type*} [CommMonoid M] {j : ℕ} (γ : MultiIdx3 j) (g : Fin 3 → M) :
    ∏ t : Fin (multiIdxOrder γ), g (multiIdxDirs γ t) = ∏ r : Fin 3, g r ^ (γ.1 r : ℕ) := by
  unfold multiIdxOrder
  set a : ℕ := (γ.1 0 : ℕ)
  set b : ℕ := (γ.1 1 : ℕ)
  set c : ℕ := (γ.1 2 : ℕ)
  rw [Fin.prod_univ_add (a := a + b) (b := c), Fin.prod_univ_add (a := a) (b := b),
    Fin.prod_univ_three]
  congr 1
  · congr 1
    · calc ∏ i : Fin a, g (multiIdxDirs γ (Fin.castAdd c (Fin.castAdd b i)))
          = ∏ _i : Fin a, g 0 := Finset.prod_congr rfl fun i _ => by
              simp only [multiIdxDirs, Fin.val_castAdd, a, i.isLt, ↓reduceIte]
        _ = g 0 ^ a := by simp
    · calc ∏ i : Fin b, g (multiIdxDirs γ (Fin.castAdd c (Fin.natAdd a i)))
          = ∏ _i : Fin b, g 1 := Finset.prod_congr rfl fun i _ => by
              have h1 : ¬ (a + (i : ℕ) < a) := by omega
              have h2 : a + (i : ℕ) < a + b := by have := i.isLt; omega
              simp only [multiIdxDirs, Fin.val_castAdd, Fin.val_natAdd, a, b, h1, h2, ↓reduceIte]
        _ = g 1 ^ b := by simp
  · calc ∏ i : Fin c, g (multiIdxDirs γ (Fin.natAdd (a + b) i))
        = ∏ _i : Fin c, g 2 := Finset.prod_congr rfl fun i _ => by
            have h1 : ¬ (a + b + (i : ℕ) < a) := by omega
            have h2 : ¬ (a + b + (i : ℕ) < a + b) := by omega
            simp only [multiIdxDirs, Fin.val_natAdd, a, b, h1, h2, ↓reduceIte]
      _ = g 2 ^ c := by simp

/-- Coordinate directional derivative `∂_r f(x) = D f(x)(e_r)` for any real normed space `E`. -/
def coordDerivVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Fin 3) (f : Vec3 → E) (x : Vec3) : E :=
  fderiv ℝ f x (stdBasis r)

/-- Iterated directional derivative along an axis sequence `dirs : Fin k → Fin 3`. -/
def iterDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → (Fin k → Fin 3) → (Vec3 → E) → (Vec3 → E)
  | 0, _, f => f
  | k + 1, dirs, f => coordDerivVec (dirs 0) (iterDirDeriv k (Fin.tail dirs) f)

/-- Concrete multi-index partial derivative `∂^γ f` for `γ : MultiIdx3 j`. -/
def multiPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (γ : MultiIdx3 j) (f : Vec3 → E) : Vec3 → E :=
  iterDirDeriv (multiIdxOrder γ) (multiIdxDirs γ) f

lemma multiPartial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (f : Vec3 → E) :
    multiPartial (multiIdxZero j) f = f := rfl

lemma contDiff_coordDerivVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : Vec3 → E} (hf : ContDiff ℝ (((m + 1 : ℕ) : ℕ∞)) f) (r : Fin 3) :
    ContDiff ℝ ((m : ℕ∞)) (coordDerivVec r f) := by
  have hm : (m : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
  exact (hf.fderiv_right (m := (m : WithTop ℕ∞)) hm).clm_apply contDiff_const

lemma contDiff_iterDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k m : ℕ) (dirs : Fin k → Fin 3) {f : Vec3 → E},
      ContDiff ℝ (((m + k : ℕ) : ℕ∞)) f →
      ContDiff ℝ ((m : ℕ∞)) (iterDirDeriv k dirs f)
  | 0, _, _, _, hf => hf
  | k + 1, m, dirs, _, hf => by
    have h1 : ContDiff ℝ (((m + 1 : ℕ) : ℕ∞)) (iterDirDeriv k (Fin.tail dirs) _) :=
      contDiff_iterDirDeriv k (m + 1) (Fin.tail dirs)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hf)
    exact contDiff_coordDerivVec h1 (dirs 0)

lemma iterDirDeriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (dirs : Fin k → Fin 3) {f : Vec3 → E},
      ContDiff ℝ ((k : ℕ∞)) f →
      ∀ x : Vec3, iterDirDeriv k dirs f x = iteratedFDeriv ℝ k f x (fun t => stdBasis (dirs t))
  | 0, _, _, _, _ => rfl
  | k + 1, dirs, f, hf, x => by
    have hfk : ContDiff ℝ ((k : ℕ∞)) f := hf.of_le (by norm_cast; omega)
    have hih : iterDirDeriv k (Fin.tail dirs) f =
        fun y => iteratedFDeriv ℝ k f y (Fin.tail (fun t => stdBasis (dirs t))) :=
      funext fun y => iterDirDeriv_eq_iteratedFDeriv k (Fin.tail dirs) hfk y
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf.differentiable_iteratedFDeriv (by norm_cast; omega)) x
    change fderiv ℝ (iterDirDeriv k (Fin.tail dirs) f) x (stdBasis (dirs 0)) = _
    rw [hih, ← hdiff.iteratedFDeriv_succ_apply_left']

lemma multiPartial_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (γ : MultiIdx3 j) {f : Vec3 → E} (hf : ContDiff ℝ ((j : ℕ∞)) f) (x : Vec3) :
    multiPartial γ f x =
      iteratedFDeriv ℝ (multiIdxOrder γ) f x (fun t => stdBasis (multiIdxDirs γ t)) :=
  iterDirDeriv_eq_iteratedFDeriv (multiIdxOrder γ) (multiIdxDirs γ)
    (hf.of_le (by norm_cast; exact γ.2)) x

lemma coordDerivVec_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Vec3 → E} (hf : ContDiff ℝ (1 : ℕ∞) f) (r : Fin 3) (x : Vec3) :
    coordDerivVec r (fun y => L (f y)) x = L (coordDerivVec r f x) := by
  unfold coordDerivVec
  have hd : HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]

lemma iterDirDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (k : ℕ) (dirs : Fin k → Fin 3) {f : Vec3 → E},
      ContDiff ℝ ((k : ℕ∞)) f →
      ∀ x : Vec3, iterDirDeriv k dirs (fun y => L (f y)) x = L (iterDirDeriv k dirs f x)
  | 0, _, _, _, _ => rfl
  | k + 1, dirs, f, hf, x => by
    have hfk : ContDiff ℝ ((k : ℕ∞)) f := hf.of_le (by norm_cast; omega)
    have hih : iterDirDeriv k (Fin.tail dirs) (fun y => L (f y)) =
        fun y => L (iterDirDeriv k (Fin.tail dirs) f y) :=
      funext fun y => iterDirDeriv_comp_clm L k (Fin.tail dirs) hfk y
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (iterDirDeriv k (Fin.tail dirs) f) :=
      contDiff_iterDirDeriv k 1 (Fin.tail dirs) (by simpa only [Nat.add_comm 1 k] using hf)
    change coordDerivVec (dirs 0) (iterDirDeriv k (Fin.tail dirs) (fun y => L (f y))) x = _
    rw [hih]
    exact coordDerivVec_comp_clm L hcd1 (dirs 0) x

lemma multiPartial_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {j : ℕ} (γ : MultiIdx3 j) {f : Vec3 → E} (hf : ContDiff ℝ ((j : ℕ∞)) f) (x : Vec3) :
    multiPartial γ (fun y => L (f y)) x = L (multiPartial γ f x) :=
  iterDirDeriv_comp_clm L (multiIdxOrder γ) (multiIdxDirs γ)
    (hf.of_le (by norm_cast; exact γ.2)) x

lemma iterDirDeriv_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (dirs : Fin k → Fin 3) {f g : Vec3 → E} {x : Vec3},
      f =ᶠ[𝓝 x] g → iterDirDeriv k dirs f =ᶠ[𝓝 x] iterDirDeriv k dirs g
  | 0, _, _, _, _, hfg => hfg
  | k + 1, dirs, _, _, _, hfg => by
    have hih := iterDirDeriv_congr_nhds k (Fin.tail dirs) hfg
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) hih] with y hy
    change fderiv ℝ _ y (stdBasis (dirs 0)) = fderiv ℝ _ y (stdBasis (dirs 0))
    rw [hy]

/-- Complete complex Banach space `C^j(B̄; ℂ)` modeled as the finite product of continuous partial
derivatives `γ ↦ ∂^γ u ∈ C(closedCenteredCube n_e, ℂ)` for `|γ| ≤ j`, equipped with the `C^j(B̄)`
sup norm `max_{|γ| ≤ j} ‖∂^γ u‖_{C(B̄)}`. -/
abbrev CJetSpace (n_e : ℝ) (j : ℕ) :=
  MultiIdx3 j → C(closedCenteredCube n_e, ℂ)

/-- Pointwise partial-derivative evaluation functional `F ↦ (F γ) x` on `CJetSpace n_e j`. -/
def evalCJetCLM (n_e : ℝ) (j : ℕ) (γ : MultiIdx3 j) (x : closedCenteredCube n_e) :
    CJetSpace n_e j →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F => F γ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun F => by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (F γ) x).trans (norm_le_pi_norm F γ)

/-! #### 5.2 Arbitrary-order periodic Sobolev space `H^{j+2}(W)` and `H^{j+2} ↪ C^j(B̄)` embedding -/

/-- Scalar Hilbert space `ℓ²(ℤ³; ℂ)` representing periodic `H^{j+2}` Fourier coefficients. -/
abbrev ScalarSobolevL2 := lp (fun _ : Fin 3 → ℤ => ℂ) 2

lemma scalarSobolevL2_norm_sq_eq (a : ScalarSobolevL2) :
    ‖a‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖a n‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.tsum_eq.symm

lemma scalarSobolevL2_summable_norm_sq (a : ScalarSobolevL2) :
    Summable fun n : Fin 3 → ℤ => ‖a n‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.summable

/-- Order-`(j + 2)` Sobolev weight `(1 + (2π / W)² |n|²)^{(j+2)/2}`. -/
def sobolevWeightCj (W : ℝ) (j : ℕ) (n : Fin 3 → ℤ) : ℝ :=
  (sobolevWeight W n) ^ (((j + 2 : ℕ) : ℝ) / 2)

lemma sobolevWeightCj_pos (W : ℝ) (j : ℕ) (n : Fin 3 → ℤ) : 0 < sobolevWeightCj W j n :=
  Real.rpow_pos_of_pos (sobolevWeight_pos W n) _

lemma sobolevWeightCj_sq (W : ℝ) (j : ℕ) (n : Fin 3 → ℤ) :
    sobolevWeightCj W j n ^ 2 = sobolevWeight W n ^ (j + 2) := by
  unfold sobolevWeightCj
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (sobolevWeight_pos W n).le]
  have heq : (((j + 2 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [heq, Real.rpow_natCast]

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Real-linear frequency functional `v ↦ i ⟪ξ_n, v⟫_ℝ` for the 3D Fourier mode `e_n(x)`. -/
private def fourier3DFreqCLM (W : ℝ) (n : Fin 3 → ℤ) : Vec3 →L[ℝ] ℂ :=
  let ξ : Vec3 := WithLp.toLp 2 fun r : Fin 3 => (2 * Real.pi / W) * (n r : ℝ)
  LinearMap.mkContinuous
    { toFun := fun v => Complex.I * (⟪ξ, v⟫_ℝ : ℂ)
      map_add' := fun v w => by rw [inner_add_right, Complex.ofReal_add, mul_add]
      map_smul' := fun c v => by
        rw [inner_smul_right, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]; ring }
    ‖ξ‖
    fun v => by
      change ‖Complex.I * (⟪ξ, v⟫_ℝ : ℂ)‖ ≤ ‖ξ‖ * ‖v‖
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact abs_real_inner_le_norm ξ v

private lemma fourier3DFreqCLM_apply (W : ℝ) (n : Fin 3 → ℤ) (v : Vec3) :
    fourier3DFreqCLM W n v =
      Complex.I * ((∑ r : Fin 3, (2 * Real.pi / W) * (n r : ℝ) * v r : ℝ) : ℂ) := by
  unfold fourier3DFreqCLM
  change Complex.I * (⟪(WithLp.toLp 2 fun r : Fin 3 => (2 * Real.pi / W) * (n r : ℝ) : Vec3), v⟫_ℝ : ℂ) = _
  congr 2
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  change v r * ((2 * Real.pi / W) * (n r : ℝ)) = (2 * Real.pi / W) * (n r : ℝ) * v r
  ring

private lemma fourier3DFreqCLM_stdBasis (W : ℝ) (n : Fin 3 → ℤ) (r : Fin 3) :
    fourier3DFreqCLM W n (stdBasis r) = Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ) := by
  rw [fourier3DFreqCLM_apply]
  congr 2
  have hterm : ∀ s : Fin 3, (2 * Real.pi / W) * (n s : ℝ) * stdBasis r s =
      if s = r then (2 * Real.pi / W) * (n r : ℝ) else 0 := fun s => by
    by_cases hs : s = r
    · subst hs; simp [stdBasis]
    · simp [stdBasis, hs]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma norm_fourier3DFreqCLM_le (W : ℝ) (n : Fin 3 → ℤ) :
    ‖fourier3DFreqCLM W n‖ ≤ Real.sqrt (sobolevWeight W n) := by
  let ξ : Vec3 := WithLp.toLp 2 fun r : Fin 3 => (2 * Real.pi / W) * (n r : ℝ)
  have h1 : ‖fourier3DFreqCLM W n‖ ≤ ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun v => ?_
    change ‖Complex.I * (⟪ξ, v⟫_ℝ : ℂ)‖ ≤ ‖ξ‖ * ‖v‖
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact abs_real_inner_le_norm ξ v
  have hsq : ‖ξ‖ ^ 2 ≤ sobolevWeight W n := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold sobolevWeight
    have heq : ∑ r : Fin 3, ‖ξ r‖ ^ 2 = (2 * Real.pi / W) ^ 2 * ∑ r : Fin 3, (n r : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change ‖(2 * Real.pi / W) * (n r : ℝ)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow]
    linarith
  exact h1.trans (Real.le_sqrt_of_sq_le hsq)

private lemma fourier3DMode_eq_cexp (W : ℝ) (n : Fin 3 → ℤ) (x : Vec3) :
    fourier3DMode W n x = Complex.exp (fourier3DFreqCLM W n x) := by
  unfold fourier3DMode fourier1DExp
  rw [← Complex.exp_sum, fourier3DFreqCLM_apply, Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

/-- Constant `k`-multilinear product `(v₀,…,v_{k-1}) ↦ ∏ t, L (v t)`. -/
private def prodMultilin (L : Vec3 →L[ℝ] ℂ) (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun m => ∏ t : Fin k, L (m t)
      map_update_add' := fun m i x y => by
        classical
        have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
          (fun t => L (Function.update m i (x + y) t)) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
          (fun t => L (Function.update m i x t)) (Finset.mem_univ i)
        have h3 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
          (fun t => L (Function.update m i y t)) (Finset.mem_univ i)
        rw [← h1, ← h2, ← h3]
        simp only [Function.update_self, map_add]
        have hrest : ∀ z : Vec3, ∏ t ∈ Finset.univ.erase i, L (Function.update m i z t) =
            ∏ t ∈ Finset.univ.erase i, L (m t) := fun z =>
          Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        rw [hrest (x + y), hrest x, hrest y, add_mul]
      map_update_smul' := fun m i r x => by
        classical
        have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
          (fun t => L (Function.update m i (r • x) t)) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
          (fun t => L (Function.update m i x t)) (Finset.mem_univ i)
        rw [← h1, ← h2]
        simp only [Function.update_self, map_smul, Complex.real_smul]
        have hrest : ∀ z : Vec3, ∏ t ∈ Finset.univ.erase i, L (Function.update m i z t) =
            ∏ t ∈ Finset.univ.erase i, L (m t) := fun z =>
          Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        rw [hrest (r • x), hrest x, mul_assoc] }
    (‖L‖ ^ k)
    fun m => by
      change ‖∏ t : Fin k, L (m t)‖ ≤ ‖L‖ ^ k * ∏ i : Fin k, ‖m i‖
      rw [norm_prod]
      calc ∏ t : Fin k, ‖L (m t)‖
          ≤ ∏ t : Fin k, (‖L‖ * ‖m t‖) :=
            real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun t _ => L.le_opNorm (m t))
        _ = (∏ _t : Fin k, ‖L‖) * ∏ t : Fin k, ‖m t‖ := Finset.prod_mul_distrib
        _ = ‖L‖ ^ k * ∏ t : Fin k, ‖m t‖ := by simp

private lemma iteratedFDeriv_const_mul_cexp_clm (c : ℂ) (L : Vec3 →L[ℝ] ℂ) :
    ∀ (k : ℕ) (x : Vec3) (m : Fin k → Vec3),
      iteratedFDeriv ℝ k (fun y => c * Complex.exp (L y)) x m =
        c * Complex.exp (L x) * ∏ t : Fin k, L (m t)
  | 0, x, _ => by simp [iteratedFDeriv_zero_apply]
  | k + 1, x, m => by
    let Mk := prodMultilin L k
    let smulM : ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) ℂ :=
      LinearMap.mkContinuous
        { toFun := fun z => z • Mk
          map_add' := fun z w => add_smul z w Mk
          map_smul' := fun r z => by
            ext v
            simp only [RingHom.id_apply, smul_apply, Complex.real_smul, smul_eq_mul]
            ring }
        ‖Mk‖
        fun z => by change ‖z • Mk‖ ≤ ‖Mk‖ * ‖z‖; rw [norm_smul, mul_comm]
    have heq : iteratedFDeriv ℝ k (fun y => c * Complex.exp (L y)) =
        fun y => smulM (c * Complex.exp (L y)) := by
      funext y; ext v
      exact iteratedFDeriv_const_mul_cexp_clm c L k y v
    have hexp : HasFDerivAt (fun y => c * Complex.exp (L y))
        ((c * Complex.exp (L x)) • L) x := by
      have h1 : HasFDerivAt (fun y => Complex.exp (L y)) (Complex.exp (L x) • L) x :=
        (Complex.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt
      have hmul : HasFDerivAt (fun y => c • Complex.exp (L y)) (c • (Complex.exp (L x) • L)) x :=
        h1.const_smul c
      simpa only [smul_eq_mul, smul_smul] using hmul
    have hd : HasFDerivAt (iteratedFDeriv ℝ k (fun y => c * Complex.exp (L y)))
        (smulM.comp ((c * Complex.exp (L x)) • L)) x := by
      rw [heq]; exact smulM.hasFDerivAt.comp x hexp
    rw [iteratedFDeriv_succ_apply_left, hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply]
    change ((c * Complex.exp (L x) * L (m 0)) • Mk) (Fin.tail m) = _
    change (c * Complex.exp (L x) * L (m 0)) * (∏ t : Fin k, L (m t.succ)) = _
    rw [Fin.prod_univ_succ]; ring

private lemma contDiff_const_mul_fourier3DMode (W : ℝ) (n : Fin 3 → ℤ) (c : ℂ) :
    ContDiff ℝ ∞ (fun x : Vec3 => c * fourier3DMode W n x) := by
  have heq : (fun x : Vec3 => c * fourier3DMode W n x) =
      fun x => c * Complex.exp (fourier3DFreqCLM W n x) :=
    funext fun x => by rw [fourier3DMode_eq_cexp]
  rw [heq]
  exact contDiff_const.mul (Complex.contDiff_exp.comp (fourier3DFreqCLM W n).contDiff)

private lemma norm_iteratedFDeriv_const_mul_fourier3DMode_le (W : ℝ) (n : Fin 3 → ℤ)
    (c : ℂ) (k : ℕ) (x : Vec3) :
    ‖iteratedFDeriv ℝ k (fun y : Vec3 => c * fourier3DMode W n y) x‖ ≤
      ‖c‖ * (sobolevWeight W n) ^ ((k : ℝ) / 2) := by
  have heq : (fun y : Vec3 => c * fourier3DMode W n y) =
      fun y => c * Complex.exp (fourier3DFreqCLM W n y) :=
    funext fun y => by rw [fourier3DMode_eq_cexp]
  rw [heq]
  refine ContinuousMultilinearMap.opNorm_le_bound (by have := sobolevWeight_pos W n; positivity) fun m => ?_
  rw [iteratedFDeriv_const_mul_cexp_clm c (fourier3DFreqCLM W n) k x m, norm_mul, norm_mul,
    ← fourier3DMode_eq_cexp, norm_fourier3DMode, mul_one, norm_prod]
  have hL := norm_fourier3DFreqCLM_le W n
  have hprod : ∏ t : Fin k, ‖fourier3DFreqCLM W n (m t)‖ ≤
      (sobolevWeight W n) ^ ((k : ℝ) / 2) * ∏ t : Fin k, ‖m t‖ := by
    calc ∏ t : Fin k, ‖fourier3DFreqCLM W n (m t)‖
        ≤ ∏ t : Fin k, (Real.sqrt (sobolevWeight W n) * ‖m t‖) :=
          real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) fun t _ =>
            ((fourier3DFreqCLM W n).le_opNorm (m t)).trans
              (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      _ = (Real.sqrt (sobolevWeight W n)) ^ k * ∏ t : Fin k, ‖m t‖ := by
          rw [Finset.prod_mul_distrib]; simp
      _ = (sobolevWeight W n) ^ ((k : ℝ) / 2) * ∏ t : Fin k, ‖m t‖ := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (sobolevWeight_pos W n).le]
          congr 1; ring
  calc ‖c‖ * ∏ t : Fin k, ‖fourier3DFreqCLM W n (m t)‖
      ≤ ‖c‖ * ((sobolevWeight W n) ^ ((k : ℝ) / 2) * ∏ t : Fin k, ‖m t‖) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg c)
    _ = ‖c‖ * (sobolevWeight W n) ^ ((k : ℝ) / 2) * ∏ t : Fin k, ‖m t‖ := by ring

/-- Pointwise evaluation of the order-`(j + 2)` periodic Sobolev Fourier series on `ℝ³`:
`sobolevEvalCj W j a x = ∑' n : ℤ³, sobolevWeightCj W j n⁻¹ * a n * fourier3DMode W n x`. -/
def sobolevEvalCj (W : ℝ) (j : ℕ) (a : ScalarSobolevL2) (x : Vec3) : ℂ :=
  ∑' n : Fin 3 → ℤ, (((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n * fourier3DMode W n x

/-- Exact termwise `∂^γ` Fourier series of `sobolevEvalCj W j a` for `γ : MultiIdx3 j`. -/
def sobolevEvalDerivCj (W : ℝ) (j : ℕ) (γ : MultiIdx3 j) (a : ScalarSobolevL2) (x : Vec3) : ℂ :=
  ∑' n : Fin 3 → ℤ,
    (((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n * fourier3DMode W n x *
      ∏ r : Fin 3, (Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)

private lemma sobolevWeightCj_inv_mul_rpow_le (W : ℝ) {j k : ℕ} (hk : k ≤ j) (n : Fin 3 → ℤ) :
    (sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ ((k : ℝ) / 2) ≤ (sobolevWeight W n)⁻¹ := by
  have hw1 : 1 ≤ sobolevWeight W n := sobolevWeight_ge_one W n
  have hw0 : 0 < sobolevWeight W n := sobolevWeight_pos W n
  have hmono : (sobolevWeight W n) ^ ((k : ℝ) / 2) ≤ (sobolevWeight W n) ^ ((j : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hw1 (by
      have hkj : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hk
      linarith)
  calc (sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ ((k : ℝ) / 2)
      ≤ (sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ ((j : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (sobolevWeightCj_pos W j n).le)
    _ = (sobolevWeight W n)⁻¹ := by
        unfold sobolevWeightCj
        rw [← Real.rpow_neg hw0.le, ← Real.rpow_add hw0]
        have heq : -(((j + 2 : ℕ) : ℝ) / 2) + (j : ℝ) / 2 = -1 := by push_cast; ring
        rw [heq, Real.rpow_neg_one]

private lemma summable_sobolevWeight_inv_mul_norm {W : ℝ} (hW : 0 < W) (a : ScalarSobolevL2) :
    Summable fun n : Fin 3 → ℤ => (sobolevWeight W n)⁻¹ * ‖a n‖ := by
  have hs1 := summable_sobolevWeight_inv_sq hW
  have hs2 := scalarSobolevL2_summable_norm_sq a
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (inv_nonneg.2 (sobolevWeight_pos W n).le) (norm_nonneg _))
    (fun n => by nlinarith [sq_nonneg ((sobolevWeight W n)⁻¹ - ‖a n‖)])
    ((hs1.add hs2).mul_left (1 / 2))

private lemma tsum_sobolevWeight_inv_mul_norm_le {W : ℝ} (hW : 0 < W) (a : ScalarSobolevL2) :
    ∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ * ‖a n‖ ≤ Real.sqrt (sobolevWeightSum W) * ‖a‖ := by
  have hs1 := summable_sobolevWeight_inv_sq hW
  have hs2 := scalarSobolevL2_summable_norm_sq a
  have hsm := summable_sobolevWeight_inv_mul_norm hW a
  have hsq : (∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ * ‖a n‖) ^ 2 ≤
      sobolevWeightSum W * ‖a‖ ^ 2 := by
    rw [sobolevWeightSum, scalarSobolevL2_norm_sq_eq]
    have hfin : ∀ s : Finset (Fin 3 → ℤ),
        (∑ n ∈ s, (sobolevWeight W n)⁻¹ * ‖a n‖) ^ 2 ≤
          (∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ ^ 2) * ∑' n : Fin 3 → ℤ, ‖a n‖ ^ 2 := fun s => by
      calc (∑ n ∈ s, (sobolevWeight W n)⁻¹ * ‖a n‖) ^ 2
          ≤ (∑ n ∈ s, (sobolevWeight W n)⁻¹ ^ 2) * ∑ n ∈ s, ‖a n‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq s _ _
        _ ≤ (∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ ^ 2) * ∑' n : Fin 3 → ℤ, ‖a n‖ ^ 2 :=
            mul_le_mul (hs1.sum_le_tsum s fun _ _ => sq_nonneg _)
              (hs2.sum_le_tsum s fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (tsum_nonneg fun _ => sq_nonneg _)
    exact le_of_tendsto (hsm.hasSum.pow 2) (Eventually.of_forall hfin)
  have hrhs : 0 ≤ Real.sqrt (sobolevWeightSum W) * ‖a‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a)
  have hsq2 : (Real.sqrt (sobolevWeightSum W) * ‖a‖) ^ 2 = sobolevWeightSum W * ‖a‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sobolevWeightSum_pos hW).le]
  have hts_nn : 0 ≤ ∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ * ‖a n‖ :=
    tsum_nonneg fun n => mul_nonneg (inv_nonneg.2 (sobolevWeight_pos W n).le) (norm_nonneg _)
  nlinarith

/-- **Every element `a ∈ H^{j+2}(W)` evaluates to a genuine `ContDiff ℝ j` function on all of `ℝ³`**. -/
theorem contDiff_sobolevEvalCj {W : ℝ} (hW : 0 < W) (j : ℕ) (a : ScalarSobolevL2) :
    ContDiff ℝ ((j : ℕ∞)) (sobolevEvalCj W j a) := by
  let term : (Fin 3 → ℤ) → Vec3 → ℂ := fun n x =>
    ((((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n) * fourier3DMode W n x
  have heq : sobolevEvalCj W j a = fun x => ∑' n : Fin 3 → ℤ, term n x := rfl
  rw [heq]
  refine contDiff_tsum (v := fun _ n => (sobolevWeight W n)⁻¹ * ‖a n‖)
    (fun n => (contDiff_const_mul_fourier3DMode W n _).of_le (by simp))
    (fun _ _ => summable_sobolevWeight_inv_mul_norm hW a) ?_
  intro k n x hk
  have hkj : k ≤ j := by exact_mod_cast hk
  have h1 := norm_iteratedFDeriv_const_mul_fourier3DMode_le W n
    ((((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n) k x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeightCj_pos W j n).le)] at h1
  calc ‖iteratedFDeriv ℝ k (term n) x‖
      ≤ (sobolevWeightCj W j n)⁻¹ * ‖a n‖ * (sobolevWeight W n) ^ ((k : ℝ) / 2) := h1
    _ = ((sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ ((k : ℝ) / 2)) * ‖a n‖ := by ring
    _ ≤ (sobolevWeight W n)⁻¹ * ‖a n‖ :=
        mul_le_mul_of_nonneg_right (sobolevWeightCj_inv_mul_rpow_le W hkj n) (norm_nonneg _)

/-- Exact termwise `multiPartial γ` identity for `sobolevEvalCj W j a` (`|γ| ≤ j`). -/
theorem multiPartial_sobolevEvalCj {W : ℝ} (hW : 0 < W) (j : ℕ) (γ : MultiIdx3 j)
    (a : ScalarSobolevL2) (x : Vec3) :
    multiPartial γ (sobolevEvalCj W j a) x = sobolevEvalDerivCj W j γ a x := by
  let term : (Fin 3 → ℤ) → Vec3 → ℂ := fun n y =>
    ((((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n) * fourier3DMode W n y
  have hcd := contDiff_sobolevEvalCj hW j a
  rw [multiPartial_eq_iteratedFDeriv γ hcd x]
  have htsum : iteratedFDeriv ℝ (multiIdxOrder γ) (sobolevEvalCj W j a) x =
      ∑' n : Fin 3 → ℤ, iteratedFDeriv ℝ (multiIdxOrder γ) (term n) x := by
    refine iteratedFDeriv_tsum_apply (N := (j : ℕ∞))
      (v := fun _ n => (sobolevWeight W n)⁻¹ * ‖a n‖)
      (fun n => (contDiff_const_mul_fourier3DMode W n _).of_le (by simp))
      (fun _ _ => summable_sobolevWeight_inv_mul_norm hW a) ?_
      (by exact_mod_cast γ.2) x
    intro k n y hk
    have hkj : k ≤ j := by exact_mod_cast hk
    have h1 := norm_iteratedFDeriv_const_mul_fourier3DMode_le W n
      ((((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n) k y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeightCj_pos W j n).le)] at h1
    calc ‖iteratedFDeriv ℝ k (term n) y‖
        ≤ (sobolevWeightCj W j n)⁻¹ * ‖a n‖ * (sobolevWeight W n) ^ ((k : ℝ) / 2) := h1
      _ = ((sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ ((k : ℝ) / 2)) * ‖a n‖ := by ring
      _ ≤ (sobolevWeight W n)⁻¹ * ‖a n‖ :=
          mul_le_mul_of_nonneg_right (sobolevWeightCj_inv_mul_rpow_le W hkj n) (norm_nonneg _)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (multiIdxOrder γ) => Vec3) ℂ →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiIdxOrder γ) => Vec3) ℂ
      (fun t => stdBasis (multiIdxDirs γ t))
  have hsumm_it : Summable fun n : Fin 3 → ℤ => iteratedFDeriv ℝ (multiIdxOrder γ) (term n) x := by
    refine Summable.of_norm_bounded (summable_sobolevWeight_inv_mul_norm hW a) fun n => ?_
    have h1 := norm_iteratedFDeriv_const_mul_fourier3DMode_le W n
      ((((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n) (multiIdxOrder γ) x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeightCj_pos W j n).le)] at h1
    calc ‖iteratedFDeriv ℝ (multiIdxOrder γ) (term n) x‖
        ≤ ((sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ (((multiIdxOrder γ : ℕ) : ℝ) / 2)) * ‖a n‖ := by
          linarith
      _ ≤ (sobolevWeight W n)⁻¹ * ‖a n‖ :=
          mul_le_mul_of_nonneg_right (sobolevWeightCj_inv_mul_rpow_le W γ.2 n) (norm_nonneg _)
  change ev (iteratedFDeriv ℝ (multiIdxOrder γ) (sobolevEvalCj W j a) x) = _
  rw [htsum, ev.map_tsum hsumm_it]
  unfold sobolevEvalDerivCj
  refine tsum_congr fun n => ?_
  have hterm_eq : term n = fun y =>
      ((((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n) * Complex.exp (fourier3DFreqCLM W n y) :=
    funext fun y => by simp only [term, fourier3DMode_eq_cexp]
  change iteratedFDeriv ℝ (multiIdxOrder γ) (term n) x (fun t => stdBasis (multiIdxDirs γ t)) = _
  rw [hterm_eq, iteratedFDeriv_const_mul_cexp_clm, ← fourier3DMode_eq_cexp]
  congr 1
  simp_rw [fourier3DFreqCLM_stdBasis]
  exact prod_multiIdxDirs γ fun r => Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)

private lemma norm_sobolevEvalDerivCj_term_le (W : ℝ) (j : ℕ) (γ : MultiIdx3 j)
    (a : ScalarSobolevL2) (x : Vec3) (n : Fin 3 → ℤ) :
    ‖(((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n * fourier3DMode W n x *
        ∏ r : Fin 3, (Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖ ≤
      (sobolevWeight W n)⁻¹ * ‖a n‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_fourier3DMode, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeightCj_pos W j n).le), norm_prod]
  have hprod_le : ∏ r : Fin 3, ‖(Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖ ≤
      (sobolevWeight W n) ^ (((multiIdxOrder γ : ℕ) : ℝ) / 2) := by
    have hfac : ∀ r : Fin 3,
        ‖(Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖ ≤
          (Real.sqrt (sobolevWeight W n)) ^ (γ.1 r : ℕ) := fun r => by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (Real.le_sqrt_of_sq_le ?_) _
      rw [sq_abs, mul_pow]
      unfold sobolevWeight
      have hle : (n r : ℝ) ^ 2 ≤ ∑ s : Fin 3, (n s : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun s : Fin 3 => (n s : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (2 * Real.pi / W))
      linarith
    calc ∏ r : Fin 3, ‖(Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖
        ≤ ∏ r : Fin 3, (Real.sqrt (sobolevWeight W n)) ^ (γ.1 r : ℕ) :=
          real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) fun r _ => hfac r
      _ = (Real.sqrt (sobolevWeight W n)) ^ (multiIdxOrder γ) := by
          rw [Fin.prod_univ_three, ← pow_add, ← pow_add]; rfl
      _ = (sobolevWeight W n) ^ (((multiIdxOrder γ : ℕ) : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (multiIdxOrder γ),
            ← Real.rpow_mul (sobolevWeight_pos W n).le]
          congr 1; ring
  calc (sobolevWeightCj W j n)⁻¹ * ‖a n‖ *
          ∏ r : Fin 3, ‖(Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖
      ≤ (sobolevWeightCj W j n)⁻¹ * ‖a n‖ *
          (sobolevWeight W n) ^ (((multiIdxOrder γ : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg (inv_nonneg.2 (sobolevWeightCj_pos W j n).le) (norm_nonneg _))
    _ = ((sobolevWeightCj W j n)⁻¹ * (sobolevWeight W n) ^ (((multiIdxOrder γ : ℕ) : ℝ) / 2)) * ‖a n‖ := by
        ring
    _ ≤ (sobolevWeight W n)⁻¹ * ‖a n‖ :=
        mul_le_mul_of_nonneg_right (sobolevWeightCj_inv_mul_rpow_le W γ.2 n) (norm_nonneg _)

lemma norm_sobolevEvalDerivCj_le {W : ℝ} (hW : 0 < W) (j : ℕ) (γ : MultiIdx3 j)
    (a : ScalarSobolevL2) (x : Vec3) :
    ‖sobolevEvalDerivCj W j γ a x‖ ≤ Real.sqrt (sobolevWeightSum W) * ‖a‖ := by
  have hsumm : Summable fun n : Fin 3 → ℤ =>
      ‖(((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n * fourier3DMode W n x *
          ∏ r : Fin 3, (Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sobolevEvalDerivCj_term_le W j γ a x)
      (summable_sobolevWeight_inv_mul_norm hW a)
  calc ‖sobolevEvalDerivCj W j γ a x‖
      ≤ ∑' n : Fin 3 → ℤ,
          ‖(((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n * fourier3DMode W n x *
            ∏ r : Fin 3, (Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ)‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ * ‖a n‖ :=
        Summable.tsum_le_tsum (norm_sobolevEvalDerivCj_term_le W j γ a x) hsumm
          (summable_sobolevWeight_inv_mul_norm hW a)
    _ ≤ Real.sqrt (sobolevWeightSum W) * ‖a‖ :=
        tsum_sobolevWeight_inv_mul_norm_le hW a

private lemma summable_sobolevEvalDerivCj_term {W : ℝ} (hW : 0 < W) (j : ℕ) (γ : MultiIdx3 j)
    (a : ScalarSobolevL2) (x : Vec3) :
    Summable fun n : Fin 3 → ℤ =>
      (((sobolevWeightCj W j n)⁻¹ : ℝ) : ℂ) * a n * fourier3DMode W n x *
        ∏ r : Fin 3, (Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)) ^ (γ.1 r : ℕ) :=
  Summable.of_norm_bounded (summable_sobolevWeight_inv_mul_norm hW a)
    (norm_sobolevEvalDerivCj_term_le W j γ a x)

/-- **Bounded Sobolev embedding `H^{j+2}([-W/2, W/2]³) ↪ C^j(closedCenteredCube n_e)`**
(`W = n_e + 4`, so `closedCenteredCube n_e` lies strictly in the interior of `closedCenteredCube (n_e + 2)`). -/
def sobolevEmbedCj (n_e : ℝ) (hn : 0 < n_e) (j : ℕ) :
    ScalarSobolevL2 →L[ℂ] CJetSpace n_e j :=
  let W : ℝ := n_e + 4
  have hW : 0 < W := by dsimp only [W]; linarith
  LinearMap.mkContinuous
    { toFun := fun a γ =>
        ⟨fun x => sobolevEvalDerivCj W j γ a x.1, by
          have hcd := contDiff_sobolevEvalCj hW j a
          have hcont : Continuous (multiPartial γ (sobolevEvalCj W j a)) :=
            (contDiff_iterDirDeriv (multiIdxOrder γ) 0 (multiIdxDirs γ)
              (by simpa only [Nat.zero_add] using hcd.of_le (by norm_cast; exact γ.2))).continuous
          have heq : (fun x : closedCenteredCube n_e => sobolevEvalDerivCj W j γ a x.1) =
              fun x => multiPartial γ (sobolevEvalCj W j a) x.1 :=
            funext fun x => (multiPartial_sobolevEvalCj hW j γ a x.1).symm
          rw [heq]
          exact hcont.comp continuous_subtype_val⟩
      map_add' := fun a b => by
        ext γ x
        change sobolevEvalDerivCj W j γ (a + b) x.1 =
          sobolevEvalDerivCj W j γ a x.1 + sobolevEvalDerivCj W j γ b x.1
        unfold sobolevEvalDerivCj
        rw [← (summable_sobolevEvalDerivCj_term hW j γ a x.1).tsum_add
          (summable_sobolevEvalDerivCj_term hW j γ b x.1)]
        refine tsum_congr fun n => ?_
        simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c a => by
        ext γ x
        change sobolevEvalDerivCj W j γ (c • a) x.1 = c * sobolevEvalDerivCj W j γ a x.1
        unfold sobolevEvalDerivCj
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (Real.sqrt (sobolevWeightSum W))
    fun a => by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a))).2 fun γ => ?_
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a))]
      intro x
      exact norm_sobolevEvalDerivCj_le hW j γ a x.1

lemma sobolevEmbedCj_apply (n_e : ℝ) (hn : 0 < n_e) (j : ℕ) (a : ScalarSobolevL2)
    (γ : MultiIdx3 j) (x : closedCenteredCube n_e) :
    sobolevEmbedCj n_e hn j a γ x = multiPartial γ (sobolevEvalCj (n_e + 4) j a) x.1 :=
  (multiPartial_sobolevEvalCj (by linarith) j γ a x.1).symm

/-! #### 5.3 Exact `H^m` Parseval identity via 1st-order 3D IBP and universal Leibniz bound -/

/-- Optional directional derivative: `none ↦ id`, `some r ↦ ∂_r`. -/
private def optDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : Option (Fin 3)) (f : Vec3 → E) : Vec3 → E :=
  match o with
  | none => f
  | some r => coordDerivVec r f

/-- Iterated optional directional derivative along `p : Fin m → Option (Fin 3)`. -/
private def iterOptDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (m : ℕ) → (Fin m → Option (Fin 3)) → (Vec3 → E) → (Vec3 → E)
  | 0, _, f => f
  | m + 1, p, f => optDeriv (p 0) (iterOptDeriv m (Fin.tail p) f)

private def optFreqC (W : ℝ) (n : Fin 3 → ℤ) (o : Option (Fin 3)) : ℂ :=
  match o with
  | none => 1
  | some r => Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ)

private lemma sum_norm_sq_optFreqC (W : ℝ) (n : Fin 3 → ℤ) :
    ∑ o : Option (Fin 3), ‖optFreqC W n o‖ ^ 2 = sobolevWeight W n := by
  rw [Fintype.sum_option]
  unfold optFreqC sobolevWeight
  simp only [norm_one, one_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]

private lemma sobolevWeight_pow_eq_sum_optFreqC (W : ℝ) (n : Fin 3 → ℤ) (m : ℕ) :
    sobolevWeight W n ^ m =
      ∑ p : Fin m → Option (Fin 3), ‖∏ t : Fin m, optFreqC W n (p t)‖ ^ 2 := by
  have h1 : sobolevWeight W n ^ m = ∏ _t : Fin m, ∑ o : Option (Fin 3), ‖optFreqC W n o‖ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_norm_sq_optFreqC]
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_prod, Finset.prod_pow]

private lemma contDiff_optDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : Vec3 → E} (hf : ContDiff ℝ (((m + 1 : ℕ) : ℕ∞)) f) (o : Option (Fin 3)) :
    ContDiff ℝ ((m : ℕ∞)) (optDeriv o f) := by
  cases o with
  | none => exact hf.of_le (by norm_cast; omega)
  | some r => exact contDiff_coordDerivVec hf r

private lemma contDiff_iterOptDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k m : ℕ) (p : Fin k → Option (Fin 3)) {f : Vec3 → E},
      ContDiff ℝ (((m + k : ℕ) : ℕ∞)) f →
      ContDiff ℝ ((m : ℕ∞)) (iterOptDeriv k p f)
  | 0, _, _, _, hf => hf
  | k + 1, m, p, _, hf => by
    have h1 : ContDiff ℝ (((m + 1 : ℕ) : ℕ∞)) (iterOptDeriv k (Fin.tail p) _) :=
      contDiff_iterOptDeriv k (m + 1) (Fin.tail p)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hf)
    exact contDiff_optDeriv h1 (p 0)

private lemma iterOptDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (k : ℕ) (p : Fin k → Option (Fin 3)) {f : Vec3 → E},
      ContDiff ℝ ((k : ℕ∞)) f →
      ∀ x : Vec3, iterOptDeriv k p (fun y => L (f y)) x = L (iterOptDeriv k p f x)
  | 0, _, _, _, _ => rfl
  | k + 1, p, f, hf, x => by
    have hfk : ContDiff ℝ ((k : ℕ∞)) f := hf.of_le (by norm_cast; omega)
    have hih : iterOptDeriv k (Fin.tail p) (fun y => L (f y)) =
        fun y => L (iterOptDeriv k (Fin.tail p) f y) :=
      funext fun y => iterOptDeriv_comp_clm L k (Fin.tail p) hfk y
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (iterOptDeriv k (Fin.tail p) f) :=
      contDiff_iterOptDeriv k 1 (Fin.tail p) (by simpa only [Nat.add_comm 1 k] using hf)
    cases h0 : p 0 with
    | none =>
      unfold iterOptDeriv optDeriv
      rw [h0]
      exact congrFun hih x
    | some r =>
      unfold iterOptDeriv optDeriv
      rw [h0, hih]
      exact coordDerivVec_comp_clm L hcd1 r x

private lemma contDiff_cutoff3DC (W : ℝ) :
    ContDiff ℝ ∞ (fun x : Vec3 => (cutoff3D W x : ℂ)) := by
  have hreal : ContDiff ℝ ∞ (cutoff3D W) := by
    have heq : cutoff3D W = fun x : Vec3 =>
        cutoff1D W (x 0) * (cutoff1D W (x 1) * cutoff1D W (x 2)) :=
      funext fun x => by unfold cutoff3D; rw [Fin.prod_univ_three, mul_assoc]
    rw [heq]
    exact ((contDiff_cutoff1D W).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (((contDiff_cutoff1D W).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).mul
        ((contDiff_cutoff1D W).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  exact Complex.ofRealCLM.contDiff.comp hreal

/-- Boundary-vanishing predicate on the exterior of the open cube `(-W/2, W/2)³`. -/
private def VanishesOutsideOpenCube (W : ℝ) (g : Vec3 → ℂ) : Prop :=
  ∀ x : Vec3, (∃ r : Fin 3, W / 2 ≤ |x r|) → g x = 0

private lemma vanishesOutsideOpenCube_cutoff3D_mul (W : ℝ) (u : Vec3 → ℂ) :
    VanishesOutsideOpenCube W (fun x => (cutoff3D W x : ℂ) * u x) := by
  intro x ⟨r, hr⟩
  have hzero : cutoff1D W (x r) = 0 := by
    rcases le_or_gt 0 (x r) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hr; exact cutoff1D_eq_zero_of_half_le hr
    · rw [abs_of_neg hneg] at hr; exact cutoff1D_eq_zero_of_le_neg_half (by linarith)
  have hprod : cutoff3D W x = 0 := Finset.prod_eq_zero (Finset.mem_univ r) hzero
  dsimp only
  rw [hprod, Complex.ofReal_zero, zero_mul]

private lemma vanishesOutsideOpenCube_coordDerivVec {W : ℝ} {g : Vec3 → ℂ}
    (hg : ContDiff ℝ (1 : ℕ∞) g) (hvan : VanishesOutsideOpenCube W g) (r : Fin 3) :
    VanishesOutsideOpenCube W (coordDerivVec r g) := by
  intro x ⟨s, hs⟩
  let sgn : ℝ := if 0 ≤ x s then 1 else -1
  let γ : ℝ → Vec3 := fun t => x + t • (sgn • stdBasis s)
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    simpa [γ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont_d : Continuous (coordDerivVec r g) :=
    (contDiff_coordDerivVec (m := 0) hg r).continuous
  have hzero_pos : ∀ t : ℝ, 0 < t → coordDerivVec r g (γ t) = 0 := fun t ht => by
    have hgt : W / 2 < |(γ t) s| := by
      have hcoord : (γ t) s = x s + t * sgn := by
        simp [γ, stdBasis]
      rw [hcoord]
      by_cases hnn : 0 ≤ x s
      · have hsgn : sgn = 1 := by simp [sgn, hnn]
        rw [hsgn, mul_one, abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg hnn] at hs
        linarith
      · push Not at hnn
        have hsgn : sgn = -1 := by simp [sgn, not_le.2 hnn]
        rw [hsgn, mul_neg_one, abs_of_neg (by linarith)]
        rw [abs_of_neg hnn] at hs
        linarith
    have hopen : IsOpen {z : Vec3 | W / 2 < |z s|} :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) s).abs)
    have hev : g =ᶠ[𝓝 (γ t)] Function.const Vec3 (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      exact hvan z ⟨s, hz.le⟩
    unfold coordDerivVec
    rw [hev.fderiv_eq, fderiv_const]
    rfl
  have htend0 : Tendsto (fun t => coordDerivVec r g (γ t)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hzero_pos t ht).symm)
  exact tendsto_nhds_unique ((hcont_d.tendsto x).comp hγ_tend) htend0

private lemma vanishesOutsideOpenCube_iterOptDeriv {W : ℝ} :
    ∀ (m : ℕ) (p : Fin m → Option (Fin 3)) {g : Vec3 → ℂ},
      ContDiff ℝ ((m : ℕ∞)) g → VanishesOutsideOpenCube W g →
      VanishesOutsideOpenCube W (iterOptDeriv m p g)
  | 0, _, _, _, hvan => hvan
  | m + 1, p, g, hg, hvan => by
    have hgm : ContDiff ℝ ((m : ℕ∞)) g := hg.of_le (by norm_cast; omega)
    have hih := vanishesOutsideOpenCube_iterOptDeriv m (Fin.tail p) hgm hvan
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (iterOptDeriv m (Fin.tail p) g) :=
      contDiff_iterOptDeriv m 1 (Fin.tail p) (by simpa only [Nat.add_comm 1 m] using hg)
    cases h0 : p 0 with
    | none => simpa [iterOptDeriv, optDeriv, h0] using hih
    | some r =>
      simpa [iterOptDeriv, optDeriv, h0] using vanishesOutsideOpenCube_coordDerivVec hcd1 hih r

/-- 1D first-order integration by parts on `[-W/2, W/2]` for `C¹` functions vanishing at `±W/2`. -/
private lemma fourierCoeffOn_deriv1_of_vanish {W : ℝ} (hW : 0 < W) {f f' : ℝ → ℂ}
    (hf1 : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (h0l : f (-W / 2) = 0) (h0r : f (W / 2) = 0) (n : ℤ) :
    let hlt : -W / 2 < W / 2 := by linarith
    fourierCoeffOn hlt f' n =
      Complex.I * (((2 * Real.pi / W) * (n : ℝ) : ℝ) : ℂ) * fourierCoeffOn hlt f n := by
  intro hlt
  have hsubC : ((W / 2 : ℝ) : ℂ) - ((-W / 2 : ℝ) : ℂ) = (W : ℂ) := by push_cast; ring
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul]
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf1 t) (hf'.intervalIntegrable _ _),
      h0r, h0l, sub_self, smul_zero]
  · have h1 := fourierCoeffOn_of_hasDerivAt hlt hn (fun t _ => hf1 t) (hf'.intervalIntegrable _ _)
    rw [h0r, h0l, sub_self, mul_zero, zero_sub, hsubC] at h1
    have hne1 : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hnC
    have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
    rw [h1]
    push_cast
    field_simp [hne1, hWne]

/-- 3D first-order integration by parts for `C¹` functions vanishing outside `(-W/2, W/2)³`. -/
private lemma fourier3DCoeff_coordDerivVec {W : ℝ} (hW : 0 < W) {g : Vec3 → ℂ}
    (hg : ContDiff ℝ (1 : ℕ∞) g) (hvan : VanishesOutsideOpenCube W g)
    (r : Fin 3) (n : Fin 3 → ℤ) :
    fourier3DCoeff W (coordDerivVec r g) n =
      Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ) * fourier3DCoeff W g n := by
  have hlt : -W / 2 < W / 2 := by linarith
  have hsub : W / 2 - (-W / 2) = W := by ring
  have hcd_cont : Continuous (coordDerivVec r g) :=
    (contDiff_coordDerivVec (m := 0) hg r).continuous
  have hupd_deriv : ∀ (x : Vec3) (s : Fin 3) (t : ℝ),
      HasDerivAt (fun a : ℝ => (WithLp.toLp 2 (Function.update x.ofLp s a) : Vec3)) (stdBasis s) t := by
    intro x s t
    have heq : (fun a : ℝ => (WithLp.toLp 2 (Function.update x.ofLp s a) : Vec3)) =
        fun a => WithLp.toLp 2 (Function.update x.ofLp s 0) + a • stdBasis s := by
      funext a; ext j
      by_cases hj : j = s
      · subst hj; simp [stdBasis]
      · simp [stdBasis, hj]
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (stdBasis s)).const_add
      (WithLp.toLp 2 (Function.update x.ofLp s 0))
  have h1d_ibp : ∀ (x : Vec3),
      fourierCoeffOn hlt (fun t => coordDerivVec r g (WithLp.toLp 2 (Function.update x.ofLp r t))) (n r) =
        Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ) *
          fourierCoeffOn hlt (fun t => g (WithLp.toLp 2 (Function.update x.ofLp r t))) (n r) := fun x => by
    have hf1 : ∀ t : ℝ,
        HasDerivAt (fun a => g (WithLp.toLp 2 (Function.update x.ofLp r a)))
          (coordDerivVec r g (WithLp.toLp 2 (Function.update x.ofLp r t))) t := fun t => by
      exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hupd_deriv x r t)
    have hf'_cont : Continuous (fun t => coordDerivVec r g (WithLp.toLp 2 (Function.update x.ofLp r t))) :=
      hcd_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
        by_cases hj : j = r
        · subst hj
          have : (fun a : ℝ => Function.update x.ofLp j a j) = id := funext fun a => Function.update_self j a x.ofLp
          rw [this]; exact continuous_id
        · have : (fun a : ℝ => Function.update x.ofLp r a j) = fun _ => x.ofLp j :=
            funext fun a => Function.update_of_ne hj a x.ofLp
          rw [this]; exact continuous_const))
    have h0l : g (WithLp.toLp 2 (Function.update x.ofLp r (-W / 2))) = 0 :=
      hvan _ ⟨r, by simp only [Function.update_self]; rw [abs_of_neg (by linarith : -W / 2 < 0)]; linarith⟩
    have h0r : g (WithLp.toLp 2 (Function.update x.ofLp r (W / 2))) = 0 :=
      hvan _ ⟨r, by simp only [Function.update_self]; rw [abs_of_pos (by linarith : 0 < W / 2)]⟩
    exact fourierCoeffOn_deriv1_of_vanish hW hf1 hf'_cont h0l h0r (n r)
  have hfc_const_mul : ∀ (c : ℂ) (f : ℝ → ℂ) (k : ℤ),
      fourierCoeffOn hlt (fun t => c * f t) k = c * fourierCoeffOn hlt f k := fun c f k => by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [hsub, Complex.real_smul, smul_eq_mul, one_div]
    rw [mul_left_comm c ((W⁻¹ : ℝ) : ℂ)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  -- Helper: permute coordinates so axis `r` is the innermost coordinate (`x2`).
  have hperm_axis : ∀ (σ : Equiv.Perm (Fin 3)) (h : Vec3 → ℂ), Continuous h →
      fourier3DCoeff W h n =
        fourier3DCoeff W (fun x => h (WithLp.toLp 2 (x.ofLp ∘ σ))) (n ∘ σ.symm) := by
    intro σ h hh
    unfold fourier3DCoeff
    congr 1
    let e : Vec3 ≃ᵐ Vec3 :=
      (vecMeasurableEquivPi 3).trans
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ).trans
          (vecMeasurableEquivPi 3).symm)
    have he_mp : MeasurePreserving e volume volume :=
      (measurePreserving_vecMeasurableEquivPi 3).symm.comp
        ((MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 3 => (volume : Measure ℝ)) σ).comp
          (measurePreserving_vecMeasurableEquivPi 3))
    have he_apply : ∀ (x : Vec3) (i : Fin 3), (e x) i = x (σ.symm i) := fun x i => by
      change (Equiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ x.ofLp) i = x (σ.symm i)
      conv_lhs => rw [← σ.apply_symm_apply i]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) σ x.ofLp (σ.symm i)
    have he_cube : closedCenteredCube W = e ⁻¹' closedCenteredCube W := by
      ext x
      simp only [closedCenteredCube, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro hx i; rw [he_apply]; exact hx (σ.symm i)
      · intro hx i; simpa [he_apply] using hx (σ i)
    conv_lhs => rw [he_cube]
    have hcongr : ∀ x : Vec3, fourier3DMode W (-n) x * h x =
        (fun y => fourier3DMode W (-(n ∘ σ.symm)) y * h (WithLp.toLp 2 (y.ofLp ∘ σ))) (e x) := fun x => by
      dsimp only
      have harg : (WithLp.toLp 2 ((e x).ofLp ∘ σ) : Vec3) = x := by
        ext i; change (e x) (σ i) = x i; rw [he_apply, σ.symm_apply_apply]
      rw [harg]
      congr 1
      unfold fourier3DMode
      have hprod := Fintype.prod_equiv σ.symm
        (fun i : Fin 3 => fourier1DExp W (-(n (σ.symm i))) ((e x) i))
        (fun j : Fin 3 => fourier1DExp W (-(n j)) (x j))
        (fun i => by rw [he_apply])
      exact hprod.symm
    simp_rw [hcongr]
    exact he_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun y => fourier3DMode W (-(n ∘ σ.symm)) y * h (WithLp.toLp 2 (y.ofLp ∘ σ))) (closedCenteredCube W)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap r 2
  have hσ_2 : σ 2 = r := Equiv.swap_apply_right r 2
  have hσ_r : σ r = 2 := Equiv.swap_apply_left r 2
  have hσ_symm : σ.symm = σ := Equiv.symm_swap r 2
  have hcont_perm : ∀ (h : Vec3 → ℂ), Continuous h →
      Continuous (fun x : Vec3 => h (WithLp.toLp 2 (x.ofLp ∘ σ))) := fun h hh =>
    hh.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (σ i)))
  rw [hperm_axis σ (coordDerivVec r g) hcd_cont, hperm_axis σ g hg.continuous,
    fourier3DCoeff_eq_iterated hW (hcont_perm (coordDerivVec r g) hcd_cont) (n ∘ σ.symm),
    fourier3DCoeff_eq_iterated hW (hcont_perm g hg.continuous) (n ∘ σ.symm)]
  have hinner : ∀ x0 x1 : ℝ,
      fourierCoeffOn hlt
          (fun x2 => coordDerivVec r g (WithLp.toLp 2 ((WithLp.toLp 2 ![x0, x1, x2] : Vec3).ofLp ∘ σ)))
          ((n ∘ σ.symm) 2) =
        Complex.I * (((2 * Real.pi / W) * (n r : ℝ) : ℝ) : ℂ) *
          fourierCoeffOn hlt
            (fun x2 => g (WithLp.toLp 2 ((WithLp.toLp 2 ![x0, x1, x2] : Vec3).ofLp ∘ σ)))
            ((n ∘ σ.symm) 2) := fun x0 x1 => by
    have hn2 : (n ∘ σ.symm) 2 = n r := by simp [hσ_symm, hσ_2]
    rw [hn2]
    let base : Vec3 := WithLp.toLp 2 ((WithLp.toLp 2 ![x0, x1, (0 : ℝ)] : Vec3).ofLp ∘ σ)
    have hupd : ∀ t : ℝ,
        (WithLp.toLp 2 ((WithLp.toLp 2 ![x0, x1, t] : Vec3).ofLp ∘ σ) : Vec3) =
          WithLp.toLp 2 (Function.update base.ofLp r t) := fun t => by
      ext j
      by_cases hj : j = r
      · subst hj
        simp [Function.update_self, hσ_r]
      · simp only [Function.update_of_ne hj, base, Function.comp_apply]
        have hne2 : σ j ≠ 2 := by
          intro heq
          apply hj
          have := congrArg σ heq
          simpa [σ] using this
        rcases (show σ j = 0 ∨ σ j = 1 ∨ σ j = 2 by omega) with h0 | h1 | h2
        · rw [h0]; rfl
        · rw [h1]; rfl
        · exact absurd h2 hne2
    have h1 := h1d_ibp base
    simp_rw [hupd]
    exact h1
  simp_rw [hinner, hfc_const_mul]

private lemma fourier3DCoeff_iterOptDeriv {W : ℝ} (hW : 0 < W) :
    ∀ (m : ℕ) (p : Fin m → Option (Fin 3)) {g : Vec3 → ℂ},
      ContDiff ℝ ((m : ℕ∞)) g → VanishesOutsideOpenCube W g →
      ∀ n : Fin 3 → ℤ,
        fourier3DCoeff W (iterOptDeriv m p g) n =
          (∏ t : Fin m, optFreqC W n (p t)) * fourier3DCoeff W g n
  | 0, _, _, _, _, _ => by simp [iterOptDeriv]
  | m + 1, p, g, hg, hvan, n => by
    have hgm : ContDiff ℝ ((m : ℕ∞)) g := hg.of_le (by norm_cast; omega)
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (iterOptDeriv m (Fin.tail p) g) :=
      contDiff_iterOptDeriv m 1 (Fin.tail p) (by simpa only [Nat.add_comm 1 m] using hg)
    have hvanm : VanishesOutsideOpenCube W (iterOptDeriv m (Fin.tail p) g) :=
      vanishesOutsideOpenCube_iterOptDeriv m (Fin.tail p) hgm hvan
    have hih := fourier3DCoeff_iterOptDeriv hW m (Fin.tail p) hgm hvan n
    rw [Fin.prod_univ_succ]
    unfold iterOptDeriv optDeriv
    cases h0 : p 0 with
    | none =>
      rw [hih]; simp [optFreqC, Fin.tail]
    | some r =>
      rw [fourier3DCoeff_coordDerivVec hW hcd1 hvanm r n, hih]
      simp only [optFreqC, Fin.tail]; ring

/-- **Exact order-`m` periodic Sobolev Parseval identity** for `χ_W u` (`u ∈ C^m(ℝ³)`). -/
theorem hasSum_sobolevWeight_pow_fourier3DCoeff {W : ℝ} (hW : 0 < W) (m : ℕ)
    {u : Vec3 → ℂ} (hu : ContDiff ℝ ((m : ℕ∞)) u) :
    HasSum
      (fun n : Fin 3 → ℤ =>
        sobolevWeight W n ^ m * ‖fourier3DCoeff W (fun x => (cutoff3D W x : ℂ) * u x) n‖ ^ 2)
      ((W⁻¹ ^ 3) * ∑ p : Fin m → Option (Fin 3),
        ∫ x in closedCenteredCube W,
          ‖iterOptDeriv m p (fun y => (cutoff3D W y : ℂ) * u y) x‖ ^ 2) := by
  let v : Vec3 → ℂ := fun x => (cutoff3D W x : ℂ) * u x
  have hv_cd : ContDiff ℝ ((m : ℕ∞)) v :=
    ((contDiff_cutoff3DC W).of_le (by simp)).mul hu
  have hv_van : VanishesOutsideOpenCube W v := vanishesOutsideOpenCube_cutoff3D_mul W u
  have hp_sum : ∀ p : Fin m → Option (Fin 3),
      HasSum (fun n : Fin 3 → ℤ => ‖fourier3DCoeff W (iterOptDeriv m p v) n‖ ^ 2)
        ((W⁻¹ ^ 3) * ∫ x in closedCenteredCube W, ‖iterOptDeriv m p v x‖ ^ 2) := fun p =>
    hasSum_sq_fourier3DCoeff hW
      ((contDiff_iterOptDeriv m 0 p (by simpa only [Nat.zero_add] using hv_cd)).continuous)
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin m → Option (Fin 3)))) fun p _ => hp_sum p
  rw [← Finset.mul_sum] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [sobolevWeight_pow_eq_sum_optFreqC W n m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fourier3DCoeff_iterOptDeriv hW m p hv_cd hv_van n, norm_mul, mul_pow]

/-- Exact universal Leibniz expansion of `iterOptDeriv m p (χ * u)` in terms of smooth scalar
coefficients depending only on `(m, p, χ)`. -/
private lemma exists_leibniz_iterOptDeriv (χ : Vec3 → ℂ) (hχ : ContDiff ℝ ∞ χ) :
    ∀ (m : ℕ) (p : Fin m → Option (Fin 3)),
      ∃ c : (Fin m → Option (Fin 3)) → Vec3 → ℂ,
        (∀ q, ContDiff ℝ ∞ (c q)) ∧
        ∀ (u : Vec3 → ℂ), ContDiff ℝ ((m : ℕ∞)) u → ∀ x : Vec3,
          iterOptDeriv m p (fun y => χ y * u y) x =
            ∑ q : Fin m → Option (Fin 3), c q x * iterOptDeriv m q u x
  | 0, _ => by
    refine ⟨fun _ => χ, fun _ => hχ, fun u _ x => ?_⟩
    simp [iterOptDeriv]
  | m + 1, p => by
    classical
    obtain ⟨c₀, hc₀_cd, hc₀_eq⟩ := exists_leibniz_iterOptDeriv χ hχ m (Fin.tail p)
    cases hp0 : p 0 with
    | none =>
      let c : (Fin (m + 1) → Option (Fin 3)) → Vec3 → ℂ := fun q =>
        if q 0 = none then c₀ (Fin.tail q) else fun _ => 0
      refine ⟨c, fun q => ?_, fun u hu x => ?_⟩
      · dsimp only [c]; split_ifs
        · exact hc₀_cd _
        · exact contDiff_const
      · have hum : ContDiff ℝ ((m : ℕ∞)) u := hu.of_le (by norm_cast; omega)
        unfold iterOptDeriv optDeriv
        rw [hp0]
        dsimp only
        rw [hc₀_eq u hum x]
        let e : (Fin (m + 1) → Option (Fin 3)) ≃ Option (Fin 3) × (Fin m → Option (Fin 3)) :=
          Fin.consEquiv (fun _ : Fin (m + 1) => Option (Fin 3)) |>.symm
        conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
        have hsome : ∀ r : Fin 3,
            ∑ q : Fin m → Option (Fin 3),
              c (e.symm (some r, q)) x *
                (match e.symm (some r, q) 0 with
                  | none => iterOptDeriv m (Fin.tail (e.symm (some r, q))) u
                  | some s => coordDerivVec s (iterOptDeriv m (Fin.tail (e.symm (some r, q))) u)) x = 0 := fun r =>
          Finset.sum_eq_zero fun q _ => by
            have hq0 : e.symm (some r, q) 0 = some r := rfl
            simp [c, hq0]
        simp only [hsome, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hq0 : e.symm (none, q) 0 = none := rfl
        have hqt : Fin.tail (e.symm (none, q)) = q := by ext t; rfl
        simp only [c, hq0, ↓reduceIte, hqt]
    | some r =>
      let c : (Fin (m + 1) → Option (Fin 3)) → Vec3 → ℂ := fun q =>
        match q 0 with
        | none => coordDerivVec r (c₀ (Fin.tail q))
        | some s => if s = r then c₀ (Fin.tail q) else fun _ => 0
      refine ⟨c, fun q => ?_, fun u hu x => ?_⟩
      · dsimp only [c]
        cases q 0 with
        | none =>
          rw [contDiff_infty]
          intro k
          exact contDiff_coordDerivVec ((hc₀_cd _).of_le (by simp)) r
        | some s =>
          dsimp only
          split_ifs
          · exact hc₀_cd _
          · exact contDiff_const
      · have hum : ContDiff ℝ ((m : ℕ∞)) u := hu.of_le (by norm_cast; omega)
        have hfn : iterOptDeriv m (Fin.tail p) (fun y => χ y * u y) =
            fun y => ∑ q : Fin m → Option (Fin 3), c₀ q y * iterOptDeriv m q u y :=
          funext fun y => hc₀_eq u hum y
        unfold iterOptDeriv optDeriv
        rw [hp0]
        dsimp only
        rw [hfn]
        have hterm_cd : ∀ q : Fin m → Option (Fin 3),
            ContDiff ℝ (1 : ℕ∞) (iterOptDeriv m q u) := fun q =>
          contDiff_iterOptDeriv m 1 q (by simpa only [Nat.add_comm 1 m] using hu)
        have hsum_deriv :
            coordDerivVec r (fun y => ∑ q : Fin m → Option (Fin 3), c₀ q y * iterOptDeriv m q u y) x =
              ∑ q : Fin m → Option (Fin 3),
                (coordDerivVec r (c₀ q) x * iterOptDeriv m q u x +
                  c₀ q x * coordDerivVec r (iterOptDeriv m q u) x) := by
          have hd : ∀ q : Fin m → Option (Fin 3),
              HasFDerivAt (fun y => c₀ q y * iterOptDeriv m q u y)
                (c₀ q x • fderiv ℝ (iterOptDeriv m q u) x +
                  iterOptDeriv m q u x • fderiv ℝ (c₀ q) x) x := fun q =>
            ((hc₀_cd q).differentiable (by simp) x).hasFDerivAt.mul
              ((hterm_cd q).differentiable (by simp) x).hasFDerivAt
          have htot := HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => hd q
          unfold coordDerivVec
          rw [htot.fderiv, sum_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
        rw [hsum_deriv, Finset.sum_add_distrib]
        let e : (Fin (m + 1) → Option (Fin 3)) ≃ Option (Fin 3) × (Fin m → Option (Fin 3)) :=
          Fin.consEquiv (fun _ : Fin (m + 1) => Option (Fin 3)) |>.symm
        conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun q _ => ?_
          have hq0 : e.symm (none, q) 0 = none := rfl
          have hqt : Fin.tail (e.symm (none, q)) = q := by ext t; rfl
          simp only [c, hq0, hqt]
        · have hpick : ∀ s : Fin 3,
              ∑ q : Fin m → Option (Fin 3),
                c (e.symm (some s, q)) x *
                  (match e.symm (some s, q) 0 with
                    | none => iterOptDeriv m (Fin.tail (e.symm (some s, q))) u
                    | some t => coordDerivVec t (iterOptDeriv m (Fin.tail (e.symm (some s, q))) u)) x =
              if s = r then ∑ q : Fin m → Option (Fin 3), c₀ q x * coordDerivVec r (iterOptDeriv m q u) x
              else 0 := fun s => by
            by_cases hsr : s = r
            · subst hsr
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hq0 : e.symm (some s, q) 0 = some s := rfl
              have hqt : Fin.tail (e.symm (some s, q)) = q := by ext t; rfl
              simp only [c, hq0, ↓reduceIte, hqt]
            · simp only [hsr, ↓reduceIte]
              exact Finset.sum_eq_zero fun q _ => by
                have hq0 : e.symm (some s, q) 0 = some s := rfl
                simp [c, hq0, hsr]
          simp only [hpick, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Uniform pointwise `H^m` Leibniz inequality on `closedCenteredCube W`: there exists `C ≥ 0`
(depending only on `W, m`) such that for every `u ∈ C^m(ℝ³)` and `x ∈ closedCenteredCube W`,
`∑_p ‖iterOptDeriv m p (χ_W * u) x‖² ≤ C * ∑_q ‖iterOptDeriv m q u x‖²`. -/
private lemma exists_cutoff3D_leibniz_bound (W : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec3 → ℂ), ContDiff ℝ ((m : ℕ∞)) u → ∀ x ∈ closedCenteredCube W,
      ∑ p : Fin m → Option (Fin 3), ‖iterOptDeriv m p (fun y => (cutoff3D W y : ℂ) * u y) x‖ ^ 2 ≤
        C * ∑ q : Fin m → Option (Fin 3), ‖iterOptDeriv m q u x‖ ^ 2 := by
  have hχ : ContDiff ℝ ∞ (fun x : Vec3 => (cutoff3D W x : ℂ)) := contDiff_cutoff3DC W
  have hex : ∀ p : Fin m → Option (Fin 3), ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ (u : Vec3 → ℂ), ContDiff ℝ ((m : ℕ∞)) u → ∀ x ∈ closedCenteredCube W,
        ‖iterOptDeriv m p (fun y => (cutoff3D W y : ℂ) * u y) x‖ ^ 2 ≤
          Cp * ∑ q : Fin m → Option (Fin 3), ‖iterOptDeriv m q u x‖ ^ 2 := fun p => by
    obtain ⟨c, hc_cd, hc_eq⟩ := exists_leibniz_iterOptDeriv _ hχ m p
    have hbd : ∀ q : Fin m → Option (Fin 3), ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedCenteredCube W, ‖c q x‖ ≤ M := fun q => by
      obtain ⟨M, hM⟩ := (isCompact_closedCenteredCube W).exists_bound_of_continuousOn (hc_cd q).continuous.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
    choose M hM_nn hM using hbd
    refine ⟨∑ q : Fin m → Option (Fin 3), M q ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun u hu x hx => ?_⟩
    rw [hc_eq u hu x]
    have htri : ‖∑ q : Fin m → Option (Fin 3), c q x * iterOptDeriv m q u x‖ ≤
        ∑ q : Fin m → Option (Fin 3), M q * ‖iterOptDeriv m q u x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM q x hx) (norm_nonneg _)
    calc ‖∑ q : Fin m → Option (Fin 3), c q x * iterOptDeriv m q u x‖ ^ 2
        ≤ (∑ q : Fin m → Option (Fin 3), M q * ‖iterOptDeriv m q u x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ q : Fin m → Option (Fin 3), M q ^ 2) *
            ∑ q : Fin m → Option (Fin 3), ‖iterOptDeriv m q u x‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ M fun q => ‖iterOptDeriv m q u x‖
  choose Cp hCp_nn hCp using hex
  refine ⟨∑ p : Fin m → Option (Fin 3), Cp p, Finset.sum_nonneg fun _ _ => hCp_nn _, fun u hu x hx => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => hCp p u hu x hx

/-! #### 5.4 Smooth Gaussian field version in `H^{j+2}(B)` and `C^j(B̄)` for arbitrary `j : ℕ` -/

/-- Weighted `H^{j+2}` Fourier coefficient vector of `u : Vec3 → ℂ` on `[-W/2, W/2]³` (`W = n_e + 4`). -/
def modeSobolevCj (n_e : ℝ) (hn : 0 < n_e) (j : ℕ) (u : Vec3 → ℂ)
    (hu : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) u) : ScalarSobolevL2 :=
  let W : ℝ := n_e + 4
  have hW : 0 < W := by dsimp only [W]; linarith
  ⟨fun n => ((sobolevWeightCj W j n : ℝ) : ℂ) *
      fourier3DCoeff W (fun x => (cutoff3D W x : ℂ) * u x) n, by
    refine memℓp_gen ?_
    have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
    simp_rw [hr, Real.rpow_two, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeightCj_pos W j _).le, sobolevWeightCj_sq]
    exact (hasSum_sobolevWeight_pow_fourier3DCoeff hW (j + 2) hu).summable⟩

lemma norm_sq_modeSobolevCj (n_e : ℝ) (hn : 0 < n_e) (j : ℕ) (u : Vec3 → ℂ)
    (hu : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) u) :
    ‖modeSobolevCj n_e hn j u hu‖ ^ 2 =
      ((n_e + 4)⁻¹ ^ 3) * ∑ p : Fin (j + 2) → Option (Fin 3),
        ∫ x in closedCenteredCube (n_e + 4),
          ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D (n_e + 4) y : ℂ) * u y) x‖ ^ 2 := by
  have hW : 0 < n_e + 4 := by linarith
  rw [scalarSobolevL2_norm_sq_eq]
  have hcongr : (fun n : Fin 3 → ℤ => ‖modeSobolevCj n_e hn j u hu n‖ ^ 2) =
      fun n => sobolevWeight (n_e + 4) n ^ (j + 2) *
        ‖fourier3DCoeff (n_e + 4) (fun x => (cutoff3D (n_e + 4) x : ℂ) * u x) n‖ ^ 2 := by
    funext n
    change ‖((sobolevWeightCj (n_e + 4) j n : ℝ) : ℂ) *
        fourier3DCoeff (n_e + 4) (fun x => (cutoff3D (n_e + 4) x : ℂ) * u x) n‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeightCj_pos (n_e + 4) j n).le, sobolevWeightCj_sq]
  rw [hcongr]
  exact (hasSum_sobolevWeight_pow_fourier3DCoeff hW (j + 2) hu).tsum_eq

/-- On `closedCenteredCube n_e`, `sobolevEmbedCj` recovers the exact `C^j` jet of `u`. -/
theorem sobolevEmbedCj_modeSobolevCj (n_e : ℝ) (hn : 0 < n_e) (j : ℕ) (u : Vec3 → ℂ)
    (hu : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) u) (γ : MultiIdx3 j) (x : closedCenteredCube n_e) :
    sobolevEmbedCj n_e hn j (modeSobolevCj n_e hn j u hu) γ x = multiPartial γ u x.1 := by
  rw [sobolevEmbedCj_apply]
  -- On the open cube `(-(n_e+2)/2, (n_e+2)/2)³ ⊃ closedCenteredCube n_e`,
  -- `sobolevEvalCj (n_e + 4) j (modeSobolevCj ...) = u` identically!
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by
    have h2 : ((2 : ℕ) : ℕ∞) ≤ ((j + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
    exact WithTop.coe_le_coe.2 h2)
  have hopen : IsOpen {y : Vec3 | ∀ r : Fin 3, |y r| < (n_e + 2) / 2} := by
    have heq : {y : Vec3 | ∀ r : Fin 3, |y r| < (n_e + 2) / 2} =
        ⋂ r : Fin 3, {y : Vec3 | |y r| < (n_e + 2) / 2} := by ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun r =>
      isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r).abs) continuous_const
  have hx_mem : x.1 ∈ {y : Vec3 | ∀ r : Fin 3, |y r| < (n_e + 2) / 2} := fun r => by
    have hxr := x.2 r; linarith
  have hev : sobolevEvalCj (n_e + 4) j (modeSobolevCj n_e hn j u hu) =ᶠ[𝓝 x.1] u := by
    filter_upwards [hopen.mem_nhds hx_mem] with y hy
    have hW4_pos : 0 < n_e + 4 := by linarith
    have hy_cube2 : y ∈ closedCenteredCube (n_e + 2) := fun r => (hy r).le
    have hy_cube4 : y ∈ closedCenteredCube (n_e + 4) := closedCenteredCube_mono (by linarith) hy_cube2
    have hinv := hasSum_fourier3D_cutoff_mul hW4_pos hu2 hy_cube4
    have hterm : (fun n : Fin 3 → ℤ =>
        (((sobolevWeightCj (n_e + 4) j n)⁻¹ : ℝ) : ℂ) * modeSobolevCj n_e hn j u hu n *
          fourier3DMode (n_e + 4) n y) =
        fun n => (((sobolevWeight (n_e + 4) n)⁻¹ : ℝ) : ℂ) *
          fourier3DCoeff (n_e + 4) (oneSubLapCutoff (n_e + 4) u) n *
          fourier3DMode (n_e + 4) n y := by
      funext n
      rw [← fourier3DCoeff_oneSubLapCutoff hW4_pos hu2 n]
      change (((sobolevWeightCj (n_e + 4) j n)⁻¹ : ℝ) : ℂ) *
          (((sobolevWeightCj (n_e + 4) j n : ℝ) : ℂ) *
            fourier3DCoeff (n_e + 4) (fun z => (cutoff3D (n_e + 4) z : ℂ) * u z) n) *
          fourier3DMode (n_e + 4) n y = _
      have hne1 : ((sobolevWeightCj (n_e + 4) j n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (sobolevWeightCj_pos (n_e + 4) j n).ne'
      have hne2 : ((sobolevWeight (n_e + 4) n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (sobolevWeight_pos (n_e + 4) n).ne'
      rw [Complex.ofReal_inv, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne1, one_mul,
        ← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
    have hcut : cutoff3D (n_e + 4) y = 1 := by
      rw [show n_e + 4 = (n_e + 2) + 2 by ring]
      exact cutoff3D_eq_one_of_mem hy_cube2
    rw [sobolevEvalCj, hterm, hinv.tsum_eq, hcut, Complex.ofReal_one, one_mul]
  exact (iterDirDeriv_congr_nhds (multiIdxOrder γ) (multiIdxDirs γ) hev).eq_of_nhds

private lemma contDiff_inner_comp {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (w : ℌ) {m : ℕ} {f : Vec3 → ℌ} (hf : ContDiff ℝ ((m : ℕ∞)) f) :
    ContDiff ℝ ((m : ℕ∞)) (fun x : Vec3 => ⟪w, f x⟫_ℂ) :=
  ((innerSL ℂ w).restrictScalars ℝ).contDiff.comp hf

/-- Mode Sobolev coefficient vector for a `C^{j+2}` family `f : Vec3 → ℌ` along a Hilbert basis `b`. -/
def smoothModeSobolev {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (b : HilbertBasis ι ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) (m : ι) : ScalarSobolevL2 :=
  modeSobolevCj n_e hn j (fun x => ⟪b m, f x⟫_ℂ) (contDiff_inner_comp (b m) hf)

/-- Square-summability `∑_m ‖smoothModeSobolev b n_e hn j hf m‖² < ∞` in `H^{j+2}(B)` via Bessel's
inequality and the universal `H^{j+2}` Leibniz bound. -/
theorem summable_norm_sq_smoothModeSobolev {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) :
    Summable fun m : ι => ‖smoothModeSobolev b n_e hn j hf m‖ ^ 2 := by
  set W : ℝ := n_e + 4
  have hW : 0 < W := by dsimp only [W]; linarith
  obtain ⟨C, hC_nn, hC⟩ := exists_cutoff3D_leibniz_bound W (j + 2)
  have hq_bd : ∀ q : Fin (j + 2) → Option (Fin 3),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closedCenteredCube W, ‖iterOptDeriv (j + 2) q f x‖ ^ 2 ≤ K := fun q => by
    have hcont : Continuous (fun x => ‖iterOptDeriv (j + 2) q f x‖ ^ 2) :=
      ((contDiff_iterOptDeriv (j + 2) 0 q (by simpa only [Nat.zero_add] using hf)).continuous.norm).pow 2
    obtain ⟨K, hK⟩ := (isCompact_closedCenteredCube W).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun x hx => ?_⟩
    have h1 := hK x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose K hK_nn hK using hq_bd
  let M : ℝ := ∑ q : Fin (j + 2) → Option (Fin 3), K q
  have hbessel : ∀ (s : Finset ι) (v : ℌ), ∑ m ∈ s, ‖⟪b m, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := fun s v => by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply, b.repr.norm_map] at h
    exact (h.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq h.tsum_eq
  refine summable_of_sum_le (fun _ => sq_nonneg _)
    (c := (W⁻¹ ^ 3) * (C * (volume.real (closedCenteredCube W) * M))) fun s => ?_
  have hcd_m : ∀ m : ι, ContDiff ℝ (((j + 2 : ℕ) : ℕ∞))
      (fun y : Vec3 => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) := fun m =>
    ((contDiff_cutoff3DC W).of_le (by simp)).mul (contDiff_inner_comp (b m) hf)
  have hnorm_m : ∀ m : ι, ‖smoothModeSobolev b n_e hn j hf m‖ ^ 2 =
      (W⁻¹ ^ 3) * ∫ x in closedCenteredCube W,
        ∑ p : Fin (j + 2) → Option (Fin 3),
          ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2 := fun m => by
    rw [smoothModeSobolev, norm_sq_modeSobolevCj]
    congr 1
    have hint : ∀ p ∈ (Finset.univ : Finset (Fin (j + 2) → Option (Fin 3))),
        IntegrableOn (fun x => ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2)
          (closedCenteredCube W) volume := fun p _ =>
      (((contDiff_iterOptDeriv (j + 2) 0 p (by simpa only [Nat.zero_add] using hcd_m m)).continuous.norm).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube W)
    exact (integral_finsetSum Finset.univ hint).symm
  simp_rw [hnorm_m, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_m : ∀ m ∈ s, IntegrableOn
      (fun x => ∑ p : Fin (j + 2) → Option (Fin 3),
        ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2)
      (closedCenteredCube W) volume := fun m _ =>
    integrable_finsetSum Finset.univ fun p _ =>
      (((contDiff_iterOptDeriv (j + 2) 0 p (by simpa only [Nat.zero_add] using hcd_m m)).continuous.norm).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube W)
  rw [← integral_finsetSum s hint_m]
  have hpt : ∀ x ∈ closedCenteredCube W,
      ∑ m ∈ s, ∑ p : Fin (j + 2) → Option (Fin 3),
          ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2 ≤
        C * M := fun x hx => by
    calc ∑ m ∈ s, ∑ p : Fin (j + 2) → Option (Fin 3),
            ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2
        ≤ ∑ m ∈ s, C * ∑ q : Fin (j + 2) → Option (Fin 3),
            ‖iterOptDeriv (j + 2) q (fun y => ⟪b m, f y⟫_ℂ) x‖ ^ 2 :=
          Finset.sum_le_sum fun m _ => hC (fun y => ⟪b m, f y⟫_ℂ) (contDiff_inner_comp (b m) hf) x hx
      _ = C * ∑ q : Fin (j + 2) → Option (Fin 3), ∑ m ∈ s,
            ‖⟪b m, iterOptDeriv (j + 2) q f x⟫_ℂ‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => ?_
          have h1 := iterOptDeriv_comp_clm ((innerSL ℂ (b m)).restrictScalars ℝ) (j + 2) q hf x
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) h1
      _ ≤ C * ∑ q : Fin (j + 2) → Option (Fin 3), ‖iterOptDeriv (j + 2) q f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hbessel s _) hC_nn
      _ ≤ C * M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hK q x hx) hC_nn
  have hint_lhs : IntegrableOn
      (fun x => ∑ m ∈ s, ∑ p : Fin (j + 2) → Option (Fin 3),
        ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2)
      (closedCenteredCube W) volume :=
    integrable_finsetSum s hint_m
  have hint_rhs : IntegrableOn (fun _ : Vec3 => C * M) (closedCenteredCube W) volume :=
    integrableOn_const (isCompact_closedCenteredCube W).measure_lt_top.ne
  calc ∫ x in closedCenteredCube W,
        ∑ m ∈ s, ∑ p : Fin (j + 2) → Option (Fin 3),
          ‖iterOptDeriv (j + 2) p (fun y => (cutoff3D W y : ℂ) * ⟪b m, f y⟫_ℂ) x‖ ^ 2
      ≤ ∫ _x in closedCenteredCube W, (C * M) :=
        setIntegral_mono_on hint_lhs hint_rhs (measurableSet_closedCenteredCube W) hpt
    _ = C * (volume.real (closedCenteredCube W) * M) := by
        rw [setIntegral_const, smul_eq_mul]; ring

/-- `H^{j+2}(B)`-valued Gaussian field version `∈ Lp ScalarSobolevL2 2 (qMeasure ι)`. -/
def smoothFieldH {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) :
    Lp ScalarSobolevL2 2 (qMeasure ι) :=
  hilbertGaussianSeries (smoothModeSobolev b n_e hn j hf)
    (summable_norm_sq_smoothModeSobolev b n_e hn j hf)

/-- `C^j(B̄)`-valued Banach-space Gaussian field version `∈ Lp (CJetSpace n_e j) 2 (qMeasure ι)`. -/
def smoothFieldCj {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) :
    Lp (CJetSpace n_e j) 2 (qMeasure ι) :=
  banachFieldVersion (sobolevEmbedCj n_e hn j) (smoothModeSobolev b n_e hn j hf)
    (summable_norm_sq_smoothModeSobolev b n_e hn j hf)

/-- Sample-path `C^j(ℝ³; ℂ)` realization `R_q(x)` evaluated directly from `smoothFieldH`. -/
def smoothFieldPath {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) (q : QSpace ι) : Vec3 → ℂ :=
  sobolevEvalCj (n_e + 4) j ((smoothFieldH b n_e hn j hf : QSpace ι → ScalarSobolevL2) q)

/-- **Paper I, Remark 3.4 (`rem:smooth`) — General `C^j(B̄)` smooth version theorem**:
For ANY complex Hilbert space `ℌ`, Hilbert basis `b`, box `B = closedCenteredCube n_e` (`n_e > 0`),
arbitrary regularity order `j : ℕ`, and any `C^{j+2}` family `f : Vec3 → ℌ`, the Gaussian field
`smoothFieldPath b n_e hn j hf` satisfies:
1. Every sample path `q ↦ R_q` is genuinely `ContDiff ℝ j` on all of `ℝ³`.
2. For `qMeasure ι`-a.e. `q`, its `C^j(B̄)` jet `multiPartial γ R_q` agrees simultaneously for all
   `|γ| ≤ j` and `x ∈ B̄` with `smoothFieldCj b n_e hn j hf q ∈ C^j(B̄)`.
3. For every `x ∈ B̄` and every `|γ| ≤ j`, `q ↦ ∂^γ R_q(x)` agrees `qMeasure ι`-a.e. with the
   Q-space Segal field `qField b (∂^γ f_x)` (and in particular `R_q(x) = qField b (f x)` a.e.). -/
theorem paperI_remark_3_4_smooth_version {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) :
    (∀ q : QSpace ι, ContDiff ℝ ((j : ℕ∞)) (smoothFieldPath b n_e hn j hf q)) ∧
    (∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (γ : MultiIdx3 j) (x : closedCenteredCube n_e),
      multiPartial γ (smoothFieldPath b n_e hn j hf q) x.1 =
        ((smoothFieldCj b n_e hn j hf : QSpace ι → CJetSpace n_e j) q) γ x) ∧
    (∀ (γ : MultiIdx3 j) (x : closedCenteredCube n_e),
      (fun q : QSpace ι => multiPartial γ (smoothFieldPath b n_e hn j hf q) x.1) =ᵐ[qMeasure ι]
        (qField b (multiPartial γ f x.1) : QSpace ι → ℂ)) := by
  have h1 : ∀ q : QSpace ι, ContDiff ℝ ((j : ℕ∞)) (smoothFieldPath b n_e hn j hf q) := fun q =>
    contDiff_sobolevEvalCj (by linarith) j _
  have h2 : ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (γ : MultiIdx3 j) (x : closedCenteredCube n_e),
      multiPartial γ (smoothFieldPath b n_e hn j hf q) x.1 =
        ((smoothFieldCj b n_e hn j hf : QSpace ι → CJetSpace n_e j) q) γ x := by
    filter_upwards [(sobolevEmbedCj n_e hn j).coeFn_compLp (smoothFieldH b n_e hn j hf)] with q hq γ x
    change multiPartial γ (sobolevEvalCj (n_e + 4) j ((smoothFieldH b n_e hn j hf : QSpace ι → ScalarSobolevL2) q)) x.1 =
      (((sobolevEmbedCj n_e hn j).compLp (smoothFieldH b n_e hn j hf) : QSpace ι → CJetSpace n_e j) q) γ x
    rw [hq, sobolevEmbedCj_apply]
  refine ⟨h1, h2, fun γ x => ?_⟩
  have hfunc := banachFieldVersion_functional_ae (sobolevEmbedCj n_e hn j)
    (summable_norm_sq_smoothModeSobolev b n_e hn j hf) (evalCJetCLM n_e j γ x)
  have hrepr :
      (⟨fun m : ι => evalCJetCLM n_e j γ x
          (sobolevEmbedCj n_e hn j (smoothModeSobolev b n_e hn j hf m)),
        memℓp_functional_comp (summable_norm_sq_smoothModeSobolev b n_e hn j hf)
          ((evalCJetCLM n_e j γ x).comp (sobolevEmbedCj n_e hn j))⟩ : lp (fun _ : ι => ℂ) 2) =
      b.repr (multiPartial γ f x.1) := by
    ext m
    change sobolevEmbedCj n_e hn j (smoothModeSobolev b n_e hn j hf m) γ x =
      (b.repr (multiPartial γ f x.1)) m
    rw [smoothModeSobolev, sobolevEmbedCj_modeSobolevCj, b.repr_apply_apply]
    exact multiPartial_comp_clm ((innerSL ℂ (b m)).restrictScalars ℝ) γ
      (hf.of_le (by norm_cast; omega)) x.1
  rw [hrepr] at hfunc
  filter_upwards [h2, hfunc] with q hq2 hqf
  rw [hq2 γ x]
  exact hqf

/-- **Paper I, Remark 3.4 (`rem:smooth`) — Almost-sure `C^j(B̄)` subsequence convergence**:
For a countable Hilbert basis `b : HilbertBasis ℕ ℂ ℌ`, there is a strictly increasing subsequence
`φ : ℕ → ℕ` such that the finite-mode partial sums converge `qMeasure ℕ`-a.s. to
`smoothFieldCj b n_e hn j hf` in the `C^j(B̄)` Banach norm (and `smoothFieldH` in `H^{j+2}`). -/
theorem paperI_remark_3_4_smooth_subseq_ae {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ℕ ℂ ℌ) (n_e : ℝ) (hn : 0 < n_e) (j : ℕ)
    {f : Vec3 → ℌ} (hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ q : QSpace ℕ ∂qMeasure ℕ,
        Tendsto
          (fun k => ∑ m ∈ Finset.range (φ k),
            (q m : ℂ) • sobolevEmbedCj n_e hn j (smoothModeSobolev b n_e hn j hf m))
          atTop (𝓝 ((smoothFieldCj b n_e hn j hf : QSpace ℕ → CJetSpace n_e j) q)) :=
  banachFieldVersion_exists_ae_tendsto_subseq (sobolevEmbedCj n_e hn j)
    (summable_norm_sq_smoothModeSobolev b n_e hn j hf)

/-! #### 5.5 Concrete instantiation for Paper I's band-limited vector potential `ballFormVec` -/

private lemma norm_cexp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hftc : Complex.exp (Complex.I * (t : ℂ)) - 1 =
      ∫ s in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * (s : ℂ)) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s _ => by
      have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    have hc : Continuous (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ))) := by fun_prop
    simpa [Complex.exp_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)).symm
  rw [hftc]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ 1 := fun s _ => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma norm_cexp_I_sub_one_sub_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 := by
  have hftc : Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ) =
      ∫ s in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) - 1 - Complex.I * (r : ℂ))
          (Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) s := fun s _ => by
      have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      have h2 := ((h1.cexp).sub_const 1).sub h1
      convert h2 using 1; ring
    have hc : Continuous (fun s : ℝ => Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) := by fun_prop
    simpa [Complex.exp_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)).symm
  rw [hftc]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)‖ ≤ |t| := fun s hs => by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hs_le : |s| ≤ |t| := by
      rw [Set.mem_uIoc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_neg (lt_of_lt_of_le h1 h2)]; linarith
    exact (norm_cexp_I_sub_one_le s).trans hs_le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [sq_abs, sq] using hle

private lemma memLp_phaseShiftBall (x : Vec3) (g : BallFieldSpace) :
    MemLp (fun k : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • (g.1 : Vec3 → Vec3C) k) 2 volume := by
  have hcont : Continuous (fun k : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by fun_prop
  refine (Lp.memLp g.1).norm.mono' (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g.1))
    (Eventually.of_forall fun k => ?_)
  rw [norm_smul, show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Phase shift `(phaseShiftBall x g)(k) = e^{-i ⟪k, x⟫} g(k)` on `BallFieldSpace`. -/
private def phaseShiftBall (x : Vec3) (g : BallFieldSpace) : BallFieldSpace :=
  ⟨(memLp_phaseShiftBall x g).toLp _, by
    change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → ((memLp_phaseShiftBall x g).toLp _ : Vec3 → Vec3C) k = 0
    filter_upwards [(memLp_phaseShiftBall x g).coeFn_toLp, g.2] with k hk hg hge
    rw [hk, hg hge, smul_zero]⟩

private lemma phaseShiftBall_coeFn_ae (x : Vec3) (g : BallFieldSpace) :
    ((phaseShiftBall x g).1 : Vec3 → Vec3C) =ᵐ[volume]
      fun k => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • (g.1 : Vec3 → Vec3C) k :=
  (memLp_phaseShiftBall x g).coeFn_toLp

private lemma memLp_multNegIKBall (r : Fin 3) (g : BallFieldSpace) :
    MemLp (fun k : Vec3 =>
      if ‖k‖ < Real.pi then (-Complex.I * (k r : ℂ)) • (g.1 : Vec3 → Vec3C) k else 0) 2 volume := by
  have hopen : IsOpen {k : Vec3 | ‖k‖ < Real.pi} := isOpen_lt continuous_norm continuous_const
  have hm1 : AEStronglyMeasurable (fun k : Vec3 => (-Complex.I * (k r : ℂ)) • (g.1 : Vec3 → Vec3C) k) volume :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable g.1)
  have hm : AEStronglyMeasurable (fun k : Vec3 =>
      if ‖k‖ < Real.pi then (-Complex.I * (k r : ℂ)) • (g.1 : Vec3 → Vec3C) k else 0) volume :=
    (hm1.indicator hopen.measurableSet).congr (Eventually.of_forall fun k => by simp [Set.indicator])
  refine ((Lp.memLp g.1).norm.const_mul Real.pi).mono' hm (Eventually.of_forall fun k => ?_)
  split_ifs with hk
  · rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hkr : |k r| ≤ Real.pi := ((PiLp.norm_apply_le k r).trans hk.le)
    exact mul_le_mul_of_nonneg_right hkr (norm_nonneg _)
  · rw [norm_zero]; exact mul_nonneg Real.pi_pos.le (norm_nonneg _)

/-- Bounded momentum multiplication `(-i k_r) 1_{|k| < π}` on `BallFieldSpace`. -/
private def multNegIKBall (r : Fin 3) (g : BallFieldSpace) : BallFieldSpace :=
  ⟨(memLp_multNegIKBall r g).toLp _, by
    change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → ((memLp_multNegIKBall r g).toLp _ : Vec3 → Vec3C) k = 0
    filter_upwards [(memLp_multNegIKBall r g).coeFn_toLp] with k hk hge
    rw [hk]; simp [not_lt.2 hge]⟩

private lemma multNegIKBall_coeFn_ae (r : Fin 3) (g : BallFieldSpace) :
    ((multNegIKBall r g).1 : Vec3 → Vec3C) =ᵐ[volume]
      fun k => if ‖k‖ < Real.pi then (-Complex.I * (k r : ℂ)) • (g.1 : Vec3 → Vec3C) k else 0 :=
  (memLp_multNegIKBall r g).coeFn_toLp

private def phaseShiftBallDerivCLM (g : BallFieldSpace) (x : Vec3) : Vec3 →L[ℝ] BallFieldSpace :=
  LinearMap.mkContinuous
    { toFun := fun v => ∑ r : Fin 3, (v r : ℂ) • phaseShiftBall x (multNegIKBall r g)
      map_add' := fun v w => by
        simp only [PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun (c : ℝ) (v : Vec3) => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
        rfl }
    (∑ r : Fin 3, ‖phaseShiftBall x (multNegIKBall r g)‖)
    fun v => by
      change ‖∑ r : Fin 3, (v r : ℂ) • phaseShiftBall x (multNegIKBall r g)‖ ≤ _
      calc ‖∑ r : Fin 3, (v r : ℂ) • phaseShiftBall x (multNegIKBall r g)‖
          ≤ ∑ r : Fin 3, ‖(v r : ℂ) • phaseShiftBall x (multNegIKBall r g)‖ := norm_sum_le _ _
        _ ≤ ∑ r : Fin 3, ‖phaseShiftBall x (multNegIKBall r g)‖ * ‖v‖ :=
            Finset.sum_le_sum fun r _ => by
              rw [norm_smul, Complex.norm_real, mul_comm]
              exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v r) (norm_nonneg _)
        _ = (∑ r : Fin 3, ‖phaseShiftBall x (multNegIKBall r g)‖) * ‖v‖ :=
            (Finset.sum_mul _ _ _).symm

private lemma hasFDerivAt_phaseShiftBall (g : BallFieldSpace) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => phaseShiftBall y g) (phaseShiftBallDerivCLM g x) x := by
  let L : Vec3 →L[ℝ] BallFieldSpace := phaseShiftBallDerivCLM g x
  have hrem_le : ∀ h : Vec3,
      ‖phaseShiftBall (x + h) g - phaseShiftBall x g - L h‖ ≤ Real.pi ^ 2 * ‖g‖ * ‖h‖ ^ 2 := fun h => by
    have hL_ae : ((L h).1 : Vec3 → Vec3C) =ᵐ[volume] fun k =>
        if ‖k‖ < Real.pi then
          (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (-Complex.I * (⟪k, h⟫_ℝ : ℂ))) • (g.1 : Vec3 → Vec3C) k
        else 0 := by
      let t : Fin 3 → Lp Vec3C 2 (volume : Measure Vec3) := fun r =>
        (h r : ℂ) • (phaseShiftBall x (multNegIKBall r g)).1
      have hsum_val : (L h).1 = t 0 + t 1 + t 2 := by
        change (∑ r : Fin 3, (h r : ℂ) • phaseShiftBall x (multNegIKBall r g)).1 = t 0 + t 1 + t 2
        rw [Fin.sum_univ_three]; rfl
      have hterm_ae : ∀ r : Fin 3,
          (t r : Vec3 → Vec3C) =ᵐ[volume]
            fun k => if ‖k‖ < Real.pi then
              (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (-Complex.I * ((h r * k r : ℝ) : ℂ))) • (g.1 : Vec3 → Vec3C) k
            else 0 := fun r => by
        filter_upwards [Lp.coeFn_smul (h r : ℂ) (phaseShiftBall x (multNegIKBall r g)).1,
          phaseShiftBall_coeFn_ae x (multNegIKBall r g),
          multNegIKBall_coeFn_ae r g] with k h1 h2 h3
        rw [h1, Pi.smul_apply, h2, h3]
        split_ifs
        · rw [smul_smul, smul_smul]; congr 1; push_cast; ring
        · simp
      rw [hsum_val]
      filter_upwards [Lp.coeFn_add (t 0 + t 1) (t 2), Lp.coeFn_add (t 0) (t 1),
        hterm_ae 0, hterm_ae 1, hterm_ae 2] with k ha1 ha2 h0 h1 h2
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1, h2]
      split_ifs
      · rw [← add_smul, ← add_smul]
        congr 1
        have hinner : ⟪k, h⟫_ℝ = h 0 * k 0 + h 1 * k 1 + h 2 * k 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; rfl
        rw [hinner]; push_cast; ring
      · simp
    have hdiff_ae : (((phaseShiftBall (x + h) g - phaseShiftBall x g - L h).1 : Lp Vec3C 2 volume) :
        Vec3 → Vec3C) =ᵐ[volume]
        fun k => if ‖k‖ < Real.pi then
          (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            (Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 - Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ))) •
            (g.1 : Vec3 → Vec3C) k
        else 0 := by
      have hsub1 := Lp.coeFn_sub ((phaseShiftBall (x + h) g).1 - (phaseShiftBall x g).1) (L h).1
      have hsub2 := Lp.coeFn_sub (phaseShiftBall (x + h) g).1 (phaseShiftBall x g).1
      filter_upwards [hsub1, hsub2, phaseShiftBall_coeFn_ae (x + h) g,
        phaseShiftBall_coeFn_ae x g, hL_ae, g.2] with k hs1 hs2 hp1 hp2 hl hg0
      change (((phaseShiftBall (x + h) g).1 - (phaseShiftBall x g).1 - (L h).1 : Lp Vec3C 2 volume) :
        Vec3 → Vec3C) k = _
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hp1, hp2, hl]
      split_ifs with hk
      · rw [← sub_smul, ← sub_smul]
        congr 1
        have hadd : -Complex.I * (⟪k, x + h⟫_ℝ : ℂ) =
            -Complex.I * (⟪k, x⟫_ℝ : ℂ) + Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ) := by
          rw [inner_add_right]; push_cast; ring
        rw [hadd, Complex.exp_add]; push_cast; ring
      · rw [hg0 (not_lt.1 hk), smul_zero, smul_zero, sub_self, sub_zero]
    change ‖(phaseShiftBall (x + h) g - phaseShiftBall x g - L h).1‖ ≤ Real.pi ^ 2 * ‖g.1‖ * ‖h‖ ^ 2
    have hconst : Real.pi ^ 2 * ‖g.1‖ * ‖h‖ ^ 2 = (Real.pi ^ 2 * ‖h‖ ^ 2) * ‖g.1‖ := by ring
    rw [hconst, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 * ‖h‖ ^ 2),
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g.1).eLpNorm_lt_top.ne) ?_
    rw [eLpNorm_congr_ae hdiff_ae]
    have hsm : ENNReal.ofReal (Real.pi ^ 2 * ‖h‖ ^ 2) * eLpNorm (g.1 : Vec3 → Vec3C) 2 volume =
        eLpNorm ((Real.pi ^ 2 * ‖h‖ ^ 2) • (g.1 : Vec3 → Vec3C)) 2 volume := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    rw [hsm]
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).congr hdiff_ae) (Eventually.of_forall fun k => ?_)
    change ‖_‖ ≤ ‖(Real.pi ^ 2 * ‖h‖ ^ 2) • (g.1 : Vec3 → Vec3C) k‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    split_ifs with hk
    · rw [norm_smul, norm_mul,
        show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := norm_cexp_I_sub_one_sub_le (-⟪k, h⟫_ℝ)
      have h2 : (-⟪k, h⟫_ℝ) ^ 2 ≤ Real.pi ^ 2 * ‖h‖ ^ 2 := by
        rw [neg_sq]
        have hcs : |⟪k, h⟫_ℝ| ≤ ‖k‖ * ‖h‖ := abs_real_inner_le_norm k h
        have hcs2 : |⟪k, h⟫_ℝ| ≤ Real.pi * ‖h‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg h))
        calc ⟪k, h⟫_ℝ ^ 2 = |⟪k, h⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.pi * ‖h‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs2 2
          _ = Real.pi ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ _
      exact h1.trans h2
    · rw [norm_zero]; positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  let δ : ℝ := c / (Real.pi ^ 2 * ‖g‖ + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  calc ‖phaseShiftBall (x + h) g - phaseShiftBall x g - L h‖
      ≤ Real.pi ^ 2 * ‖g‖ * ‖h‖ ^ 2 := hrem_le h
    _ = (Real.pi ^ 2 * ‖g‖ * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hlt : Real.pi ^ 2 * ‖g‖ * ‖h‖ ≤ (Real.pi ^ 2 * ‖g‖ + 1) * δ := by
          have h1 : Real.pi ^ 2 * ‖g‖ * ‖h‖ ≤ (Real.pi ^ 2 * ‖g‖ + 1) * ‖h‖ := by
            nlinarith [norm_nonneg h]
          exact h1.trans (mul_le_mul_of_nonneg_left hh.le (by positivity))
        have hcancel : (Real.pi ^ 2 * ‖g‖ + 1) * δ = c := by
          dsimp only [δ]; field_simp [show Real.pi ^ 2 * ‖g‖ + 1 ≠ 0 by positivity]
        linarith

private lemma contDiff_phaseShiftBall_nat :
    ∀ (m : ℕ) (g : BallFieldSpace), ContDiff ℝ ((m : ℕ∞)) (fun x : Vec3 => phaseShiftBall x g)
  | 0, g => by
    change ContDiff ℝ 0 (fun x : Vec3 => phaseShiftBall x g)
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x => (hasFDerivAt_phaseShiftBall g x).continuousAt
  | m + 1, g => by
    rw [show (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) + 1 from by norm_cast,
      contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hasFDerivAt_phaseShiftBall g x).differentiableAt, fun h => absurd h (by simp), fun v => ?_⟩
    have heq : (fun x : Vec3 => fderiv ℝ (fun y => phaseShiftBall y g) x v) =
        fun x => ∑ r : Fin 3, (((v r : ℂ) • ContinuousLinearMap.id ℂ BallFieldSpace).restrictScalars ℝ)
          (phaseShiftBall x (multNegIKBall r g)) :=
      funext fun x => by rw [(hasFDerivAt_phaseShiftBall g x).fderiv]; rfl
    rw [heq]
    refine ContDiff.sum fun r _ => ?_
    exact (((v r : ℂ) • ContinuousLinearMap.id ℂ BallFieldSpace).restrictScalars ℝ).contDiff.comp
      (contDiff_phaseShiftBall_nat m (multNegIKBall r g))

/-- **Infinite smoothness of Paper I's band-limited coupling vector `x ↦ ballFormVec x i`**. -/
theorem contDiff_ballFormVec (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : Vec3 => ballFormVec x i) := by
  have heq : (fun x : Vec3 => ballFormVec x i) = fun x => phaseShiftBall x (ballFormVec 0 i) := by
    funext x
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [phaseShiftBall_coeFn_ae x (ballFormVec 0 i),
      couplingVec_coeFn_ae bandCouplingData x i,
      couplingVec_coeFn_ae bandCouplingData 0 i] with k h1 h2 h3
    rw [h1]
    change (couplingVec bandCouplingData x i).toLp k =
      Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • (couplingVec bandCouplingData 0 i).toLp k
    rw [h2, h3]
    unfold couplingVecFun
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, smul_smul]
    congr 1
    rw [neg_zero, Complex.exp_zero, mul_one]
    ring_nf
  rw [heq, contDiff_infty]
  exact fun m => contDiff_phaseShiftBall_nat m (ballFormVec 0 i)

/-- **Paper I, Remark 3.4 (`rem:smooth`) — Concrete `C^j(B̄)` real-valued smooth version of the
band-limited vector potential `A_q(x) = (A_{q,0}(x), A_{q,1}(x), A_{q,2}(x))`** for ANY `j : ℕ`,
any box `B = closedCenteredCube n_e` (`n_e > 0`), and any `ballFieldConj`-real Hilbert basis `b`:
1. Every sample path `x ↦ A_{q,i}(x)` is genuinely `ContDiff ℝ j` on all of `ℝ³`.
2. For `qMeasure ι`-a.e. `q`, every partial derivative `∂^γ A_{q,i}(x)` (`|γ| ≤ j`, `x ∈ B̄`) is
   simultaneously real-valued (`.im = 0`) and equals the corresponding `C^j(B̄)` Banach-space jet.
3. For every `x ∈ B̄`, `|γ| ≤ j`, and `i : Fin 3`, `q ↦ ∂^γ A_{q,i}(x)` agrees `qMeasure ι`-a.e.
   with the Q-space Segal field `qField b (∂^γ (ballFormVec · i) x)`. -/
theorem paperI_remark_3_4_bandSmoothField {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) (j : ℕ) (i : Fin 3) :
    let hf : ContDiff ℝ (((j + 2 : ℕ) : ℕ∞)) (fun x : Vec3 => ballFormVec x i) :=
      (contDiff_ballFormVec i).of_le (by simp)
    (∀ q : QSpace ι, ContDiff ℝ ((j : ℕ∞)) (smoothFieldPath b n_e hn j hf q)) ∧
    (∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (γ : MultiIdx3 j) (x : closedCenteredCube n_e),
      (multiPartial γ (smoothFieldPath b n_e hn j hf q) x.1).im = 0) ∧
    (∀ (γ : MultiIdx3 j) (x : closedCenteredCube n_e),
      (fun q : QSpace ι => multiPartial γ (smoothFieldPath b n_e hn j hf q) x.1) =ᵐ[qMeasure ι]
        (qField b (multiPartial γ (fun y : Vec3 => ballFormVec y i) x.1) : QSpace ι → ℂ)) := by
  intro hf
  obtain ⟨hcd, hjet, heval⟩ := paperI_remark_3_4_smooth_version b n_e hn j hf
  refine ⟨hcd, ?_, heval⟩
  -- Reality of every `multiPartial γ (ballFormVec · i) x`: `ballFieldConj.toEquiv` is ℝ-linear and
  -- fixes `ballFormVec y i` for all `y : Vec3`, hence fixes all its ℝ-derivatives!
  let Jclm : BallFieldSpace →L[ℝ] BallFieldSpace :=
    LinearMap.mkContinuous
      { toFun := fun v => ballFieldConj.toEquiv v
        map_add' := fun v w => map_add ballFieldConj.toEquiv v w
        map_smul' := fun (r : ℝ) (v : BallFieldSpace) => by
          change ballFieldConj.toEquiv ((r : ℂ) • v) = (r : ℂ) • ballFieldConj.toEquiv v
          rw [map_smulₛₗ, Complex.conj_ofReal] }
      1 fun v => by rw [one_mul]; exact (ballFieldConj.toEquiv.norm_map v).le
  have hreal_part : ∀ (γ : MultiIdx3 j) (x : Vec3),
      ballFieldConj.IsReal (multiPartial γ (fun y : Vec3 => ballFormVec y i) x) := fun γ x => by
    change Jclm (multiPartial γ (fun y : Vec3 => ballFormVec y i) x) =
      multiPartial γ (fun y : Vec3 => ballFormVec y i) x
    rw [← multiPartial_comp_clm Jclm γ (hf.of_le (by norm_cast; omega)) x]
    have hfix : (fun y : Vec3 => Jclm (ballFormVec y i)) = fun y => ballFormVec y i :=
      funext fun y => ballFormVec_isReal y i
    rw [hfix]
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (closedCenteredCube n_e)
  have : Countable D := hD_count.to_subtype
  have him_pt : ∀ (γ : MultiIdx3 j) (d : D), ∀ᵐ q : QSpace ι ∂qMeasure ι,
      (multiPartial γ (smoothFieldPath b n_e hn j hf q) d.1.1).im = 0 := fun γ d => by
    filter_upwards [heval γ d.1, qField_real_im_zero hb (hreal_part γ d.1.1)] with q h1 h2
    rw [h1]; exact h2
  filter_upwards [ae_all_iff.mpr fun γ => ae_all_iff.mpr fun d => him_pt γ d] with q hq γ x
  have hcont : Continuous (fun y : closedCenteredCube n_e =>
      (multiPartial γ (smoothFieldPath b n_e hn j hf q) y.1).im) :=
    Complex.continuous_im.comp
      ((contDiff_iterDirDeriv (multiIdxOrder γ) 0 (multiIdxDirs γ)
        (by simpa only [Nat.zero_add] using (hcd q).of_le (by norm_cast; exact γ.2))).continuous.comp
        continuous_subtype_val)
  have hcl : IsClosed {y : closedCenteredCube n_e |
      (multiPartial γ (smoothFieldPath b n_e hn j hf q) y.1).im = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : D ⊆ {y : closedCenteredCube n_e |
      (multiPartial γ (smoothFieldPath b n_e hn j hf q) y.1).im = 0} := fun y hy => hq γ ⟨y, hy⟩
  have huniv := Set.eq_univ_of_subset (hcl.closure_subset_iff.mpr hsub) hD_dense.closure_eq
  have hmem : x ∈ {y : closedCenteredCube n_e |
      (multiPartial γ (smoothFieldPath b n_e hn j hf q) y.1).im = 0} := by rw [huniv]; trivial
  exact hmem

end RemarkSmooth

/-! ### Section 6: Proposition A.2 (`prop:A2`) — Infinite-Dimensional Continuum Operators on `L²(ℝ³; ℂ³)` -/

section PropositionA2Continuum

open PauliFierzUV.Foundations.Analysis.Fourier

/-! #### 6.1 Positive operator calculus, resolvent inversion, and operator monotonicity of `opSqrt` -/

section OpSqrtMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma real_smul_clm_eq_complex (r : ℝ) (T : H →L[ℂ] H) :
    r • T = (r : ℂ) • T := by
  ext v
  simp [Complex.coe_smul]

private lemma opPos_of_isSelfAdjoint_re_nonneg {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hre : ∀ v : H, 0 ≤ (⟪v, T v⟫_ℂ).re) : T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨T.isSelfAdjoint_iff_isSymmetric.1 hsa, fun v => ?_⟩
  have hsym : ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := (T.isSelfAdjoint_iff_isSymmetric.1 hsa) v v
  have hconj : starRingEnd ℂ ⟪T v, v⟫_ℂ = ⟪T v, v⟫_ℂ := by
    rw [inner_conj_symm, hsym]
  have him : (⟪T v, v⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1 hconj
  have hre' : (⟪T v, v⟫_ℂ).re = (⟪v, T v⟫_ℂ).re := congrArg Complex.re hsym
  rw [RCLike.nonneg_iff, RCLike.re_to_complex, RCLike.im_to_complex, hre']
  exact ⟨hre v, him⟩

private lemma opPos_one : (1 : H →L[ℂ] H).IsPositive := by
  refine opPos_of_isSelfAdjoint_re_nonneg (IsSelfAdjoint.one _) fun v => ?_
  have hre : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [one_apply_eq_self, hre]
  exact sq_nonneg ‖v‖

private lemma opPos_add {X Y : H →L[ℂ] H} (hX : X.IsPositive) (hY : Y.IsPositive) :
    (X + Y).IsPositive := by
  refine opPos_of_isSelfAdjoint_re_nonneg
    ((isSelfAdjoint_of_isPositive hX).add (isSelfAdjoint_of_isPositive hY)) fun v => ?_
  rw [add_apply, inner_add_right, Complex.add_re]
  exact add_nonneg (hX.re_inner_nonneg_right v) (hY.re_inner_nonneg_right v)

private lemma opPos_smul_real {c : ℝ} (hc : 0 ≤ c) {X : H →L[ℂ] H} (hX : X.IsPositive) :
    (c • X).IsPositive := by
  have hsa : IsSelfAdjoint (c • X) := by
    change star (c • X) = c • X
    rw [star_smul, star_trivial, isSelfAdjoint_of_isPositive hX]
  refine opPos_of_isSelfAdjoint_re_nonneg hsa fun v => ?_
  rw [smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
  exact mul_nonneg hc (hX.re_inner_nonneg_right v)

private lemma opPos_smul_complex {c : ℝ} (hc : 0 ≤ c) {X : H →L[ℂ] H} (hX : X.IsPositive) :
    ((c : ℂ) • X).IsPositive := by
  rw [← real_smul_clm_eq_complex]; exact opPos_smul_real hc hX

private lemma opPos_conj_adjoint {T : H →L[ℂ] H} (hT : T.IsPositive) (S : H →L[ℂ] H) :
    (S.adjoint.comp (T.comp S)).IsPositive := by
  have hTadj : T.adjoint = T := isSelfAdjoint_of_isPositive hT
  have hsa : IsSelfAdjoint (S.adjoint.comp (T.comp S)) := by
    change (S.adjoint.comp (T.comp S)).adjoint = S.adjoint.comp (T.comp S)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hTadj, ContinuousLinearMap.comp_assoc]
  refine opPos_of_isSelfAdjoint_re_nonneg hsa fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact hT.re_inner_nonneg_right (S v)

private lemma opPos_cfc {X : H →L[ℂ] H} (hX : X.IsPositive) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ X)) (hf_nn : ∀ s ∈ spectrum ℝ X, 0 ≤ f s) :
    (cfc f X).IsPositive := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  let Q : H →L[ℂ] H := cfc (fun s : ℝ => Real.sqrt (f s)) X
  have hQsa : IsSelfAdjoint Q := cfc_predicate _ X
  have hQcont : ContinuousOn (fun s : ℝ => Real.sqrt (f s)) (spectrum ℝ X) :=
    Real.continuous_sqrt.comp_continuousOn hf
  have hQmul : Q.adjoint.comp Q = cfc f X := by
    have hadj : Q.adjoint = Q := hQsa
    rw [hadj]
    change Q * Q = cfc f X
    dsimp only [Q]
    rw [← cfc_mul (fun s => Real.sqrt (f s)) (fun s => Real.sqrt (f s)) X hQcont hQcont]
    exact cfc_congr fun s hs => Real.mul_self_sqrt (hf_nn s hs)
  rw [← hQmul]
  have h := ContinuousLinearMap.isPositive_self_comp_adjoint Q.adjoint
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

private lemma opNorm_le_one_of_adjoint_mul_self_le_one {Z : H →L[ℂ] H}
    (hZ : ((1 : H →L[ℂ] H) - Z.adjoint.comp Z).IsPositive) :
    ((1 : H →L[ℂ] H) - Z.comp Z.adjoint).IsPositive := by
  have hnormZ : ‖Z‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound Z zero_le_one fun v => ?_
    have hre := hZ.re_inner_nonneg_right v
    rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      inner_sub_right, ContinuousLinearMap.adjoint_inner_right, RCLike.re_to_complex,
      Complex.sub_re] at hre
    have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
    have hZv : (⟪Z v, Z v⟫_ℂ).re = ‖Z v‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (Z v)
    rw [hvv, hZv] at hre
    nlinarith [norm_nonneg (Z v), norm_nonneg v]
  have hnormAdj : ‖Z.adjoint‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hsa : IsSelfAdjoint ((1 : H →L[ℂ] H) - Z.comp Z.adjoint) := by
    refine (IsSelfAdjoint.one _).sub ?_
    change (Z.comp Z.adjoint).adjoint = Z.comp Z.adjoint
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  refine opPos_of_isSelfAdjoint_re_nonneg hsa fun v => ?_
  rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, Complex.sub_re]
  have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hAv : (⟪Z.adjoint v, Z.adjoint v⟫_ℂ).re = ‖Z.adjoint v‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (Z.adjoint v)
  rw [hvv, hAv]
  have hle : ‖Z.adjoint v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (ContinuousLinearMap.le_opNorm Z.adjoint v).trans
      (mul_le_mul_of_nonneg_right hnormAdj (norm_nonneg v))
  nlinarith [norm_nonneg (Z.adjoint v), norm_nonneg v]

/-- Uniqueness of the positive operator square root: if `S ≥ 0` and `S * S = B`, then `S = opSqrt B`. -/
theorem opSqrt_unique {S B : H →L[ℂ] H} (hS : S.IsPositive) (hsq : S * S = B) :
    opSqrt B = S := by
  have hsa : IsSelfAdjoint S := isSelfAdjoint_of_isPositive hS
  unfold opSqrt
  rw [← hsq, ← sq, ← cfc_comp_pow Real.sqrt 2 S Real.continuous_sqrt.continuousOn hsa]
  have hcongr : cfc (fun x : ℝ => Real.sqrt (x ^ 2)) S = cfc (fun x : ℝ => x) S :=
    cfc_congr fun x hx => Real.sqrt_sq (spectrum_nonneg_of_isPositive hS x hx)
  rw [hcongr, cfc_id' ℝ S hsa]

lemma opSqrt_smul_real {c : ℝ} (hc : 0 ≤ c) {B : H →L[ℂ] H} (hB : B.IsPositive) :
    opSqrt (c • B) = Real.sqrt c • opSqrt B := by
  refine opSqrt_unique (opPos_smul_real (Real.sqrt_nonneg c) (opSqrt_isPositive hB)) ?_
  rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, opSqrt_mul_self hB]

lemma opSqrt_smul_complex {c : ℝ} (hc : 0 ≤ c) {B : H →L[ℂ] H} (hB : B.IsPositive) :
    opSqrt ((c : ℂ) • B) = ((Real.sqrt c : ℝ) : ℂ) • opSqrt B := by
  rw [← real_smul_clm_eq_complex, ← real_smul_clm_eq_complex]
  exact opSqrt_smul_real hc hB

lemma opSqrt_one : opSqrt (1 : H →L[ℂ] H) = 1 :=
  opSqrt_unique opPos_one (one_mul _)

omit [CompleteSpace H] in
lemma opTrace_mono {ι : Type*} (b : HilbertBasis ι ℂ H) {X Y : H →L[ℂ] H}
    (hXY : (Y - X).IsPositive) : opTrace b X ≤ opTrace b Y := by
  unfold opTrace
  refine ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  have hre := hXY.re_inner_nonneg_right (b i)
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hre
  linarith

omit [CompleteSpace H] in
lemma opTrace_smul_real {ι : Type*} (b : HilbertBasis ι ℂ H) {c : ℝ} (hc : 0 ≤ c)
    (X : H →L[ℂ] H) :
    opTrace b (c • X) = ENNReal.ofReal c * opTrace b X := by
  unfold opTrace
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [smul_apply, ← Complex.coe_smul, inner_smul_right,
    Complex.re_ofReal_mul, ENNReal.ofReal_mul hc]

omit [CompleteSpace H] in
lemma opTrace_smul_complex {ι : Type*} (b : HilbertBasis ι ℂ H) {c : ℝ} (hc : 0 ≤ c)
    (X : H →L[ℂ] H) :
    opTrace b ((c : ℂ) • X) = ENNReal.ofReal c * opTrace b X := by
  rw [← real_smul_clm_eq_complex]; exact opTrace_smul_real b hc X

/-- Positive resolvent `(X + t · 1)⁻¹ := cfc (fun s => (max s 0 + t)⁻¹) X` for `X ≥ 0`, `t > 0`. -/
def resolventPos (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (fun s : ℝ => (max s 0 + t)⁻¹) X

private lemma continuous_resolventFn {t : ℝ} (ht : 0 < t) :
    Continuous (fun s : ℝ => (max s 0 + t)⁻¹) :=
  ((continuous_id.max continuous_const).add continuous_const).inv₀ fun s =>
    (add_pos_of_nonneg_of_pos (le_max_right s 0) ht).ne'

private lemma resolventPos_isSelfAdjoint (X : H →L[ℂ] H) (t : ℝ) :
    IsSelfAdjoint (resolventPos X t) :=
  cfc_predicate _ X

private lemma resolventPos_isPositive {X : H →L[ℂ] H} (hX : X.IsPositive) {t : ℝ} (ht : 0 < t) :
    (resolventPos X t).IsPositive :=
  opPos_cfc hX (continuous_resolventFn ht).continuousOn fun s _ =>
    inv_nonneg.2 (add_nonneg (le_max_right s 0) ht.le)

private lemma add_smul_one_eq_cfc {X : H →L[ℂ] H} (hX : X.IsPositive) (t : ℝ) :
    X + t • (1 : H →L[ℂ] H) = cfc (fun s : ℝ => s + t) X := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  rw [cfc_add X (fun s : ℝ => s) (fun _ : ℝ => t) continuous_id.continuousOn
    continuous_const.continuousOn, cfc_id' ℝ X hsa, cfc_const t X,
    Algebra.algebraMap_eq_smul_one]

private lemma mul_resolventPos {X : H →L[ℂ] H} (hX : X.IsPositive) {t : ℝ} (ht : 0 < t) :
    (X + t • (1 : H →L[ℂ] H)) * resolventPos X t = 1 := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  rw [add_smul_one_eq_cfc hX t, resolventPos,
    ← cfc_mul (fun s : ℝ => s + t) (fun s : ℝ => (max s 0 + t)⁻¹) X
      (continuous_id.add continuous_const).continuousOn (continuous_resolventFn ht).continuousOn]
  have hcongr : cfc (fun s : ℝ => (s + t) * (max s 0 + t)⁻¹) X = cfc (fun _ : ℝ => (1 : ℝ)) X :=
    cfc_congr fun s hs => by
      have hs_nn : 0 ≤ s := spectrum_nonneg_of_isPositive hX s hs
      rw [max_eq_left hs_nn, mul_inv_cancel₀ (by linarith)]
  rw [hcongr, cfc_const 1 X, map_one]

private lemma resolventPos_mul {X : H →L[ℂ] H} (hX : X.IsPositive) {t : ℝ} (ht : 0 < t) :
    resolventPos X t * (X + t • (1 : H →L[ℂ] H)) = 1 := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  rw [add_smul_one_eq_cfc hX t, resolventPos,
    ← cfc_mul (fun s : ℝ => (max s 0 + t)⁻¹) (fun s : ℝ => s + t) X
      (continuous_resolventFn ht).continuousOn (continuous_id.add continuous_const).continuousOn]
  have hcongr : cfc (fun s : ℝ => (max s 0 + t)⁻¹ * (s + t)) X = cfc (fun _ : ℝ => (1 : ℝ)) X :=
    cfc_congr fun s hs => by
      have hs_nn : 0 ≤ s := spectrum_nonneg_of_isPositive hX s hs
      rw [max_eq_left hs_nn, inv_mul_cancel₀ (by linarith)]
  rw [hcongr, cfc_const 1 X, map_one]

private lemma resolventPos_le_inv {X : H →L[ℂ] H} (hX : X.IsPositive) {t : ℝ} (ht : 0 < t) :
    (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos X t).IsPositive := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  have heq : t⁻¹ • (1 : H →L[ℂ] H) - resolventPos X t =
      cfc (fun s : ℝ => t⁻¹ - (max s 0 + t)⁻¹) X := by
    rw [cfc_sub (fun _ : ℝ => t⁻¹) (fun s : ℝ => (max s 0 + t)⁻¹) X
      continuous_const.continuousOn (continuous_resolventFn ht).continuousOn,
      cfc_const t⁻¹ X, Algebra.algebraMap_eq_smul_one, resolventPos]
  rw [heq]
  refine opPos_cfc hX (continuous_const.sub (continuous_resolventFn ht)).continuousOn fun s _ => ?_
  have hle : (max s 0 + t)⁻¹ ≤ t⁻¹ :=
    inv_anti₀ ht (le_add_of_nonneg_left (le_max_right s 0))
  linarith

private lemma resolventPos_sq_le_inv_mul {X : H →L[ℂ] H} (hX : X.IsPositive) {t : ℝ} (ht : 0 < t) :
    (t⁻¹ • resolventPos X t - resolventPos X t * resolventPos X t).IsPositive := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  have hcont := continuous_resolventFn ht
  have heq : t⁻¹ • resolventPos X t - resolventPos X t * resolventPos X t =
      cfc (fun s : ℝ => t⁻¹ * (max s 0 + t)⁻¹ - (max s 0 + t)⁻¹ * (max s 0 + t)⁻¹) X := by
    unfold resolventPos
    rw [cfc_sub (fun s : ℝ => t⁻¹ * (max s 0 + t)⁻¹)
        (fun s : ℝ => (max s 0 + t)⁻¹ * (max s 0 + t)⁻¹) X
        (continuous_const.mul hcont).continuousOn (hcont.mul hcont).continuousOn,
      cfc_const_mul t⁻¹ (fun s : ℝ => (max s 0 + t)⁻¹) X hcont.continuousOn,
      cfc_mul (fun s : ℝ => (max s 0 + t)⁻¹) (fun s : ℝ => (max s 0 + t)⁻¹) X
        hcont.continuousOn hcont.continuousOn]
  rw [heq]
  refine opPos_cfc hX ((continuous_const.mul hcont).sub (hcont.mul hcont)).continuousOn fun s _ => ?_
  have hpos : 0 ≤ (max s 0 + t)⁻¹ := inv_nonneg.2 (add_nonneg (le_max_right s 0) ht.le)
  have hle : (max s 0 + t)⁻¹ ≤ t⁻¹ :=
    inv_anti₀ ht (le_add_of_nonneg_left (le_max_right s 0))
  nlinarith

/-- Operator antitonicity of the resolvent on any complex Hilbert space:
if `0 ≤ X ≤ Y` and `t > 0`, then `(Y + t · 1)⁻¹ ≤ (X + t · 1)⁻¹`. -/
theorem resolventPos_antitone {X Y : H →L[ℂ] H} (hX : X.IsPositive) (hY : Y.IsPositive)
    (hXY : (Y - X).IsPositive) {t : ℝ} (ht : 0 < t) :
    (resolventPos X t - resolventPos Y t).IsPositive := by
  have hXsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  have hYsa : IsSelfAdjoint Y := isSelfAdjoint_of_isPositive hY
  have hcA : Continuous (fun s : ℝ => Real.sqrt (max s 0 + t)) :=
    Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)
  have hcI : Continuous (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹)) :=
    Real.continuous_sqrt.comp (continuous_resolventFn ht)
  let A : H →L[ℂ] H := cfc (fun s : ℝ => Real.sqrt (max s 0 + t)) X
  let Ainv : H →L[ℂ] H := cfc (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹)) X
  let Binv : H →L[ℂ] H := cfc (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹)) Y
  have hAsa : A.adjoint = A := show IsSelfAdjoint A from cfc_predicate _ X
  have hAinv_sa : Ainv.adjoint = Ainv := show IsSelfAdjoint Ainv from cfc_predicate _ X
  have hBinv_sa : Binv.adjoint = Binv := show IsSelfAdjoint Binv from cfc_predicate _ Y
  have hAA : A * A = X + t • (1 : H →L[ℂ] H) := by
    rw [add_smul_one_eq_cfc hX t]
    dsimp only [A]
    rw [← cfc_mul _ _ X hcA.continuousOn hcA.continuousOn]
    exact cfc_congr fun s hs => by
      have hs_nn := spectrum_nonneg_of_isPositive hX s hs
      rw [Real.mul_self_sqrt (by linarith [le_max_right s 0]), max_eq_left hs_nn]
  have hAinv2 : Ainv * Ainv = resolventPos X t := by
    dsimp only [Ainv, resolventPos]
    rw [← cfc_mul _ _ X hcI.continuousOn hcI.continuousOn]
    exact cfc_congr fun s _ => Real.mul_self_sqrt (inv_nonneg.2 (by linarith [le_max_right s 0]))
  have hBinv2 : Binv * Binv = resolventPos Y t := by
    dsimp only [Binv, resolventPos]
    rw [← cfc_mul _ _ Y hcI.continuousOn hcI.continuousOn]
    exact cfc_congr fun s _ => Real.mul_self_sqrt (inv_nonneg.2 (by linarith [le_max_right s 0]))
  have hAinvA : Ainv * A = 1 := by
    dsimp only [Ainv, A]
    rw [← cfc_mul _ _ X hcI.continuousOn hcA.continuousOn]
    have hcongr : cfc (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹) * Real.sqrt (max s 0 + t)) X
        = cfc (fun _ : ℝ => (1 : ℝ)) X :=
      cfc_congr fun s _ => by
        have hpos : 0 < max s 0 + t := by linarith [le_max_right s 0]
        rw [← Real.sqrt_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne', Real.sqrt_one]
    rw [hcongr, cfc_const 1 X, map_one]
  have hAAinv : A * Ainv = 1 := by
    dsimp only [Ainv, A]
    rw [← cfc_mul _ _ X hcA.continuousOn hcI.continuousOn]
    have hcongr : cfc (fun s : ℝ => Real.sqrt (max s 0 + t) * Real.sqrt ((max s 0 + t)⁻¹)) X
        = cfc (fun _ : ℝ => (1 : ℝ)) X :=
      cfc_congr fun s _ => by
        have hpos : 0 < max s 0 + t := by linarith [le_max_right s 0]
        rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
    rw [hcongr, cfc_const 1 X, map_one]
  have hBinvYBinv : Binv * (Y + t • (1 : H →L[ℂ] H)) * Binv = 1 := by
    rw [add_smul_one_eq_cfc hY t]
    dsimp only [Binv]
    have hlin : Continuous (fun s : ℝ => s + t) := continuous_id.add continuous_const
    rw [← cfc_mul (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹)) (fun s : ℝ => s + t) Y
        hcI.continuousOn hlin.continuousOn,
      ← cfc_mul (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹) * (s + t))
        (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹)) Y
        (hcI.mul hlin).continuousOn hcI.continuousOn]
    have hcongr : cfc (fun s : ℝ => Real.sqrt ((max s 0 + t)⁻¹) * (s + t) *
        Real.sqrt ((max s 0 + t)⁻¹)) Y = cfc (fun _ : ℝ => (1 : ℝ)) Y :=
      cfc_congr fun s hs => by
        have hs_nn := spectrum_nonneg_of_isPositive hY s hs
        have hpos : 0 < s + t := by linarith
        rw [max_eq_left hs_nn]
        calc Real.sqrt (s + t)⁻¹ * (s + t) * Real.sqrt (s + t)⁻¹
            = (Real.sqrt (s + t)⁻¹ * Real.sqrt (s + t)⁻¹) * (s + t) := by ring
          _ = (s + t)⁻¹ * (s + t) := by rw [Real.mul_self_sqrt (inv_nonneg.2 hpos.le)]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
    rw [hcongr, cfc_const 1 Y, map_one]
  let Z : H →L[ℂ] H := A.comp Binv
  have hZ1 : (1 : H →L[ℂ] H) - Z.adjoint.comp Z = Binv.adjoint.comp ((Y - X).comp Binv) := by
    have hZadj : Z.adjoint = Binv.comp A := by
      dsimp only [Z]
      rw [ContinuousLinearMap.adjoint_comp, hAsa, hBinv_sa]
    change 1 - Z.adjoint * Z = Binv.adjoint * ((Y - X) * Binv)
    rw [hZadj, hBinv_sa]
    change 1 - (Binv * A) * (A * Binv) = Binv * ((Y - X) * Binv)
    have hYX : Y - X = (Y + t • (1 : H →L[ℂ] H)) - (X + t • (1 : H →L[ℂ] H)) := by abel
    rw [hYX, sub_mul, mul_sub, ← mul_assoc Binv (Y + t • (1 : H →L[ℂ] H)) Binv, hBinvYBinv,
      ← mul_assoc Binv (X + t • (1 : H →L[ℂ] H)) Binv, ← hAA]
    noncomm_ring
  have hZpos : ((1 : H →L[ℂ] H) - Z.adjoint.comp Z).IsPositive := by
    rw [hZ1]; exact opPos_conj_adjoint hXY Binv
  have hZ2 : ((1 : H →L[ℂ] H) - Z.comp Z.adjoint).IsPositive :=
    opNorm_le_one_of_adjoint_mul_self_le_one hZpos
  have hconj : Ainv.adjoint.comp (((1 : H →L[ℂ] H) - Z.comp Z.adjoint).comp Ainv) =
      resolventPos X t - resolventPos Y t := by
    have hZadj : Z.adjoint = Binv.comp A := by
      dsimp only [Z]
      rw [ContinuousLinearMap.adjoint_comp, hAsa, hBinv_sa]
    change Ainv.adjoint * ((1 - Z * Z.adjoint) * Ainv) = resolventPos X t - resolventPos Y t
    rw [hAinv_sa, hZadj]
    change Ainv * ((1 - (A * Binv) * (Binv * A)) * Ainv) = resolventPos X t - resolventPos Y t
    rw [sub_mul, one_mul, mul_sub, hAinv2]
    congr 1
    calc Ainv * ((A * Binv) * (Binv * A) * Ainv)
        = (Ainv * A) * (Binv * Binv) * (A * Ainv) := by noncomm_ring
      _ = 1 * resolventPos Y t * 1 := by rw [hAinvA, hBinv2, hAAinv]
      _ = resolventPos Y t := by rw [one_mul, mul_one]
  rw [← hconj]
  exact opPos_conj_adjoint hZ2 Ainv

private lemma resolventPos_smul_inv {A : H →L[ℂ] H} (hA : A.IsPositive) {t : ℝ} (ht : 0 < t) :
    resolventPos (t⁻¹ • A) 1 = t • resolventPos A t := by
  have hpos : (t⁻¹ • A).IsPositive := opPos_smul_real (inv_nonneg.2 ht.le) hA
  have hmul : (t⁻¹ • A + (1 : ℝ) • (1 : H →L[ℂ] H)) * (t • resolventPos A t) = 1 := by
    calc (t⁻¹ • A + (1 : ℝ) • (1 : H →L[ℂ] H)) * (t • resolventPos A t)
        = (t • (t⁻¹ • A + (1 : ℝ) • (1 : H →L[ℂ] H))) * resolventPos A t := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = (A + t • (1 : H →L[ℂ] H)) * resolventPos A t := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, one_smul]
      _ = 1 := mul_resolventPos hA ht
  calc resolventPos (t⁻¹ • A) 1
      = resolventPos (t⁻¹ • A) 1 * 1 := (mul_one _).symm
    _ = resolventPos (t⁻¹ • A) 1 * ((t⁻¹ • A + (1 : ℝ) • (1 : H →L[ℂ] H)) * (t • resolventPos A t)) := by
          rw [hmul]
    _ = (resolventPos (t⁻¹ • A) 1 * (t⁻¹ • A + (1 : ℝ) • (1 : H →L[ℂ] H))) * (t • resolventPos A t) := by
          rw [mul_assoc]
    _ = 1 * (t • resolventPos A t) := by rw [resolventPos_mul hpos one_pos]
    _ = t • resolventPos A t := one_mul _

/-- Elementary truncated resolvent integral approximation to `√x`:
`(1 / π) ∫_ε^R t^{-1/2} (1 - t (max x 0 + t)⁻¹) dt`. -/
def sqrtApprox (ε R x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t in ε..R, t ^ (-(1 / 2 : ℝ)) * (1 - t * (max x 0 + t)⁻¹)

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hdiff : ∀ y ∈ Set.Icc (0 : ℝ) u, HasDerivAt (fun z => z - Real.arctan z) (1 - (1 + y ^ 2)⁻¹) y :=
    fun y _ => (hasDerivAt_id y).sub (Real.hasDerivAt_arctan' y)
  have hmono : MonotoneOn (fun z => z - Real.arctan z) (Set.Icc (0 : ℝ) u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (fun y hy => (hdiff y (Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at hy))).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [(hdiff y (Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at hy))).deriv]
    have hle : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
    linarith
  have h0 := hmono (Set.left_mem_Icc.2 hu) (Set.right_mem_Icc.2 hu) hu
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

private lemma arctan_add_arctan_inv {u : ℝ} (hu : 0 < u) :
    Real.arctan u + Real.arctan u⁻¹ = Real.pi / 2 := by
  let f : ℝ → ℝ := fun y => Real.arctan y + Real.arctan y⁻¹
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 y := fun y hy => by
    have hy0 : y ≠ 0 := ne_of_gt hy
    have h1 := Real.hasDerivAt_arctan' y
    have h2 := (Real.hasDerivAt_arctan' y⁻¹).comp y (hasDerivAt_inv hy0)
    have hsum := h1.add h2
    have hzero : (1 + y ^ 2)⁻¹ + (1 + (y⁻¹) ^ 2)⁻¹ * -(y ^ 2)⁻¹ = 0 := by
      have hpos1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < y ^ 2 := by positivity
      have hpos3 : (0 : ℝ) < 1 + (y⁻¹) ^ 2 := by positivity
      field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
      ring
    rwa [hzero] at hsum
  have hconst : f u = f 1 :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hy, (hderiv y hy).hasFDerivAt.fderiv]
        ext; simp)
      hu (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
  have h1 : Real.arctan u + Real.arctan u⁻¹ = Real.pi / 4 + Real.pi / 4 := by
    simpa [f, inv_one, Real.arctan_one] using hconst
  linarith

private lemma sqrtApprox_bounds {ε R x : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hx : 0 ≤ x) :
    0 ≤ Real.sqrt x - sqrtApprox ε R x ∧
      Real.sqrt x - sqrtApprox ε R x ≤ (2 / Real.pi) * (Real.sqrt ε + x / Real.sqrt R) := by
  have hpi := Real.pi_pos
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero : sqrtApprox ε R 0 = 0 := by
      unfold sqrtApprox
      have hcongr : ∫ t in ε..R, t ^ (-(1 / 2 : ℝ)) * (1 - t * (max (0 : ℝ) 0 + t)⁻¹) =
          ∫ _t in ε..R, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hεR] at ht
        have htpos : 0 < t := lt_of_lt_of_le hε ht.1
        rw [max_self, zero_add, mul_inv_cancel₀ htpos.ne', sub_self, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero, mul_zero]
    rw [hzero, Real.sqrt_zero, sub_zero]
    exact ⟨le_rfl, by positivity⟩
  · -- Exact antiderivative `F(t) = 2 √x arctan(√t / √x)` on `[ε, R]`.
    let F : ℝ → ℝ := fun t => 2 * Real.sqrt x * Real.arctan (Real.sqrt t / Real.sqrt x)
    have hFderiv : ∀ t ∈ Set.uIcc ε R,
        HasDerivAt F (t ^ (-(1 / 2 : ℝ)) * (1 - t * (max x 0 + t)⁻¹)) t := by
      intro t ht
      rw [Set.uIcc_of_le hεR] at ht
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1
      have hsqrt_t : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
        simpa [one_div] using Real.hasDerivAt_sqrt htpos.ne'
      have hdiv := hsqrt_t.div_const (Real.sqrt x)
      have harc := (Real.hasDerivAt_arctan' (Real.sqrt t / Real.sqrt x)).comp t hdiv
      have hmul := harc.const_mul (2 * Real.sqrt x)
      refine hmul.congr_deriv ?_
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
      have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
      have htrpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
        rw [Real.rpow_neg htpos.le, ← Real.sqrt_eq_rpow]
      rw [max_eq_left hxpos.le, htrpow, div_pow, hsqt, hsqx]
      have hxt_ne : x + t ≠ 0 := (add_pos hxpos htpos).ne'
      have hden_ne : 1 + t / x ≠ 0 := (by positivity : (0 : ℝ) < 1 + t / x).ne'
      field_simp [hst_ne, hsx_ne, hxt_ne, hden_ne, hxpos.ne']
      ring
    have hcont_int : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t * (max x 0 + t)⁻¹))
        (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'
      · refine continuousOn_const.sub (continuousOn_id.mul (ContinuousOn.inv₀ ?_ ?_))
        · exact continuousOn_const.add continuousOn_id
        · intro t ht
          rw [max_eq_left hxpos.le]
          exact (add_pos hxpos (lt_of_lt_of_le hε ht.1)).ne'
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv
      (hcont_int.intervalIntegrable)
    have hval : sqrtApprox ε R x =
        (2 * Real.sqrt x / Real.pi) *
          (Real.arctan (Real.sqrt R / Real.sqrt x) - Real.arctan (Real.sqrt ε / Real.sqrt x)) := by
      unfold sqrtApprox
      rw [hFTC]
      dsimp only [F]; ring
    have hdiff_eq : Real.sqrt x - sqrtApprox ε R x =
        (2 * Real.sqrt x / Real.pi) *
          ((Real.pi / 2 - Real.arctan (Real.sqrt R / Real.sqrt x)) +
            Real.arctan (Real.sqrt ε / Real.sqrt x)) := by
      rw [hval]; field_simp [hpi.ne']; ring
    have huR : 0 < Real.sqrt R / Real.sqrt x := div_pos (Real.sqrt_pos.2 hR) (Real.sqrt_pos.2 hxpos)
    have huε : 0 < Real.sqrt ε / Real.sqrt x := div_pos (Real.sqrt_pos.2 hε) (Real.sqrt_pos.2 hxpos)
    have hR_tail : Real.pi / 2 - Real.arctan (Real.sqrt R / Real.sqrt x) =
        Real.arctan (Real.sqrt x / Real.sqrt R) := by
      have hinv := arctan_add_arctan_inv huR
      rw [inv_div] at hinv
      linarith
    rw [hdiff_eq, hR_tail]
    have ha1 : 0 ≤ Real.arctan (Real.sqrt x / Real.sqrt R) :=
      le_of_lt (Real.arctan_pos.2 (div_pos (Real.sqrt_pos.2 hxpos) (Real.sqrt_pos.2 hR)))
    have ha2 : 0 ≤ Real.arctan (Real.sqrt ε / Real.sqrt x) :=
      le_of_lt (Real.arctan_pos.2 huε)
    constructor
    · positivity
    · have hb1 : Real.arctan (Real.sqrt x / Real.sqrt R) ≤ Real.sqrt x / Real.sqrt R :=
        arctan_le_self_of_nonneg (by positivity)
      have hb2 : Real.arctan (Real.sqrt ε / Real.sqrt x) ≤ Real.sqrt ε / Real.sqrt x :=
        arctan_le_self_of_nonneg (by positivity)
      calc (2 * Real.sqrt x / Real.pi) *
            (Real.arctan (Real.sqrt x / Real.sqrt R) + Real.arctan (Real.sqrt ε / Real.sqrt x))
          ≤ (2 * Real.sqrt x / Real.pi) *
              (Real.sqrt x / Real.sqrt R + Real.sqrt ε / Real.sqrt x) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
        _ = (2 / Real.pi) * (Real.sqrt ε + x / Real.sqrt R) := by
            have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
            have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
            have hsR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
            field_simp [hpi.ne', hsx_ne, hsR_ne]
            nlinarith [hsqx]

private lemma continuousOn_resolventPos {X : H →L[ℂ] H} (hX : X.IsPositive)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ContinuousOn (fun t : ℝ => resolventPos X t) (Set.uIcc ε R) := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  have : CompactSpace (spectrum ℝ X) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum X)
  let Φ : C(spectrum ℝ X, ℝ) →L[ℝ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous (cfcHom (R := ℝ) hsa).toLinearMap 1 fun f => by
      rw [one_mul]; exact (norm_cfcHom X f hsa).le
  let gFun : ℝ → spectrum ℝ X → ℝ := fun t s => (max s.1 0 + max t ε)⁻¹
  have hgFun_cont : Continuous (Function.uncurry gFun) :=
    (((continuous_subtype_val.comp continuous_snd).max continuous_const).add
      (continuous_fst.max continuous_const)).inv₀ fun p =>
        (add_pos_of_nonneg_of_pos (le_max_right p.2.1 0)
          (lt_of_lt_of_le hε (le_max_right p.1 ε))).ne'
  let g : ℝ → C(spectrum ℝ X, ℝ) := fun t =>
    ⟨gFun t, hgFun_cont.comp (continuous_const.prodMk continuous_id)⟩
  refine (Φ.continuous.comp (ContinuousMap.continuous_of_continuous_uncurry g hgFun_cont)).continuousOn.congr ?_
  intro t ht
  rw [Set.uIcc_of_le hεR] at ht
  have htpos : 0 < t := lt_of_lt_of_le hε ht.1
  change resolventPos X t = cfcHom (R := ℝ) hsa (g t)
  rw [resolventPos, cfc_apply (fun s : ℝ => (max s 0 + t)⁻¹) X hsa (continuous_resolventFn htpos).continuousOn]
  congr 1; ext s; change (max s.1 0 + t)⁻¹ = gFun t s; dsimp only [gFun]; rw [max_eq_left ht.1]

private lemma continuousOn_sqrtApprox {X : H →L[ℂ] H} {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ContinuousOn (sqrtApprox ε R) (spectrum ℝ X) := by
  have : CompactSpace (spectrum ℝ X) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum X)
  let gFun : ℝ → spectrum ℝ X → ℝ := fun t s =>
    (max t ε) ^ (-(1 / 2 : ℝ)) * (1 - (max t ε) * (max s.1 0 + max t ε)⁻¹)
  have hgFun_cont : Continuous (Function.uncurry gFun) := by
    have hτ : Continuous (fun p : ℝ × spectrum ℝ X => max p.1 ε) :=
      continuous_fst.max continuous_const
    have hτ_pos : ∀ p : ℝ × spectrum ℝ X, 0 < max p.1 ε := fun p =>
      lt_of_lt_of_le hε (le_max_right p.1 ε)
    exact (hτ.rpow_const fun p => Or.inl (hτ_pos p).ne').mul
      (continuous_const.sub (hτ.mul ((((continuous_subtype_val.comp continuous_snd).max
        continuous_const).add hτ).inv₀ fun p =>
          (add_pos_of_nonneg_of_pos (le_max_right p.2.1 0) (hτ_pos p)).ne')))
  let g : ℝ → C(spectrum ℝ X, ℝ) := fun t =>
    ⟨gFun t, hgFun_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hg_int : IntervalIntegrable g volume ε R :=
    (ContinuousMap.continuous_of_continuous_uncurry g hgFun_cont).intervalIntegrable ε R
  let I : C(spectrum ℝ X, ℝ) := ∫ t in ε..R, g t
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (spectrum ℝ X).domRestrict (sqrtApprox ε R) = fun s => (1 / Real.pi) * I s := by
    funext s
    let ev : C(spectrum ℝ X, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f => f s
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 fun f => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f s
    have hev := ev.intervalIntegral_comp_comm hg_int
    change sqrtApprox ε R s.1 = (1 / Real.pi) * ev I
    rw [← hev]; unfold sqrtApprox; congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hεR] at ht
    change _ = gFun t s; dsimp only [gFun]; rw [max_eq_left ht.1]
  rw [heq]
  exact continuous_const.mul I.continuous

private lemma cfc_sqrtApprox_eq_intervalIntegral {X : H →L[ℂ] H} (hX : X.IsPositive)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    cfc (sqrtApprox ε R) X =
      (1 / Real.pi) • ∫ t in ε..R, (t ^ (-(1 / 2 : ℝ))) • ((1 : H →L[ℂ] H) - t • resolventPos X t) := by
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  have : CompactSpace (spectrum ℝ X) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum X)
  let gFun : ℝ → spectrum ℝ X → ℝ := fun t s =>
    (max t ε) ^ (-(1 / 2 : ℝ)) * (1 - (max t ε) * (max s.1 0 + max t ε)⁻¹)
  have hgFun_cont : Continuous (Function.uncurry gFun) := by
    have hτ : Continuous (fun p : ℝ × spectrum ℝ X => max p.1 ε) :=
      continuous_fst.max continuous_const
    have hτ_pos : ∀ p : ℝ × spectrum ℝ X, 0 < max p.1 ε := fun p =>
      lt_of_lt_of_le hε (le_max_right p.1 ε)
    exact (hτ.rpow_const fun p => Or.inl (hτ_pos p).ne').mul
      (continuous_const.sub (hτ.mul ((((continuous_subtype_val.comp continuous_snd).max
        continuous_const).add hτ).inv₀ fun p =>
          (add_pos_of_nonneg_of_pos (le_max_right p.2.1 0) (hτ_pos p)).ne')))
  let g : ℝ → C(spectrum ℝ X, ℝ) := fun t =>
    ⟨gFun t, hgFun_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hg_int : IntervalIntegrable g volume ε R :=
    (ContinuousMap.continuous_of_continuous_uncurry g hgFun_cont).intervalIntegrable ε R
  let Φ : C(spectrum ℝ X, ℝ) →L[ℝ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous (cfcHom (R := ℝ) hsa).toLinearMap 1 fun f => by
      rw [one_mul]; exact (norm_cfcHom X f hsa).le
  have hcomm := Φ.intervalIntegral_comp_comm hg_int
  let I : C(spectrum ℝ X, ℝ) := ∫ t in ε..R, g t
  have hI_apply : ∀ s : spectrum ℝ X, I s = Real.pi * sqrtApprox ε R s.1 := fun s => by
    let ev : C(spectrum ℝ X, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f => f s
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 fun f => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f s
    have hev := ev.intervalIntegral_comp_comm hg_int
    change ev I = Real.pi * sqrtApprox ε R s.1
    rw [← hev]
    unfold sqrtApprox
    rw [← mul_assoc, mul_one_div_cancel Real.pi_pos.ne', one_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hεR] at ht
    change gFun t s = _
    dsimp only [gFun]
    rw [max_eq_left ht.1]
  have hΦI : (1 / Real.pi) • Φ I = cfc (sqrtApprox ε R) X := by
    rw [cfc_apply (sqrtApprox ε R) X hsa (continuousOn_sqrtApprox hε hεR)]
    change (1 / Real.pi) • cfcHom (R := ℝ) hsa I = cfcHom (R := ℝ) hsa _
    rw [← map_smul]
    congr 1
    ext s
    change (1 / Real.pi) * I s = sqrtApprox ε R s.1
    rw [hI_apply s, ← mul_assoc, one_div_mul_cancel Real.pi_pos.ne', one_mul]
  rw [← hΦI]
  congr 1
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hεR] at ht
  have htpos : 0 < t := lt_of_lt_of_le hε ht.1
  change cfcHom (R := ℝ) hsa (g t) = _
  have hc1 : Continuous (fun s : ℝ => t * (max s 0 + t)⁻¹) :=
    continuous_const.mul (continuous_resolventFn htpos)
  have hc2 : Continuous (fun s : ℝ => 1 - t * (max s 0 + t)⁻¹) := continuous_const.sub hc1
  have hc3 : Continuous (fun s : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t * (max s 0 + t)⁻¹)) :=
    continuous_const.mul hc2
  have hgt_eq : cfcHom (R := ℝ) hsa (g t) =
      cfc (fun s : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t * (max s 0 + t)⁻¹)) X := by
    rw [cfc_apply (fun s : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 - t * (max s 0 + t)⁻¹)) X hsa hc3.continuousOn]
    congr 1
    ext s
    change gFun t s = _
    dsimp only [gFun]
    rw [max_eq_left ht.1]
    rfl
  rw [hgt_eq, cfc_const_mul (t ^ (-(1 / 2 : ℝ))) (fun s : ℝ => 1 - t * (max s 0 + t)⁻¹) X hc2.continuousOn,
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => t * (max s 0 + t)⁻¹) X
      continuous_const.continuousOn hc1.continuousOn,
    cfc_const 1 X, map_one,
    cfc_const_mul t (fun s : ℝ => (max s 0 + t)⁻¹) X (continuous_resolventFn htpos).continuousOn]
  rfl

private lemma norm_opSqrt_sub_cfc_sqrtApprox_le {X : H →L[ℂ] H} (hX : X.IsPositive)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ‖opSqrt X - cfc (sqrtApprox ε R) X‖ ≤ (2 / Real.pi) * (Real.sqrt ε + ‖X‖ / Real.sqrt R) := by
  have hpi := Real.pi_pos
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  have hsa : IsSelfAdjoint X := isSelfAdjoint_of_isPositive hX
  unfold opSqrt
  rw [← cfc_sub Real.sqrt (sqrtApprox ε R) X Real.continuous_sqrt.continuousOn
    (continuousOn_sqrtApprox hε hεR)]
  refine norm_cfc_le (by positivity) fun s hs => ?_
  have hs_nn : 0 ≤ s := spectrum_nonneg_of_isPositive hX s hs
  have hs_le : s ≤ ‖X‖ := by
    have hn : ‖s‖ ≤ ‖X‖ := IsometricContinuousFunctionalCalculus.norm_spectrum_le X hs hsa
    rwa [Real.norm_of_nonneg hs_nn] at hn
  have hbd := sqrtApprox_bounds hε hεR hs_nn
  rw [Real.norm_of_nonneg hbd.1]
  calc Real.sqrt s - sqrtApprox ε R s
      ≤ (2 / Real.pi) * (Real.sqrt ε + s / Real.sqrt R) := hbd.2
    _ ≤ (2 / Real.pi) * (Real.sqrt ε + ‖X‖ / Real.sqrt R) := by gcongr

private lemma cfc_sqrtApprox_le_opSqrt {X : H →L[ℂ] H} (hX : X.IsPositive)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    (opSqrt X - cfc (sqrtApprox ε R) X).IsPositive := by
  have hcont_sa : ContinuousOn (sqrtApprox ε R) (spectrum ℝ X) := continuousOn_sqrtApprox hε hεR
  unfold opSqrt
  rw [← cfc_sub Real.sqrt (sqrtApprox ε R) X Real.continuous_sqrt.continuousOn hcont_sa]
  exact opPos_cfc hX (Real.continuous_sqrt.continuousOn.sub hcont_sa) fun s hs =>
    (sqrtApprox_bounds hε hεR (spectrum_nonneg_of_isPositive hX s hs)).1

private lemma cfc_sqrtApprox_sub_eq_intervalIntegral {X Y : H →L[ℂ] H}
    (hX : X.IsPositive) (hY : Y.IsPositive) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    cfc (sqrtApprox ε R) Y - cfc (sqrtApprox ε R) X =
      (1 / Real.pi) • ∫ t in ε..R, (t ^ (1 / 2 : ℝ)) • (resolventPos X t - resolventPos Y t) := by
  have hpow_cont : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.uIcc ε R) := by
    rw [Set.uIcc_of_le hεR]
    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'
  have hcont_term : ∀ (Z : H →L[ℂ] H), Z.IsPositive →
      ContinuousOn (fun t : ℝ => (t ^ (-(1 / 2 : ℝ))) • ((1 : H →L[ℂ] H) - t • resolventPos Z t))
        (Set.uIcc ε R) := fun Z hZ =>
    hpow_cont.smul (continuousOn_const.sub (continuousOn_id.smul (continuousOn_resolventPos hZ hε hεR)))
  rw [cfc_sqrtApprox_eq_intervalIntegral hY hε hεR, cfc_sqrtApprox_eq_intervalIntegral hX hε hεR,
    ← smul_sub, ← intervalIntegral.integral_sub (hcont_term Y hY).intervalIntegrable
      (hcont_term X hX).intervalIntegrable]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hεR] at ht
  have htpos : 0 < t := lt_of_lt_of_le hε ht.1
  have htr : t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add htpos]
    norm_num
  rw [← smul_sub, sub_sub_sub_cancel_left, ← smul_sub, smul_smul, htr]

/-- **Infinite-dimensional operator monotonicity of `opSqrt`** on any complex Hilbert space `H`:
if `0 ≤ X ≤ Y` (`X.IsPositive`, `Y.IsPositive`, `(Y - X).IsPositive`), then `opSqrt X ≤ opSqrt Y`. -/
theorem opSqrt_mono {X Y : H →L[ℂ] H} (hX : X.IsPositive) (hY : Y.IsPositive)
    (hXY : (Y - X).IsPositive) :
    (opSqrt Y - opSqrt X).IsPositive := by
  refine opPos_of_isSelfAdjoint_re_nonneg
    ((opSqrt_isSelfAdjoint Y).sub (opSqrt_isSelfAdjoint X)) fun v => ?_
  -- Approximate `opSqrt Y - opSqrt X` by `cfc (sqrtApprox ε_n R_n) Y - cfc (sqrtApprox ε_n R_n) X`.
  let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun T => (⟪v, T v⟫_ℂ).re
        map_add' := fun T₁ T₂ => by simp
        map_smul' := fun r T => by simp }
      (‖v‖ ^ 2) fun T => by
        change |(⟪v, T v⟫_ℂ).re| ≤ ‖v‖ ^ 2 * ‖T‖
        calc |(⟪v, T v⟫_ℂ).re| ≤ ‖⟪v, T v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
          _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T v) (norm_nonneg v)
          _ = ‖v‖ ^ 2 * ‖T‖ := by ring
  let D : ℕ → H →L[ℂ] H := fun n =>
    cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Y -
      cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) X
  have hD_nn : ∀ n : ℕ, 0 ≤ L (D n) := fun n => by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hεR : (1 / ((n : ℝ) + 1) : ℝ) ≤ (n : ℝ) + 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
        _ ≤ (n : ℝ) + 1 := hn1
    have hsub := cfc_sqrtApprox_sub_eq_intervalIntegral hX hY hε hεR
    have hcont_int : ContinuousOn (fun t : ℝ =>
        (t ^ (1 / 2 : ℝ)) • (resolventPos X t - resolventPos Y t))
        (Set.uIcc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
      have hpow : ContinuousOn (fun t : ℝ => t ^ (1 / 2 : ℝ))
          (Set.uIcc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
        rw [Set.uIcc_of_le hεR]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'
      exact hpow.smul ((continuousOn_resolventPos hX hε hεR).sub (continuousOn_resolventPos hY hε hεR))
    dsimp only [D]
    rw [hsub, map_smul, ← L.intervalIntegral_comp_comm hcont_int.intervalIntegrable]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hεR fun t ht => ?_)
    have htpos : 0 < t := lt_of_lt_of_le hε ht.1
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (Real.rpow_nonneg htpos.le _)
      ((resolventPos_antitone hX hY hXY htpos).re_inner_nonneg_right v)
  have hD_tend : Tendsto D atTop (𝓝 (opSqrt Y - opSqrt X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ =>
        (2 / Real.pi) * (Real.sqrt (1 / ((n : ℝ) + 1)) + ‖Y‖ / Real.sqrt ((n : ℝ) + 1)) +
        (2 / Real.pi) * (Real.sqrt (1 / ((n : ℝ) + 1)) + ‖X‖ / Real.sqrt ((n : ℝ) + 1)))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hεR : (1 / ((n : ℝ) + 1) : ℝ) ≤ (n : ℝ) + 1 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
          _ ≤ (n : ℝ) + 1 := hn1
      have hrew : D n - (opSqrt Y - opSqrt X) =
          -(opSqrt Y - cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Y) +
            (opSqrt X - cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) X) := by
        dsimp only [D]; abel
      rw [hrew]
      exact (norm_add_le _ _).trans (by
        rw [norm_neg]
        exact add_le_add (norm_opSqrt_sub_cfc_sqrtApprox_le hY hε hεR)
          (norm_opSqrt_sub_cfc_sqrtApprox_le hX hε hεR))
    · have hinv : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsqrt_inv : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hinv
        rwa [Real.sqrt_zero] at hcomp
      have hdiv_sqrt : ∀ c : ℝ, Tendsto (fun n : ℕ => c / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := fun c => by
        have heq : (fun n : ℕ => c / Real.sqrt ((n : ℝ) + 1)) =
            fun n : ℕ => c * Real.sqrt (1 / ((n : ℝ) + 1)) := by
          funext n; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
        rw [heq]
        have hmul : Tendsto (fun n : ℕ => c * Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
          hsqrt_inv.const_mul c
        rwa [mul_zero] at hmul
      have h1 := ((hsqrt_inv.add (hdiv_sqrt ‖Y‖)).const_mul (2 / Real.pi))
      have h2 := ((hsqrt_inv.add (hdiv_sqrt ‖X‖)).const_mul (2 / Real.pi))
      have h12 := h1.add h2
      simpa only [add_zero, mul_zero] using h12
  exact ge_of_tendsto (L.continuous.tendsto _ |>.comp hD_tend) (Eventually.of_forall hD_nn)

end OpSqrtMonotonicity

/-! #### 6.2 Proposition A.2, Part (1): Infinite-dimensional `Tr(√(K + A) - √K) ≤ Tr(√A)` -/

section PropositionA2Part1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Woodbury resolvent-difference trace inequality at each `t > 0`:
for positive `K, A : H →L[ℂ] H`, `Tr((K + t)⁻¹ - (K + A + t)⁻¹) ≤ Tr(t⁻¹ - (A + t)⁻¹)`. -/
private lemma opTrace_resolventPos_sub_le {ι : Type*} (b : HilbertBasis ι ℂ H)
    {K A : H →L[ℂ] H} (hK : K.IsPositive) (hA : A.IsPositive) {t : ℝ} (ht : 0 < t) :
    opTrace b (resolventPos K t - resolventPos (K + A) t) ≤
      opTrace b (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) := by
  have hKA : (K + A).IsPositive := opPos_add hK hA
  let R₀ : H →L[ℂ] H := resolventPos K t
  let R₁ : H →L[ℂ] H := resolventPos (K + A) t
  let Q : H →L[ℂ] H := opSqrt A
  let W : H →L[ℂ] H := Q.comp (R₀.comp Q)
  have hR₀pos : R₀.IsPositive := resolventPos_isPositive hK ht
  have hR₀sa : R₀.adjoint = R₀ := resolventPos_isSelfAdjoint K t
  have hQsa : Q.adjoint = Q := opSqrt_adjoint A
  have hQQ : Q * Q = A := opSqrt_mul_self hA
  have hWpos : W.IsPositive := by
    have heq : W = Q.adjoint.comp (R₀.comp Q) := by rw [hQsa]
    rw [heq]; exact opPos_conj_adjoint hR₀pos Q
  have hWsa : IsSelfAdjoint W := isSelfAdjoint_of_isPositive hWpos
  have hcB : Continuous (fun s : ℝ => Real.sqrt ((max s 0 + 1)⁻¹)) :=
    Real.continuous_sqrt.comp (continuous_resolventFn one_pos)
  let Binv : H →L[ℂ] H := resolventPos W 1
  let BinvSqrt : H →L[ℂ] H := cfc (fun s : ℝ => Real.sqrt ((max s 0 + 1)⁻¹)) W
  have hBinvSqrt_sa : BinvSqrt.adjoint = BinvSqrt := show IsSelfAdjoint BinvSqrt from cfc_predicate _ W
  have hBinvSqrt2 : BinvSqrt * BinvSqrt = Binv := by
    dsimp only [BinvSqrt, Binv, resolventPos]
    rw [← cfc_mul _ _ W hcB.continuousOn hcB.continuousOn]
    exact cfc_congr fun s _ => Real.mul_self_sqrt (inv_nonneg.2 (by linarith [le_max_right s 0]))
  have hBinvW : BinvSqrt * W * BinvSqrt = 1 - Binv := by
    dsimp only [BinvSqrt, Binv, resolventPos]
    have hW_id : W = cfc (fun s : ℝ => s) W := (cfc_id' ℝ W hWsa).symm
    nth_rw 2 [hW_id]
    rw [← cfc_mul (fun s : ℝ => Real.sqrt ((max s 0 + 1)⁻¹)) (fun s : ℝ => s) W
        hcB.continuousOn continuous_id.continuousOn,
      ← cfc_mul (fun s : ℝ => Real.sqrt ((max s 0 + 1)⁻¹) * s)
        (fun s : ℝ => Real.sqrt ((max s 0 + 1)⁻¹)) W
        (hcB.mul continuous_id).continuousOn hcB.continuousOn,
      show (1 : H →L[ℂ] H) = cfc (fun _ : ℝ => (1 : ℝ)) W by rw [cfc_const (1 : ℝ) W, map_one],
      ← cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => (max s 0 + 1)⁻¹) W
        continuous_const.continuousOn (continuous_resolventFn one_pos).continuousOn]
    exact cfc_congr fun s hs => by
      have hs_nn := spectrum_nonneg_of_isPositive hWpos s hs
      have hpos : 0 < s + 1 := by linarith
      rw [max_eq_left hs_nn]
      calc Real.sqrt (s + 1)⁻¹ * s * Real.sqrt (s + 1)⁻¹
          = (Real.sqrt (s + 1)⁻¹ * Real.sqrt (s + 1)⁻¹) * s := by ring
        _ = (s + 1)⁻¹ * s := by rw [Real.mul_self_sqrt (inv_nonneg.2 hpos.le)]
        _ = 1 - (s + 1)⁻¹ := by field_simp [hpos.ne']; ring
  let S : H →L[ℂ] H := BinvSqrt.comp (Q.comp R₀)
  have hSadj : S.adjoint = R₀.comp (Q.comp BinvSqrt) := by
    dsimp only [S]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hBinvSqrt_sa, hQsa, hR₀sa, ContinuousLinearMap.comp_assoc]
  -- Exact Woodbury identity: `R₀ - R₁ = S† S`.
  have hwood : R₀ - R₁ = S.adjoint.comp S := by
    have hStS : S.adjoint.comp S = R₀ * Q * Binv * Q * R₀ := by
      rw [hSadj]
      change (R₀ * (Q * BinvSqrt)) * (BinvSqrt * (Q * R₀)) = R₀ * Q * Binv * Q * R₀
      calc (R₀ * (Q * BinvSqrt)) * (BinvSqrt * (Q * R₀))
          = R₀ * Q * (BinvSqrt * BinvSqrt) * Q * R₀ := by noncomm_ring
        _ = R₀ * Q * Binv * Q * R₀ := by rw [hBinvSqrt2]
    have hprod : (K + A + t • (1 : H →L[ℂ] H)) * (R₀ - S.adjoint.comp S) = 1 := by
      have hrew : K + A + t • (1 : H →L[ℂ] H) = (K + t • (1 : H →L[ℂ] H)) + Q * Q := by
        rw [hQQ]; abel
      have hKR₀ : (K + t • (1 : H →L[ℂ] H)) * R₀ = 1 := mul_resolventPos hK ht
      have hWB : (W + (1 : ℝ) • (1 : H →L[ℂ] H)) * Binv = 1 := mul_resolventPos hWpos one_pos
      rw [hrew, hStS, mul_sub, add_mul, hKR₀, add_mul]
      have hterm1 : (K + t • (1 : H →L[ℂ] H)) * (R₀ * Q * Binv * Q * R₀) = Q * Binv * Q * R₀ := by
        calc (K + t • (1 : H →L[ℂ] H)) * (R₀ * Q * Binv * Q * R₀)
            = ((K + t • (1 : H →L[ℂ] H)) * R₀) * Q * Binv * Q * R₀ := by noncomm_ring
          _ = Q * Binv * Q * R₀ := by rw [hKR₀, one_mul]
      have hterm2 : Q * Q * (R₀ * Q * Binv * Q * R₀) = Q * (W * Binv) * Q * R₀ := by
        change Q * Q * (R₀ * Q * Binv * Q * R₀) = Q * ((Q * (R₀ * Q)) * Binv) * Q * R₀
        noncomm_ring
      have hsumB : Binv + W * Binv = 1 := by
        simpa [one_smul, add_mul, one_mul, add_comm] using hWB
      rw [hterm1, hterm2]
      calc 1 + Q * Q * R₀ - (Q * Binv * Q * R₀ + Q * (W * Binv) * Q * R₀)
          = 1 + Q * Q * R₀ - Q * (Binv + W * Binv) * Q * R₀ := by noncomm_ring
        _ = 1 + Q * Q * R₀ - Q * 1 * Q * R₀ := by rw [hsumB]
        _ = 1 := by rw [mul_one]; abel
    have hR₁_eq : R₀ - S.adjoint.comp S = R₁ := by
      calc R₀ - S.adjoint.comp S
          = 1 * (R₀ - S.adjoint.comp S) := (one_mul _).symm
        _ = (R₁ * (K + A + t • (1 : H →L[ℂ] H))) * (R₀ - S.adjoint.comp S) := by
              rw [resolventPos_mul hKA ht]
        _ = R₁ * ((K + A + t • (1 : H →L[ℂ] H)) * (R₀ - S.adjoint.comp S)) := mul_assoc _ _ _
        _ = R₁ := by rw [hprod, mul_one]
    rw [← hR₁_eq]; abel
  -- Upper bound: `S S† ≤ t⁻¹ (1 - Binv) ≤ t⁻¹ · 1 - (A + t)⁻¹`.
  have hSS_le1 : (t⁻¹ • (1 - Binv) - S.comp S.adjoint).IsPositive := by
    have heq : t⁻¹ • (1 - Binv) - S.comp S.adjoint =
        (Q.comp BinvSqrt).adjoint.comp ((t⁻¹ • R₀ - R₀ * R₀).comp (Q.comp BinvSqrt)) := by
      rw [← hBinvW, hSadj]
      have hadj : (Q.comp BinvSqrt).adjoint = BinvSqrt.comp Q := by
        rw [ContinuousLinearMap.adjoint_comp, hQsa, hBinvSqrt_sa]
      rw [hadj]
      change t⁻¹ • (BinvSqrt * (Q * (R₀ * Q)) * BinvSqrt) -
          (BinvSqrt * (Q * R₀)) * (R₀ * (Q * BinvSqrt)) =
        (BinvSqrt * Q) * ((t⁻¹ • R₀ - R₀ * R₀) * (Q * BinvSqrt))
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      rfl
    rw [heq]
    exact opPos_conj_adjoint (resolventPos_sq_le_inv_mul hK ht) (Q.comp BinvSqrt)
  have hSS_le2 : ((t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) - t⁻¹ • (1 - Binv)).IsPositive := by
    have hW_le : (t⁻¹ • A - W).IsPositive := by
      have heq : t⁻¹ • A - W = Q.adjoint.comp ((t⁻¹ • (1 : H →L[ℂ] H) - R₀).comp Q) := by
        rw [hQsa]
        change t⁻¹ • A - Q * (R₀ * Q) = Q * ((t⁻¹ • 1 - R₀) * Q)
        rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, hQQ]
      rw [heq]
      exact opPos_conj_adjoint (resolventPos_le_inv hK ht) Q
    have hanti := resolventPos_antitone hWpos (opPos_smul_real (inv_nonneg.2 ht.le) hA) hW_le one_pos
    rw [resolventPos_smul_inv hA ht] at hanti
    have hrew : (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) - t⁻¹ • (1 - Binv) =
        t⁻¹ • (Binv - t • resolventPos A t) := by
      rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      abel
    rw [hrew]
    exact opPos_smul_real (inv_nonneg.2 ht.le) hanti
  have hSS_le : ((t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) - S.comp S.adjoint).IsPositive := by
    have hrew : (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) - S.comp S.adjoint =
        ((t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) - t⁻¹ • (1 - Binv)) +
          (t⁻¹ • (1 - Binv) - S.comp S.adjoint) := by abel
    rw [hrew]
    exact opPos_add hSS_le2 hSS_le1
  calc opTrace b (R₀ - R₁)
      = opTrace b (S.adjoint.comp S) := by rw [hwood]
    _ = opTrace b (S.comp S.adjoint) := opTrace_adjoint_mul_self_eq b b S
    _ ≤ opTrace b (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) := opTrace_mono b hSS_le

/-- **Paper I, Proposition A.2, Part (1) — Infinite-dimensional operator version (`bh_X_le_trace_sqrt_op`)**:
For ANY complex Hilbert space `H`, ANY Hilbert basis `b`, and ANY bounded positive operators
`K, A : H →L[ℂ] H`,
`Tr(√(K + A) - √K) ≤ Tr(√A)` in `[0, ∞]`. -/
theorem bh_X_le_trace_sqrt_op {ι : Type*} (b : HilbertBasis ι ℂ H)
    {K A : H →L[ℂ] H} (hK : K.IsPositive) (hA : A.IsPositive) :
    opTrace b (opSqrt (K + A) - opSqrt K) ≤ opTrace b (opSqrt A) := by
  by_cases hfin : opTrace b (opSqrt A) = ⊤
  · rw [hfin]; exact le_top
  have hKA : (K + A).IsPositive := opPos_add hK hA
  have hKA_ge : ((K + A) - K).IsPositive := by simpa [add_sub_cancel_left] using hA
  have hpi := Real.pi_pos
  -- Support of `i ↦ Re ⟪b i, opSqrt A (b i)⟫` is countable since `opTrace b (opSqrt A) < ⊤`.
  let fA : ι → ℝ := fun i => (⟪b i, opSqrt A (b i)⟫_ℂ).re
  have hfA_nn : ∀ i, 0 ≤ fA i := fun i => (opSqrt_isPositive hA).re_inner_nonneg_right (b i)
  have hfA_sum : Summable fA := by
    have hsum := ENNReal.summable_toReal hfin
    refine hsum.congr fun i => ?_
    exact ENNReal.toReal_ofReal (hfA_nn i)
  have hsupp_count : (Function.support fA).Countable := hfA_sum.countable_support
  have : Countable (Function.support fA) := hsupp_count.to_subtype
  -- Outside `Function.support fA`, `A (b i) = 0`, so `(t⁻¹ 1 - resolventPos A t) (b i) = 0`.
  have hzero_out : ∀ {i : ι}, i ∉ Function.support fA → ∀ {t : ℝ}, 0 < t →
      (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) (b i) = 0 := by
    intro i hi t ht
    have hfi : fA i = 0 := by simpa [Function.mem_support] using hi
    have hQ4 : opSqrt (opSqrt A) (b i) = 0 := by
      have hsq : ‖opSqrt (opSqrt A) (b i)‖ ^ 2 = 0 := by
        rw [norm_opSqrt_apply_sq (opSqrt_isPositive hA) (b i)]
        exact hfi
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have hQ2 : opSqrt A (b i) = 0 := by
      have hcomp := congrArg (fun T : H →L[ℂ] H => T (b i)) (opSqrt_comp_self (opSqrt_isPositive hA))
      rw [ContinuousLinearMap.comp_apply, hQ4, map_zero] at hcomp
      exact hcomp.symm
    have hAbi : A (b i) = 0 := by
      have hcomp := congrArg (fun T : H →L[ℂ] H => T (b i)) (opSqrt_comp_self hA)
      rw [ContinuousLinearMap.comp_apply, hQ2, map_zero] at hcomp
      exact hcomp.symm
    have hres : resolventPos A t (b i) = t⁻¹ • b i := by
      have h1 : (A + t • (1 : H →L[ℂ] H)) (b i) = (t : ℂ) • b i := by
        rw [add_apply, hAbi, zero_add, smul_apply, one_apply_eq_self, ← Complex.coe_smul]
      have h2 := congrArg (fun T : H →L[ℂ] H => T (b i)) (resolventPos_mul hA ht)
      change resolventPos A t ((A + t • (1 : H →L[ℂ] H)) (b i)) = b i at h2
      rw [h1, map_smul, Complex.coe_smul] at h2
      have h3 := congrArg (fun v : H => t⁻¹ • v) h2
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h3
      exact h3
    rw [sub_apply, smul_apply, one_apply_eq_self, hres, sub_self]
  -- Helper: linear functional `T ↦ Re ⟪v, T v⟫` commutes with `intervalIntegral`.
  let evalRe : H → (H →L[ℂ] H) →L[ℝ] ℝ := fun v =>
    LinearMap.mkContinuous
      { toFun := fun T => (⟪v, T v⟫_ℂ).re
        map_add' := fun T₁ T₂ => by simp
        map_smul' := fun r T => by simp }
      (‖v‖ ^ 2) fun T => by
        change |(⟪v, T v⟫_ℂ).re| ≤ ‖v‖ ^ 2 * ‖T‖
        calc |(⟪v, T v⟫_ℂ).re| ≤ ‖⟪v, T v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
          _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T v) (norm_nonneg v)
          _ = ‖v‖ ^ 2 * ‖T‖ := by ring
  -- For any finite subset `s : Finset ι` and `0 < ε ≤ R`, bound the truncated sum by `opTrace b (opSqrt A)`.
  have hfin_trunc : ∀ (s : Finset ι) {ε R : ℝ}, 0 < ε → ε ≤ R →
      ∑ i ∈ s, ENNReal.ofReal (⟪b i, (cfc (sqrtApprox ε R) (K + A) - cfc (sqrtApprox ε R) K) (b i)⟫_ℂ).re
        ≤ opTrace b (opSqrt A) := by
    intro s ε R hε hεR
    have hpow_pos : ContinuousOn (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'
    have hpow_neg : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hε ht.1).ne'
    have hcont_KA : ContinuousOn (fun t : ℝ =>
        (t ^ (1 / 2 : ℝ)) • (resolventPos K t - resolventPos (K + A) t)) (Set.uIcc ε R) :=
      hpow_pos.smul ((continuousOn_resolventPos hK hε hεR).sub (continuousOn_resolventPos hKA hε hεR))
    have hcont_A : ContinuousOn (fun t : ℝ =>
        (t ^ (-(1 / 2 : ℝ))) • ((1 : H →L[ℂ] H) - t • resolventPos A t)) (Set.uIcc ε R) :=
      hpow_neg.smul (continuousOn_const.sub (continuousOn_id.smul (continuousOn_resolventPos hA hε hεR)))
    -- LHS times `π` as a Lebesgue integral over `Ioc ε R`.
    have hLHS : ENNReal.ofReal Real.pi *
          ∑ i ∈ s, ENNReal.ofReal (⟪b i, (cfc (sqrtApprox ε R) (K + A) - cfc (sqrtApprox ε R) K) (b i)⟫_ℂ).re
        = ∫⁻ t in Set.Ioc ε R,
            ∑ i ∈ s, ENNReal.ofReal (t ^ (1 / 2 : ℝ) *
              (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re) := by
      rw [Finset.mul_sum, lintegral_finsetSum' _ fun i _ => ?_]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hval := cfc_sqrtApprox_sub_eq_intervalIntegral hK hKA hε hεR
        have hcomm := (evalRe (b i)).intervalIntegral_comp_comm (hcont_KA.intervalIntegrable (μ := volume))
        have hre_eq : Real.pi * (⟪b i, (cfc (sqrtApprox ε R) (K + A) - cfc (sqrtApprox ε R) K) (b i)⟫_ℂ).re
            = ∫ t in ε..R, t ^ (1 / 2 : ℝ) * (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re := by
          change Real.pi * evalRe (b i) (cfc (sqrtApprox ε R) (K + A) - cfc (sqrtApprox ε R) K) = _
          rw [hval, map_smul, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hpi.ne', one_mul, ← hcomm]
          refine intervalIntegral.integral_congr fun t _ => ?_
          change evalRe (b i) _ = _
          rw [map_smul, smul_eq_mul]; rfl
        rw [← ENNReal.ofReal_mul hpi.le, hre_eq, intervalIntegral.integral_of_le hεR]
        have hint : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) *
            (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re) (Set.Ioc ε R) volume := by
          have h1 : IntervalIntegrable (fun t : ℝ => evalRe (b i)
              ((t ^ (1 / 2 : ℝ)) • (resolventPos K t - resolventPos (K + A) t))) volume ε R :=
            ((evalRe (b i)).continuous.comp_continuousOn hcont_KA).intervalIntegrable
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεR] at h1
          exact h1.congr_fun (fun t _ => by dsimp only; rw [map_smul, smul_eq_mul]; rfl) measurableSet_Ioc
        refine ofReal_integral_eq_lintegral_ofReal hint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hε ht.1.le).le _)
          ((resolventPos_antitone hK hKA hKA_ge (lt_of_lt_of_le hε ht.1.le)).re_inner_nonneg_right (b i))
      · have hcm : ContinuousOn (fun t : ℝ => evalRe (b i)
            ((t ^ (1 / 2 : ℝ)) • (resolventPos K t - resolventPos (K + A) t))) (Set.Ioc ε R) :=
          ((evalRe (b i)).continuous.comp_continuousOn hcont_KA).mono
            (by rw [Set.uIcc_of_le hεR]; exact Set.Ioc_subset_Icc_self)
        have hcm' : ContinuousOn (fun t : ℝ => t ^ (1 / 2 : ℝ) *
            (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re) (Set.Ioc ε R) :=
          hcm.congr fun t _ => by change t ^ (1 / 2 : ℝ) * _ = evalRe (b i) _; rw [map_smul, smul_eq_mul]; rfl
        exact (hcm'.aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal
    -- Pointwise bound on `t ∈ Ioc ε R` via Woodbury + countable support `Function.support fA`.
    have hpt : ∀ t ∈ Set.Ioc ε R,
        ∑ i ∈ s, ENNReal.ofReal (t ^ (1 / 2 : ℝ) *
            (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re)
          ≤ ∑' j : Function.support fA, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
              (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re) := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1.le
      have h1 : ∑ i ∈ s, ENNReal.ofReal (t ^ (1 / 2 : ℝ) *
              (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re)
          ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * opTrace b (resolventPos K t - resolventPos (K + A) t) := by
        simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _), ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum s) zero_le
      have h2 : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * opTrace b (resolventPos K t - resolventPos (K + A) t)
          ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * opTrace b (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) :=
        mul_le_mul_of_nonneg_left (opTrace_resolventPos_sub_le b hK hA htpos) zero_le
      have h3 : opTrace b (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) =
          ∑' j : Function.support fA,
            ENNReal.ofReal (⟪b j.1, (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) (b j.1)⟫_ℂ).re := by
        unfold opTrace
        symm
        exact tsum_subtype_eq_of_support_subset
          (s := Function.support fA)
          (f := fun i => ENNReal.ofReal (⟪b i, (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) (b i)⟫_ℂ).re)
          fun i hi => by
            by_contra hnot
            exact hi (by simp [hzero_out hnot htpos])
      refine (h1.trans h2).trans (le_of_eq ?_)
      rw [h3, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _)]
      congr 1
      have hscale : (t ^ (1 / 2 : ℝ)) • (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) =
          (t ^ (-(1 / 2 : ℝ))) • ((1 : H →L[ℂ] H) - t • resolventPos A t) := by
        rw [smul_sub, smul_sub, smul_smul, smul_smul]
        congr 1
        · congr 1
          rw [← Real.rpow_neg_one t, ← Real.rpow_add htpos]; norm_num
        · congr 1
          nth_rw 3 [← Real.rpow_one t]
          rw [← Real.rpow_add htpos]; norm_num
      have hval := congrArg (fun T : H →L[ℂ] H => evalRe (b j.1) T) hscale
      simp only [map_smul, smul_eq_mul] at hval
      exact hval
    -- Integrate over `Ioc ε R` and swap `∫⁻` with `∑'` on countable `Function.support fA`.
    have hRHS_eq : ∀ j : Function.support fA,
        ∫⁻ t in Set.Ioc ε R, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
            (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re)
          = ENNReal.ofReal Real.pi * ENNReal.ofReal (⟪b j.1, cfc (sqrtApprox ε R) A (b j.1)⟫_ℂ).re := by
      intro j
      have hcomm := (evalRe (b j.1)).intervalIntegral_comp_comm (hcont_A.intervalIntegrable (μ := volume))
      have hval := cfc_sqrtApprox_eq_intervalIntegral hA hε hεR
      have hre_eq : Real.pi * (⟪b j.1, cfc (sqrtApprox ε R) A (b j.1)⟫_ℂ).re =
          ∫ t in ε..R, t ^ (-(1 / 2 : ℝ)) *
            (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re := by
        change Real.pi * evalRe (b j.1) (cfc (sqrtApprox ε R) A) = _
        rw [hval, map_smul, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hpi.ne', one_mul, ← hcomm]
        refine intervalIntegral.integral_congr fun t _ => ?_
        change evalRe (b j.1) _ = _
        rw [map_smul, smul_eq_mul]; rfl
      rw [← ENNReal.ofReal_mul hpi.le, hre_eq, intervalIntegral.integral_of_le hεR]
      have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) *
          (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re) (Set.Ioc ε R) volume := by
        have h1 : IntervalIntegrable (fun t : ℝ => evalRe (b j.1)
            ((t ^ (-(1 / 2 : ℝ))) • ((1 : H →L[ℂ] H) - t • resolventPos A t))) volume ε R :=
          ((evalRe (b j.1)).continuous.comp_continuousOn hcont_A).intervalIntegrable
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεR] at h1
        exact h1.congr_fun (fun t _ => by dsimp only; rw [map_smul, smul_eq_mul]; rfl) measurableSet_Ioc
      refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1.le
      have hpos : ((1 : H →L[ℂ] H) - t • resolventPos A t).IsPositive := by
        have heq : (1 : H →L[ℂ] H) - t • resolventPos A t =
            t • (t⁻¹ • (1 : H →L[ℂ] H) - resolventPos A t) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
        rw [heq]; exact opPos_smul_real htpos.le (resolventPos_le_inv hA htpos)
      exact mul_nonneg (Real.rpow_nonneg htpos.le _) (hpos.re_inner_nonneg_right (b j.1))
    have hmul_le : ENNReal.ofReal Real.pi *
          ∑ i ∈ s, ENNReal.ofReal (⟪b i, (cfc (sqrtApprox ε R) (K + A) - cfc (sqrtApprox ε R) K) (b i)⟫_ℂ).re
        ≤ ENNReal.ofReal Real.pi * opTrace b (opSqrt A) := by
      calc ENNReal.ofReal Real.pi *
              ∑ i ∈ s, ENNReal.ofReal (⟪b i, (cfc (sqrtApprox ε R) (K + A) - cfc (sqrtApprox ε R) K) (b i)⟫_ℂ).re
          = ∫⁻ t in Set.Ioc ε R, ∑ i ∈ s, ENNReal.ofReal (t ^ (1 / 2 : ℝ) *
              (⟪b i, (resolventPos K t - resolventPos (K + A) t) (b i)⟫_ℂ).re) := hLHS
        _ ≤ ∫⁻ t in Set.Ioc ε R, ∑' j : Function.support fA, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
              (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re) :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
        _ = ∑' j : Function.support fA, ∫⁻ t in Set.Ioc ε R, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) *
              (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re) := by
            refine lintegral_tsum fun j => ?_
            have hcm : ContinuousOn (fun t : ℝ => evalRe (b j.1)
                ((t ^ (-(1 / 2 : ℝ))) • ((1 : H →L[ℂ] H) - t • resolventPos A t))) (Set.Ioc ε R) :=
              ((evalRe (b j.1)).continuous.comp_continuousOn hcont_A).mono
                (by rw [Set.uIcc_of_le hεR]; exact Set.Ioc_subset_Icc_self)
            have hcm' : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) *
                (⟪b j.1, ((1 : H →L[ℂ] H) - t • resolventPos A t) (b j.1)⟫_ℂ).re) (Set.Ioc ε R) :=
              hcm.congr fun t _ => by change t ^ (-(1 / 2 : ℝ)) * _ = evalRe (b j.1) _; rw [map_smul, smul_eq_mul]; rfl
            exact (hcm'.aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal
        _ = ∑' j : Function.support fA,
              ENNReal.ofReal Real.pi * ENNReal.ofReal (⟪b j.1, cfc (sqrtApprox ε R) A (b j.1)⟫_ℂ).re := by
            simp_rw [hRHS_eq]
        _ = ENNReal.ofReal Real.pi *
              ∑' j : Function.support fA, ENNReal.ofReal (⟪b j.1, cfc (sqrtApprox ε R) A (b j.1)⟫_ℂ).re :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal Real.pi * opTrace b (opSqrt A) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            calc ∑' j : Function.support fA, ENNReal.ofReal (⟪b j.1, cfc (sqrtApprox ε R) A (b j.1)⟫_ℂ).re
                ≤ ∑' j : Function.support fA, ENNReal.ofReal (⟪b j.1, opSqrt A (b j.1)⟫_ℂ).re := by
                  refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
                  have hre := (cfc_sqrtApprox_le_opSqrt hA hε hεR).re_inner_nonneg_right (b j.1)
                  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hre
                  linarith
              _ = opTrace b (opSqrt A) := by
                  unfold opTrace
                  exact tsum_subtype_eq_of_support_subset
                    (s := Function.support fA)
                    (f := fun i => ENNReal.ofReal (⟪b i, opSqrt A (b i)⟫_ℂ).re)
                    fun i hi => by
                      by_contra hnot
                      have hfi : fA i = 0 := by simpa [Function.mem_support] using hnot
                      exact hi (by simp [fA] at hfi; simp [hfi])
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hpi).ne' ENNReal.ofReal_ne_top).1 hmul_le
  -- Pass to `ε = 1/(n+1), R = n+1` (`n → ∞`) for fixed finite `s : Finset ι`, then take `⨆ s`.
  rw [opTrace, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let u : ℕ → ℝ≥0∞ := fun n =>
    ∑ i ∈ s, ENNReal.ofReal
      (⟪b i, (cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) (K + A) -
        cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) K) (b i)⟫_ℂ).re
  have hu_le : ∀ n : ℕ, u n ≤ opTrace b (opSqrt A) := fun n => by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hεR : (1 / ((n : ℝ) + 1) : ℝ) ≤ (n : ℝ) + 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
        _ ≤ (n : ℝ) + 1 := hn1
    exact hfin_trunc s hε hεR
  have hD_tend : Tendsto (fun n : ℕ =>
        cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) (K + A) -
          cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) K)
      atTop (𝓝 (opSqrt (K + A) - opSqrt K)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ =>
        (2 / Real.pi) * (Real.sqrt (1 / ((n : ℝ) + 1)) + ‖K + A‖ / Real.sqrt ((n : ℝ) + 1)) +
        (2 / Real.pi) * (Real.sqrt (1 / ((n : ℝ) + 1)) + ‖K‖ / Real.sqrt ((n : ℝ) + 1)))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hεR : (1 / ((n : ℝ) + 1) : ℝ) ≤ (n : ℝ) + 1 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
          _ ≤ (n : ℝ) + 1 := hn1
      have hrew : (cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) (K + A) -
            cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) K) - (opSqrt (K + A) - opSqrt K) =
          -(opSqrt (K + A) - cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) (K + A)) +
            (opSqrt K - cfc (sqrtApprox (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) K) := by abel
      rw [hrew]
      exact (norm_add_le _ _).trans (by
        rw [norm_neg]
        exact add_le_add (norm_opSqrt_sub_cfc_sqrtApprox_le hKA hε hεR)
          (norm_opSqrt_sub_cfc_sqrtApprox_le hK hε hεR))
    · have hinv : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsqrt_inv : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hinv
        rwa [Real.sqrt_zero] at hcomp
      have hdiv_sqrt : ∀ c : ℝ, Tendsto (fun n : ℕ => c / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := fun c => by
        have heq : (fun n : ℕ => c / Real.sqrt ((n : ℝ) + 1)) =
            fun n : ℕ => c * Real.sqrt (1 / ((n : ℝ) + 1)) := by
          funext n; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
        rw [heq]
        have hmul : Tendsto (fun n : ℕ => c * Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
          hsqrt_inv.const_mul c
        rwa [mul_zero] at hmul
      have h1 := ((hsqrt_inv.add (hdiv_sqrt ‖K + A‖)).const_mul (2 / Real.pi))
      have h2 := ((hsqrt_inv.add (hdiv_sqrt ‖K‖)).const_mul (2 / Real.pi))
      have h12 := h1.add h2
      simpa only [add_zero, mul_zero] using h12
  have hu_tend : Tendsto u atTop
      (𝓝 (∑ i ∈ s, ENNReal.ofReal (⟪b i, (opSqrt (K + A) - opSqrt K) (b i)⟫_ℂ).re)) := by
    refine tendsto_finsetSum s fun i _ => ?_
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((evalRe (b i)).continuous.tendsto _ |>.comp hD_tend)
  exact le_of_tendsto hu_tend (Eventually.of_forall hu_le)

end PropositionA2Part1

/-! #### 6.3 Concrete continuum operators on `L²(ℝ³; ℂ³)` -/

section ConcreteBHOperators

private lemma memLp_bhMomShellProj (σ Λ : ℝ) (g : Lp Vec3C 2 (volume : Measure Vec3)) :
    MemLp (fun k : Vec3 => if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then transverseProjC k ((g : Vec3 → Vec3C) k) else 0)
      2 volume := by
  have hm : AEStronglyMeasurable (fun k : Vec3 =>
      if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then transverseProjC k ((g : Vec3 → Vec3C) k) else 0) volume := by
    have htr : AEStronglyMeasurable (fun k : Vec3 => transverseProjC k ((g : Vec3 → Vec3C) k)) volume :=
      (measurable_transverseProjC.comp_aemeasurable
        (aemeasurable_id.prodMk (Lp.aestronglyMeasurable g).aemeasurable)).aestronglyMeasurable
    have hset : MeasurableSet {k : Vec3 | σ ≤ ‖k‖ ∧ ‖k‖ < Λ} :=
      (measurableSet_Ico.preimage continuous_norm.measurable)
    exact (htr.indicator hset).congr (Eventually.of_forall fun k => by simp [Set.indicator])
  refine (Lp.memLp g).norm.mono' hm (Eventually.of_forall fun k => ?_)
  split_ifs
  · exact norm_transverseProjC_le k _
  · simp

/-- Momentum-space transverse spherical-shell projection `1_{σ ≤ |k| < Λ} P_⊥(k)` on `L²(ℝ³; ℂ³)`. -/
def bhMomShellProj (σ Λ : ℝ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_bhMomShellProj σ Λ g).toLp _
      map_add' := fun g h => by
        apply Lp.ext
        filter_upwards [(memLp_bhMomShellProj σ Λ (g + h)).coeFn_toLp,
          Lp.coeFn_add ((memLp_bhMomShellProj σ Λ g).toLp _) ((memLp_bhMomShellProj σ Λ h).toLp _),
          (memLp_bhMomShellProj σ Λ g).coeFn_toLp, (memLp_bhMomShellProj σ Λ h).coeFn_toLp,
          Lp.coeFn_add g h] with k h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        split_ifs
        · exact transverseProjC_add k _ _
        · simp
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(memLp_bhMomShellProj σ Λ (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bhMomShellProj σ Λ g).toLp _),
          (memLp_bhMomShellProj σ Λ g).coeFn_toLp, Lp.coeFn_smul c g] with k h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        split_ifs
        · exact transverseProjC_smul k c _
        · simp }
    1 fun g => by
      change ‖(memLp_bhMomShellProj σ Λ g).toLp _‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne ?_
      rw [eLpNorm_congr_ae (memLp_bhMomShellProj σ Λ g).coeFn_toLp]
      refine eLpNorm_mono_ae (memLp_bhMomShellProj σ Λ g).aestronglyMeasurable
        (Eventually.of_forall fun k => ?_)
      split_ifs
      · exact norm_transverseProjC_le k _
      · simp

lemma bhMomShellProj_coeFn_ae (σ Λ : ℝ) (g : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((bhMomShellProj σ Λ g : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun k => if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then transverseProjC k ((g : Vec3 → Vec3C) k) else 0 :=
  (memLp_bhMomShellProj σ Λ g).coeFn_toLp

lemma bhMomShellProj_adjoint (σ Λ : ℝ) : (bhMomShellProj σ Λ).adjoint = bhMomShellProj σ Λ := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bhMomShellProj_coeFn_ae σ Λ g, bhMomShellProj_coeFn_ae σ Λ f] with k hg hf
  rw [hg, hf]
  split_ifs
  · exact (inner_transverseProjC_self k _ _).symm
  · simp

lemma bhMomShellProj_comp_self (σ Λ : ℝ) :
    (bhMomShellProj σ Λ).comp (bhMomShellProj σ Λ) = bhMomShellProj σ Λ := by
  ext1 g
  apply Lp.ext
  filter_upwards [bhMomShellProj_coeFn_ae σ Λ (bhMomShellProj σ Λ g),
    bhMomShellProj_coeFn_ae σ Λ g] with k h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2]
  split_ifs
  · exact transverseProjC_idempotent k _
  · rfl

lemma bhMomShellProj_zero_pi_eq : bhMomShellProj 0 Real.pi = momBandProjR3 := by
  ext1 g
  apply Lp.ext
  filter_upwards [bhMomShellProj_coeFn_ae 0 Real.pi g, momBandProjR3_coeFn_ae g] with k h1 h2
  rw [h1, h2]
  simp [norm_nonneg k]

/-- Position-space transverse spherical-shell projection `P_{σ,Λ} = ℱ⁻¹ (1_{σ ≤ |k| < Λ} P_⊥(k)) ℱ`
on `L²(ℝ³; ℂ³)`. -/
def bhShellProj (σ Λ : ℝ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  vec3PhysFourierₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((bhMomShellProj σ Λ).comp vec3PhysFourierₗᵢ.toLinearIsometry.toContinuousLinearMap)

/-- Full ball projection `P_Λ := P_{0,Λ} = χ_{0,Λ} P_C` on `L²(ℝ³; ℂ³)`. -/
def bhBallProj (Λ : ℝ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  bhShellProj 0 Λ

lemma bhShellProj_adjoint (σ Λ : ℝ) : (bhShellProj σ Λ).adjoint = bhShellProj σ Λ := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪vec3PhysFourierₗᵢ.symm (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ g)), f⟫_ℂ =
    ⟪g, vec3PhysFourierₗᵢ.symm (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ f))⟫_ℂ
  rw [← vec3PhysFourierₗᵢ.inner_map_map, vec3PhysFourierₗᵢ.apply_symm_apply,
    ← vec3PhysFourierₗᵢ.inner_map_map g, vec3PhysFourierₗᵢ.apply_symm_apply]
  have h := ContinuousLinearMap.adjoint_inner_right (bhMomShellProj σ Λ)
    (vec3PhysFourierₗᵢ g) (vec3PhysFourierₗᵢ f)
  rw [bhMomShellProj_adjoint] at h
  exact h.symm

lemma bhShellProj_comp_self (σ Λ : ℝ) :
    (bhShellProj σ Λ).comp (bhShellProj σ Λ) = bhShellProj σ Λ := by
  ext1 f
  change vec3PhysFourierₗᵢ.symm (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ
    (vec3PhysFourierₗᵢ.symm (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ f))))) =
    vec3PhysFourierₗᵢ.symm (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ f))
  rw [vec3PhysFourierₗᵢ.apply_symm_apply]
  congr 1
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (fun T => T (vec3PhysFourierₗᵢ f)) (bhMomShellProj_comp_self σ Λ)

lemma bhShellProj_isPositive (σ Λ : ℝ) : (bhShellProj σ Λ).IsPositive := by
  have heq : bhShellProj σ Λ = (bhShellProj σ Λ).comp (bhShellProj σ Λ).adjoint := by
    rw [bhShellProj_adjoint, bhShellProj_comp_self]
  rw [heq]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (bhShellProj σ Λ)

lemma bhBallProj_pi_eq_bandProjR3 : bhBallProj Real.pi = bandProjR3 := by
  unfold bhBallProj bhShellProj bandProjR3
  rw [bhMomShellProj_zero_pi_eq]

lemma bhShellProj_le_bhBallProj {σ Λ : ℝ} (_hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) :
    (bhBallProj Λ - bhShellProj σ Λ).IsPositive := by
  have hdiff : bhBallProj Λ - bhShellProj σ Λ = bhShellProj 0 σ := by
    ext1 f
    change vec3PhysFourierₗᵢ.symm (bhMomShellProj 0 Λ (vec3PhysFourierₗᵢ f)) -
        vec3PhysFourierₗᵢ.symm (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ f)) =
      vec3PhysFourierₗᵢ.symm (bhMomShellProj 0 σ (vec3PhysFourierₗᵢ f))
    rw [← map_sub]
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (bhMomShellProj 0 Λ (vec3PhysFourierₗᵢ f))
        (bhMomShellProj σ Λ (vec3PhysFourierₗᵢ f)),
      bhMomShellProj_coeFn_ae 0 Λ (vec3PhysFourierₗᵢ f),
      bhMomShellProj_coeFn_ae σ Λ (vec3PhysFourierₗᵢ f),
      bhMomShellProj_coeFn_ae 0 σ (vec3PhysFourierₗᵢ f)] with k h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    have hnn := norm_nonneg k
    by_cases hltσ : ‖k‖ < σ
    · have hltΛ : ‖k‖ < Λ := lt_of_lt_of_le hltσ hσΛ
      have hgeσ : ¬σ ≤ ‖k‖ := not_le.2 hltσ
      simp [hnn, hltσ, hltΛ, hgeσ]
    · push Not at hltσ
      by_cases hltΛ : ‖k‖ < Λ
      · simp [hnn, hltσ, hltΛ, not_lt.2 hltσ]
      · simp [hnn, hltσ, hltΛ, not_lt.2 hltσ]
  rw [hdiff]
  exact bhShellProj_isPositive 0 σ

private lemma memLp_bhMomKineticOp (σ Λ : ℝ) (g : Lp Vec3C 2 (volume : Measure Vec3)) :
    MemLp (fun k : Vec3 => if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then
      ((‖k‖ ^ 2 : ℝ) : ℂ) • transverseProjC k ((g : Vec3 → Vec3C) k) else 0) 2 volume := by
  have hm : AEStronglyMeasurable (fun k : Vec3 => if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then
      ((‖k‖ ^ 2 : ℝ) : ℂ) • transverseProjC k ((g : Vec3 → Vec3C) k) else 0) volume := by
    have htr : AEStronglyMeasurable (fun k : Vec3 =>
        ((‖k‖ ^ 2 : ℝ) : ℂ) • transverseProjC k ((g : Vec3 → Vec3C) k)) volume :=
      (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.smul
        (measurable_transverseProjC.comp_aemeasurable
          (aemeasurable_id.prodMk (Lp.aestronglyMeasurable g).aemeasurable)).aestronglyMeasurable
    have hset : MeasurableSet {k : Vec3 | σ ≤ ‖k‖ ∧ ‖k‖ < Λ} :=
      measurableSet_Ico.preimage continuous_norm.measurable
    exact (htr.indicator hset).congr (Eventually.of_forall fun k => by simp [Set.indicator])
  refine ((Lp.memLp g).norm.const_mul ((max Λ 0) ^ 2)).mono' hm (Eventually.of_forall fun k => ?_)
  split_ifs with hk
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hkΛ : ‖k‖ ^ 2 ≤ (max Λ 0) ^ 2 := by
      have h1 : ‖k‖ ≤ max Λ 0 := le_trans hk.2.le (le_max_left Λ 0)
      nlinarith [norm_nonneg k]
    exact (mul_le_mul_of_nonneg_left (norm_transverseProjC_le k _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hkΛ (norm_nonneg _))
  · simp; positivity

/-- Momentum-space photon kinetic operator `1_{σ ≤ |k| < Λ} |k|² P_⊥(k)` on `L²(ℝ³; ℂ³)`. -/
def bhMomKineticOp (σ Λ : ℝ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_bhMomKineticOp σ Λ g).toLp _
      map_add' := fun g h => by
        apply Lp.ext
        filter_upwards [(memLp_bhMomKineticOp σ Λ (g + h)).coeFn_toLp,
          Lp.coeFn_add ((memLp_bhMomKineticOp σ Λ g).toLp _) ((memLp_bhMomKineticOp σ Λ h).toLp _),
          (memLp_bhMomKineticOp σ Λ g).coeFn_toLp, (memLp_bhMomKineticOp σ Λ h).coeFn_toLp,
          Lp.coeFn_add g h] with k h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        split_ifs
        · rw [transverseProjC_add, smul_add]
        · simp
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(memLp_bhMomKineticOp σ Λ (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bhMomKineticOp σ Λ g).toLp _),
          (memLp_bhMomKineticOp σ Λ g).coeFn_toLp, Lp.coeFn_smul c g] with k h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        split_ifs
        · rw [transverseProjC_smul, smul_comm]
        · simp }
    ((max Λ 0) ^ 2) fun g => by
      change ‖(memLp_bhMomKineticOp σ Λ g).toLp _‖ ≤ (max Λ 0) ^ 2 * ‖g‖
      rw [Lp.norm_def, Lp.norm_def]
      conv_rhs => rw [← ENNReal.toReal_ofReal (sq_nonneg (max Λ 0)), ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_lt_top.ne) ?_
      rw [eLpNorm_congr_ae (memLp_bhMomKineticOp σ Λ g).coeFn_toLp]
      have hsc : eLpNorm ((((max Λ 0) ^ 2 : ℝ) : ℂ) • (g : Vec3 → Vec3C)) 2 volume =
          ENNReal.ofReal ((max Λ 0) ^ 2) * eLpNorm g 2 volume := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
      rw [← hsc]
      refine eLpNorm_mono_ae (memLp_bhMomKineticOp σ Λ g).aestronglyMeasurable
        (Eventually.of_forall fun k => ?_)
      change ‖if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then
          ((‖k‖ ^ 2 : ℝ) : ℂ) • transverseProjC k ((g : Vec3 → Vec3C) k) else 0‖ ≤
        ‖(((max Λ 0) ^ 2 : ℝ) : ℂ) • (g : Vec3 → Vec3C) k‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      split_ifs with hk
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        have hkΛ : ‖k‖ ^ 2 ≤ (max Λ 0) ^ 2 := by
          have h1 : ‖k‖ ≤ max Λ 0 := le_trans hk.2.le (le_max_left Λ 0)
          nlinarith [norm_nonneg k]
        exact (mul_le_mul_of_nonneg_left (norm_transverseProjC_le k _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hkΛ (norm_nonneg _))
      · simp; positivity

lemma bhMomKineticOp_coeFn_ae (σ Λ : ℝ) (g : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((bhMomKineticOp σ Λ g : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun k => if σ ≤ ‖k‖ ∧ ‖k‖ < Λ then
        ((‖k‖ ^ 2 : ℝ) : ℂ) • transverseProjC k ((g : Vec3 → Vec3C) k) else 0 :=
  (memLp_bhMomKineticOp σ Λ g).coeFn_toLp

lemma bhMomKineticOp_adjoint (σ Λ : ℝ) : (bhMomKineticOp σ Λ).adjoint = bhMomKineticOp σ Λ := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bhMomKineticOp_coeFn_ae σ Λ g, bhMomKineticOp_coeFn_ae σ Λ f] with k hg hf
  rw [hg, hf]
  split_ifs
  · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_transverseProjC_self]
  · simp

lemma bhMomKineticOp_isPositive (σ Λ : ℝ) : (bhMomKineticOp σ Λ).IsPositive := by
  refine opPos_of_isSelfAdjoint_re_nonneg (bhMomKineticOp_adjoint σ Λ) fun g => ?_
  rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner g (bhMomKineticOp σ Λ g))]
  refine integral_nonneg_of_ae ?_
  filter_upwards [bhMomKineticOp_coeFn_ae σ Λ g] with k hk
  change (⟪(g : Vec3 → Vec3C) k, (bhMomKineticOp σ Λ g : Vec3 → Vec3C) k⟫_ℂ).re ≥ 0
  rw [hk]
  split_ifs
  · rw [inner_smul_right, Complex.re_ofReal_mul]
    have hre : (⟪(g : Vec3 → Vec3C) k, transverseProjC k ((g : Vec3 → Vec3C) k)⟫_ℂ).re =
        ‖transverseProjC k ((g : Vec3 → Vec3C) k)‖ ^ 2 := by
      conv_lhs => rw [← transverseProjC_idempotent k ((g : Vec3 → Vec3C) k)]
      rw [inner_transverseProjC_self k _ _]
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ)
        (transverseProjC k ((g : Vec3 → Vec3C) k))
    rw [hre]; positivity
  · simp

/-- Position-space kinetic operator `K_{σ,Λ} = P_{σ,Λ} (-Δ) P_{σ,Λ}` on `L²(ℝ³; ℂ³)`. -/
def bhKineticOp (σ Λ : ℝ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  vec3PhysFourierₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((bhMomKineticOp σ Λ).comp vec3PhysFourierₗᵢ.toLinearIsometry.toContinuousLinearMap)

lemma bhKineticOp_adjoint (σ Λ : ℝ) : (bhKineticOp σ Λ).adjoint = bhKineticOp σ Λ := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪vec3PhysFourierₗᵢ.symm (bhMomKineticOp σ Λ (vec3PhysFourierₗᵢ g)), f⟫_ℂ =
    ⟪g, vec3PhysFourierₗᵢ.symm (bhMomKineticOp σ Λ (vec3PhysFourierₗᵢ f))⟫_ℂ
  rw [← vec3PhysFourierₗᵢ.inner_map_map, vec3PhysFourierₗᵢ.apply_symm_apply,
    ← vec3PhysFourierₗᵢ.inner_map_map g, vec3PhysFourierₗᵢ.apply_symm_apply]
  have h := ContinuousLinearMap.adjoint_inner_right (bhMomKineticOp σ Λ)
    (vec3PhysFourierₗᵢ g) (vec3PhysFourierₗᵢ f)
  rw [bhMomKineticOp_adjoint] at h
  exact h.symm

lemma bhKineticOp_isPositive (σ Λ : ℝ) : (bhKineticOp σ Λ).IsPositive := by
  refine opPos_of_isSelfAdjoint_re_nonneg (bhKineticOp_adjoint σ Λ) fun f => ?_
  change 0 ≤ (⟪f, vec3PhysFourierₗᵢ.symm (bhMomKineticOp σ Λ (vec3PhysFourierₗᵢ f))⟫_ℂ).re
  rw [← vec3PhysFourierₗᵢ.inner_map_map, vec3PhysFourierₗᵢ.apply_symm_apply]
  exact (bhMomKineticOp_isPositive σ Λ).re_inner_nonneg_right (vec3PhysFourierₗᵢ f)

lemma bhKineticOp_le_sq {σ Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (((Λ ^ 2 : ℝ) : ℂ) • (1 : Lp Vec3C 2 volume →L[ℂ] Lp Vec3C 2 volume) - bhKineticOp σ Λ).IsPositive := by
  let Id : Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) := 1
  have hsa_smul : IsSelfAdjoint (((Λ ^ 2 : ℝ) : ℂ) • Id) := by
    rw [← real_smul_clm_eq_complex]
    change star ((Λ ^ 2) • Id) = (Λ ^ 2) • Id
    rw [star_smul, star_trivial, star_one]
  have hsa : IsSelfAdjoint (((Λ ^ 2 : ℝ) : ℂ) • Id - bhKineticOp σ Λ) :=
    hsa_smul.sub (bhKineticOp_adjoint σ Λ)
  have hnorm_mom : ‖bhMomKineticOp σ Λ‖ ≤ Λ ^ 2 := by
    unfold bhMomKineticOp
    exact (LinearMap.mkContinuous_norm_le _ (sq_nonneg (max Λ 0)) _).trans_eq (by rw [max_eq_left hΛ])
  refine opPos_of_isSelfAdjoint_re_nonneg hsa fun f => ?_
  set g := vec3PhysFourierₗᵢ f
  have h1 : ⟪f, (((Λ ^ 2 : ℝ) : ℂ) • Id - bhKineticOp σ Λ) f⟫_ℂ =
      ((Λ ^ 2 : ℝ) : ℂ) * ⟪g, g⟫_ℂ - ⟪g, bhMomKineticOp σ Λ g⟫_ℂ := by
    rw [sub_apply, inner_sub_right]
    congr 1
    · rw [smul_apply, one_apply_eq_self, inner_smul_right, ← vec3PhysFourierₗᵢ.inner_map_map]
    · change ⟪f, vec3PhysFourierₗᵢ.symm (bhMomKineticOp σ Λ g)⟫_ℂ = _
      rw [← vec3PhysFourierₗᵢ.inner_map_map, vec3PhysFourierₗᵢ.apply_symm_apply]
  rw [h1, Complex.sub_re, Complex.re_ofReal_mul]
  have hgg : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) g
  rw [hgg]
  have hcs : (⟪g, bhMomKineticOp σ Λ g⟫_ℂ).re ≤ Λ ^ 2 * ‖g‖ ^ 2 := by
    calc (⟪g, bhMomKineticOp σ Λ g⟫_ℂ).re
        ≤ ‖⟪g, bhMomKineticOp σ Λ g⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖g‖ * ‖bhMomKineticOp σ Λ g‖ := norm_inner_le_norm g _
      _ ≤ ‖g‖ * (‖bhMomKineticOp σ Λ‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ g) (norm_nonneg g)
      _ ≤ ‖g‖ * (Λ ^ 2 * ‖g‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_mom (norm_nonneg g)) (norm_nonneg g)
      _ = Λ ^ 2 * ‖g‖ ^ 2 := by ring
  linarith

private lemma mulRealOpVec3_isPositive {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |φ x| ≤ M) (hφ_nn : ∀ x, 0 ≤ φ x) :
    (mulRealOpVec3 hφ_meas hM_nn hM).IsPositive := by
  refine opPos_of_isSelfAdjoint_re_nonneg (mulRealOpVec3_adjoint hφ_meas hM_nn hM) fun f => ?_
  rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner f (mulRealOpVec3 hφ_meas hM_nn hM f))]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mulRealOpVec3_coeFn_ae hφ_meas hM_nn hM f] with x hx
  change 0 ≤ (⟪(f : Vec3 → Vec3C) x, (mulRealOpVec3 hφ_meas hM_nn hM f : Vec3 → Vec3C) x⟫_ℂ).re
  rw [hx, inner_smul_right, Complex.re_ofReal_mul]
  have hff : (⟪(f : Vec3 → Vec3C) x, (f : Vec3 → Vec3C) x⟫_ℂ).re = ‖(f : Vec3 → Vec3C) x‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) ((f : Vec3 → Vec3C) x)
  rw [hff]
  exact mul_nonneg (hφ_nn x) (sq_nonneg _)

private lemma mulRealOpVec3_mono {φ₁ φ₂ : Vec3 → ℝ}
    (h1m : AEStronglyMeasurable φ₁ volume) {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, |φ₁ x| ≤ M₁)
    (h2m : AEStronglyMeasurable φ₂ volume) {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ x, |φ₂ x| ≤ M₂)
    (hle : ∀ x, φ₁ x ≤ φ₂ x) :
    (mulRealOpVec3 h2m hM₂_nn hM₂ - mulRealOpVec3 h1m hM₁_nn hM₁).IsPositive := by
  have hdiff : mulRealOpVec3 h2m hM₂_nn hM₂ - mulRealOpVec3 h1m hM₁_nn hM₁ =
      mulRealOpVec3 (h2m.sub h1m) (add_nonneg hM₂_nn hM₁_nn) (fun x =>
        (abs_sub (φ₂ x) (φ₁ x)).trans (add_le_add (hM₂ x) (hM₁ x))) := by
    ext1 f
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (mulRealOpVec3 h2m hM₂_nn hM₂ f) (mulRealOpVec3 h1m hM₁_nn hM₁ f),
      mulRealOpVec3_coeFn_ae h2m hM₂_nn hM₂ f, mulRealOpVec3_coeFn_ae h1m hM₁_nn hM₁ f,
      mulRealOpVec3_coeFn_ae (h2m.sub h1m) (add_nonneg hM₂_nn hM₁_nn) (fun x =>
        (abs_sub (φ₂ x) (φ₁ x)).trans (add_le_add (hM₂ x) (hM₁ x))) f] with x hsub h2 h1 hd
    change ((mulRealOpVec3 h2m hM₂_nn hM₂ f - mulRealOpVec3 h1m hM₁_nn hM₁ f : Lp Vec3C 2 volume) :
      Vec3 → Vec3C) x = _
    rw [hsub, Pi.sub_apply, h2, h1, hd, Pi.sub_apply, Complex.ofReal_sub, sub_smul]
  rw [hdiff]
  exact mulRealOpVec3_isPositive _ _ _ fun x => sub_nonneg.2 (hle x)

private lemma mulRealOpVec3_comp {φ₁ φ₂ : Vec3 → ℝ}
    (h1m : AEStronglyMeasurable φ₁ volume) {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, |φ₁ x| ≤ M₁)
    (h2m : AEStronglyMeasurable φ₂ volume) {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ x, |φ₂ x| ≤ M₂) :
    (mulRealOpVec3 h1m hM₁_nn hM₁).comp (mulRealOpVec3 h2m hM₂_nn hM₂) =
      mulRealOpVec3 (h1m.mul h2m) (mul_nonneg hM₁_nn hM₂_nn) (fun x => by
        rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hM₁ x) (hM₂ x) (abs_nonneg _) hM₁_nn) := by
  ext1 f
  apply Lp.ext
  filter_upwards [mulRealOpVec3_coeFn_ae h1m hM₁_nn hM₁ (mulRealOpVec3 h2m hM₂_nn hM₂ f),
    mulRealOpVec3_coeFn_ae h2m hM₂_nn hM₂ f,
    mulRealOpVec3_coeFn_ae (h1m.mul h2m) (mul_nonneg hM₁_nn hM₂_nn) (fun x => by
      rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hM₁ x) (hM₂ x) (abs_nonneg _) hM₁_nn) f] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, Pi.mul_apply, Complex.ofReal_mul, mul_smul]

end ConcreteBHOperators

/-! #### 6.4 Proposition A.2, Part (2): Smooth Majorant, Unitary Dilation, and Continuum Failure of [BH22, (7.8)] -/

section PropositionA2Part2

/-- Pure operator algebra: `(P M)(P M)† = P M² P` for self-adjoint `P, M`. -/
private lemma comp_self_adjoint_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P M : H →L[ℂ] H} (hP : P.adjoint = P) (hM : M.adjoint = M) :
    (P.comp M).comp (P.comp M).adjoint = P.comp ((M.comp M).comp P) := by
  rw [ContinuousLinearMap.adjoint_comp, hP, hM, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]

/-- Pure operator algebra: `(P M)† (P M) = M (P M)` for self-adjoint idempotent `P` and self-adjoint `M`. -/
private lemma adjoint_comp_self_idem_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P M : H →L[ℂ] H} (hP : P.adjoint = P) (hP2 : P.comp P = P) (hM : M.adjoint = M) :
    (P.comp M).adjoint.comp (P.comp M) = M.comp (P.comp M) := by
  rw [ContinuousLinearMap.adjoint_comp, hP, hM, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc P P M, hP2]

/-- Pure operator algebra: unitary conjugation of `(P M)(P M)†`. -/
private lemma conj_comp_adjoint_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U Uinv P M : H →L[ℂ] H}
    (hUadj : U.adjoint = Uinv) (hUUinv : Uinv.comp U = 1)
    (hP : P.adjoint = P) (hM : M.adjoint = M) :
    (U.comp (P.comp M)).comp (U.comp (P.comp M)).adjoint =
      (U.comp (P.comp Uinv)).comp
        (((U.comp (M.comp Uinv)).comp (U.comp (M.comp Uinv))).comp (U.comp (P.comp Uinv))) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hUadj, hP, hM]
  simp only [ContinuousLinearMap.comp_assoc]
  have hcancel : ∀ X : H →L[ℂ] H, Uinv.comp (U.comp X) = X := fun X => by
    rw [← ContinuousLinearMap.comp_assoc, hUUinv, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [hcancel, hcancel, hcancel]

/-- Pure operator algebra: `P B P - P A P = P† (B - A) P` for self-adjoint `P`. -/
private lemma sub_conj_eq_adjoint_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P A B : H →L[ℂ] H} (hP : P.adjoint = P) :
    P.comp (B.comp P) - P.comp (A.comp P) = P.adjoint.comp ((B - A).comp P) := by
  rw [hP, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

/-- Pure operator algebra: `c • (P B P) - P A P = P† (c • B - A) P` for self-adjoint `P`. -/
private lemma smul_sub_conj_eq_adjoint_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P A B : H →L[ℂ] H} (hP : P.adjoint = P) (c : ℂ) :
    c • (P.comp (B.comp P)) - P.comp (A.comp P) = P.adjoint.comp ((c • B - A).comp P) := by
  rw [hP, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul]

private lemma coherentMulOp_coeFn_ae {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((coherentMulOp P f : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun x => (φ x : ℂ) • (f : Vec3 → Vec3C) x :=
  mulRealOpVec3_coeFn_ae P.continuous.aestronglyMeasurable _ _ f

/-- Every Hilbert basis of a separable complex Hilbert space has a countable index type. -/
private lemma countable_of_hilbertBasis_separable {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis ι ℂ H) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hD_count.to_subtype
  have hex : ∀ i : ι, ∃ d : D, (d : H) ∈ Metric.ball (b i) (1 / 2) := fun i => by
    obtain ⟨x, hxb, hxD⟩ := hD_dense.inter_open_nonempty (Metric.ball (b i) (1 / 2))
      Metric.isOpen_ball ⟨b i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨x, hxD⟩, hxb⟩
  choose f hf using hex
  refine Function.Injective.countable (f := f) fun i j hij => ?_
  by_contra hne
  have hi : ‖(f i : H) - b i‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf i
  have hj : ‖(f j : H) - b j‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf j
  rw [hij] at hi
  have hdist : ‖b i - b j‖ < 1 := by
    calc ‖b i - b j‖ = ‖(b i - (f j : H)) + ((f j : H) - b j)‖ := by congr 1; abel
      _ ≤ ‖b i - (f j : H)‖ + ‖(f j : H) - b j‖ := norm_add_le _ _
      _ = ‖(f j : H) - b i‖ + ‖(f j : H) - b j‖ := by rw [norm_sub_rev]
      _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
      _ = 1 := by norm_num
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    have horth : ⟪b i, b j⟫_ℂ = 0 := b.orthonormal.2 hne
    have hnorm : ∀ k, ‖b k‖ = 1 := fun k => b.orthonormal.1 k
    have hsub := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [hnorm i, hnorm j, horth] at hsub
    simp at hsub
    linarith
  nlinarith [norm_nonneg (b i - b j)]

/-- **Smooth majorant for `0 ≤ φ ∈ C¹_c(ℝ³)`**: for any `ε > 0`, there exists `0 ≤ φ' ∈ C_c^∞(ℝ³)`
packaged as a `CoherentProfile φ' R' L₁' L₂'` with `φ ≤ φ'` pointwise and `∫ φ' ≤ ∫ φ + ε`. -/
private lemma exists_smooth_majorant_of_contDiff_one {φ : Vec3 → ℝ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_supp : ∀ x, L < ‖x‖ → φ x = 0) :
    ∃ (φ' : Vec3 → ℝ) (R' L₁' L₂' : ℝ) (_P' : CoherentProfile φ' R' L₁' L₂'),
      (∀ x, φ x ≤ φ' x) ∧ (∫ x : Vec3, φ' x) ≤ (∫ x : Vec3, φ x) + ε := by
  -- Global Lipschitz constant `K₁ ≥ 0` from compactness of `closedBall 0 L`.
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : Vec3) L).exists_bound_of_continuousOn
    (hφ_cd.continuous_fderiv (by norm_num)).continuousOn
  set K₁ : ℝ := max K₀ 0
  have hK₁_nn : 0 ≤ K₁ := le_max_right K₀ 0
  have hgrad_le : ∀ y : Vec3, ‖fderiv ℝ φ y‖ ≤ K₁ := fun y => by
    by_cases hy : ‖y‖ ≤ L
    · have hmem : y ∈ Metric.closedBall (0 : Vec3) L := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      exact (hK₀ y hmem).trans (le_max_left K₀ 0)
    · push Not at hy
      have hev : φ =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        exact hφ_supp z hz
      rw [hev.fderiv_eq, fderiv_const]; simp [hK₁_nn]
  have hlip : ∀ x y : Vec3, |φ y - φ x| ≤ K₁ * ‖y - x‖ := fun x y => by
    have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := φ)
      (fun z _ => hφ_cd.differentiable (by norm_num) z) (fun z _ => hgrad_le z)
      convex_univ (Set.mem_univ x) (Set.mem_univ y)
    simpa [Real.norm_eq_abs] using hconv
  -- Smooth cutoff `χ = 1` on `closedBall 0 (L + 1)`, supported in `ball 0 (L + 2)`.
  let χ : ContDiffBump (0 : Vec3) :=
    { rIn := L + 1
      rOut := L + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  set V : ℝ := (volume (Metric.ball (0 : Vec3) (L + 2))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set δ : ℝ := min 1 (ε / (2 * (K₁ * V + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_err : K₁ * δ * V ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (K₁ * V + 1)) := min_le_right _ _
    have hden : 0 < 2 * (K₁ * V + 1) := by positivity
    calc K₁ * δ * V = (K₁ * V) * δ := by ring
      _ ≤ (K₁ * V) * (ε / (2 * (K₁ * V + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (K₁ * V + 1) * (ε / (2 * (K₁ * V + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hden.ne']
  let ρ : Vec3 → ℝ := (stdBump 3 hδ).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := (stdBump 3 hδ).nonneg_normed
  have hρ_int : ∫ y : Vec3, ρ y = 1 := (stdBump 3 hδ).integral_normed
  have hρ_cont : Continuous ρ := (stdBump 3 hδ).continuous_normed
  have hρ_L1 : Integrable ρ volume := (stdBump 3 hδ).integrable_normed
  have hρ_zero : ∀ y : Vec3, δ ≤ ‖y‖ → ρ y = 0 := fun y hy => by
    have hnot : y ∉ Function.support ρ := by
      rw [(stdBump 3 hδ).support_normed_eq]
      simp only [Metric.mem_ball, dist_zero_right, stdBump]
      linarith
    exact Function.notMem_support.1 hnot
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) L) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hx (hφ_supp x (lt_of_not_ge hgt))
  have hφ_L1 : Integrable φ volume := hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs
  -- Define smooth majorant `φ'(x) = (mollify δ hδ φ x + K₁ * δ) * χ x`.
  let φ' : Vec3 → ℝ := fun x => (mollify δ hδ φ x + K₁ * δ) * χ x
  have hφ'_cd : ContDiff ℝ ∞ φ' :=
    ((mollify_contDiff hδ hφ_cd.continuous.locallyIntegrable).add contDiff_const).mul χ.contDiff
  have hmoll_nn : ∀ x : Vec3, 0 ≤ mollify δ hδ φ x := fun x => by
    rw [mollify_apply]
    exact integral_nonneg fun y => mul_nonneg (hρ_nn y) (hφ_nn (x - y))
  have hφ'_nn : ∀ x : Vec3, 0 ≤ φ' x := fun x =>
    mul_nonneg (add_nonneg (hmoll_nn x) (by positivity)) χ.nonneg
  have hφ'_supp : ∀ x : Vec3, L + 2 < ‖x‖ → φ' x = 0 := fun x hx => by
    have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hx.le)
    simp [φ', hχ0]
  have hφ_le : ∀ x : Vec3, φ x ≤ φ' x := fun x => by
    by_cases hx : L < ‖x‖
    · rw [hφ_supp x hx]; exact hφ'_nn x
    · push Not at hx
      have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_zero_right, χ]; linarith)
      have hdiff_le : |mollify δ hδ φ x - φ x| ≤ K₁ * δ := by
        have hint1 : Integrable (fun y : Vec3 => ρ y * φ (x - y)) volume := by
          have hcont : Continuous (fun y : Vec3 => ρ y * φ (x - y)) :=
            hρ_cont.mul (hφ_cd.continuous.comp (continuous_const.sub continuous_id))
          exact hcont.integrable_of_hasCompactSupport
            ((stdBump 3 hδ).hasCompactSupport_normed.mul_right)
        have hint2 : Integrable (fun y : Vec3 => ρ y * φ x) volume := hρ_L1.mul_const (φ x)
        have hsub_eq : mollify δ hδ φ x - φ x = ∫ y : Vec3, ρ y * (φ (x - y) - φ x) := by
          rw [mollify_apply]
          have hfx : φ x = ∫ y : Vec3, ρ y * φ x := by
            rw [integral_mul_const, hρ_int, one_mul]
          have hmoll_eq : ∫ y : Vec 3, (stdBump 3 hδ).normed volume y • φ (x - y) =
              ∫ y : Vec3, ρ y * φ (x - y) := rfl
          rw [hmoll_eq]
          conv_lhs => rw [hfx]
          rw [← integral_sub hint1 hint2]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          ring
        rw [hsub_eq]
        calc |∫ y : Vec3, ρ y * (φ (x - y) - φ x)|
            ≤ ∫ y : Vec3, |ρ y * (φ (x - y) - φ x)| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y : Vec3 => ρ y * (φ (x - y) - φ x))
          _ ≤ ∫ y : Vec3, ρ y * (K₁ * δ) := by
              refine integral_mono ((hint1.sub hint2).congr (Eventually.of_forall fun y => by
                rw [Pi.sub_apply]; ring)).abs (hρ_L1.mul_const (K₁ * δ)) fun y => ?_
              rw [abs_mul, abs_of_nonneg (hρ_nn y)]
              by_cases hy : δ ≤ ‖y‖
              · rw [hρ_zero y hy, zero_mul, zero_mul]
              · push Not at hy
                refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
                calc |φ (x - y) - φ x| ≤ K₁ * ‖(x - y) - x‖ := hlip x (x - y)
                  _ = K₁ * ‖y‖ := by rw [sub_sub_cancel_left, norm_neg]
                  _ ≤ K₁ * δ := mul_le_mul_of_nonneg_left hy.le hK₁_nn
          _ = K₁ * δ := by rw [integral_mul_const, hρ_int, one_mul]
      have h1 : φ x - mollify δ hδ φ x ≤ K₁ * δ := by
        linarith [(abs_le.1 hdiff_le).1]
      dsimp only [φ']
      rw [hχ1, mul_one]
      linarith
  -- Exact integral preservation of mollification `∫ mollify δ hδ φ = ∫ φ` via Fubini.
  have hmoll_int_eq : ∫ x : Vec3, mollify δ hδ φ x = ∫ x : Vec3, φ x := by
    let F : Vec3 × Vec3 → ℝ := fun p => ρ p.2 * φ (p.1 - p.2)
    have hF_cont : Continuous F :=
      (hρ_cont.comp continuous_snd).mul (hφ_cd.continuous.comp (continuous_fst.sub continuous_snd))
    have hF_cs : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : Vec3) (L + δ)).prod (isCompact_closedBall (0 : Vec3) δ)) ?_
      intro p hp
      have h1 : ρ p.2 ≠ 0 := fun h0 => hp (by simp [F, h0])
      have h2 : φ (p.1 - p.2) ≠ 0 := fun h0 => hp (by simp [F, h0])
      have hp2 : ‖p.2‖ ≤ δ := by
        by_contra hgt; exact h1 (hρ_zero p.2 (lt_of_not_ge hgt).le)
      have hp12 : ‖p.1 - p.2‖ ≤ L := by
        by_contra hgt; exact h2 (hφ_supp (p.1 - p.2) (lt_of_not_ge hgt))
      have hp1 : ‖p.1‖ ≤ L + δ := by
        calc ‖p.1‖ = ‖(p.1 - p.2) + p.2‖ := by congr 1; abel
          _ ≤ ‖p.1 - p.2‖ + ‖p.2‖ := norm_add_le _ _
          _ ≤ L + δ := add_le_add hp12 hp2
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp1,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hp2⟩
    have hF_int : Integrable F (volume.prod volume) :=
      hF_cont.integrable_of_hasCompactSupport hF_cs
    have hswap := MeasureTheory.integral_integral_swap (f := fun x y => ρ y * φ (x - y)) hF_int
    calc ∫ x : Vec3, mollify δ hδ φ x
        = ∫ x : Vec3, ∫ y : Vec3, ρ y * φ (x - y) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            rw [mollify_apply]; rfl
      _ = ∫ y : Vec3, ∫ x : Vec3, ρ y * φ (x - y) := hswap
      _ = ∫ y : Vec3, ρ y * ∫ x : Vec3, φ x := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [integral_const_mul, integral_sub_right_eq_self]
      _ = ∫ x : Vec3, φ x := by rw [integral_mul_const, hρ_int, one_mul]
  have hφ'_int_le : (∫ x : Vec3, φ' x) ≤ (∫ x : Vec3, φ x) + ε := by
    have hφ'_cs : HasCompactSupport φ' := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (L + 2)) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      exact hx (hφ'_supp x (lt_of_not_ge hgt))
    have hφ'_L1 : Integrable φ' volume := hφ'_cd.continuous.integrable_of_hasCompactSupport hφ'_cs
    have hmoll_L1 : Integrable (mollify δ hδ φ) volume :=
      (mollify_contDiff hδ hφ_cd.continuous.locallyIntegrable).continuous.integrable_of_hasCompactSupport
        (mollify_hasCompactSupport hδ hφ_cs)
    have hind_L1 : Integrable (fun x : Vec3 =>
        (K₁ * δ) * (Metric.ball (0 : Vec3) (L + 2)).indicator (fun _ => (1 : ℝ)) x) volume :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball).const_mul (K₁ * δ)
    have hpt_le : ∀ x : Vec3, φ' x ≤ mollify δ hδ φ x +
        (K₁ * δ) * (Metric.ball (0 : Vec3) (L + 2)).indicator (fun _ => (1 : ℝ)) x := fun x => by
      dsimp only [φ']
      by_cases hx : x ∈ Metric.ball (0 : Vec3) (L + 2)
      · rw [Set.indicator_of_mem hx, mul_one, add_mul]
        have h1 : mollify δ hδ φ x * χ x ≤ mollify δ hδ φ x :=
          mul_le_of_le_one_right (hmoll_nn x) χ.le_one
        have h2 : K₁ * δ * χ x ≤ K₁ * δ := mul_le_of_le_one_right (by positivity) χ.le_one
        linarith
      · have hdist : L + 2 ≤ dist x 0 := by simpa [Metric.mem_ball] using hx
        have hχ0 : χ x = 0 := χ.zero_of_le_dist hdist
        rw [hχ0, mul_zero, Set.indicator_of_notMem hx, mul_zero, add_zero]
        exact hmoll_nn x
    calc ∫ x : Vec3, φ' x
        ≤ ∫ x : Vec3, (mollify δ hδ φ x +
            (K₁ * δ) * (Metric.ball (0 : Vec3) (L + 2)).indicator (fun _ => (1 : ℝ)) x) :=
          integral_mono hφ'_L1 (hmoll_L1.add hind_L1) hpt_le
      _ = (∫ x : Vec3, mollify δ hδ φ x) +
            (K₁ * δ) * ∫ x : Vec3, (Metric.ball (0 : Vec3) (L + 2)).indicator (fun _ => (1 : ℝ)) x := by
          rw [integral_add hmoll_L1 hind_L1, integral_const_mul]
      _ = (∫ x : Vec3, φ x) + K₁ * δ * V := by
          rw [hmoll_int_eq, integral_indicator measurableSet_ball, setIntegral_const,
            Measure.real_def, smul_eq_mul, mul_one, mul_assoc]
      _ ≤ (∫ x : Vec3, φ x) + ε := by linarith [hδ_err, hε]
  -- Package `φ'` as a `CoherentProfile φ' (L + 2) L₁' L₂'`.
  have hφ'_cd2 : ContDiff ℝ 2 φ' := hφ'_cd.of_le (by simp)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Vec3) (L + 2)).exists_bound_of_continuousOn
    (hφ'_cd2.continuous_fderiv (by norm_num)).continuousOn
  set L₁' : ℝ := max M₁ 0
  have hgrad'_bd : ∀ y : Vec3, ‖fderiv ℝ φ' y‖ ≤ L₁' := fun y => by
    by_cases hy : ‖y‖ ≤ L + 2
    · exact (hM₁ y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans (le_max_left M₁ 0)
    · push Not at hy
      have hev : φ' =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        exact hφ'_supp z hz
      rw [hev.fderiv_eq, fderiv_const]; simp [L₁']
  have hlap_cont : Continuous (fun y : Vec3 =>
      ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ' z (stdBasis i)) y (stdBasis i)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hcd1 : ContDiff ℝ 1 (fun z : Vec3 => fderiv ℝ φ' z (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp
        (hφ'_cd2.fderiv_right (m := 1) (by norm_num))
    exact (hcd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Vec3) (L + 2)).exists_bound_of_continuousOn
    hlap_cont.continuousOn
  set L₂' : ℝ := max M₂ 0
  have hlap'_bd : ∀ y : Vec3,
      |∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ' z (stdBasis i)) y (stdBasis i)| ≤ L₂' := fun y => by
    by_cases hy : ‖y‖ ≤ L + 2
    · have hb := hM₂ y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left M₂ 0)
    · push Not at hy
      have hzero : ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ' z (stdBasis i)) y (stdBasis i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hev : (fun z : Vec3 => fderiv ℝ φ' z (stdBasis i)) =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
          have hev2 : φ' =ᶠ[nhds z] Function.const Vec3 (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
            exact hφ'_supp w hw
          rw [hev2.fderiv_eq, fderiv_const]; rfl
        rw [hev.fderiv_eq, fderiv_const]; rfl
      rw [hzero, abs_zero]; exact le_max_right M₂ 0
  let P' : CoherentProfile φ' (L + 2) L₁' L₂' :=
    coherentProfile_of_contDiff_two (by linarith) (le_max_right M₁ 0) (le_max_right M₂ 0)
      hφ'_nn hφ'_cd2 hφ'_supp hgrad'_bd hlap'_bd
  exact ⟨φ', L + 2, L₁', L₂', P', hφ_le, hφ'_int_le⟩

/-- Unitary `L²`-dilation on `L²(ℝ³; ℂ³)` acting coordinatewise:
`(vec3Dilateₗᵢ c f)(x) = c^{3/2} f(c x)`. -/
def vec3Dilateₗᵢ {c : ℝ} (hc : 0 < c) :
    Lp Vec3C 2 (volume : Measure Vec3) ≃ₗᵢ[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  let coordDilate : WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) ≃ₗᵢ[ℂ]
      WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :=
    { toLinearEquiv :=
        { toFun := fun g => (WithLp.equiv 2 _).symm fun i => dilateL2ₗᵢ hc (g.ofLp i)
          invFun := fun g => (WithLp.equiv 2 _).symm fun i => (dilateL2ₗᵢ hc).symm (g.ofLp i)
          map_add' := fun g h => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact map_add (dilateL2ₗᵢ hc) (g.ofLp i) (h.ofLp i)
          map_smul' := fun a g => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact map_smul (dilateL2ₗᵢ hc) a (g.ofLp i)
          left_inv := fun g => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact (dilateL2ₗᵢ hc).symm_apply_apply (g.ofLp i)
          right_inv := fun g => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact (dilateL2ₗᵢ hc).apply_symm_apply (g.ofLp i) }
      norm_map' := fun g => by
        let w : WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :=
          (WithLp.equiv 2 _).symm fun i => dilateL2ₗᵢ hc (g.ofLp i)
        change ‖w‖ = ‖g‖
        suffices hsq : ‖w‖ ^ 2 = ‖g‖ ^ 2 by nlinarith [norm_nonneg w, norm_nonneg g]
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖dilateL2ₗᵢ hc (g.ofLp i)‖ ^ 2 = ‖g.ofLp i‖ ^ 2
        rw [(dilateL2ₗᵢ hc).norm_map] }
  lpVec3CEquiv.trans (coordDilate.trans lpVec3CEquiv.symm)

private lemma lpVec3CEquiv_vec3Dilateₗᵢ {c : ℝ} (hc : 0 < c)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) (i : Fin 3) :
    (lpVec3CEquiv (vec3Dilateₗᵢ hc f)).ofLp i = dilateL2ₗᵢ hc ((lpVec3CEquiv f).ofLp i) := by
  unfold vec3Dilateₗᵢ
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma lpVec3CEquiv_vec3PhysFourierₗᵢ
    (f : Lp Vec3C 2 (volume : Measure Vec3)) (i : Fin 3) :
    (lpVec3CEquiv (vec3PhysFourierₗᵢ f)).ofLp i = physFourierₗᵢ 3 ((lpVec3CEquiv f).ofLp i) := by
  unfold vec3PhysFourierₗᵢ
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma vec3Dilateₗᵢ_symm_eq {c : ℝ} (hc : 0 < c) :
    (vec3Dilateₗᵢ hc).symm = vec3Dilateₗᵢ (inv_pos.mpr hc) := by
  ext1 f
  apply (vec3Dilateₗᵢ hc).injective
  rw [(vec3Dilateₗᵢ hc).apply_symm_apply]
  apply lpVec3CEquiv.injective
  apply (WithLp.equiv 2 _).injective
  funext i
  change (lpVec3CEquiv f).ofLp i =
    (lpVec3CEquiv (vec3Dilateₗᵢ hc (vec3Dilateₗᵢ (inv_pos.mpr hc) f))).ofLp i
  rw [lpVec3CEquiv_vec3Dilateₗᵢ, lpVec3CEquiv_vec3Dilateₗᵢ]
  exact ((dilateL2ₗᵢ hc).apply_symm_apply ((lpVec3CEquiv f).ofLp i)).symm

private lemma vec3Dilateₗᵢ_comp_inv {c : ℝ} (hc : 0 < c) (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    vec3Dilateₗᵢ hc (vec3Dilateₗᵢ (inv_pos.mpr hc) f) = f := by
  rw [← vec3Dilateₗᵢ_symm_eq hc]; exact (vec3Dilateₗᵢ hc).apply_symm_apply f

private lemma vec3Dilateₗᵢ_inv_comp {c : ℝ} (hc : 0 < c) (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    vec3Dilateₗᵢ (inv_pos.mpr hc) (vec3Dilateₗᵢ hc f) = f := by
  rw [← vec3Dilateₗᵢ_symm_eq hc]; exact (vec3Dilateₗᵢ hc).symm_apply_apply f

private lemma vec3Dilateₗᵢ_coeFn_ae {c : ℝ} (hc : 0 < c) (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((vec3Dilateₗᵢ hc f : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun x => ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ) • (f : Vec3 → Vec3C) (c • x) := by
  have hq : QuasiMeasurePreserving (fun x : Vec3 => c • x) volume volume := by
    refine ⟨(continuous_const_smul c).measurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure Vec3) hc.ne']
    exact Measure.smul_absolutelyContinuous
  have hcoord : ∀ i : Fin 3,
      ((vec3CProjCLM i).compLp (vec3Dilateₗᵢ hc f) : Lp ℂ 2 volume) =
        dilateL2ₗᵢ hc ((vec3CProjCLM i).compLp f) := fun i =>
    lpVec3CEquiv_vec3Dilateₗᵢ hc f i
  have hcomp_ae : ∀ i : Fin 3,
      (fun x : Vec3 => ((vec3Dilateₗᵢ hc f : Lp Vec3C 2 volume) : Vec3 → Vec3C) x i) =ᵐ[volume]
        fun x => ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((f : Vec3 → Vec3C) (c • x) i) := fun i => by
    have h1 := (vec3CProjCLM i).coeFn_compLp (vec3Dilateₗᵢ hc f)
    rw [hcoord i] at h1
    filter_upwards [h1, dilateL2ₗᵢ_coe_ae hc ((vec3CProjCLM i).compLp f),
      hq.ae ((vec3CProjCLM i).coeFn_compLp f)] with x hx1 hx2 hx3
    change vec3CProjCLM i ((vec3Dilateₗᵢ hc f : Vec3 → Vec3C) x) = _
    rw [← hx1, hx2, hx3]
    rfl
  filter_upwards [hcomp_ae 0, hcomp_ae 1, hcomp_ae 2] with x h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma physFourierₗᵢ_dilateL2ₗᵢ {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 (volume : Measure Vec3)) :
    physFourierₗᵢ 3 (dilateL2ₗᵢ hc g) = dilateL2ₗᵢ (inv_pos.mpr hc) (physFourierₗᵢ 3 g) := by
  have hq_inv : QuasiMeasurePreserving (fun k : Vec3 => c⁻¹ • k) volume volume := by
    refine ⟨(continuous_const_smul c⁻¹).measurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure Vec3) (inv_ne_zero hc.ne')]
    exact Measure.smul_absolutelyContinuous
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fun u => physFourierₗᵢ 3 (dilateL2ₗᵢ hc u) = dilateL2ₗᵢ (inv_pos.mpr hc) (physFourierₗᵢ 3 u))
    ?_ ?_ ?_ g
  · intro a s hs hμs
    let f : Vec3 → ℂ := s.indicator fun _ => a
    have hf1 : Integrable f volume :=
      (integrableOn_const (C := a) (hs := hμs.ne)).integrable_indicator hs
    have hf2 : MemLp f 2 volume := memLp_indicator_const 2 hs.nullMeasurableSet a (Or.inr hμs.ne)
    have hind_eq : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne a : Lp ℂ 2 volume) = hf2.toLp f := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := hs) (hμs := hμs.ne) (c := a),
        hf2.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    let fc : Vec3 → ℂ := fun x => ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * f (c • x)
    have hfc1 : Integrable fc volume := (hf1.comp_smul hc.ne').const_mul _
    have hfc2 : MemLp fc 2 volume := by
      refine (Lp.memLp (dilateL2ₗᵢ hc (hf2.toLp f))).ae_eq ?_
      have hq : QuasiMeasurePreserving (fun x : Vec3 => c • x) volume volume := by
        refine ⟨(continuous_const_smul c).measurable, ?_⟩
        rw [Measure.map_addHaar_smul (volume : Measure Vec3) hc.ne']
        exact Measure.smul_absolutelyContinuous
      filter_upwards [dilateL2ₗᵢ_coe_ae hc (hf2.toLp f), hq.ae hf2.coeFn_toLp] with x h1 h2
      rw [h1, h2]; dsimp only [fc]; norm_num
    have hdil_eq : dilateL2ₗᵢ hc (hf2.toLp f) = hfc2.toLp fc := by
      apply Lp.ext
      have hq : QuasiMeasurePreserving (fun x : Vec3 => c • x) volume volume := by
        refine ⟨(continuous_const_smul c).measurable, ?_⟩
        rw [Measure.map_addHaar_smul (volume : Measure Vec3) hc.ne']
        exact Measure.smul_absolutelyContinuous
      filter_upwards [dilateL2ₗᵢ_coe_ae hc (hf2.toLp f), hq.ae hf2.coeFn_toLp, hfc2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]; dsimp only [fc]; norm_num
    have hfour_fc : ∀ k : Vec3, physFourierInt fc k =
        ((c ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt f (c⁻¹ • k) := fun k => by
      unfold physFourierInt
      have h1 : ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * fc x =
          ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ x : Vec3, (fun y : Vec3 => Complex.exp (-Complex.I * (⟪c⁻¹ • k, y⟫_ℝ : ℂ)) * f y) (c • x) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [fc]
        have hinner : ⟪c⁻¹ • k, c • x⟫_ℝ = ⟪k, x⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        rw [hinner]; ring
      rw [h1,
        Measure.integral_comp_smul_of_nonneg (μ := volume)
          (fun y : Vec3 => Complex.exp (-Complex.I * (⟪c⁻¹ • k, y⟫_ℝ : ℂ)) * f y) c (hR := hc.le),
        finrank_euclideanSpace_fin, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [← Real.rpow_natCast c 3, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
      norm_num
    rw [hind_eq, hdil_eq]
    apply Lp.ext
    filter_upwards [physFourierₗᵢ_eq_physFourierInt_ae hfc1 hfc2,
      dilateL2ₗᵢ_coe_ae (inv_pos.mpr hc) (physFourierₗᵢ 3 (hf2.toLp f)),
      hq_inv.ae (physFourierₗᵢ_eq_physFourierInt_ae hf1 hf2)] with k h1 h2 h3
    rw [h1, h2, h3, hfour_fc k]
    have hinv_pow : (c⁻¹) ^ (((3 : ℕ) : ℝ) / 2) = c ^ (-(3 : ℝ) / 2) := by
      rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]; congr 1; norm_num
    rw [hinv_pow]; ring
  · intro u v hu hv _ hmu hmv
    rw [map_add, map_add, map_add, map_add, hmu, hmv]
  · exact isClosed_eq ((physFourierₗᵢ 3).continuous.comp (dilateL2ₗᵢ hc).continuous)
      ((dilateL2ₗᵢ (inv_pos.mpr hc)).continuous.comp (physFourierₗᵢ 3).continuous)

private lemma vec3PhysFourierₗᵢ_vec3Dilateₗᵢ {c : ℝ} (hc : 0 < c)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    vec3PhysFourierₗᵢ (vec3Dilateₗᵢ hc f) = vec3Dilateₗᵢ (inv_pos.mpr hc) (vec3PhysFourierₗᵢ f) := by
  apply lpVec3CEquiv.injective
  apply (WithLp.equiv 2 _).injective
  funext i
  change (lpVec3CEquiv (vec3PhysFourierₗᵢ (vec3Dilateₗᵢ hc f))).ofLp i =
    (lpVec3CEquiv (vec3Dilateₗᵢ (inv_pos.mpr hc) (vec3PhysFourierₗᵢ f))).ofLp i
  rw [lpVec3CEquiv_vec3PhysFourierₗᵢ, lpVec3CEquiv_vec3Dilateₗᵢ,
    lpVec3CEquiv_vec3Dilateₗᵢ, lpVec3CEquiv_vec3PhysFourierₗᵢ]
  exact physFourierₗᵢ_dilateL2ₗᵢ hc ((lpVec3CEquiv f).ofLp i)

private lemma transverseProjC_smul_left {R : ℝ} (hR : 0 < R) (k : Vec3) (v : Vec3C) :
    transverseProjC (R • k) v = transverseProjC k v := by
  unfold transverseProjC
  by_cases hk : k = 0
  · subst hk; simp
  · have hRk : R • k ≠ 0 := smul_ne_zero hR.ne' hk
    simp only [hk, hRk, ↓reduceIte]
    have hv : vecToComplex 3 (R • k) = (R : ℂ) • vecToComplex 3 k := by
      ext i; simp [vecToComplex_apply]
    rw [hv, inner_smul_left, Complex.conj_ofReal, norm_smul, Real.norm_of_nonneg hR.le, mul_pow,
      Complex.ofReal_mul, Complex.ofReal_pow, smul_smul]
    congr 2
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    have hkne : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_pos (norm_pos_iff.2 hk) 2).ne'
    field_simp [hRne, hkne]

private lemma vec3Dilate_conj_bhBallProj {Λ R : ℝ} (hR : 0 < R) (hΛR : Λ = R * Real.pi) :
    (vec3Dilateₗᵢ (inv_pos.mpr hR)).toLinearIsometry.toContinuousLinearMap.comp
      ((bhBallProj Λ).comp (vec3Dilateₗᵢ hR).toLinearIsometry.toContinuousLinearMap) =
      bandProjR3 := by
  ext1 f
  apply vec3PhysFourierₗᵢ.injective
  have h1 : vec3PhysFourierₗᵢ
      (vec3Dilateₗᵢ (inv_pos.mpr hR) (bhBallProj Λ (vec3Dilateₗᵢ hR f))) =
      vec3Dilateₗᵢ hR (bhMomShellProj 0 Λ (vec3Dilateₗᵢ (inv_pos.mpr hR) (vec3PhysFourierₗᵢ f))) := by
    change vec3PhysFourierₗᵢ (vec3Dilateₗᵢ (inv_pos.mpr hR) (vec3PhysFourierₗᵢ.symm
      (bhMomShellProj 0 Λ (vec3PhysFourierₗᵢ (vec3Dilateₗᵢ hR f))))) = _
    rw [vec3PhysFourierₗᵢ_vec3Dilateₗᵢ (inv_pos.mpr hR), vec3PhysFourierₗᵢ.apply_symm_apply,
      vec3PhysFourierₗᵢ_vec3Dilateₗᵢ hR]
    simp only [inv_inv]
  have h2 : vec3PhysFourierₗᵢ (bandProjR3 f) = momBandProjR3 (vec3PhysFourierₗᵢ f) := by
    change vec3PhysFourierₗᵢ (vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ f))) = _
    exact vec3PhysFourierₗᵢ.apply_symm_apply _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change vec3PhysFourierₗᵢ (vec3Dilateₗᵢ (inv_pos.mpr hR) (bhBallProj Λ (vec3Dilateₗᵢ hR f))) = _
  rw [h1, h2]
  have hq : QuasiMeasurePreserving (fun k : Vec3 => R • k) volume volume := by
    refine ⟨(continuous_const_smul R).measurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure Vec3) hR.ne']
    exact Measure.smul_absolutelyContinuous
  apply Lp.ext
  filter_upwards [vec3Dilateₗᵢ_coeFn_ae hR _,
    hq.ae (bhMomShellProj_coeFn_ae 0 Λ (vec3Dilateₗᵢ (inv_pos.mpr hR) (vec3PhysFourierₗᵢ f))),
    hq.ae (vec3Dilateₗᵢ_coeFn_ae (inv_pos.mpr hR) (vec3PhysFourierₗᵢ f)),
    momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ f)] with k h3 h4 h5 h6
  rw [h3, h4, h5, h6]
  have hlt_iff : (0 ≤ ‖R • k‖ ∧ ‖R • k‖ < Λ) ↔ ‖k‖ < Real.pi := by
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    have hnn : 0 ≤ R * ‖k‖ := mul_nonneg hR.le (norm_nonneg k)
    simp only [hnn, true_and, hΛR]
    exact mul_lt_mul_iff_right₀ hR
  by_cases hk : ‖k‖ < Real.pi
  · simp only [hlt_iff, hk, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul,
      transverseProjC_smul_left hR, transverseProjC_smul, smul_smul, ← Complex.ofReal_mul,
      Real.inv_rpow hR.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', Complex.ofReal_one, one_smul]
  · simp only [hlt_iff, hk, ↓reduceIte, smul_zero]

private lemma vec3Dilate_conj_coherentMulOp {φ' : Vec3 → ℝ} {R' L₁' L₂' R : ℝ}
    (P' : CoherentProfile φ' R' L₁' L₂') (hR : 0 < R) :
    (vec3Dilateₗᵢ (inv_pos.mpr hR)).toLinearIsometry.toContinuousLinearMap.comp
      ((coherentMulOp P').comp (vec3Dilateₗᵢ hR).toLinearIsometry.toContinuousLinearMap) =
      (R ^ ((3 : ℝ) / 2)) • coherentMulOp (coherentProfile_rescale P' hR) := by
  ext1 f
  apply Lp.ext
  rw [smul_apply]
  have hq_inv : QuasiMeasurePreserving (fun x : Vec3 => R⁻¹ • x) volume volume := by
    refine ⟨(continuous_const_smul R⁻¹).measurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure Vec3) (inv_ne_zero hR.ne')]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [vec3Dilateₗᵢ_coeFn_ae (inv_pos.mpr hR) (coherentMulOp P' (vec3Dilateₗᵢ hR f)),
    hq_inv.ae (coherentMulOp_coeFn_ae P' (vec3Dilateₗᵢ hR f)),
    hq_inv.ae (vec3Dilateₗᵢ_coeFn_ae hR f),
    Lp.coeFn_smul (R ^ ((3 : ℝ) / 2)) (coherentMulOp (coherentProfile_rescale P' hR) f),
    coherentMulOp_coeFn_ae (coherentProfile_rescale P' hR) f] with x h1 h2 h3 h4 h5
  change ((vec3Dilateₗᵢ (inv_pos.mpr hR) (coherentMulOp P' (vec3Dilateₗᵢ hR f)) : Lp Vec3C 2 volume) :
      Vec3 → Vec3C) x = _
  rw [h1, h2, h3, h4, Pi.smul_apply, h5]
  rw [smul_smul R R⁻¹ x, mul_inv_cancel₀ hR.ne', one_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [Real.inv_rpow hR.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpos : (R ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hneg : R ^ (-(3 : ℝ) / 2) = (R ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hR.le]
  rw [hneg]
  field_simp [hpos]

/-- Polymorphic unitary-conjugation + scaling identity for `opTrace b (opSqrt (P M² P))`
(eliminating `Lp` typeclass-diamond overhead inside `rw`). -/
private lemma opTrace_opSqrt_unitary_conj_smul {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {U Uinv P M P' M' : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c)
    (hUadj : U.adjoint = Uinv) (hUUinv : Uinv.comp U = 1)
    (hP : P.adjoint = P) (hM : M.adjoint = M) (hP' : P'.adjoint = P') (hM' : M'.adjoint = M')
    (hconjP : U.comp (P.comp Uinv) = P') (hconjM : U.comp (M.comp Uinv) = c • M') :
    opTrace b (opSqrt (P.comp ((M.comp M).comp P))) =
      ENNReal.ofReal c * opTrace b (opSqrt (P'.comp ((M'.comp M').comp P'))) := by
  let T : H →L[ℂ] H := P.comp M
  let T₁ : H →L[ℂ] H := U.comp T
  have hTT : T.comp T.adjoint = P.comp ((M.comp M).comp P) := comp_self_adjoint_eq hP hM
  have hT₁adj : T₁.adjoint.comp T₁ = T.adjoint.comp T := by
    change (U.comp T).adjoint.comp (U.comp T) = T.adjoint.comp T
    rw [ContinuousLinearMap.adjoint_comp, hUadj, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc Uinv U T, hUUinv,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hT₁T₁ : T₁.comp T₁.adjoint = (c ^ 2) • (P'.comp ((M'.comp M').comp P')) := by
    change (U.comp (P.comp M)).comp (U.comp (P.comp M)).adjoint = _
    rw [conj_comp_adjoint_eq hUadj hUUinv hP hM, hconjP, hconjM]
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul, sq]
  have hpos' : (P'.comp ((M'.comp M').comp P')).IsPositive := by
    rw [← comp_self_adjoint_eq hP' hM']
    exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  calc opTrace b (opSqrt (P.comp ((M.comp M).comp P)))
      = opTrace b (opSqrt (T.comp T.adjoint)) := by rw [hTT]
    _ = opTrace b (opSqrt (T.adjoint.comp T)) := (opTrace_opSqrt_adjoint_mul_self_eq b b T).symm
    _ = opTrace b (opSqrt (T₁.adjoint.comp T₁)) := by rw [hT₁adj]
    _ = opTrace b (opSqrt (T₁.comp T₁.adjoint)) := opTrace_opSqrt_adjoint_mul_self_eq b b T₁
    _ = opTrace b (opSqrt ((c ^ 2) • (P'.comp ((M'.comp M').comp P')))) := by rw [hT₁T₁]
    _ = opTrace b (Real.sqrt (c ^ 2) • opSqrt (P'.comp ((M'.comp M').comp P'))) := by
          rw [opSqrt_smul_real (sq_nonneg c) hpos']
    _ = ENNReal.ofReal c * opTrace b (opSqrt (P'.comp ((M'.comp M').comp P'))) := by
          rw [Real.sqrt_sq hc, opTrace_smul_real b hc]

/-- Rescaled coherent-state square-root trace bound for `bhBallProj Λ` (`Λ > 0`) on `L²(ℝ³; ℂ³)`. -/
private theorem opTrace_opSqrt_bhBallProj_coherentProfile_le {φ' : Vec3 → ℝ} {R' L₁' L₂' : ℝ}
    (P' : CoherentProfile φ' R' L₁' L₂') {Λ t : ℝ} (hΛ : 0 < Λ) (ht : 1 ≤ t)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    opTrace b (opSqrt ((bhBallProj Λ).comp (((coherentMulOp P').comp (coherentMulOp P')).comp (bhBallProj Λ))))
      ≤ ENNReal.ofReal ((Λ ^ 3 / (3 * Real.pi ^ 2)) * (1 + coherentConst / t) * (∫ x : Vec3, φ' x) +
          coherentConst * (Λ / Real.pi) ^ ((3 : ℝ) / 2) * ((Λ / Real.pi) * R' + t) ^ 3 *
            ((Λ / Real.pi) ^ (-(5 : ℝ) / 2) * L₁' * t + (Λ / Real.pi) ^ (-(7 : ℝ) / 2) * L₂' +
              (Λ / Real.pi) ^ (-(5 : ℝ) / 2) * L₁' / t)) := by
  have : Countable ι := countable_of_hilbertBasis_separable b
  let R : ℝ := Λ / Real.pi
  have hR : 0 < R := div_pos hΛ Real.pi_pos
  have hΛR : Λ = R * Real.pi := by dsimp only [R]; field_simp [Real.pi_pos.ne']
  let U : Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
    (vec3Dilateₗᵢ (inv_pos.mpr hR)).toLinearIsometry.toContinuousLinearMap
  let Uinv : Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
    (vec3Dilateₗᵢ hR).toLinearIsometry.toContinuousLinearMap
  have hUadj : U.adjoint = Uinv := by
    ext1 f; apply ext_inner_left ℂ; intro g
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪vec3Dilateₗᵢ (inv_pos.mpr hR) g, f⟫_ℂ = ⟪g, vec3Dilateₗᵢ hR f⟫_ℂ
    rw [← (vec3Dilateₗᵢ (inv_pos.mpr hR)).inner_map_map g (vec3Dilateₗᵢ hR f),
      vec3Dilateₗᵢ_inv_comp hR f]
  have hUUinv : Uinv.comp U = 1 := by
    ext1 f; exact vec3Dilateₗᵢ_comp_inv hR f
  let P'_R := coherentProfile_rescale P' hR
  have htr_eq := opTrace_opSqrt_unitary_conj_smul b (Real.rpow_nonneg hR.le ((3 : ℝ) / 2))
    hUadj hUUinv (bhShellProj_adjoint 0 Λ) (coherentMulOp_adjoint P')
    bandProjR3_adjoint (coherentMulOp_adjoint P'_R)
    (vec3Dilate_conj_bhBallProj hR hΛR) (vec3Dilate_conj_coherentMulOp P' hR)
  have hint_R : ∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * φ' (R⁻¹ • x) = R ^ ((3 : ℝ) / 2) * ∫ x : Vec3, φ' x := by
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := volume) φ' R⁻¹ (hR := (inv_pos.mpr hR).le),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; norm_num
  have hstep1 := (le_of_eq htr_eq).trans (mul_le_mul_of_nonneg_left (paperI_proposition_4_3_a P'_R ht b) zero_le)
  refine hstep1.trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hint_R]
  have hR3 : R ^ ((3 : ℝ) / 2) * ((Real.pi / 3) * (1 + coherentConst / t) * (R ^ ((3 : ℝ) / 2) * ∫ x : Vec3, φ' x)) =
      (Λ ^ 3 / (3 * Real.pi ^ 2)) * (1 + coherentConst / t) * ∫ x : Vec3, φ' x := by
    have hRR : R ^ ((3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2) = R ^ 3 := by
      rw [← Real.rpow_add hR]
      norm_num
    have hRcube : R ^ 3 * (Real.pi / 3) = Λ ^ 3 / (3 * Real.pi ^ 2) := by
      dsimp only [R]; field_simp [Real.pi_pos.ne']
    calc R ^ ((3 : ℝ) / 2) * ((Real.pi / 3) * (1 + coherentConst / t) * (R ^ ((3 : ℝ) / 2) * ∫ x : Vec3, φ' x))
        = (R ^ ((3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2)) * (Real.pi / 3) * (1 + coherentConst / t) * ∫ x : Vec3, φ' x := by ring
      _ = (R ^ 3 * (Real.pi / 3)) * (1 + coherentConst / t) * ∫ x : Vec3, φ' x := by rw [hRR]
      _ = (Λ ^ 3 / (3 * Real.pi ^ 2)) * (1 + coherentConst / t) * ∫ x : Vec3, φ' x := by rw [hRcube]
  rw [mul_add, hR3]
  ring

/-- Polymorphic Step-2 trace upper bound for Proposition A.2, Part (2) (zero `Lp` `rw` overhead). -/
private lemma abstract_propA2_failure_step2 {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {P K Mφ : H →L[ℂ] H} {B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α)
    (hK_pos : K.IsPositive) (hP_adj : P.adjoint = P) (hMφ_adj : Mφ.adjoint = Mφ)
    (htr_P : opTrace b (opSqrt (P.comp ((Mφ.comp Mφ).comp P))) ≤ ENNReal.ofReal B) :
    opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K) ≠ ⊤ ∧
    (1 / 2 : ℝ) * (opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)).toReal
      ≤ (Real.sqrt 2 / 2) * Real.sqrt α * B := by
  have hPM2_pos : (P.comp ((Mφ.comp Mφ).comp P)).IsPositive := by
    rw [← comp_self_adjoint_eq hP_adj hMφ_adj]
    exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  have h2Θ_pos : ((2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))).IsPositive :=
    opPos_smul_complex (by norm_num) (opPos_smul_complex hα.le hPM2_pos)
  have h2Θ_eq : (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P))) =
      ((2 * α : ℝ) : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)) := by
    rw [smul_smul]; push_cast; rfl
  have hX_le : opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K) ≤
      ENNReal.ofReal (Real.sqrt (2 * α) * B) := by
    calc opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)
        ≤ opTrace b (opSqrt ((2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P))))) :=
          bh_X_le_trace_sqrt_op b hK_pos h2Θ_pos
      _ = ENNReal.ofReal (Real.sqrt (2 * α)) * opTrace b (opSqrt (P.comp ((Mφ.comp Mφ).comp P))) := by
          rw [h2Θ_eq, opSqrt_smul_complex (by positivity) hPM2_pos,
            opTrace_smul_complex b (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * α)) * ENNReal.ofReal B :=
          mul_le_mul_of_nonneg_left htr_P zero_le
      _ = ENNReal.ofReal (Real.sqrt (2 * α) * B) := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX_le, ?_⟩
  have htoReal : (opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)).toReal
      ≤ Real.sqrt (2 * α) * B := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hX_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at htoReal
  linarith only [htoReal]

/-- Polymorphic monotonicity of `opTrace b (opSqrt (P M² P))` in `M²`. -/
private lemma opTrace_opSqrt_conj_sq_mono {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {P M₁ M₂ : H →L[ℂ] H}
    (hP : P.adjoint = P) (hM₁ : M₁.adjoint = M₁) (hM₂ : M₂.adjoint = M₂)
    (hle : (M₂.comp M₂ - M₁.comp M₁).IsPositive) :
    opTrace b (opSqrt (P.comp ((M₁.comp M₁).comp P))) ≤
      opTrace b (opSqrt (P.comp ((M₂.comp M₂).comp P))) := by
  have h1 : (P.comp ((M₁.comp M₁).comp P)).IsPositive := by
    rw [← comp_self_adjoint_eq hP hM₁]; exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  have h2 : (P.comp ((M₂.comp M₂).comp P)).IsPositive := by
    rw [← comp_self_adjoint_eq hP hM₂]; exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  have hd : (P.comp ((M₂.comp M₂).comp P) - P.comp ((M₁.comp M₁).comp P)).IsPositive := by
    rw [sub_conj_eq_adjoint_comp hP]; exact opPos_conj_adjoint hle P
  exact opTrace_mono b (opSqrt_mono h1 h2 hd)

/-- **Paper I, Proposition A.2, Part (2) — Continuum failure of [BH22, (7.8)] as `α → ∞`**:
For any `0 ≤ φ ∈ C¹_c(ℝ³)` supported in `closedBall 0 L` (`L > 0`) with `0 < ∫ φ`, there exists
`Λ₀ > 0` such that for every `Λ ≥ Λ₀`, every Hilbert basis `b` of `L²(ℝ³; ℂ³)`, and every `C_err : ℝ`:
1. `Tr((P_Λ M_{φ²} P_Λ)^{1/2}) ≤ 2 (Λ³ / (3 π²)) ‖φ‖₁ < ∞`;
2. For all `α > 0`, `(1/2) Tr(√(K_{0,Λ} + 2 Θ) - √K_{0,Λ}) ≤ (2 √2 / (6 π²)) √α Λ³ ‖φ‖₁`;
3. There exists `α₀ > 0` such that for all `α ≥ α₀`,
   `(1/2) Tr(√(K_{0,Λ} + 2 Θ) - √K_{0,Λ}) < √(4 α / (9 π)) Λ³ ‖φ‖₁ - C_err α^{1/4} Λ^{1/2} (L Λ + 1)³ / L^{3/2} √‖φ‖₁`,
   disproving [BH22, (7.8)] on the continuum Hilbert space `L²(ℝ³; ℂ³)`. -/
theorem paperI_proposition_A_2_continuum_failure {φ : Vec3 → ℝ} {L M : ℝ}
    (hL : 0 < L) (hM_nn : 0 ≤ M) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_supp : ∀ x, L < ‖x‖ → φ x = 0)
    (hφ_bdd : ∀ x, |φ x| ≤ M) (hM1_pos : 0 < ∫ x : Vec3, φ x) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ {Λ : ℝ}, Λ₀ ≤ Λ → ∀ (C_err : ℝ) {ι : Type*}
      (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))),
      let Mφ := mulRealOpVec3 hφ_cd.continuous.aestronglyMeasurable hM_nn hφ_bdd
      let P := bhBallProj Λ
      let K := bhKineticOp 0 Λ
      let Θ : ℝ → Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
        fun α => ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))
      opTrace b (opSqrt (P.comp ((Mφ.comp Mφ).comp P)))
        ≤ ENNReal.ofReal (2 * (Λ ^ 3 / (3 * Real.pi ^ 2)) * ∫ x : Vec3, φ x) ∧
      (∀ α : ℝ, 0 < α →
        opTrace b (opSqrt (K + (2 : ℂ) • Θ α) - opSqrt K) ≠ ⊤ ∧
        (1 / 2 : ℝ) * (opTrace b (opSqrt (K + (2 : ℂ) • Θ α) - opSqrt K)).toReal
          ≤ (2 * Real.sqrt 2 / (6 * Real.pi ^ 2)) * Real.sqrt α * Λ ^ 3 * ∫ x : Vec3, φ x) ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
        (1 / 2 : ℝ) * (opTrace b (opSqrt (K + (2 : ℂ) • Θ α) - opSqrt K)).toReal <
          Real.sqrt (4 * α / (9 * Real.pi)) * Λ ^ 3 * (∫ x : Vec3, φ x) -
          C_err * α ^ (1 / 4 : ℝ) * Λ ^ (1 / 2 : ℝ) * (L * Λ + 1) ^ 3 /
            L ^ (3 / 2 : ℝ) * Real.sqrt (∫ x : Vec3, φ x) := by
  let M1 : ℝ := ∫ x : Vec3, φ x
  obtain ⟨φ', R', L₁', L₂', P', hφ_le, hφ'_int⟩ :=
    exists_smooth_majorant_of_contDiff_one hL (by positivity : 0 < M1 / 4) hφ_cd hφ_nn hφ_supp
  let t : ℝ := max 1 (4 * coherentConst)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htpos : 0 < t := by linarith
  have hcoh_t : coherentConst / t ≤ 1 / 4 := by
    rw [div_le_iff₀ htpos]
    have h4 : 4 * coherentConst ≤ t := le_max_right _ _
    linarith
  let Cerr' : ℝ := coherentConst * (R' + t) ^ 3 * (L₁' * t + L₂' + L₁' / t)
  have hCerr'_nn : 0 ≤ Cerr' := by
    have := coherentConst_pos; have := P'.R_nonneg; have := P'.L₁_nonneg; have := P'.L₂_nonneg
    positivity
  let R₀ : ℝ := max 1 (Cerr' / ((1 / 4 : ℝ) * (Real.pi / 3) * M1))
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  refine ⟨R₀ * Real.pi, by have := Real.pi_pos; positivity, fun {Λ} hΛ C_err {ι} b => ?_⟩
  intro Mφ P K Θ
  have hpi := Real.pi_pos
  have hR_ge : R₀ ≤ Λ / Real.pi := (le_div_iff₀ hpi).2 hΛ
  let R : ℝ := Λ / Real.pi
  have hR1 : 1 ≤ R := hR₀.trans hR_ge
  have hRpos : 0 < R := by linarith
  have hΛpos : 0 < Λ := by
    have h1 : 0 < R₀ * Real.pi := by positivity
    linarith
  have hP_adj : P.adjoint = P := bhShellProj_adjoint 0 Λ
  have hMφ_adj : Mφ.adjoint = Mφ := mulRealOpVec3_adjoint _ _ _
  -- Step 1: `P M_{φ²} P ≤ P M_{φ'²} P` ⇒ `Tr((P M_{φ²} P)^{1/2}) ≤ 2 (Λ³ / (3π²)) M1`.
  have hsq_le : ((coherentMulOp P').comp (coherentMulOp P') - Mφ.comp Mφ).IsPositive := by
    change (mulRealOpVec3 P'.continuous.aestronglyMeasurable _ _).comp
        (mulRealOpVec3 P'.continuous.aestronglyMeasurable _ _) -
      (mulRealOpVec3 hφ_cd.continuous.aestronglyMeasurable hM_nn hφ_bdd).comp
        (mulRealOpVec3 hφ_cd.continuous.aestronglyMeasurable hM_nn hφ_bdd) |>.IsPositive
    rw [mulRealOpVec3_comp, mulRealOpVec3_comp]
    refine mulRealOpVec3_mono _ _ _ _ _ _ fun x => ?_
    dsimp only [Pi.mul_apply]
    exact mul_le_mul (hφ_le x) (hφ_le x) (hφ_nn x) (P'.nonneg x)
  have htr_P : opTrace b (opSqrt (P.comp ((Mφ.comp Mφ).comp P)))
      ≤ ENNReal.ofReal (2 * (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1) := by
    refine (opTrace_opSqrt_conj_sq_mono b hP_adj hMφ_adj (coherentMulOp_adjoint P') hsq_le).trans ?_
    refine (opTrace_opSqrt_bhBallProj_coherentProfile_le P' hΛpos ht1 b).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hmain : (Λ ^ 3 / (3 * Real.pi ^ 2)) * (1 + coherentConst / t) * (∫ x : Vec3, φ' x)
        ≤ (25 / 16 : ℝ) * (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1 := by
      have h1 : 1 + coherentConst / t ≤ 5 / 4 := by linarith only [hcoh_t]
      have h2 : (∫ x : Vec3, φ' x) ≤ (5 / 4 : ℝ) * M1 := by linarith only [hφ'_int]
      have h3 : (1 + coherentConst / t) * (∫ x : Vec3, φ' x) ≤ (5 / 4) * ((5 / 4) * M1) :=
        mul_le_mul h1 h2 (integral_nonneg P'.nonneg) (by norm_num)
      have hfac_nn : 0 ≤ Λ ^ 3 / (3 * Real.pi ^ 2) := by positivity
      calc (Λ ^ 3 / (3 * Real.pi ^ 2)) * (1 + coherentConst / t) * (∫ x : Vec3, φ' x)
          = (Λ ^ 3 / (3 * Real.pi ^ 2)) * ((1 + coherentConst / t) * (∫ x : Vec3, φ' x)) := by ring
        _ ≤ (Λ ^ 3 / (3 * Real.pi ^ 2)) * ((5 / 4) * ((5 / 4) * M1)) :=
            mul_le_mul_of_nonneg_left h3 hfac_nn
        _ = (25 / 16 : ℝ) * (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1 := by ring
    have herr : coherentConst * R ^ ((3 : ℝ) / 2) * (R * R' + t) ^ 3 *
          (R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(7 : ℝ) / 2) * L₂' + R ^ (-(5 : ℝ) / 2) * L₁' / t)
        ≤ (1 / 4 : ℝ) * (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1 := by
      have hRt : R * R' + t ≤ R * (R' + t) := by nlinarith only [hR1, htpos]
      have hRt3 : (R * R' + t) ^ 3 ≤ R ^ 3 * (R' + t) ^ 3 := by
        calc (R * R' + t) ^ 3 ≤ (R * (R' + t)) ^ 3 :=
              pow_le_pow_left₀ (by have := P'.R_nonneg; positivity) hRt 3
          _ = R ^ 3 * (R' + t) ^ 3 := mul_pow _ _ _
      have hR75 : R ^ (-(7 : ℝ) / 2) ≤ R ^ (-(5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      have hsumL : R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(7 : ℝ) / 2) * L₂' + R ^ (-(5 : ℝ) / 2) * L₁' / t
          ≤ R ^ (-(5 : ℝ) / 2) * (L₁' * t + L₂' + L₁' / t) := by
        have hL2 := P'.L₂_nonneg
        have h2 : R ^ (-(7 : ℝ) / 2) * L₂' ≤ R ^ (-(5 : ℝ) / 2) * L₂' :=
          mul_le_mul_of_nonneg_right hR75 hL2
        linarith only [h2, show R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(5 : ℝ) / 2) * L₂' +
          R ^ (-(5 : ℝ) / 2) * L₁' / t = R ^ (-(5 : ℝ) / 2) * (L₁' * t + L₂' + L₁' / t) by ring]
      have hpow_comb : R ^ ((3 : ℝ) / 2) * R ^ 3 * R ^ (-(5 : ℝ) / 2) = R ^ 2 := by
        rw [← Real.rpow_natCast R 3, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos]
        norm_num
      have hbound_R2 : coherentConst * R ^ ((3 : ℝ) / 2) * (R * R' + t) ^ 3 *
            (R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(7 : ℝ) / 2) * L₂' + R ^ (-(5 : ℝ) / 2) * L₁' / t)
          ≤ Cerr' * R ^ 2 := by
        have hcoh_nn := coherentConst_pos.le
        have hL_nn : 0 ≤ R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(7 : ℝ) / 2) * L₂' + R ^ (-(5 : ℝ) / 2) * L₁' / t := by
          have := P'.L₁_nonneg; have := P'.L₂_nonneg; positivity
        calc coherentConst * R ^ ((3 : ℝ) / 2) * (R * R' + t) ^ 3 *
              (R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(7 : ℝ) / 2) * L₂' + R ^ (-(5 : ℝ) / 2) * L₁' / t)
            ≤ coherentConst * R ^ ((3 : ℝ) / 2) * (R ^ 3 * (R' + t) ^ 3) *
                (R ^ (-(5 : ℝ) / 2) * (L₁' * t + L₂' + L₁' / t)) := by
              refine mul_le_mul ?_ hsumL hL_nn (by have := P'.R_nonneg; positivity)
              exact mul_le_mul_of_nonneg_left hRt3 (by positivity)
          _ = Cerr' * (R ^ ((3 : ℝ) / 2) * R ^ 3 * R ^ (-(5 : ℝ) / 2)) := by dsimp only [Cerr']; ring
          _ = Cerr' * R ^ 2 := by rw [hpow_comb]
      have hCerr_le : Cerr' ≤ (1 / 4 : ℝ) * (Real.pi / 3) * M1 * R := by
        have h1 : Cerr' / ((1 / 4 : ℝ) * (Real.pi / 3) * M1) ≤ R :=
          (le_max_right _ _).trans hR_ge
        have h2 := (div_le_iff₀ (by positivity)).1 h1
        linarith only [h2]
      have hR3_eq : (Real.pi / 3) * R ^ 3 = Λ ^ 3 / (3 * Real.pi ^ 2) := by
        dsimp only [R]; field_simp [hpi.ne']
      calc coherentConst * R ^ ((3 : ℝ) / 2) * (R * R' + t) ^ 3 *
            (R ^ (-(5 : ℝ) / 2) * L₁' * t + R ^ (-(7 : ℝ) / 2) * L₂' + R ^ (-(5 : ℝ) / 2) * L₁' / t)
          ≤ Cerr' * R ^ 2 := hbound_R2
        _ ≤ ((1 / 4 : ℝ) * (Real.pi / 3) * M1 * R) * R ^ 2 :=
            mul_le_mul_of_nonneg_right hCerr_le (sq_nonneg R)
        _ = (1 / 4 : ℝ) * ((Real.pi / 3) * R ^ 3) * M1 := by ring
        _ = (1 / 4 : ℝ) * (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1 := by rw [hR3_eq]
    have hfac_nn : 0 ≤ (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1 := by positivity
    linarith only [hmain, herr, hfac_nn]
  -- Step 2: Combine with Part (1) (`bh_X_le_trace_sqrt_op`) via polymorphic `abstract_propA2_failure_step2`.
  have hupper_all : ∀ α : ℝ, 0 < α →
      opTrace b (opSqrt (K + (2 : ℂ) • Θ α) - opSqrt K) ≠ ⊤ ∧
      (1 / 2 : ℝ) * (opTrace b (opSqrt (K + (2 : ℂ) • Θ α) - opSqrt K)).toReal
        ≤ (2 * Real.sqrt 2 / (6 * Real.pi ^ 2)) * Real.sqrt α * Λ ^ 3 * M1 := by
    intro α hα
    have hstep := abstract_propA2_failure_step2 b (by positivity : 0 ≤ 2 * (Λ ^ 3 / (3 * Real.pi ^ 2)) * M1)
      hα (bhKineticOp_isPositive 0 Λ) hP_adj hMφ_adj htr_P
    refine ⟨hstep.1, hstep.2.trans_eq ?_⟩
    ring
  -- Step 3: Conclude failure of [BH22, (7.8)] as `α → ∞` via `paperI_proposition_A_2_failure`.
  refine ⟨htr_P, hupper_all, ?_⟩
  exact paperI_proposition_A_2_failure hΛpos hM1_pos hL C_err
    (fun α => (1 / 2 : ℝ) * (opTrace b (opSqrt (K + (2 : ℂ) • Θ α) - opSqrt K)).toReal)
    fun α hα => (hupper_all α hα).2

end PropositionA2Part2

/-! #### 6.5 Proposition A.2, Part (3): Exact Shell Trace, Compactness, Spectral Basis, and Continuum Lower Bound -/

section PropositionA2Part3

private lemma remarks_inner_stdBasisC_left (j : Fin 3) (v : Vec3C) :
    ⟪stdBasisC j, v⟫_ℂ = v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases j <;> simp [stdBasisC_apply]

private lemma remarks_lp_norm_sq_eq_integral (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ‖f‖ ^ 2 = ∫ x : Vec3, ‖(f : Vec3 → Vec3C) x‖ ^ 2 := by
  have h1 : (‖f‖ ^ 2 : ℝ) = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) ((f : Vec3 → Vec3C) x))

private lemma sum_norm_sq_transverseProjC_stdBasisC {k : Vec3} (hk : k ≠ 0) :
    ∑ j : Fin 3, ‖transverseProjC k (stdBasisC j)‖ ^ 2 = 2 := by
  have hk2 : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.2 hk) 2
  have hterm : ∀ j : Fin 3, ‖transverseProjC k (stdBasisC j)‖ ^ 2 = 1 - (k j) ^ 2 / ‖k‖ ^ 2 := fun j => by
    have hre : ‖transverseProjC k (stdBasisC j)‖ ^ 2 =
        (⟪stdBasisC j, transverseProjC k (stdBasisC j)⟫_ℂ).re := by
      conv_rhs => rw [← transverseProjC_idempotent k (stdBasisC j)]
      rw [inner_transverseProjC_self k _ _]
      simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (transverseProjC k (stdBasisC j))).symm
    rw [hre]
    unfold transverseProjC
    simp only [hk, ↓reduceIte]
    rw [inner_sub_right, inner_smul_right]
    have hjj : ⟪stdBasisC j, stdBasisC j⟫_ℂ = 1 := by
      rw [remarks_inner_stdBasisC_left, stdBasisC_apply]; simp
    have hjk : ⟪stdBasisC j, vecToComplex 3 k⟫_ℂ = (k j : ℂ) := by
      rw [remarks_inner_stdBasisC_left, vecToComplex_apply]
    have hkj : ⟪vecToComplex 3 k, stdBasisC j⟫_ℂ = (k j : ℂ) := by
      rw [← inner_conj_symm, hjk, Complex.conj_ofReal]
    rw [hjj, hkj, hjk]
    have hcast : ((k j : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ) = (((k j) ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.sum_div, ← norm_sq_vec, div_self hk2.ne']
  norm_num

private lemma inner_shellKernel_eq_fourierInt {φ : Vec3 → ℝ}
    (hsqrt_meas : AEStronglyMeasurable (fun x : Vec3 => Real.sqrt (φ x)) volume)
    (hsqrt_memLp : MemLp (fun x : Vec3 => Real.sqrt (φ x)) 2 volume)
    (u : Lp Vec3C 2 (volume : Measure Vec3)) (k : Vec3) (j : Fin 3)
    (hg_mem : MemLp (fun x : Vec3 =>
      (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (Real.sqrt (φ x) : ℂ)) •
        transverseProjC k (stdBasisC j)) 2 volume) :
    ⟪hg_mem.toLp _, u⟫_ℂ =
      ⟪transverseProjC k (stdBasisC j),
        vec3PhysFourierInt (fun x => (Real.sqrt (φ x) : ℂ) • (u : Vec3 → Vec3C) x) k⟫_ℂ := by
  let fu : Vec3 → Vec3C := fun x => (Real.sqrt (φ x) : ℂ) • (u : Vec3 → Vec3C) x
  have hfu1 : Integrable fu volume := by
    have hprod := hsqrt_memLp.norm.integrable_mul (Lp.memLp u).norm
    refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hsqrt_meas).smul
      (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Complex.norm_real]
    exact le_rfl
  rw [L2.inner_def]
  have hpt : (fun x : Vec3 => ⟪(hg_mem.toLp _ : Vec3 → Vec3C) x, (u : Vec3 → Vec3C) x⟫_ℂ) =ᵐ[volume]
      fun x => ⟪transverseProjC k (stdBasisC j),
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • fu x⟫_ℂ := by
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx, inner_smul_left, inner_smul_right, inner_smul_right]
    have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [map_mul, hconj_exp, Complex.conj_ofReal]; ring
  rw [integral_congr_ae hpt]
  have hint_e : Integrable (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • fu x) volume := by
    refine hfu1.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul
      hfu1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have hexp : ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, hexp, one_mul]
  have hvec : ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • fu x =
      vec3PhysFourierInt fu k := by
    ext m
    have hproj := (vec3CProjCLM m).integral_comp_comm hint_e
    change vec3CProjCLM m (∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • fu x) =
      physFourierInt (fun x => fu x m) k
    rw [← hproj]
    rfl
  rw [← hvec]
  exact (innerSL ℂ (transverseProjC k (stdBasisC j))).integral_comp_comm hint_e

/-- **Exact spherical-shell trace identity on `L²(ℝ³; ℂ³)`**:
for any `0 ≤ σ ≤ Λ`, any bounded integrable measurable `0 ≤ φ`, and ANY Hilbert basis `b` of `L²(ℝ³; ℂ³)`,
`Tr(P_{σ,Λ} M_φ P_{σ,Λ}) = ((Λ³ - σ³) / (3 π²)) ∫ φ`. -/
theorem opTrace_bhShellProj_mulRealOpVec3 {σ Λ M : ℝ} (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ)
    (hM_nn : 0 ≤ M) {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, |φ x| ≤ M) (hφ_int : Integrable φ volume)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    opTrace b ((bhShellProj σ Λ).comp ((mulRealOpVec3 hφ_meas hM_nn hφ_bdd).comp (bhShellProj σ Λ)))
      = ENNReal.ofReal (((Λ ^ 3 - σ ^ 3) / (3 * Real.pi ^ 2)) * ∫ x : Vec3, φ x) := by
  have : Countable ι := countable_of_hilbertBasis_separable b
  have hpi := Real.pi_pos
  have hsqrt_meas : AEStronglyMeasurable (fun x => Real.sqrt (φ x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hφ_meas
  have hsqrt_bdd : ∀ x, |Real.sqrt (φ x)| ≤ Real.sqrt M := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self (φ x)).trans (hφ_bdd x))
  let Msqrt := mulRealOpVec3 hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd
  let T := (bhShellProj σ Λ).comp Msqrt
  have hTT : T.comp T.adjoint =
      (bhShellProj σ Λ).comp ((mulRealOpVec3 hφ_meas hM_nn hφ_bdd).comp (bhShellProj σ Λ)) := by
    have hMsq : Msqrt.comp Msqrt = mulRealOpVec3 hφ_meas hM_nn hφ_bdd := by
      ext1 f
      apply Lp.ext
      filter_upwards [mulRealOpVec3_coeFn_ae hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd (Msqrt f),
        mulRealOpVec3_coeFn_ae hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd f,
        mulRealOpVec3_coeFn_ae hφ_meas hM_nn hφ_bdd f] with x h1 h2 h3
      rw [ContinuousLinearMap.comp_apply, h1, h2, h3, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hφ_nn x)]
    rw [comp_self_adjoint_eq (bhShellProj_adjoint σ Λ) (mulRealOpVec3_adjoint _ _ _), hMsq]
  rw [← hTT, ← opTrace_adjoint_mul_self_eq b b T]
  -- Define explicit kernel vectors `g_{k,j} ∈ L²(ℝ³; ℂ³)` for `k : Vec3`, `j : Fin 3`.
  have hsqrt_memLp : MemLp (fun x : Vec3 => Real.sqrt (φ x)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hsqrt_meas).2 ?_
    exact hφ_int.congr (Eventually.of_forall fun x => by
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hφ_nn x)])
  have hg_memLp : ∀ (k : Vec3) (j : Fin 3),
      MemLp (fun x : Vec3 => (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (Real.sqrt (φ x) : ℂ)) •
        transverseProjC k (stdBasisC j)) 2 volume := fun k j => by
    have hmeas : AEStronglyMeasurable (fun x : Vec3 =>
        (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (Real.sqrt (φ x) : ℂ)) •
          transverseProjC k (stdBasisC j)) volume :=
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hsqrt_meas)).smul aestronglyMeasurable_const
    refine (hsqrt_memLp.norm.const_mul ‖transverseProjC k (stdBasisC j)‖).mono' hmeas
      (Eventually.of_forall fun x => ?_)
    have hexp : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, norm_mul, hexp, one_mul, Complex.norm_real, mul_comm]
  let gVec : Vec3 → Fin 3 → Lp Vec3C 2 (volume : Measure Vec3) := fun k j =>
    (hg_memLp k j).toLp _
  have hnorm_gVec : ∀ (k : Vec3) (j : Fin 3),
      ‖gVec k j‖ ^ 2 = ‖transverseProjC k (stdBasisC j)‖ ^ 2 * ∫ x : Vec3, φ x := fun k j => by
    rw [remarks_lp_norm_sq_eq_integral (gVec k j)]
    have hpt : (fun x : Vec3 => ‖(gVec k j : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume]
        fun x => ‖transverseProjC k (stdBasisC j)‖ ^ 2 * φ x := by
      filter_upwards [(hg_memLp k j).coeFn_toLp] with x hx
      rw [hx]
      have hexp : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
        rw [show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_smul, norm_mul, hexp, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hφ_nn x), mul_comm]
    rw [integral_congr_ae hpt, integral_const_mul]
  -- For each `i : ι`, express `ENNReal.ofReal (Re ⟪b i, (T† T) (b i)⟫)` as a shell integral over `k`.
  let S : Set Vec3 := Metric.ball (0 : Vec3) Λ \ Metric.ball (0 : Vec3) σ
  have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hS_iff : ∀ k : Vec3, k ∈ S ↔ (σ ≤ ‖k‖ ∧ ‖k‖ < Λ) := fun k => by
    simp only [S, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, and_comm]
  have hterm_i : ∀ i : ι,
      ENNReal.ofReal (⟪b i, (T.adjoint.comp T) (b i)⟫_ℂ).re =
        ∫⁻ k in S, ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
          ∑ j : Fin 3, ENNReal.ofReal (‖⟪b i, gVec k j⟫_ℂ‖ ^ 2) := by
    intro i
    let ψi := bhMomShellProj σ Λ (vec3PhysFourierₗᵢ (Msqrt (b i)))
    have hre_norm : (⟪b i, (T.adjoint.comp T) (b i)⟫_ℂ).re = ‖ψi‖ ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have hself : (⟪T (b i), T (b i)⟫_ℂ).re = ‖T (b i)‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T (b i))
      rw [hself]
      change ‖vec3PhysFourierₗᵢ.symm ψi‖ ^ 2 = _
      rw [vec3PhysFourierₗᵢ.symm.norm_map]
    let fi : Vec3 → Vec3C := fun x => (Real.sqrt (φ x) : ℂ) • (b i : Vec3 → Vec3C) x
    have hfi1 : Integrable fi volume := by
      have hprod := hsqrt_memLp.norm.integrable_mul (Lp.memLp (b i)).norm
      refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hsqrt_meas).smul
        (Lp.aestronglyMeasurable (b i))) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Complex.norm_real]
      exact le_rfl
    have hfi2 : MemLp fi 2 volume := (Lp.memLp (Msqrt (b i))).ae_eq
      (mulRealOpVec3_coeFn_ae hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd (b i))
    have hMsqrt_eq : Msqrt (b i) = hfi2.toLp fi := by
      apply Lp.ext
      filter_upwards [mulRealOpVec3_coeFn_ae hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd (b i),
        hfi2.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have hae_norm_sq : (fun k : Vec3 => ‖(ψi : Vec3 → Vec3C) k‖ ^ 2) =ᵐ[volume]
        S.indicator (fun k => ((2 * Real.pi) ^ 3)⁻¹ * ∑ j : Fin 3, ‖⟪b i, gVec k j⟫_ℂ‖ ^ 2) := by
      filter_upwards [bhMomShellProj_coeFn_ae σ Λ (vec3PhysFourierₗᵢ (Msqrt (b i))),
        vec3PhysFourierₗᵢ_eq_int_ae hfi1 hfi2] with k h1 h2
      change ‖(bhMomShellProj σ Λ (vec3PhysFourierₗᵢ (Msqrt (b i))) : Vec3 → Vec3C) k‖ ^ 2 = _
      rw [h1, hMsqrt_eq, h2]
      by_cases hkS : k ∈ S
      · have hk_in : σ ≤ ‖k‖ ∧ ‖k‖ < Λ := (hS_iff k).1 hkS
        rw [Set.indicator_of_mem hkS]
        simp only [hk_in, and_self, ↓reduceIte]
        rw [transverseProjC_smul, norm_smul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        have hpow : (2 * Real.pi) ^ (-(3 : ℝ) / 2 * (2 : ℕ)) = ((2 * Real.pi) ^ 3)⁻¹ := by
          have he : -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) := by norm_num
          rw [he, Real.rpow_neg (by positivity)]; norm_num
        rw [hpow]
        congr 1
        rw [norm_sq_vecC]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← remarks_inner_stdBasisC_left j, inner_transverseProjC_self,
          ← inner_shellKernel_eq_fourierInt hsqrt_meas hsqrt_memLp (b i) k j (hg_memLp k j),
          ← inner_conj_symm (b i) (gVec k j), Complex.norm_conj]
      · have hk_out : ¬(σ ≤ ‖k‖ ∧ ‖k‖ < Λ) := fun h => hkS ((hS_iff k).2 h)
        rw [Set.indicator_of_notMem hkS]
        simp only [hk_out, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    have hnorm_sq_eq : ‖ψi‖ ^ 2 =
        ∫ k in S, ((2 * Real.pi) ^ 3)⁻¹ * ∑ j : Fin 3, ‖⟪b i, gVec k j⟫_ℂ‖ ^ 2 := by
      rw [remarks_lp_norm_sq_eq_integral ψi, integral_congr_ae hae_norm_sq, integral_indicator hS_meas]
    have hint_S : IntegrableOn (fun k : Vec3 => ((2 * Real.pi) ^ 3)⁻¹ *
        ∑ j : Fin 3, ‖⟪b i, gVec k j⟫_ℂ‖ ^ 2) S volume := by
      rw [← integrable_indicator_iff hS_meas]
      exact (Lp.memLp ψi).norm.integrable_sq.congr hae_norm_sq
    rw [hre_norm, hnorm_sq_eq, ofReal_integral_eq_lintegral_ofReal hint_S
      (Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun k => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  -- Sum over `i : ι` and exchange `∑'` with `∫⁻` via Tonelli (`lintegral_tsum`).
  unfold opTrace
  simp_rw [hterm_i]
  have hmeas_i : ∀ i : ι, AEMeasurable (fun k : Vec3 =>
      ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * ∑ j : Fin 3, ENNReal.ofReal (‖⟪b i, gVec k j⟫_ℂ‖ ^ 2))
      (volume.restrict S) := fun i => by
    have hcont_g : ∀ j : Fin 3, AEMeasurable (fun k : Vec3 => ‖⟪b i, gVec k j⟫_ℂ‖ ^ 2) (volume.restrict S) := fun j => by
      let fi : Vec3 → Vec3C := fun x => (Real.sqrt (φ x) : ℂ) • (b i : Vec3 → Vec3C) x
      have hfi1 : Integrable fi volume := by
        have hprod := hsqrt_memLp.norm.integrable_mul (Lp.memLp (b i)).norm
        refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hsqrt_meas).smul
          (Lp.aestronglyMeasurable (b i))) (Eventually.of_forall fun x => ?_)
        rw [norm_smul, Complex.norm_real]
        exact le_rfl
      have hfour_cont : Continuous (vec3PhysFourierInt fi) := by
        have hcoord : ∀ m : Fin 3, Continuous (fun k : Vec3 => physFourierInt (fun x => fi x m) k) := fun m =>
          continuous_physFourierInt ((vec3CProjCLM m).integrable_comp hfi1)
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi hcoord)
      have hmeas_in : Measurable (fun k : Vec3 =>
          ‖⟪transverseProjC k (stdBasisC j), vec3PhysFourierInt fi k⟫_ℂ‖ ^ 2) := by
        have htr : Measurable (fun k : Vec3 => transverseProjC k (stdBasisC j)) :=
          measurable_transverseProjC.comp (measurable_id.prodMk measurable_const)
        exact (((continuous_inner (𝕜 := ℂ)).measurable.comp
          (htr.prodMk hfour_cont.measurable)).norm.pow_const 2)
      refine hmeas_in.aemeasurable.congr (Eventually.of_forall fun k => ?_)
      dsimp only [fi]
      rw [← inner_shellKernel_eq_fourierInt hsqrt_meas hsqrt_memLp (b i) k j (hg_memLp k j),
        ← inner_conj_symm (b i) (gVec k j), Complex.norm_conj]
    exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun j _ => (hcont_g j).ennreal_ofReal)
  rw [← lintegral_tsum hmeas_i]
  have hpoint : ∀ k : Vec3, k ≠ 0 →
      ∑' i : ι, ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
          ∑ j : Fin 3, ENNReal.ofReal (‖⟪b i, gVec k j⟫_ℂ‖ ^ 2)
        = ENNReal.ofReal (2 / (2 * Real.pi) ^ 3 * ∫ x : Vec3, φ x) := fun k hk => by
    have htsum_fin3 : ∀ f : ι → Fin 3 → ℝ≥0∞, ∑' i, ∑ j : Fin 3, f i j = ∑ j : Fin 3, ∑' i, f i j :=
      fun f => by simp_rw [Fin.sum_univ_three, ENNReal.tsum_add]
    rw [ENNReal.tsum_mul_left, htsum_fin3]
    simp_rw [parseval_ennreal b, hnorm_gVec k, ENNReal.ofReal_mul (sq_nonneg _), ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_norm_sq_transverseProjC_stdBasisC hk]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hae_ne0 : ∀ᵐ k ∂(volume.restrict S), k ≠ (0 : Vec3) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp
  calc ∫⁻ k in S, ∑' i : ι, ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
          ∑ j : Fin 3, ENNReal.ofReal (‖⟪b i, gVec k j⟫_ℂ‖ ^ 2)
      = ∫⁻ _k in S, ENNReal.ofReal (2 / (2 * Real.pi) ^ 3 * ∫ x : Vec3, φ x) :=
          lintegral_congr_ae (hae_ne0.mono fun k hk => hpoint k hk)
    _ = ENNReal.ofReal (2 / (2 * Real.pi) ^ 3 * ∫ x : Vec3, φ x) * volume S := by
          rw [setLIntegral_const]
    _ = ENNReal.ofReal ((2 * (volume S).toReal / (2 * Real.pi) ^ 3) * ∫ x : Vec3, φ x) := by
          have hS_fin : volume S ≠ ⊤ :=
            ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
          conv_lhs => rw [← ENNReal.ofReal_toReal hS_fin]
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (integral_nonneg hφ_nn))]
          congr 1; ring
    _ = ENNReal.ofReal (((Λ ^ 3 - σ ^ 3) / (3 * Real.pi ^ 2)) * ∫ x : Vec3, φ x) := by
          rw [bh_shell_trace_density hσ hσΛ]

/-- **Hilbert–Schmidt ⇒ Compact** on any complex Hilbert space `H`:
if `opTrace b (T† T) < ⊤`, then `T` is a compact operator. -/
private lemma isCompactOperator_of_opTrace_adjoint_mul_self_ne_top {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (hfin : opTrace b (T.adjoint.comp T) ≠ ⊤) :
    IsCompactOperator T := by
  classical
  have hnorm_re : ∀ i : ι, (⟪b i, (T.adjoint.comp T) (b i)⟫_ℂ).re = ‖T (b i)‖ ^ 2 := fun i => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T (b i))
  have hsum : Summable (fun i : ι => ‖T (b i)‖ ^ 2) := by
    have h1 := ENNReal.summable_toReal hfin
    refine h1.congr fun i => ?_
    rw [hnorm_re i, ENNReal.toReal_ofReal (sq_nonneg _)]
  -- Finite-rank approximants `T_s x = ∑ i ∈ s, ⟪b i, x⟫ • T (b i)`.
  let T_s : Finset ι → H →L[ℂ] H := fun s =>
    ∑ i ∈ s, ContinuousLinearMap.smulRight (innerSL ℂ (b i)) (T (b i))
  have hTs_compact : ∀ s : Finset ι, IsCompactOperator (T_s s) := fun s => by
    change T_s s ∈ compactOperator (RingHom.id ℂ) H H
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : IsCompactOperator (innerSL ℂ (b i)) :=
      isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b i))
    have h2 : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ (T (b i))).comp (innerSL ℂ (b i))) :=
      h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (T (b i)))
    have heq : ((ContinuousLinearMap.toSpanSingleton ℂ (T (b i))).comp (innerSL ℂ (b i)) : H → H) =
        (ContinuousLinearMap.smulRight (innerSL ℂ (b i)) (T (b i)) : H → H) := by
      funext x; simp [ContinuousLinearMap.toSpanSingleton, ContinuousLinearMap.smulRight_apply]
    change IsCompactOperator (ContinuousLinearMap.smulRight (innerSL ℂ (b i)) (T (b i)))
    rwa [← heq]
  have hnorm_diff : ∀ s : Finset ι,
      ‖T - T_s s‖ ≤ Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := fun s => by
    have htail_nn : 0 ≤ (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2 :=
      sub_nonneg.2 (hsum.sum_le_tsum s fun _ _ => sq_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hhas : HasSum (fun i : ι => ⟪b i, x⟫_ℂ • T (b i)) (T x) := by
      have hrepr := (b.hasSum_repr x).mapL T
      refine hrepr.congr_fun fun i => ?_
      rw [b.repr_apply_apply, map_smul]
    have hts_apply : T_s s x = ∑ i ∈ s, ⟪b i, x⟫_ℂ • T (b i) := by
      simp [T_s, ContinuousLinearMap.smulRight_apply]
    have hdiff_tend : Tendsto (fun t : Finset ι => (∑ i ∈ t, ⟪b i, x⟫_ℂ • T (b i)) - T_s s x)
        atTop (𝓝 ((T - T_s s) x)) := by
      rw [sub_apply]
      exact Filter.Tendsto.sub hhas tendsto_const_nhds
    have hbound_ev : ∀ᶠ t : Finset ι in atTop,
        ‖(∑ i ∈ t, ⟪b i, x⟫_ℂ • T (b i)) - T_s s x‖ ≤
          Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2) * ‖x‖ := by
      filter_upwards [eventually_ge_atTop s] with t hst
      rw [hts_apply, ← Finset.sum_sdiff hst, add_sub_cancel_right]
      have hcs : (∑ i ∈ t \ s, ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖) ^ 2 ≤
          (∑ i ∈ t \ s, ‖⟪b i, x⟫_ℂ‖ ^ 2) * (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (t \ s) (fun i => ‖⟪b i, x⟫_ℂ‖) (fun i => ‖T (b i)‖)
      have hsum_x : ∑ i ∈ t \ s, ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have hxsum : HasSum (fun i : ι => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
          have h1 := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
          have hpt : (fun i : ι => Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) =
              fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
            funext i; change (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪b i, x⟫_ℂ‖ ^ 2
            rw [← inner_conj_symm x (b i)]
            have hm : starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.conj_mul]; norm_cast
            rw [hm, Complex.ofReal_re]
          have hxx : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
            simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) x
          rwa [hpt, hxx] at h1
        exact hxsum.summable.sum_le_tsum (t \ s) (fun _ _ => sq_nonneg _) |>.trans_eq hxsum.tsum_eq
      have hsum_T : ∑ i ∈ t \ s, ‖T (b i)‖ ^ 2 ≤ (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2 := by
        have hle : ∑ i ∈ t, ‖T (b i)‖ ^ 2 ≤ ∑' i : ι, ‖T (b i)‖ ^ 2 :=
          hsum.sum_le_tsum t fun _ _ => sq_nonneg _
        rw [← Finset.sum_sdiff hst] at hle
        linarith
      have htri : ‖∑ i ∈ t \ s, ⟪b i, x⟫_ℂ • T (b i)‖ ≤ ∑ i ∈ t \ s, ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => norm_smul _ _
      have hsq_le : (∑ i ∈ t \ s, ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖) ^ 2 ≤
          (Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htail_nn, mul_comm]
        exact hcs.trans (mul_le_mul hsum_x hsum_T (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      have hlin : ∑ i ∈ t \ s, ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖ ≤
          Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2) * ‖x‖ := by
        nlinarith [Finset.sum_nonneg (s := t \ s) fun i _ => mul_nonneg (norm_nonneg ⟪b i, x⟫_ℂ) (norm_nonneg (T (b i))),
          mul_nonneg (Real.sqrt_nonneg ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)) (norm_nonneg x)]
      exact htri.trans hlin
    exact le_of_tendsto hdiff_tend.norm hbound_ev
  have htend : Tendsto T_s atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun s : Finset ι =>
        Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2))
      (fun _ => norm_nonneg _) (fun s => by rw [norm_sub_rev]; exact hnorm_diff s) ?_
    have hsub : Tendsto (fun s : Finset ι => (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)
        atTop (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := ∑' i : ι, ‖T (b i)‖ ^ 2).sub hsum.hasSum
      rwa [sub_self] at h1
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
    rwa [Real.sqrt_zero] at hcomp
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hTs_compact)

/-- Continuous functional calculus acts scalarly on any eigenvector of a self-adjoint operator. -/
private lemma cfc_apply_eigenvector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Continuous f)
    {μ : ℝ} {v : H} (hv : A v = (μ : ℂ) • v) :
    cfc f A v = (f μ : ℂ) • v := by
  have hpow : ∀ n : ℕ, (A ^ n) v = ((μ ^ n : ℝ) : ℂ) • v := fun n => by
    induction n with
    | zero => simp [one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv,
        smul_smul, ← Complex.ofReal_mul, ← pow_succ]
  have hpoly : ∀ p : Polynomial ℝ, (Polynomial.aeval (R := ℝ) A p) v = ((p.eval μ : ℝ) : ℂ) • v := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_apply, hp, hq, Polynomial.eval_add, Complex.ofReal_add, add_smul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_apply, hpow n, ← Complex.coe_smul, smul_smul,
        ← Complex.ofReal_mul]
  have hpoly_cfc : ∀ p : Polynomial ℝ, Polynomial.aeval (R := ℝ) A p = cfc (fun x : ℝ => p.eval x) A := fun p => by
    induction p using Polynomial.induction_on' with
    | add r s hr hs =>
      have hfn : (fun x : ℝ => (r + s).eval x) = fun x => r.eval x + s.eval x := by
        funext x; exact Polynomial.eval_add
      rw [map_add, hr, hs, hfn, cfc_add A (fun x => r.eval x) (fun x => s.eval x)
        r.continuous.continuousOn s.continuous.continuousOn]
    | monomial n c =>
      have hfn : (fun x : ℝ => (Polynomial.monomial n c).eval x) = fun x => c * x ^ n := by
        funext x; exact Polynomial.eval_monomial
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hfn,
        cfc_const_mul c (fun x : ℝ => x ^ n) A (continuous_pow n).continuousOn,
        cfc_pow_id (R := ℝ) A n hA]
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hμ_le : |μ| ≤ ‖A‖ := by
    have h1 : |μ| * ‖v‖ = ‖A v‖ := by
      rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖A v‖ ≤ ‖A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm A v
    nlinarith [norm_pos_iff.2 hv0]
  set K : ℝ := ‖A‖ + 1
  have hK : 0 < K := by positivity
  suffices h0 : ‖cfc f A v - (f μ : ℂ) • v‖ = 0 by exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  have hδ : 0 < ε / (2 * (‖v‖ + 1)) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-K) K f hf.continuousOn _ hδ
  have hμ_mem : μ ∈ Set.Icc (-K) K := abs_le.1 (hμ_le.trans (by linarith))
  have hspec : ∀ x ∈ spectrum ℝ A, x ∈ Set.Icc (-K) K := fun x hx => by
    have hn : ‖x‖ ≤ ‖A‖ := IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hA
    rw [Real.norm_eq_abs] at hn
    exact abs_le.1 (hn.trans (by linarith))
  have hdiffA : ‖cfc f A - cfc (fun x => p.eval x) A‖ ≤ ε / (2 * (‖v‖ + 1)) := by
    rw [← cfc_sub f (fun x => p.eval x) A hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le hδ.le fun x hx => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x (hspec x hx)).le
  have hsplit : cfc f A v - (f μ : ℂ) • v =
      (cfc f A - cfc (fun x => p.eval x) A) v + ((p.eval μ - f μ : ℝ) : ℂ) • v := by
    rw [sub_apply, ← hpoly_cfc p, hpoly p, Complex.ofReal_sub, sub_smul]; abel
  rw [hsplit]
  calc ‖(cfc f A - cfc (fun x => p.eval x) A) v + ((p.eval μ - f μ : ℝ) : ℂ) • v‖
      ≤ ‖(cfc f A - cfc (fun x => p.eval x) A) v‖ + ‖((p.eval μ - f μ : ℝ) : ℂ) • v‖ := norm_add_le _ _
    _ ≤ ‖cfc f A - cfc (fun x => p.eval x) A‖ * ‖v‖ + |p.eval μ - f μ| * ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (ContinuousLinearMap.le_opNorm _ v) le_rfl
    _ ≤ (ε / (2 * (‖v‖ + 1))) * ‖v‖ + (ε / (2 * (‖v‖ + 1))) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hdiffA (norm_nonneg v))
          (mul_le_mul_of_nonneg_right (hp μ hμ_mem).le (norm_nonneg v))
    _ ≤ ε := by
        have h1 : ‖v‖ / (‖v‖ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        calc (ε / (2 * (‖v‖ + 1))) * ‖v‖ + (ε / (2 * (‖v‖ + 1))) * ‖v‖
            = ε * (‖v‖ / (‖v‖ + 1)) := by field_simp [(by positivity : (0 : ℝ) < ‖v‖ + 1).ne']; ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
          _ = ε := mul_one ε

/-- **Spectral basis of a compact positive operator** on any complex Hilbert space `H`:
there exists a `HilbertBasis κ ℂ H` of eigenvectors of `A` with nonnegative real eigenvalues `μ a ≥ 0`
satisfying `A (e a) = μ a • e a` and `opSqrt A (e a) = √(μ a) • e a`. -/
private lemma exists_eigenvector_hilbertBasis_of_compact_pos.{u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA_comp : IsCompactOperator A) (hA_pos : A.IsPositive) :
    ∃ (κ : Type u) (e : HilbertBasis κ ℂ H) (μ : κ → ℝ),
      ∀ a : κ, 0 ≤ μ a ∧ A (e a) = (μ a : ℂ) • e a ∧ opSqrt A (e a) = (Real.sqrt (μ a) : ℂ) • e a := by
  have hA_sym : (A : H →ₗ[ℂ] H).IsSymmetric := hA_pos.isSymmetric
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_of_isPositive hA_pos
  have horth_bot : (⨆ c : ℂ, Module.End.eigenspace (A : Module.End ℂ H) c)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hA_comp hA_sym
  let V : ℂ → Submodule ℂ H := fun c => Module.End.eigenspace (A : Module.End ℂ H) c
  have hV_closed : ∀ c : ℂ, IsClosed (V c : Set H) := fun c => by
    have heq : (V c : Set H) = (fun x : H => A x - c • x) ⁻¹' {0} := by
      ext x
      simp only [V, SetLike.mem_coe, Module.End.mem_eigenspace_iff, Set.mem_preimage,
        Set.mem_singleton_iff, sub_eq_zero]
      rfl
    rw [heq]
    exact isClosed_singleton.preimage (A.continuous.sub (continuous_const.smul continuous_id))
  have hV_complete : ∀ c : ℂ, CompleteSpace (V c) := fun c => (hV_closed c).completeSpace_coe
  have hbasis_c : ∀ c : ℂ, ∃ (w : Set (V c)) (bc : HilbertBasis w ℂ (V c)), ⇑bc = ((↑) : w → V c) :=
    fun c => by
      have := hV_complete c
      exact exists_hilbertBasis ℂ (V c)
  choose W bW hbW using hbasis_c
  let κ : Type u := Σ c : ℂ, W c
  let v : κ → H := fun a => ((bW a.1 a.2 : V a.1) : H)
  have hv_eigen : ∀ a : κ, A (v a) = a.1 • v a := fun a =>
    Module.End.mem_eigenspace_iff.1 (bW a.1 a.2).2
  have hv_norm : ∀ a : κ, ‖v a‖ = 1 := fun a => (bW a.1).orthonormal.1 a.2
  have hv_real : ∀ a : κ, starRingEnd ℂ a.1 = a.1 := fun a => by
    have h1 : starRingEnd ℂ a.1 * ⟪v a, v a⟫_ℂ = a.1 * ⟪v a, v a⟫_ℂ := by
      calc starRingEnd ℂ a.1 * ⟪v a, v a⟫_ℂ
          = ⟪a.1 • v a, v a⟫_ℂ := (inner_smul_left (v a) (v a) a.1).symm
        _ = ⟪A (v a), v a⟫_ℂ := by rw [hv_eigen a]
        _ = ⟪v a, A (v a)⟫_ℂ := hA_sym (v a) (v a)
        _ = ⟪v a, a.1 • v a⟫_ℂ := by rw [hv_eigen a]
        _ = a.1 * ⟪v a, v a⟫_ℂ := inner_smul_right (v a) (v a) a.1
    have hvv : ⟪v a, v a⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv_norm a]; simp
    rw [hvv, mul_one, mul_one] at h1
    exact h1
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨hv_norm, ?_⟩
    intro a₁ a₂ hne
    rcases a₁ with ⟨c₁, j₁⟩
    rcases a₂ with ⟨c₂, j₂⟩
    by_cases hc : c₁ = c₂
    · subst hc
      have hjne : j₁ ≠ j₂ := fun hj => hne (by subst hj; rfl)
      exact (bW c₁).orthonormal.2 hjne
    · have h1 : c₁ * ⟪v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ = c₂ * ⟪v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ := by
        calc c₁ * ⟪v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ
            = starRingEnd ℂ c₁ * ⟪v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ := by rw [hv_real ⟨c₁, j₁⟩]
          _ = ⟪c₁ • v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ := (inner_smul_left _ _ _).symm
          _ = ⟪A (v ⟨c₁, j₁⟩), v ⟨c₂, j₂⟩⟫_ℂ := by rw [hv_eigen ⟨c₁, j₁⟩]
          _ = ⟪v ⟨c₁, j₁⟩, A (v ⟨c₂, j₂⟩)⟫_ℂ := hA_sym _ _
          _ = ⟪v ⟨c₁, j₁⟩, c₂ • v ⟨c₂, j₂⟩⟫_ℂ := by rw [hv_eigen ⟨c₂, j₂⟩]
          _ = c₂ * ⟪v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ := inner_smul_right _ _ _
      have hsub : (c₁ - c₂) * ⟪v ⟨c₁, j₁⟩, v ⟨c₂, j₂⟩⟫_ℂ = 0 := by linear_combination h1
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hc)
  have hv_span : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_orth : w ∈ (⨆ c : ℂ, V c)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro c u hu
      have := hV_complete c
      let u' : V c := ⟨u, hu⟩
      have hsum : HasSum (fun j : W c => ((bW c).repr u' j) • ((bW c j : V c) : H)) u := by
        have h1 := ((bW c).hasSum_repr u').mapL (V c).subtypeL
        simpa [u'] using h1
      have hsum0 : HasSum (fun j : W c => ⟪((bW c).repr u' j) • ((bW c j : V c) : H), w⟫_ℂ) ⟪u, w⟫_ℂ := by
        have hcont : Continuous (fun z : H => ⟪z, w⟫_ℂ) := continuous_id.inner continuous_const
        have hadd : ∀ s : Finset (W c),
            ⟪∑ j ∈ s, ((bW c).repr u' j) • ((bW c j : V c) : H), w⟫_ℂ =
              ∑ j ∈ s, ⟪((bW c).repr u' j) • ((bW c j : V c) : H), w⟫_ℂ := fun s => sum_inner _ _ _
        have ht := hcont.tendsto u |>.comp hsum
        exact ht.congr fun s => hadd s
      have hzero : (fun j : W c => ⟪((bW c).repr u' j) • ((bW c j : V c) : H), w⟫_ℂ) = fun _ => 0 := by
        funext j
        rw [inner_smul_left]
        have hmem : v ⟨c, j⟩ ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.subset_span ⟨⟨c, j⟩, rfl⟩
        have h0 : ⟪v ⟨c, j⟩, w⟫_ℂ = 0 := hw (v ⟨c, j⟩) hmem
        change starRingEnd ℂ ((bW c).repr u' j) * ⟪v ⟨c, j⟩, w⟫_ℂ = 0
        rw [h0, mul_zero]
      rw [hzero] at hsum0
      exact tendsto_nhds_unique hsum0 hasSum_zero
    rw [horth_bot] at hw_orth
    exact hw_orth
  let e : HilbertBasis κ ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span
  have he_coe : ∀ a : κ, e a = v a := fun a =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_span) a
  let μ : κ → ℝ := fun a => a.1.re
  refine ⟨κ, e, μ, fun a => ?_⟩
  have ha_real : ((μ a : ℝ) : ℂ) = a.1 := Complex.conj_eq_iff_re.1 (hv_real a)
  have heig : A (e a) = (μ a : ℂ) • e a := by rw [he_coe a, ha_real]; exact hv_eigen a
  have hμ_nn : 0 ≤ μ a := by
    have hre := hA_pos.re_inner_nonneg_right (e a)
    rw [heig, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre
    have h1 : (⟪e a, e a⟫_ℂ).re = 1 := by
      have hself : (⟪e a, e a⟫_ℂ).re = ‖e a‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (e a)
      rw [hself, he_coe a, hv_norm a, one_pow]
    rwa [h1, mul_one] at hre
  have hsqrt_eig : opSqrt A (e a) = (Real.sqrt (μ a) : ℂ) • e a :=
    cfc_apply_eigenvector hA_sa Real.continuous_sqrt heig
  exact ⟨hμ_nn, heig, hsqrt_eig⟩

/-- Abstract Hilbert-space core of Proposition A.2, Part (3) (zero concrete `Lp` unfolding). -/
private lemma abstract_propA2_lower_ennreal.{u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H)
    {Mφ P K : H →L[ℂ] H} {Λ α c : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 ≤ α)
    (hMφ_pos : Mφ.IsPositive) (hMφ_adj : Mφ.adjoint = Mφ)
    (hP_adj : P.adjoint = P) (hP_idem : P.comp P = P)
    (hK_pos : K.IsPositive) (hK_le : (((Λ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - K).IsPositive)
    (hA_comp : IsCompactOperator (P.comp (Mφ.comp P)))
    (htrA : opTrace b (P.comp (Mφ.comp P)) = ENNReal.ofReal c) :
    ENNReal.ofReal ((Real.sqrt (2 * α) / 2) * c)
      ≤ ENNReal.ofReal (1 / 2 : ℝ) *
          opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)
        + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) * opTrace b (opSqrt (P.comp (Mφ.comp P))) := by
  let A : H →L[ℂ] H := P.comp (Mφ.comp P)
  let Θ : H →L[ℂ] H := (α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P))
  let D : H →L[ℂ] H := opSqrt (K + (2 : ℂ) • Θ) - opSqrt K
  change ENNReal.ofReal ((Real.sqrt (2 * α) / 2) * c)
      ≤ ENNReal.ofReal (1 / 2 : ℝ) * opTrace b D
        + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) * opTrace b (opSqrt A)
  have hA_pos : A.IsPositive := by
    have heq : A = P.adjoint.comp (Mφ.comp P) := by rw [hP_adj]
    rw [heq]; exact opPos_conj_adjoint hMφ_pos P
  have hPM2_pos : (P.comp ((Mφ.comp Mφ).comp P)).IsPositive := by
    rw [← comp_self_adjoint_eq hP_adj hMφ_adj]
    exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  have h2Θ_pos : ((2 : ℂ) • Θ).IsPositive :=
    opPos_smul_complex (by norm_num) (opPos_smul_complex hα hPM2_pos)
  have hK2Θ_pos : (K + (2 : ℂ) • Θ).IsPositive := opPos_add hK_pos h2Θ_pos
  have hD_pos : D.IsPositive :=
    opSqrt_mono hK_pos hK2Θ_pos (by simpa [add_sub_cancel_left] using h2Θ_pos)
  have hsqrtK_le : ((Λ : ℂ) • (1 : H →L[ℂ] H) - opSqrt K).IsPositive := by
    have h1 := opSqrt_mono hK_pos (opPos_smul_complex (sq_nonneg Λ) opPos_one) hK_le
    rw [opSqrt_smul_complex (sq_nonneg Λ) opPos_one, opSqrt_one, Real.sqrt_sq hΛ] at h1
    exact h1
  have hsqrtA_le : (opSqrt (K + (2 : ℂ) • Θ) - ((Real.sqrt (2 * α) : ℝ) : ℂ) • A).IsPositive := by
    have hAA_le : (P.comp ((Mφ.comp Mφ).comp P) - A.comp A).IsPositive := by
      have h1P_pos : ((1 : H →L[ℂ] H) - P).IsPositive := by
        have h1P_sa : ((1 : H →L[ℂ] H) - P).adjoint = 1 - P := by
          change star (1 - P) = 1 - P
          rw [star_sub, star_one]; exact congrArg (1 - ·) hP_adj
        have h1P_sq : ((1 : H →L[ℂ] H) - P).comp ((1 : H →L[ℂ] H) - P).adjoint = 1 - P := by
          rw [h1P_sa]
          change (1 - P) * (1 - P) = 1 - P
          have hP2 : P * P = P := hP_idem
          rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hP2]; abel
        rw [← h1P_sq]
        exact ContinuousLinearMap.isPositive_self_comp_adjoint _
      have heq : P.comp ((Mφ.comp Mφ).comp P) - A.comp A =
          (Mφ.comp P).adjoint.comp (((1 : H →L[ℂ] H) - P).comp (Mφ.comp P)) := by
        rw [ContinuousLinearMap.adjoint_comp, hP_adj, hMφ_adj,
          ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_sub]
        simp only [A, ContinuousLinearMap.comp_assoc]
        have hPP : P.comp (P.comp (Mφ.comp P)) = P.comp (Mφ.comp P) := by
          rw [← ContinuousLinearMap.comp_assoc, hP_idem]
        rw [hPP]
      rw [heq]
      exact opPos_conj_adjoint h1P_pos (Mφ.comp P)
    have h2αAA_le : ((K + (2 : ℂ) • Θ) - ((2 * α : ℝ) : ℂ) • (A.comp A)).IsPositive := by
      have hrew : (K + (2 : ℂ) • Θ) - ((2 * α : ℝ) : ℂ) • (A.comp A) =
          K + ((2 * α : ℝ) : ℂ) • (P.comp ((Mφ.comp Mφ).comp P) - A.comp A) := by
        change (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - _ = _
        rw [smul_smul, smul_sub]
        have h2a : ((2 : ℂ) * (α : ℂ)) = ((2 * α : ℝ) : ℂ) := by push_cast; rfl
        rw [h2a]; abel
      rw [hrew]
      exact opPos_add hK_pos (opPos_smul_complex (by positivity) hAA_le)
    have h2αAA_pos : (((2 * α : ℝ) : ℂ) • (A.comp A)).IsPositive := by
      have hAA_pos : (A.comp A).IsPositive := by
        have hAadj : A.adjoint = A := isSelfAdjoint_of_isPositive hA_pos
        have heq : A.comp A = A.comp A.adjoint := by rw [hAadj]
        rw [heq]
        exact ContinuousLinearMap.isPositive_self_comp_adjoint A
      exact opPos_smul_complex (by positivity) hAA_pos
    have hmono := opSqrt_mono h2αAA_pos hK2Θ_pos h2αAA_le
    have hsqrt_eq : opSqrt (((2 * α : ℝ) : ℂ) • (A.comp A)) = ((Real.sqrt (2 * α) : ℝ) : ℂ) • A := by
      refine opSqrt_unique (opPos_smul_complex (Real.sqrt_nonneg _) hA_pos) ?_
      rw [smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      rfl
    rwa [hsqrt_eq] at hmono
  have hD_ge : (D - (((Real.sqrt (2 * α) : ℝ) : ℂ) • A - (Λ : ℂ) • (1 : H →L[ℂ] H))).IsPositive := by
    have hrew : D - (((Real.sqrt (2 * α) : ℝ) : ℂ) • A - (Λ : ℂ) • (1 : H →L[ℂ] H)) =
        (opSqrt (K + (2 : ℂ) • Θ) - ((Real.sqrt (2 * α) : ℝ) : ℂ) • A) +
          ((Λ : ℂ) • (1 : H →L[ℂ] H) - opSqrt K) := by
      dsimp only [D]; abel
    rw [hrew]
    exact opPos_add hsqrtA_le hsqrtK_le
  obtain ⟨κ, e, μ, he⟩ := exists_eigenvector_hilbertBasis_of_compact_pos hA_comp hA_pos
  have hterm_e : ∀ a : κ,
      ENNReal.ofReal (Real.sqrt (2 * α) / 2) * ENNReal.ofReal (⟪e a, A (e a)⟫_ℂ).re
        ≤ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (⟪e a, D (e a)⟫_ℂ).re
          + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) *
              ENNReal.ofReal (⟪e a, opSqrt A (e a)⟫_ℂ).re := fun a => by
    obtain ⟨hμ_nn, hAe, hSqAe⟩ := he a
    have hee : (⟪e a, e a⟫_ℂ).re = 1 := by
      have hself : (⟪e a, e a⟫_ℂ).re = ‖e a‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (e a)
      rw [hself, e.orthonormal.1 a, one_pow]
    have hA_re : (⟪e a, A (e a)⟫_ℂ).re = μ a := by
      rw [hAe, inner_smul_right, Complex.re_ofReal_mul, hee, mul_one]
    have hSqA_re : (⟪e a, opSqrt A (e a)⟫_ℂ).re = Real.sqrt (μ a) := by
      rw [hSqAe, inner_smul_right, Complex.re_ofReal_mul, hee, mul_one]
    have hD_nn : 0 ≤ (⟪e a, D (e a)⟫_ℂ).re := hD_pos.re_inner_nonneg_right (e a)
    have hD_lb : Real.sqrt (2 * α) * μ a - Λ ≤ (⟪e a, D (e a)⟫_ℂ).re := by
      have hre := hD_ge.re_inner_nonneg_right (e a)
      rw [sub_apply D, sub_apply (((Real.sqrt (2 * α) : ℝ) : ℂ) • A), smul_apply, smul_apply,
        one_apply_eq_self, hAe, inner_sub_right, inner_sub_right, inner_smul_right,
        inner_smul_right, inner_smul_right, RCLike.re_to_complex, Complex.sub_re, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hee] at hre
      linarith
    have hsc : Real.sqrt (2 * α) * μ a - Real.sqrt (Λ * (Real.sqrt (2 * α) * μ a)) ≤
        (⟪e a, D (e a)⟫_ℂ).re := by
      set u := Real.sqrt (2 * α) * μ a
      have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) hμ_nn
      rcases le_or_gt u Λ with hle | hgt
      · have hrt : u ≤ Real.sqrt (Λ * u) := Real.le_sqrt_of_sq_le (by nlinarith)
        linarith
      · have hrt : Λ ≤ Real.sqrt (Λ * u) := Real.le_sqrt_of_sq_le (by nlinarith)
        linarith
    have hsqrt_eq : Real.sqrt (Λ * (Real.sqrt (2 * α) * μ a)) =
        Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * Real.sqrt (μ a) := by
      rw [Real.sqrt_mul hΛ, Real.sqrt_mul (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow (Real.sqrt (2 * α)), Real.sqrt_eq_rpow (2 * α),
        ← Real.rpow_mul (by positivity)]
      have hq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hq, mul_assoc]
    rw [hsqrt_eq] at hsc
    rw [hA_re, hSqA_re, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hterm_nn : 0 ≤ Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * Real.sqrt (μ a) := by positivity
    linarith
  have hsum_e : ENNReal.ofReal (Real.sqrt (2 * α) / 2) * opTrace e A
      ≤ ENNReal.ofReal (1 / 2 : ℝ) * opTrace e D
        + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) * opTrace e (opSqrt A) := by
    unfold opTrace
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hterm_e
  rw [opTrace_eq_of_hilbertBasis e b hA_pos, opTrace_eq_of_hilbertBasis e b hD_pos,
    opTrace_eq_of_hilbertBasis e b (opSqrt_isPositive hA_pos), htrA,
    ← ENNReal.ofReal_mul (by positivity)] at hsum_e
  exact hsum_e

private lemma isCompactOperator_bhShellProj_mulRealOpVec3 {σ Λ M : ℝ} (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ)
    (hM_nn : 0 ≤ M) {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, |φ x| ≤ M) (hφ_int : Integrable φ volume)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    IsCompactOperator ((bhShellProj σ Λ).comp ((mulRealOpVec3 hφ_meas hM_nn hφ_bdd).comp (bhShellProj σ Λ))) := by
  have hsqrt_meas : AEStronglyMeasurable (fun x => Real.sqrt (φ x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hφ_meas
  have hsqrt_bdd : ∀ x, |Real.sqrt (φ x)| ≤ Real.sqrt M := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self (φ x)).trans (hφ_bdd x))
  let Msqrt := mulRealOpVec3 hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd
  let T := (bhShellProj σ Λ).comp Msqrt
  have hMsq : Msqrt.comp Msqrt = mulRealOpVec3 hφ_meas hM_nn hφ_bdd := by
    ext1 f; apply Lp.ext
    filter_upwards [mulRealOpVec3_coeFn_ae hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd (Msqrt f),
      mulRealOpVec3_coeFn_ae hsqrt_meas (Real.sqrt_nonneg M) hsqrt_bdd f,
      mulRealOpVec3_coeFn_ae hφ_meas hM_nn hφ_bdd f] with x h1 h2 h3
    rw [ContinuousLinearMap.comp_apply, h1, h2, h3, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hφ_nn x)]
  have hTT : T.comp T.adjoint =
      (bhShellProj σ Λ).comp ((mulRealOpVec3 hφ_meas hM_nn hφ_bdd).comp (bhShellProj σ Λ)) := by
    rw [comp_self_adjoint_eq (bhShellProj_adjoint σ Λ) (mulRealOpVec3_adjoint _ _ _), hMsq]
  have htr_fin : opTrace b (T.adjoint.comp T) ≠ ⊤ := by
    rw [opTrace_adjoint_mul_self_eq b b T, hTT,
      opTrace_bhShellProj_mulRealOpVec3 hσ hσΛ hM_nn hφ_meas hφ_nn hφ_bdd hφ_int b]
    exact ENNReal.ofReal_ne_top
  have hT_comp : IsCompactOperator T :=
    isCompactOperator_of_opTrace_adjoint_mul_self_ne_top b htr_fin
  rw [← hTT]
  exact hT_comp.comp_clm T.adjoint

/-- **Paper I, Proposition A.2, Part (3) — Unconditional `ℝ≥0∞` continuum spherical-shell lower bound**:
for ANY `0 ≤ σ ≤ Λ`, ANY `α ≥ 0`, ANY bounded integrable measurable `0 ≤ φ`, and ANY Hilbert basis `b`
of `L²(ℝ³; ℂ³)`:
`(√(2 α) / (6 π²)) (Λ³ - σ³) ‖φ‖₁ ≤ (1/2) Tr(√(K_{σ,Λ} + 2 Θ) - √K_{σ,Λ}) + Λ^{1/2} (2 α)^{1/4} Tr((P_{σ,Λ} M_φ P_{σ,Λ})^{1/2})`. -/
theorem paperI_proposition_A_2_continuum_lower_ennreal {σ Λ α M : ℝ}
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hα : 0 ≤ α) (hM_nn : 0 ≤ M)
    {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, |φ x| ≤ M) (hφ_int : Integrable φ volume)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let Mφ := mulRealOpVec3 hφ_meas hM_nn hφ_bdd
    let P := bhShellProj σ Λ
    let K := bhKineticOp σ Λ
    let Θ := ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))
    ENNReal.ofReal ((Real.sqrt (2 * α) / (6 * Real.pi ^ 2)) * (Λ ^ 3 - σ ^ 3) * (∫ x : Vec3, φ x))
      ≤ ENNReal.ofReal (1 / 2 : ℝ) * opTrace b (opSqrt (K + (2 : ℂ) • Θ) - opSqrt K)
        + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) *
            opTrace b (opSqrt (P.comp (Mφ.comp P))) := by
  intro Mφ P K Θ
  have hΛ : 0 ≤ Λ := hσ.trans hσΛ
  have hcoeff : (Real.sqrt (2 * α) / (6 * Real.pi ^ 2)) * (Λ ^ 3 - σ ^ 3) * (∫ x : Vec3, φ x) =
      (Real.sqrt (2 * α) / 2) * (((Λ ^ 3 - σ ^ 3) / (3 * Real.pi ^ 2)) * ∫ x : Vec3, φ x) := by ring
  exact le_trans (le_of_eq (congrArg ENNReal.ofReal hcoeff))
    (abstract_propA2_lower_ennreal b hΛ hα
      (mulRealOpVec3_isPositive hφ_meas hM_nn hφ_bdd hφ_nn)
      (mulRealOpVec3_adjoint hφ_meas hM_nn hφ_bdd)
      (bhShellProj_adjoint σ Λ) (bhShellProj_comp_self σ Λ)
      (bhKineticOp_isPositive σ Λ) (bhKineticOp_le_sq hΛ)
      (isCompactOperator_bhShellProj_mulRealOpVec3 hσ hσΛ hM_nn hφ_meas hφ_nn hφ_bdd hφ_int b)
      (opTrace_bhShellProj_mulRealOpVec3 hσ hσΛ hM_nn hφ_meas hφ_nn hφ_bdd hφ_int b))

/-- Smooth compactly supported cutoff `χ : Vec3 → ℝ` equal to `1` on `closedBall 0 L`,
packaged as a `CoherentProfile`. -/
private lemma exists_bump_coherentProfile {L : ℝ} (hL : 0 < L) :
    ∃ (χ : Vec3 → ℝ) (L₁χ L₂χ : ℝ) (_Pχ : CoherentProfile χ (L + 2) L₁χ L₂χ),
      (∀ x : Vec3, ‖x‖ ≤ L → χ x = 1) ∧ (∀ x : Vec3, 0 ≤ χ x) := by
  let χb : ContDiffBump (0 : Vec3) :=
    { rIn := L + 1
      rOut := L + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hχ_supp : ∀ x : Vec3, L + 2 < ‖x‖ → χb x = 0 := fun x hx =>
    χb.zero_of_le_dist (by dsimp only [χb]; rw [dist_zero_right]; exact hx.le)
  have hχ_cd2 : ContDiff ℝ 2 (χb : Vec3 → ℝ) := χb.contDiff
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : Vec3) (L + 2)).exists_bound_of_continuousOn
    (hχ_cd2.continuous_fderiv (by norm_num)).continuousOn
  set L₁χ : ℝ := max B₁ 0
  have hgradχ : ∀ y : Vec3, ‖fderiv ℝ (χb : Vec3 → ℝ) y‖ ≤ L₁χ := fun y => by
    by_cases hy : ‖y‖ ≤ L + 2
    · exact (hB₁ y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans (le_max_left _ _)
    · push Not at hy
      have hev : (χb : Vec3 → ℝ) =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        exact hχ_supp z hz
      rw [hev.fderiv_eq, fderiv_const]; simp [L₁χ]
  have hlapχ_cont : Continuous (fun y : Vec3 =>
      ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ (χb : Vec3 → ℝ) z (stdBasis i)) y (stdBasis i)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hcd1 : ContDiff ℝ 1 (fun z : Vec3 => fderiv ℝ (χb : Vec3 → ℝ) z (stdBasis i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp
        (hχ_cd2.fderiv_right (m := 1) (by norm_num))
    exact (hcd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : Vec3) (L + 2)).exists_bound_of_continuousOn
    hlapχ_cont.continuousOn
  set L₂χ : ℝ := max B₂ 0
  have hlapχ : ∀ y : Vec3,
      |∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ (χb : Vec3 → ℝ) z (stdBasis i)) y (stdBasis i)| ≤ L₂χ := fun y => by
    by_cases hy : ‖y‖ ≤ L + 2
    · have hb := hB₂ y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
    · push Not at hy
      have hzero : ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ (χb : Vec3 → ℝ) z (stdBasis i)) y (stdBasis i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hev : (fun z : Vec3 => fderiv ℝ (χb : Vec3 → ℝ) z (stdBasis i)) =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
          have hev2 : (χb : Vec3 → ℝ) =ᶠ[nhds z] Function.const Vec3 (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
            exact hχ_supp w hw
          rw [hev2.fderiv_eq, fderiv_const]; rfl
        rw [hev.fderiv_eq, fderiv_const]; rfl
      rw [hzero, abs_zero]; exact le_max_right _ _
  let Pχ : CoherentProfile (χb : Vec3 → ℝ) (L + 2) L₁χ L₂χ :=
    coherentProfile_of_contDiff_two (by linarith) (le_max_right _ _) (le_max_right _ _)
      (fun _ => χb.nonneg) hχ_cd2 hχ_supp hgradχ hlapχ
  exact ⟨χb, L₁χ, L₂χ, Pχ, fun x hx => χb.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_zero_right, χb]; linarith), fun _ => χb.nonneg⟩

/-- Monotonicity of square-root trace in the spectral projection:
`Tr((P_{σ,Λ} S² P_{σ,Λ})^{1/2}) ≤ Tr((P_{0,Λ} S² P_{0,Λ})^{1/2})` for any self-adjoint `S`. -/
private lemma opTrace_opSqrt_bhShellProj_le_bhBallProj {σ Λ : ℝ} (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3)))
    {S : Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3)}
    (hS_adj : S.adjoint = S) :
    opTrace b (opSqrt ((bhShellProj σ Λ).comp ((S.comp S).comp (bhShellProj σ Λ)))) ≤
      opTrace b (opSqrt ((bhBallProj Λ).comp ((S.comp S).comp (bhBallProj Λ)))) := by
  have hP_adj : (bhShellProj σ Λ).adjoint = bhShellProj σ Λ := bhShellProj_adjoint σ Λ
  have hP0_adj : (bhBallProj Λ).adjoint = bhBallProj Λ := bhShellProj_adjoint 0 Λ
  have hP_idem : (bhShellProj σ Λ).comp (bhShellProj σ Λ) = bhShellProj σ Λ := bhShellProj_comp_self σ Λ
  have hP0_idem : (bhBallProj Λ).comp (bhBallProj Λ) = bhBallProj Λ := bhShellProj_comp_self 0 Λ
  have hpos1 : (S.comp ((bhShellProj σ Λ).comp S)).IsPositive := by
    have heq : S.comp ((bhShellProj σ Λ).comp S) = S.adjoint.comp ((bhShellProj σ Λ).comp S) := by
      rw [hS_adj]
    rw [heq]
    exact opPos_conj_adjoint (bhShellProj_isPositive σ Λ) S
  have hpos2 : (S.comp ((bhBallProj Λ).comp S)).IsPositive := by
    have heq : S.comp ((bhBallProj Λ).comp S) = S.adjoint.comp ((bhBallProj Λ).comp S) := by
      rw [hS_adj]
    rw [heq]
    exact opPos_conj_adjoint (bhShellProj_isPositive 0 Λ) S
  have hle : (S.comp ((bhBallProj Λ).comp S) - S.comp ((bhShellProj σ Λ).comp S)).IsPositive := by
    rw [sub_conj_eq_adjoint_comp hS_adj]
    exact opPos_conj_adjoint (bhShellProj_le_bhBallProj hσ hσΛ) S
  calc opTrace b (opSqrt ((bhShellProj σ Λ).comp ((S.comp S).comp (bhShellProj σ Λ))))
      = opTrace b (opSqrt (((bhShellProj σ Λ).comp S).comp ((bhShellProj σ Λ).comp S).adjoint)) := by
          rw [comp_self_adjoint_eq hP_adj hS_adj]
    _ = opTrace b (opSqrt (((bhShellProj σ Λ).comp S).adjoint.comp ((bhShellProj σ Λ).comp S))) :=
          (opTrace_opSqrt_adjoint_mul_self_eq b b ((bhShellProj σ Λ).comp S)).symm
    _ = opTrace b (opSqrt (S.comp ((bhShellProj σ Λ).comp S))) := by
          rw [adjoint_comp_self_idem_eq hP_adj hP_idem hS_adj]
    _ ≤ opTrace b (opSqrt (S.comp ((bhBallProj Λ).comp S))) :=
          opTrace_mono b (opSqrt_mono hpos1 hpos2 hle)
    _ = opTrace b (opSqrt (((bhBallProj Λ).comp S).adjoint.comp ((bhBallProj Λ).comp S))) := by
          rw [adjoint_comp_self_idem_eq hP0_adj hP0_idem hS_adj]
    _ = opTrace b (opSqrt (((bhBallProj Λ).comp S).comp ((bhBallProj Λ).comp S).adjoint)) :=
          opTrace_opSqrt_adjoint_mul_self_eq b b ((bhBallProj Λ).comp S)
    _ = opTrace b (opSqrt ((bhBallProj Λ).comp ((S.comp S).comp (bhBallProj Λ)))) := by
          rw [comp_self_adjoint_eq hP0_adj hS_adj]

private lemma smul_coherentMulOp_sq_eq {χ : Vec3 → ℝ} {R L₁ L₂ c : ℝ}
    (Pχ : CoherentProfile χ R L₁ L₂) (hc : 0 ≤ c) :
    (c : ℂ) • ((coherentMulOp Pχ).comp (coherentMulOp Pχ)) =
      mulRealOpVec3
        ((aestronglyMeasurable_const (b := c)).mul
          (Pχ.continuous.aestronglyMeasurable.mul Pχ.continuous.aestronglyMeasurable))
        (mul_nonneg hc (mul_nonneg
          (mul_nonneg Pχ.L₁_nonneg (by linarith [Pχ.R_nonneg] : 0 ≤ R + 1))
          (mul_nonneg Pχ.L₁_nonneg (by linarith [Pχ.R_nonneg] : 0 ≤ R + 1))))
        (fun x => by
          dsimp only [Pi.mul_apply]
          rw [abs_mul, abs_of_nonneg hc, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (coherentProfile_sup_bound Pχ x) (coherentProfile_sup_bound Pχ x)
              (abs_nonneg _) (mul_nonneg Pχ.L₁_nonneg (by linarith [Pχ.R_nonneg] : 0 ≤ R + 1))) hc) := by
  ext1 f; apply Lp.ext
  rw [smul_apply]
  filter_upwards [Lp.coeFn_smul (c : ℂ) (((coherentMulOp Pχ).comp (coherentMulOp Pχ)) f),
    coherentMulOp_coeFn_ae Pχ (coherentMulOp Pχ f),
    coherentMulOp_coeFn_ae Pχ f,
    mulRealOpVec3_coeFn_ae ((aestronglyMeasurable_const (b := c)).mul
      (Pχ.continuous.aestronglyMeasurable.mul Pχ.continuous.aestronglyMeasurable)) _ _ f] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply, ContinuousLinearMap.comp_apply, h2, h3, h4]
  dsimp only [Pi.mul_apply]
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc]

/-- Polymorphic finiteness & real-subtraction reduction for Proposition A.2, Part (3)
(eliminating all `Lp` `rw` typeclass-diamond overhead). -/
private lemma abstract_propA2_lower_fin_and_real {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {P K Mφ Mχ : H →L[ℂ] H} {M α Λ lhs : ℝ}
    (hM_nn : 0 ≤ M) (hα : 0 ≤ α) (hlhs_nn : 0 ≤ lhs)
    (hP_adj : P.adjoint = P) (hMφ_pos : Mφ.IsPositive) (hMφ_adj : Mφ.adjoint = Mφ)
    (hMχ_adj : Mχ.adjoint = Mχ) (hK_pos : K.IsPositive)
    (hPχ_fin : opTrace b (opSqrt (P.comp ((Mχ.comp Mχ).comp P))) ≠ ⊤)
    (hM_le : ((M : ℂ) • (Mχ.comp Mχ) - Mφ).IsPositive)
    (hM2_le : (((M ^ 2 : ℝ) : ℂ) • (Mχ.comp Mχ) - Mφ.comp Mφ).IsPositive)
    (henn : ENNReal.ofReal lhs ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
          opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)
        + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) * opTrace b (opSqrt (P.comp (Mφ.comp P)))) :
    opTrace b (opSqrt (P.comp (Mφ.comp P))) ≠ ⊤ ∧
    opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K) ≠ ⊤ ∧
    lhs - Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * (opTrace b (opSqrt (P.comp (Mφ.comp P)))).toReal
      ≤ (1 / 2 : ℝ) *
          (opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)).toReal := by
  have hPχ_pos : (P.comp ((Mχ.comp Mχ).comp P)).IsPositive := by
    rw [← comp_self_adjoint_eq hP_adj hMχ_adj]
    exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  have hA_fin : opTrace b (opSqrt (P.comp (Mφ.comp P))) ≠ ⊤ := by
    have hPA_le : (((M : ℂ) • (P.comp ((Mχ.comp Mχ).comp P))) - P.comp (Mφ.comp P)).IsPositive := by
      rw [smul_sub_conj_eq_adjoint_comp hP_adj (M : ℂ)]
      exact opPos_conj_adjoint hM_le P
    have hPA_pos : (P.comp (Mφ.comp P)).IsPositive := by
      have heq : P.comp (Mφ.comp P) = P.adjoint.comp (Mφ.comp P) := by rw [hP_adj]
      rw [heq]; exact opPos_conj_adjoint hMφ_pos P
    have htr_le : opTrace b (opSqrt (P.comp (Mφ.comp P))) ≤
        ENNReal.ofReal (Real.sqrt M) * opTrace b (opSqrt (P.comp ((Mχ.comp Mχ).comp P))) := by
      have h1 := opTrace_mono b (opSqrt_mono hPA_pos (opPos_smul_complex hM_nn hPχ_pos) hPA_le)
      rwa [opSqrt_smul_complex hM_nn hPχ_pos, opTrace_smul_complex b (Real.sqrt_nonneg M)] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPχ_fin) htr_le
  have hD_fin : opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K) ≠ ⊤ := by
    have hPM2_pos : (P.comp ((Mφ.comp Mφ).comp P)).IsPositive := by
      rw [← comp_self_adjoint_eq hP_adj hMφ_adj]
      exact ContinuousLinearMap.isPositive_self_comp_adjoint _
    have h2Θ_pos : ((2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))).IsPositive :=
      opPos_smul_complex (by norm_num) (opPos_smul_complex hα hPM2_pos)
    have hPM2_le : (((M ^ 2 : ℝ) : ℂ) • (P.comp ((Mχ.comp Mχ).comp P)) - P.comp ((Mφ.comp Mφ).comp P)).IsPositive := by
      rw [smul_sub_conj_eq_adjoint_comp hP_adj ((M ^ 2 : ℝ) : ℂ)]
      exact opPos_conj_adjoint hM2_le P
    have h2Θ_eq : (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P))) =
        ((2 * α : ℝ) : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)) := by
      rw [smul_smul]; push_cast; rfl
    have htr_le : opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K) ≤
        ENNReal.ofReal (Real.sqrt (2 * α) * M) * opTrace b (opSqrt (P.comp ((Mχ.comp Mχ).comp P))) := by
      calc opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)
          ≤ opTrace b (opSqrt ((2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P))))) :=
            bh_X_le_trace_sqrt_op b hK_pos h2Θ_pos
        _ = ENNReal.ofReal (Real.sqrt (2 * α)) * opTrace b (opSqrt (P.comp ((Mφ.comp Mφ).comp P))) := by
            rw [h2Θ_eq, opSqrt_smul_complex (by positivity) hPM2_pos,
              opTrace_smul_complex b (Real.sqrt_nonneg _)]
        _ ≤ ENNReal.ofReal (Real.sqrt (2 * α)) *
              opTrace b (opSqrt (((M ^ 2 : ℝ) : ℂ) • (P.comp ((Mχ.comp Mχ).comp P)))) :=
            mul_le_mul_of_nonneg_left
              (opTrace_mono b (opSqrt_mono hPM2_pos (opPos_smul_complex (sq_nonneg M) hPχ_pos) hPM2_le)) zero_le
        _ = ENNReal.ofReal (Real.sqrt (2 * α) * M) * opTrace b (opSqrt (P.comp ((Mχ.comp Mχ).comp P))) := by
            rw [opSqrt_smul_complex (sq_nonneg M) hPχ_pos, Real.sqrt_sq hM_nn,
              opTrace_smul_complex b hM_nn, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPχ_fin) htr_le
  refine ⟨hA_fin, hD_fin, ?_⟩
  have hRHS_ne_top :
      ENNReal.ofReal (1 / 2 : ℝ) *
          opTrace b (opSqrt (K + (2 : ℂ) • ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))) - opSqrt K)
        + ENNReal.ofReal (Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)) * opTrace b (opSqrt (P.comp (Mφ.comp P))) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin⟩
  have hreal := ENNReal.toReal_mono hRHS_ne_top henn
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ)),
    ENNReal.toReal_ofReal hlhs_nn] at hreal
  linarith only [hreal]

/-- **Paper I, Proposition A.2, Part (3) — Finite-trace real-valued continuum spherical-shell lower bound**:
for ANY `0 ≤ σ ≤ Λ` (`0 < Λ`), ANY `α ≥ 0`, ANY bounded measurable compactly supported `0 ≤ φ`
(supported in `closedBall 0 L`, `L > 0`), and ANY Hilbert basis `b` of `L²(ℝ³; ℂ³)`, BOTH traces
`Tr((P_{σ,Λ} M_φ P_{σ,Λ})^{1/2})` and `Tr(√(K_{σ,Λ} + 2 Θ) - √K_{σ,Λ})` are automatically finite, and
`(√(2 α) / (6 π²)) (Λ³ - σ³) ‖φ‖₁ - Λ^{1/2} (2 α)^{1/4} Tr((P_{σ,Λ} M_φ P_{σ,Λ})^{1/2}) ≤ (1/2) Tr(√(K_{σ,Λ} + 2 Θ) - √K_{σ,Λ})`. -/
theorem paperI_proposition_A_2_continuum_lower {σ Λ α L M : ℝ}
    (hσ : 0 ≤ σ) (hσΛ : σ ≤ Λ) (hΛpos : 0 < Λ) (hα : 0 ≤ α) (hL : 0 < L) (hM_nn : 0 ≤ M)
    {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_supp : ∀ x, L < ‖x‖ → φ x = 0) (hφ_bdd : ∀ x, |φ x| ≤ M)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let Mφ := mulRealOpVec3 hφ_meas hM_nn hφ_bdd
    let P := bhShellProj σ Λ
    let K := bhKineticOp σ Λ
    let Θ := ((α : ℂ) • (P.comp ((Mφ.comp Mφ).comp P)))
    opTrace b (opSqrt (P.comp (Mφ.comp P))) ≠ ⊤ ∧
    opTrace b (opSqrt (K + (2 : ℂ) • Θ) - opSqrt K) ≠ ⊤ ∧
    (Real.sqrt (2 * α) / (6 * Real.pi ^ 2)) * (Λ ^ 3 - σ ^ 3) * (∫ x : Vec3, φ x)
      - Real.sqrt Λ * (2 * α) ^ (1 / 4 : ℝ) * (opTrace b (opSqrt (P.comp (Mφ.comp P)))).toReal
    ≤ (1 / 2 : ℝ) * (opTrace b (opSqrt (K + (2 : ℂ) • Θ) - opSqrt K)).toReal := by
  intro Mφ P K Θ
  have hφ_int : Integrable φ volume := by
    have hdom : Integrable (fun x : Vec3 =>
        M * (Metric.closedBall (0 : Vec3) L).indicator (fun _ => (1 : ℝ)) x) volume :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall).const_mul M
    refine hdom.mono' hφ_meas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Metric.closedBall (0 : Vec3) L
    · rw [Set.indicator_of_mem hx, mul_one]; exact hφ_bdd x
    · have hgt : L < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [hφ_supp x hgt, abs_zero, Set.indicator_of_notMem hx, mul_zero]
  obtain ⟨χ, L₁χ, L₂χ, Pχ, hχ_one, hχ_nn⟩ := exists_bump_coherentProfile hL
  let Mχ := coherentMulOp Pχ
  have hPχ_fin : opTrace b (opSqrt (P.comp ((Mχ.comp Mχ).comp P))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((opTrace_opSqrt_bhShellProj_le_bhBallProj hσ hσΛ b (coherentMulOp_adjoint Pχ)).trans
        (opTrace_opSqrt_bhBallProj_coherentProfile_le Pχ hΛpos le_rfl b))
  have hM_le : (((M : ℂ) • (Mχ.comp Mχ)) - Mφ).IsPositive := by
    rw [smul_coherentMulOp_sq_eq Pχ hM_nn]
    refine mulRealOpVec3_mono _ _ _ _ _ _ fun x => ?_
    dsimp only [Pi.mul_apply]
    by_cases hx : L < ‖x‖
    · rw [hφ_supp x hx]; exact mul_nonneg hM_nn (mul_nonneg (hχ_nn x) (hχ_nn x))
    · push Not at hx
      rw [hχ_one x hx, mul_one, mul_one]
      exact (le_abs_self (φ x)).trans (hφ_bdd x)
  have hM2_le : (((M ^ 2 : ℝ) : ℂ) • (Mχ.comp Mχ) - Mφ.comp Mφ).IsPositive := by
    rw [smul_coherentMulOp_sq_eq Pχ (sq_nonneg M)]
    change (mulRealOpVec3 _ _ _ - (mulRealOpVec3 hφ_meas hM_nn hφ_bdd).comp
      (mulRealOpVec3 hφ_meas hM_nn hφ_bdd)).IsPositive
    rw [mulRealOpVec3_comp]
    refine mulRealOpVec3_mono _ _ _ _ _ _ fun x => ?_
    dsimp only [Pi.mul_apply]
    by_cases hx : L < ‖x‖
    · rw [hφ_supp x hx, mul_zero]; exact mul_nonneg (sq_nonneg M) (mul_nonneg (hχ_nn x) (hχ_nn x))
    · push Not at hx
      rw [hχ_one x hx, mul_one, mul_one, sq]
      have hle : φ x ≤ M := (le_abs_self (φ x)).trans (hφ_bdd x)
      exact mul_le_mul hle hle (hφ_nn x) hM_nn
  have hLHS_nn : 0 ≤ (Real.sqrt (2 * α) / (6 * Real.pi ^ 2)) * (Λ ^ 3 - σ ^ 3) * ∫ x : Vec3, φ x := by
    have hdiff : 0 ≤ Λ ^ 3 - σ ^ 3 := sub_nonneg.2 (pow_le_pow_left₀ hσ hσΛ 3)
    have hint_nn : 0 ≤ ∫ x : Vec3, φ x := integral_nonneg hφ_nn
    positivity
  exact abstract_propA2_lower_fin_and_real b hM_nn hα hLHS_nn
    (bhShellProj_adjoint σ Λ) (mulRealOpVec3_isPositive hφ_meas hM_nn hφ_bdd hφ_nn)
    (mulRealOpVec3_adjoint hφ_meas hM_nn hφ_bdd) (coherentMulOp_adjoint Pχ)
    (bhKineticOp_isPositive σ Λ) hPχ_fin hM_le hM2_le
    (paperI_proposition_A_2_continuum_lower_ennreal hσ hσΛ hα hM_nn hφ_meas hφ_nn hφ_bdd hφ_int b)

end PropositionA2Part3

end PropositionA2Continuum

end PauliFierzUV.PaperI
