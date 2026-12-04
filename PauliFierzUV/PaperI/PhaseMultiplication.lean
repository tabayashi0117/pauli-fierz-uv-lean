import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule

/-!
# Paper I, Lemma 6.4 (`lem:phase`): Phase multiplication and Neumann block decomposition

Paper I is arXiv:2610.34122. This module formalizes Lemma 6.4 (`lem:phase`) on top of
`Foundations.Analysis.Sobolev.ChainRule` and `Foundations.Analysis.IMS.Localization`:
1. Restriction of `HasWeakGradOn` to open subsets, scaling, and the magnetic Neumann ground-state
   energy `neumannMagEnergy Q b` (`E_0^N(Q; b)`) with its Rayleigh quotient lower bound.
2. **Lemma 6.4(a)** (`paperI_lemma_6_4_phase_a`): for open `U ⊆ ℝ^d`, `ν ≥ 1`, `ψ ∈ H¹(U)`, and
   `u = F_ν ∘ ψ`, one has `|u| = |ψ|`, `u ∈ H¹(U)`, `|ψ| ∈ H¹(U)`, and the almost-everywhere
   and integral magnetic identities
   `|(∇ + i a) ψ|² = (1 - 1/ν²) |∇ |ψ||² + (1/ν²) |(∇ + i ν a) u|²`.
3. **Lemma 6.4(b)** (`paperI_lemma_6_4_phase_b`): for any finite family of pairwise disjoint open
   cubes `Q ⊆ U` and `lam ≥ 0`,
   `(lam / 2) ∫_U |(∇ + i a) ψ|² ≥ (1 - 1/ν²) (lam / 2) ∫_U |∇ |ψ||²`
   `  + (lam / (2 ν²)) ∑_Q E_0^N(Q; ν a) ∫_Q |ψ|²`.
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS

namespace PauliFierzUV.PaperI

/-! ### Part 1: Weak-gradient helpers and magnetic Neumann ground-state energy -/

section WeakGradHelpers

variable {d : ℕ}

/-- Explicit weak-gradient representative of `x ↦ |ψ(x)|` from `(ψ, g)`. -/
noncomputable def absWeakGrad (ψ : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
    if ψ x = 0 then (0 : ℂ) else ((⟪ψ x, g x i⟫_ℝ / ‖ψ x‖ : ℝ) : ℂ)

/-- Explicit weak-gradient representative of `x ↦ F_ν(ψ(x))` from `(ψ, g)`. -/
noncomputable def phaseWeakGrad (ν : ℕ) (ψ : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => phaseMapDeriv ν (ψ x) (g x i)

/-- Restriction of a weak gradient from `Ω` to a subset `Q ⊆ Ω`. -/
lemma hasWeakGradOn_mono {Q Ω : Set (Vec d)} (hsub : Q ⊆ Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g) :
    HasWeakGradOn Q u g := by
  refine ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    hu.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), fun φ hφ hc hsupp i => ?_⟩
  have hL_Q : ∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x
      = ∫ x : Vec d, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx_not_supp : x ∉ tsupport φ := fun hmem => hx (hsupp hmem)
    have hfd0 : fderiv ℝ φ x = 0 := by
      have hnot : x ∉ tsupport (fderiv ℝ φ) := fun hm => hx_not_supp (tsupport_fderiv_subset ℝ hm)
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hfd0]
  have hL_Ω : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x
      = ∫ x : Vec d, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx_not_supp : x ∉ tsupport φ := fun hmem => hx (hsub (hsupp hmem))
    have hfd0 : fderiv ℝ φ x = 0 := by
      have hnot : x ∉ tsupport (fderiv ℝ φ) := fun hm => hx_not_supp (tsupport_fderiv_subset ℝ hm)
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hfd0]
  have hR_Q : ∫ x in Q, (φ x : ℂ) * g x i = ∫ x : Vec d, (φ x : ℂ) * g x i := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hsupp hm))
    simp [hx0]
  have hR_Ω : ∫ x in Ω, (φ x : ℂ) * g x i = ∫ x : Vec d, (φ x : ℂ) * g x i := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hsub (hsupp hm)))
    simp [hx0]
  rw [hL_Q, ← hL_Ω, hR_Q, ← hR_Ω]
  exact hu.2.2 φ hφ hc (hsupp.trans hsub) i

/-- Scalar multiplication of a weak gradient by a complex constant `c`. -/
lemma hasWeakGradOn_const_mul {Ω : Set (Vec d)} (c : ℂ)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g) :
    HasWeakGradOn Ω (fun x => c * u x) (fun x => c • g x) := by
  refine ⟨hu.1.const_mul c, hu.2.1.const_smul c, fun φ hφ hc hsupp i => ?_⟩
  have h1 : (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (c * u x))
      = fun x => c * ((fderiv ℝ φ x (stdBasis i) : ℂ) * u x) := by
    funext x; ring
  have h2 : (fun x => (φ x : ℂ) * (c • g x) i)
      = fun x => c * ((φ x : ℂ) * g x i) := by
    funext x; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hu.2.2 φ hφ hc hsupp i]
  ring

lemma magGradSq_nonneg (a : Vec d → Vec d) (u : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) :
    0 ≤ magGradSq a u g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma magGradSq_const_mul (a : Vec d → Vec d) (c : ℂ)
    (u : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) :
    magGradSq a (fun y => c * u y) (fun y => c • g y) x = ‖c‖ ^ 2 * magGradSq a u g x := by
  unfold magGradSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : (c • g x) i + Complex.I * (a x i : ℂ) * (c * u x)
      = c * (g x i + Complex.I * (a x i : ℂ) * u x) := by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfac, norm_mul, mul_pow]

/-- Magnetic Neumann ground-state energy on `Q ⊆ ℝ^d` for vector potential `b : ℝ^d → ℝ^d`:
`E_0^N(Q; b) := inf { ∫_Q |(∇ + i b) v|² : v ∈ H¹(Q), ‖v‖_{L²(Q)} = 1 }`. -/
noncomputable def neumannMagEnergy (Q : Set (Vec d)) (b : Vec d → Vec d) : ℝ :=
  sInf { E : ℝ | ∃ (v : Vec d → ℂ) (gv : Vec d → VecC d),
    HasWeakGradOn Q v gv ∧
    (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
    Integrable (magGradSq b v gv) (volume.restrict Q) ∧
    E = ∫ x in Q, magGradSq b v gv x }

/-- Electron probability mass `m_Q(ψ) := ∫_Q |ψ|²` on a region `Q ⊆ ℝ^d`. -/
noncomputable def electronMass (Q : Set (Vec d)) (ψ : Vec d → ℂ) : ℝ :=
  ∫ x in Q, ‖ψ x‖ ^ 2

lemma neumannMagEnergy_nonneg (Q : Set (Vec d)) (b : Vec d → Vec d) :
    0 ≤ neumannMagEnergy Q b := by
  unfold neumannMagEnergy
  refine Real.sInf_nonneg ?_
  rintro E ⟨v, gv, _, _, _, rfl⟩
  exact setIntegral_nonneg_of_ae (Eventually.of_forall fun x => magGradSq_nonneg b v gv x)

lemma neumannMagEnergy_bddBelow (Q : Set (Vec d)) (b : Vec d → Vec d) :
    BddBelow { E : ℝ | ∃ (v : Vec d → ℂ) (gv : Vec d → VecC d),
      HasWeakGradOn Q v gv ∧
      (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
      Integrable (magGradSq b v gv) (volume.restrict Q) ∧
      E = ∫ x in Q, magGradSq b v gv x } := by
  refine ⟨0, ?_⟩
  rintro E ⟨v, gv, _, _, _, rfl⟩
  exact setIntegral_nonneg_of_ae (Eventually.of_forall fun x => magGradSq_nonneg b v gv x)

/-- Rayleigh quotient lower bound for `neumannMagEnergy`:
for every `v ∈ H¹(Q)` with integrable magnetic gradient energy,
`E_0^N(Q; b) * ∫_Q |v|² ≤ ∫_Q |(∇ + i b) v|²`. -/
theorem neumannMagEnergy_mul_le {Q : Set (Vec d)} {b : Vec d → Vec d}
    {v : Vec d → ℂ} {gv : Vec d → VecC d} (hv : HasWeakGradOn Q v gv)
    (hint : Integrable (magGradSq b v gv) (volume.restrict Q)) :
    neumannMagEnergy Q b * electronMass Q v ≤ ∫ x in Q, magGradSq b v gv x := by
  have hm_nn : 0 ≤ electronMass Q v :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun x => sq_nonneg _)
  by_cases hm0 : electronMass Q v = 0
  · rw [hm0, mul_zero]
    exact setIntegral_nonneg_of_ae (Eventually.of_forall fun x => magGradSq_nonneg b v gv x)
  · have hm_pos : 0 < electronMass Q v := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    set c : ℝ := (Real.sqrt (electronMass Q v))⁻¹
    have hc_pos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hm_pos)
    have hc_sq : c ^ 2 = (electronMass Q v)⁻¹ := by
      simp only [c, inv_pow, Real.sq_sqrt hm_pos.le]
    let v' : Vec d → ℂ := fun x => (c : ℂ) * v x
    let gv' : Vec d → VecC d := fun x => (c : ℂ) • gv x
    have hv' : HasWeakGradOn Q v' gv' := hasWeakGradOn_const_mul (c : ℂ) hv
    have hnorm' : ∫ x in Q, ‖v' x‖ ^ 2 = 1 := by
      have hpt : (fun x => ‖v' x‖ ^ 2) = fun x => c ^ 2 * ‖v x‖ ^ 2 := by
        funext x
        simp only [v', norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
      rw [hpt, integral_const_mul, hc_sq]
      exact inv_mul_cancel₀ hm_pos.ne'
    have hmag_eq : magGradSq b v' gv' = fun x => c ^ 2 * magGradSq b v gv x := by
      funext x
      rw [magGradSq_const_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hint' : Integrable (magGradSq b v' gv') (volume.restrict Q) := by
      rw [hmag_eq]
      exact hint.const_mul (c ^ 2)
    have hle : neumannMagEnergy Q b ≤ ∫ x in Q, magGradSq b v' gv' x :=
      csInf_le (neumannMagEnergy_bddBelow Q b) ⟨v', gv', hv', hnorm', hint', rfl⟩
    rw [hmag_eq, integral_const_mul, hc_sq] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hm_pos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hm_pos.ne'] at hmul

end WeakGradHelpers

/-! ### Part 2: Lemma 6.4 (`lem:phase` (a) & (b)) -/

section PhaseMultiplication

variable {d : ℕ}

/-- **Lemma 6.4(a) (`lem:phase`, pointwise a.e. magnetic identity)**:
Let `U ⊆ ℝ^d` be open, `a : ℝ^d → ℝ^d`, `ψ ∈ H¹(U)` with weak gradient `g`, and `ν ≥ 1`.
With `u := F_ν ∘ ψ`, `gu := phaseWeakGrad ν ψ g`, and `gabs := absWeakGrad ψ g`:
1. `‖u x‖ = ‖ψ x‖` everywhere;
2. `HasWeakGradOn U u gu` and `HasWeakGradOn U (‖ψ ·‖) gabs`;
3. Almost everywhere on `U`,
   `|(∇ + i a) ψ|² = (1 - 1/ν²) |∇ |ψ||² + (1/ν²) |(∇ + i ν a) u|²`. -/
theorem paperI_lemma_6_4_phase_a {U : Set (Vec d)} (hU : IsOpen U)
    (a : Vec d → Vec d) {ψ : Vec d → ℂ} {g : Vec d → VecC d}
    (hψ : HasWeakGradOn U ψ g) {ν : ℕ} (hν : 1 ≤ ν) :
    (∀ x, ‖phaseMap ν (ψ x)‖ = ‖ψ x‖) ∧
    HasWeakGradOn U (fun x => phaseMap ν (ψ x)) (phaseWeakGrad ν ψ g) ∧
    HasWeakGradOn U (fun x => (‖ψ x‖ : ℂ)) (absWeakGrad ψ g) ∧
    (∀ᵐ x ∂(volume.restrict U),
      magGradSq a ψ g x =
        (1 - ((ν : ℝ) ^ 2)⁻¹) * ‖absWeakGrad ψ g x‖ ^ 2 +
        ((ν : ℝ) ^ 2)⁻¹ * magGradSq (fun y => (ν : ℝ) • a y)
          (fun y => phaseMap ν (ψ y)) (phaseWeakGrad ν ψ g) x) := by
  refine ⟨fun x => norm_phaseMap hν (ψ x), HasWeakGradOn.phaseMap hU hψ hν,
    HasWeakGradOn.norm_abs hU hψ, ?_⟩
  filter_upwards [HasWeakGradOn.eq_zero_ae_on_zero_set hU hψ] with x hzero
  by_cases hψx : ψ x = 0
  · have hgx : g x = 0 := hzero hψx
    have hL : magGradSq a ψ g x = 0 := by
      unfold magGradSq
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hψx, hgx]
    have hR1 : ‖absWeakGrad ψ g x‖ ^ 2 = 0 := by
      have habs0 : absWeakGrad ψ g x = 0 := by
        ext i; simp [absWeakGrad, hψx, WithLp.equiv_symm_apply]
      simp [habs0]
    have hR2 : magGradSq (fun y => (ν : ℝ) • a y) (fun y => phaseMap ν (ψ y))
        (phaseWeakGrad ν ψ g) x = 0 := by
      unfold magGradSq
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [phaseWeakGrad, phaseMapDeriv, phaseMap, hψx, WithLp.equiv_symm_apply]
    rw [hL, hR1, hR2]; ring
  · -- Nonzero point `ψ x ≠ 0`: sum `phaseMap_magnetic_identity` over coordinates `i : Fin d`.
    have habs_sq : ‖absWeakGrad ψ g x‖ ^ 2 = ∑ i : Fin d, (⟪ψ x, g x i⟫_ℝ / ‖ψ x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [absWeakGrad, hψx, ↓reduceIte, WithLp.equiv_symm_apply, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [habs_sq]
    unfold magGradSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord := phaseMap_magnetic_identity hν hψx (g x i) (a x i)
    simpa [phaseWeakGrad, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul] using hcoord

/-- **Lemma 6.4(a), integrated form**:
If `magGradSq a ψ g` is integrable on open `U`, then `magGradSq (ν • a) u gu` is integrable on `U`
and the exact integrated identity holds:
`∫_U |(∇ + i a) ψ|² = (1 - 1/ν²) ∫_U |∇ |ψ||² + (1/ν²) ∫_U |(∇ + i ν a) u|²`. -/
theorem paperI_lemma_6_4_phase_a_integral {U : Set (Vec d)} (hU : IsOpen U)
    (a : Vec d → Vec d) {ψ : Vec d → ℂ} {g : Vec d → VecC d}
    (hψ : HasWeakGradOn U ψ g) {ν : ℕ} (hν : 1 ≤ ν)
    (hint : Integrable (magGradSq a ψ g) (volume.restrict U)) :
    Integrable (magGradSq (fun y => (ν : ℝ) • a y)
        (fun y => phaseMap ν (ψ y)) (phaseWeakGrad ν ψ g)) (volume.restrict U) ∧
    ∫ x in U, magGradSq a ψ g x =
      (1 - ((ν : ℝ) ^ 2)⁻¹) * (∫ x in U, ‖absWeakGrad ψ g x‖ ^ 2) +
      ((ν : ℝ) ^ 2)⁻¹ * ∫ x in U, magGradSq (fun y => (ν : ℝ) • a y)
        (fun y => phaseMap ν (ψ y)) (phaseWeakGrad ν ψ g) x := by
  obtain ⟨_, _, habs_wg, hae⟩ := paperI_lemma_6_4_phase_a hU a hψ hν
  have hnu_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hnu2_pos : (0 : ℝ) < (ν : ℝ) ^ 2 := sq_pos_of_pos hnu_pos
  have hint_abs : Integrable (fun x => ‖absWeakGrad ψ g x‖ ^ 2) (volume.restrict U) :=
    habs_wg.2.1.norm.integrable_sq
  have hsolve_ae :
      (fun x => (ν : ℝ) ^ 2 * (magGradSq a ψ g x - (1 - ((ν : ℝ) ^ 2)⁻¹) * ‖absWeakGrad ψ g x‖ ^ 2))
        =ᵐ[volume.restrict U]
      magGradSq (fun y => (ν : ℝ) • a y) (fun y => phaseMap ν (ψ y)) (phaseWeakGrad ν ψ g) := by
    filter_upwards [hae] with x hx
    rw [hx]
    field_simp [hnu2_pos.ne']
    ring
  have hint_u : Integrable (magGradSq (fun y => (ν : ℝ) • a y)
      (fun y => phaseMap ν (ψ y)) (phaseWeakGrad ν ψ g)) (volume.restrict U) :=
    ((hint.sub (hint_abs.const_mul (1 - ((ν : ℝ) ^ 2)⁻¹))).const_mul ((ν : ℝ) ^ 2)).congr hsolve_ae
  refine ⟨hint_u, ?_⟩
  rw [integral_congr_ae hae,
    integral_add (hint_abs.const_mul _) (hint_u.const_mul _),
    integral_const_mul, integral_const_mul]

/-- **Lemma 6.4(b) (`lem:phase`, disjoint-block Neumann lower bound)**:
Let `U ⊆ ℝ^d` be open, `P` a finite index set of pairwise disjoint open cubes `Q q ⊆ U`,
`lam ≥ 0`, `ν ≥ 1`, and `ψ ∈ H¹(U)` with weak gradient `g` and integrable magnetic energy.
Then
`(lam / 2) ∫_U |(∇ + i a) ψ|²`
`  ≥ (1 - 1/ν²) (lam / 2) ∫_U |∇ |ψ||² + (lam / (2 ν²)) ∑_{q ∈ P} E_0^N(Q q; ν a) m_{Q q}(ψ)`. -/
theorem paperI_lemma_6_4_phase_b {ι : Type*} {U : Set (Vec d)} (hU : IsOpen U)
    (P : Finset ι) (Q : ι → Set (Vec d))
    (hQ_open : ∀ q ∈ P, IsOpen (Q q))
    (hQ_sub : ∀ q ∈ P, Q q ⊆ U)
    (hQ_disj : Set.PairwiseDisjoint (P : Set ι) Q)
    {lam : ℝ} (hlam : 0 ≤ lam) (a : Vec d → Vec d)
    {ψ : Vec d → ℂ} {g : Vec d → VecC d}
    (hψ : HasWeakGradOn U ψ g) {ν : ℕ} (hν : 1 ≤ ν)
    (hint : Integrable (magGradSq a ψ g) (volume.restrict U)) :
    (1 - ((ν : ℝ) ^ 2)⁻¹) * ((lam / 2) * ∫ x in U, ‖absWeakGrad ψ g x‖ ^ 2)
      + (lam / (2 * (ν : ℝ) ^ 2)) *
          ∑ q ∈ P, neumannMagEnergy (Q q) (fun y => (ν : ℝ) • a y) * electronMass (Q q) ψ
    ≤ (lam / 2) * ∫ x in U, magGradSq a ψ g x := by
  obtain ⟨hnorm_u, hu_wg, _, _⟩ := paperI_lemma_6_4_phase_a hU a hψ hν
  obtain ⟨hint_u, hint_eq⟩ := paperI_lemma_6_4_phase_a_integral hU a hψ hν hint
  let u := fun y => phaseMap ν (ψ y)
  let gu := phaseWeakGrad ν ψ g
  let b := fun y => (ν : ℝ) • a y
  -- Step 1: On each open block `Q q ⊆ U`, apply the Rayleigh quotient lower bound to `u|_Q ∈ H¹(Q)`.
  have hblk : ∀ q ∈ P,
      neumannMagEnergy (Q q) b * electronMass (Q q) ψ
        ≤ ∫ x in Q q, magGradSq b u gu x := by
    intro q hq
    have hwg_q : HasWeakGradOn (Q q) u gu :=
      hasWeakGradOn_mono (hQ_sub q hq) hu_wg
    have hint_q : Integrable (magGradSq b u gu) (volume.restrict (Q q)) :=
      hint_u.mono_measure (Measure.restrict_mono (hQ_sub q hq) le_rfl)
    have hray := neumannMagEnergy_mul_le hwg_q hint_q
    have hmass_eq : electronMass (Q q) u = electronMass (Q q) ψ := by
      unfold electronMass
      refine setIntegral_congr_fun (hQ_open q hq).measurableSet fun x _ => ?_
      rw [hnorm_u x]
    rwa [hmass_eq] at hray
  -- Step 2: Sum over the pairwise disjoint blocks `Q q ⊆ U` and dominate by the integral on `U`.
  have hsum_blk :
      ∑ q ∈ P, neumannMagEnergy (Q q) b * electronMass (Q q) ψ
        ≤ ∑ q ∈ P, ∫ x in Q q, magGradSq b u gu x := Finset.sum_le_sum hblk
  have hsum_eq_biUnion :
      ∑ q ∈ P, ∫ x in Q q, magGradSq b u gu x
        = ∫ x in ⋃ q ∈ P, Q q, magGradSq b u gu x := by
    rw [integral_biUnion_finset P (fun q hq => (hQ_open q hq).measurableSet) hQ_disj
      (fun q hq => hint_u.mono_measure (Measure.restrict_mono (hQ_sub q hq) le_rfl))]
  have hbiUnion_le :
      ∫ x in ⋃ q ∈ P, Q q, magGradSq b u gu x ≤ ∫ x in U, magGradSq b u gu x := by
    have hsub_u : (⋃ q ∈ P, Q q) ⊆ U := Set.iUnion₂_subset hQ_sub
    exact setIntegral_mono_set hint_u
      (Eventually.of_forall fun x => magGradSq_nonneg b u gu x)
      (Eventually.of_forall fun x hx => hsub_u hx)
  have htotal : ∑ q ∈ P, neumannMagEnergy (Q q) b * electronMass (Q q) ψ
      ≤ ∫ x in U, magGradSq b u gu x :=
    hsum_blk.trans (hsum_eq_biUnion.le.trans hbiUnion_le)
  -- Step 3: Multiply by `lam / (2 ν²) ≥ 0` and substitute the exact integral identity from (a).
  have hnu_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hcoeff_nn : 0 ≤ lam / (2 * (ν : ℝ) ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left htotal hcoeff_nn
  rw [hint_eq]
  have hrew : (lam / 2) * ((1 - ((ν : ℝ) ^ 2)⁻¹) * (∫ x in U, ‖absWeakGrad ψ g x‖ ^ 2)
        + ((ν : ℝ) ^ 2)⁻¹ * ∫ x in U, magGradSq b u gu x)
      = (1 - ((ν : ℝ) ^ 2)⁻¹) * ((lam / 2) * ∫ x in U, ‖absWeakGrad ψ g x‖ ^ 2)
        + (lam / (2 * (ν : ℝ) ^ 2)) * ∫ x in U, magGradSq b u gu x := by
    field_simp [hnu_pos.ne']
  rw [hrew]
  linarith

/-- Disjointness vanishing lemma for Proposition 6.9(iii):
if `ψ` vanishes outside `U` and `Q ∩ U = ∅`, then `electronMass Q ψ = 0`. -/
lemma electronMass_eq_zero_of_disjoint {Q U : Set (Vec d)} {ψ : Vec d → ℂ}
    (hsupp : ∀ x, x ∉ U → ψ x = 0) (hdisj : Disjoint Q U) :
    electronMass Q ψ = 0 := by
  unfold electronMass
  have hzero : ∀ x ∈ Q, ‖ψ x‖ ^ 2 = 0 := fun x hx => by
    have hxU : x ∉ U := Set.disjoint_left.1 hdisj hx
    simp [hsupp x hxU]
  exact setIntegral_eq_zero_of_forall_eq_zero hzero

end PhaseMultiplication

end PauliFierzUV.PaperI
