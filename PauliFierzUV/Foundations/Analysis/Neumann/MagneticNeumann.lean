import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection

/-!
# Magnetic Neumann Quadratic Form and Ground-State Energy `E_0^N(Q; b)`

This module defines the magnetic Neumann quadratic form `magNeumannForm Q b v` and ground-state
energy `E0Neumann Q b` on domains `Q ⊆ ℝ³`, and proves their core analytical properties:

1. **Variational definitions & basic properties**:
   `magNeumannForm`, `E0Neumann`, nonnegativity (`E0Neumann_nonneg`), equivalence with the
   existential `HasWeakGradOn` formulation on open sets (`E0Neumann_eq_sInf_hasWeakGradOn`),
   Rayleigh quotient lower bound (`E0Neumann_mul_le`), a.e. invariance (`E0Neumann_congr_ae`),
   exact zero-field ground state (`E0Neumann_zero_eq_zero`), constant-trial upper bound
   (`E0Neumann_le_L2_div_vol`), and time-reversal invariance (`E0Neumann_neg`).
2. **`L³` integrability of the magnetic gradient energy on cubes**:
   using the algebraic Young inequality `3 a² c² ≤ 2 δ³ a³ + δ⁻⁶ c⁶` together with the 3D cube
   Sobolev embedding `H¹(Q) ↪ L⁶(Q)` (`sobolev_poincare_openCube`), every `v ∈ H¹(Q)` and
   `b ∈ L³(Q; ℝ³)` satisfy `Integrable (magGradSq b v gv) (volume.restrict Q)`
   (`integrable_magGradSq_of_memLp_three`, plus corollaries for `b ∈ L⁶(Q)` and bounded `b`).
3. **Magnetic phase factor `e^{i χ}` and `H¹` product rule on cubes**:
   for any real `χ ∈ H¹(Q)` with `∇χ ∈ L³(Q; ℝ³)` and any `v ∈ H¹(Q)`, both `e^{i χ}` and
   `e^{i χ} v` belong to `H¹(Q)` with exact weak gradients (`hasWeakGradOn_cexp_I`,
   `hasWeakGradOn_mul_of_bounded_memLp_three`, `hasWeakGradOn_cexp_I_mul`).
4. **Exact gauge invariance and magnetic diamagnetic lower bound on cubes**:
   `E0Neumann_gauge_invariant` (`a = a' + ∇χ` with `a, a', ∇χ ∈ L³(Q)` implies
   `E0Neumann Q a = E0Neumann Q a'`) and `diamagnetic_le_magNeumannForm`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Analysis.IMS

/-! ### Section 1: Magnetic Neumann Form `magNeumannForm` and Ground-State Energy `E0Neumann` -/

/-- Magnetic Neumann quadratic form `∫_Q |(∇ + i b) v|²` on `Q ⊆ ℝ³`. -/
def magNeumannForm (Q : Set Vec3) (b : Vec3 → Vec3) (v : Vec3 → ℂ) : ℝ :=
  ∫ x in Q, magGradSq b v (weakGradOn Q v) x

/-- Magnetic Neumann ground-state energy on `Q ⊆ ℝ³`:
`E_0^N(Q; b) := inf { ∫_Q |(∇ + i b) v|² : v ∈ H¹(Q), ∫_Q |v|² = 1 }`. -/
def E0Neumann (Q : Set Vec3) (b : Vec3 → Vec3) : ℝ :=
  sInf { E : ℝ | ∃ v : Vec3 → ℂ, InH1On Q v ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
    Integrable (magGradSq b v (weakGradOn Q v)) (volume.restrict Q) ∧
    E = magNeumannForm Q b v }

private lemma magGradSq_nonneg_aux {d : ℕ} (b : Vec d → Vec d) (v : Vec d → ℂ)
    (g : Vec d → VecC d) (x : Vec d) :
    0 ≤ magGradSq b v g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma magGradSq_const_mul_aux {d : ℕ} (b : Vec d → Vec d) (c : ℂ)
    (v : Vec d → ℂ) (g : Vec d → VecC d) (x : Vec d) :
    magGradSq b (fun y => c * v y) (fun y => c • g y) x = ‖c‖ ^ 2 * magGradSq b v g x := by
  unfold magGradSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : (c • g x) i + Complex.I * (b x i : ℂ) * (c * v x) =
      c * (g x i + Complex.I * (b x i : ℂ) * v x) := by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfac, norm_mul, mul_pow]

lemma magNeumannForm_nonneg (Q : Set Vec3) (b : Vec3 → Vec3) (v : Vec3 → ℂ) :
    0 ≤ magNeumannForm Q b v :=
  integral_nonneg fun x => magGradSq_nonneg_aux b v (weakGradOn Q v) x

lemma magGradSq_congr_ae {Q : Set Vec3} {b₁ b₂ : Vec3 → Vec3} {v₁ v₂ : Vec3 → ℂ}
    {g₁ g₂ : Vec3 → Vec3C}
    (hb : b₁ =ᵐ[volume.restrict Q] b₂) (hv : v₁ =ᵐ[volume.restrict Q] v₂)
    (hg : g₁ =ᵐ[volume.restrict Q] g₂) :
    magGradSq b₁ v₁ g₁ =ᵐ[volume.restrict Q] magGradSq b₂ v₂ g₂ := by
  filter_upwards [hb, hv, hg] with x hbx hvx hgx
  simp only [magGradSq, hbx, hvx, hgx]

lemma magNeumannForm_eq_of_hasWeakGradOn {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3)
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn Q v gv) :
    magNeumannForm Q b v = ∫ x in Q, magGradSq b v gv x := by
  unfold magNeumannForm
  exact integral_congr_ae (magGradSq_congr_ae EventuallyEq.rfl EventuallyEq.rfl (hv.weakGradOn_ae_eq hQ))

lemma E0Neumann_bddBelow (Q : Set Vec3) (b : Vec3 → Vec3) :
    BddBelow { E : ℝ | ∃ v : Vec3 → ℂ, InH1On Q v ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
      Integrable (magGradSq b v (weakGradOn Q v)) (volume.restrict Q) ∧
      E = magNeumannForm Q b v } := by
  refine ⟨0, ?_⟩
  rintro E ⟨v, -, -, -, rfl⟩
  exact magNeumannForm_nonneg Q b v

lemma E0Neumann_nonneg (Q : Set Vec3) (b : Vec3 → Vec3) :
    0 ≤ E0Neumann Q b := by
  unfold E0Neumann
  refine Real.sInf_nonneg ?_
  rintro E ⟨v, -, -, -, rfl⟩
  exact magNeumannForm_nonneg Q b v

/-- On any open set `Q ⊆ ℝ³`, `E0Neumann Q b` coincides identically with the `sInf` taken over
all pairs `(v, gv)` satisfying `HasWeakGradOn Q v gv`. -/
theorem E0Neumann_eq_sInf_hasWeakGradOn {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3) :
    E0Neumann Q b =
      sInf { E : ℝ | ∃ (v : Vec3 → ℂ) (gv : Vec3 → Vec3C),
        HasWeakGradOn Q v gv ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
        Integrable (magGradSq b v gv) (volume.restrict Q) ∧
        E = ∫ x in Q, magGradSq b v gv x } := by
  unfold E0Neumann
  congr 1
  ext E
  constructor
  · rintro ⟨v, hv, hnorm, hint, rfl⟩
    exact ⟨v, weakGradOn Q v, hv.hasWeakGradOn_weakGradOn, hnorm, hint, rfl⟩
  · rintro ⟨v, gv, hv, hnorm, hint, rfl⟩
    have hae := magGradSq_congr_ae (b₁ := b) (b₂ := b) (v₁ := v) (v₂ := v)
      EventuallyEq.rfl EventuallyEq.rfl (hv.weakGradOn_ae_eq hQ)
    refine ⟨v, hv.inH1On, hnorm, hint.congr hae.symm, ?_⟩
    rw [magNeumannForm_eq_of_hasWeakGradOn hQ b hv]

lemma E0Neumann_le_of_hasWeakGradOn {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3)
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn Q v gv)
    (hnorm : ∫ x in Q, ‖v x‖ ^ 2 = 1)
    (hint : Integrable (magGradSq b v gv) (volume.restrict Q)) :
    E0Neumann Q b ≤ ∫ x in Q, magGradSq b v gv x := by
  have hae := magGradSq_congr_ae (b₁ := b) (b₂ := b) (v₁ := v) (v₂ := v)
    EventuallyEq.rfl EventuallyEq.rfl (hv.weakGradOn_ae_eq hQ)
  have hmem : (∫ x in Q, magGradSq b v gv x) ∈
      { E : ℝ | ∃ u : Vec3 → ℂ, InH1On Q u ∧ (∫ x in Q, ‖u x‖ ^ 2 = 1) ∧
        Integrable (magGradSq b u (weakGradOn Q u)) (volume.restrict Q) ∧
        E = magNeumannForm Q b u } :=
    ⟨v, hv.inH1On, hnorm, hint.congr hae.symm, (magNeumannForm_eq_of_hasWeakGradOn hQ b hv).symm⟩
  exact csInf_le (E0Neumann_bddBelow Q b) hmem

/-- **Rayleigh Quotient Lower Bound for `E0Neumann`**:
for any open `Q ⊆ ℝ³`, `v ∈ H¹(Q)` with weak gradient `gv`, and `magGradSq b v gv ∈ L¹(Q)`,
`E0Neumann Q b * ∫_Q ‖v‖² ≤ ∫_Q |(∇ + i b) v|²`. -/
theorem E0Neumann_mul_le {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3)
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn Q v gv)
    (hint : Integrable (magGradSq b v gv) (volume.restrict Q)) :
    E0Neumann Q b * (∫ x in Q, ‖v x‖ ^ 2) ≤ ∫ x in Q, magGradSq b v gv x := by
  set m : ℝ := ∫ x in Q, ‖v x‖ ^ 2
  have hm_nn : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  by_cases hm0 : m = 0
  · rw [hm0, mul_zero]
    exact integral_nonneg fun x => magGradSq_nonneg_aux b v gv x
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    set c : ℝ := (Real.sqrt m)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)
    have hc_sq : c ^ 2 = m⁻¹ := by simp only [c, inv_pow, Real.sq_sqrt hm_pos.le]
    let v' : Vec3 → ℂ := fun x => (c : ℂ) * v x
    let gv' : Vec3 → Vec3C := fun x => (c : ℂ) • gv x
    have hv' : HasWeakGradOn Q v' gv' := hv.smul (c : ℂ)
    have hnorm' : ∫ x in Q, ‖v' x‖ ^ 2 = 1 := by
      have hpt : (fun x => ‖v' x‖ ^ 2) = fun x => c ^ 2 * ‖v x‖ ^ 2 := by
        ext x; simp only [v', norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
      rw [hpt, integral_const_mul, hc_sq]
      exact inv_mul_cancel₀ hm_pos.ne'
    have hmag_eq : magGradSq b v' gv' = fun x => c ^ 2 * magGradSq b v gv x := by
      ext x
      rw [magGradSq_const_mul_aux, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hint' : Integrable (magGradSq b v' gv') (volume.restrict Q) := by
      rw [hmag_eq]; exact hint.const_mul (c ^ 2)
    have hle := E0Neumann_le_of_hasWeakGradOn hQ b hv' hnorm' hint'
    rw [hmag_eq, integral_const_mul, hc_sq] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hm_pos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hm_pos.ne'] at hmul

/-- Almost-everywhere invariance of `E0Neumann` in the vector potential `b`. -/
theorem E0Neumann_congr_ae {Q : Set Vec3} {b₁ b₂ : Vec3 → Vec3}
    (hb : b₁ =ᵐ[volume.restrict Q] b₂) :
    E0Neumann Q b₁ = E0Neumann Q b₂ := by
  unfold E0Neumann
  congr 1
  ext E
  constructor <;> rintro ⟨v, hv, hnorm, hint, rfl⟩
  · have hae := magGradSq_congr_ae hb (v₁ := v) (v₂ := v) (g₁ := weakGradOn Q v)
      (g₂ := weakGradOn Q v) EventuallyEq.rfl EventuallyEq.rfl
    exact ⟨v, hv, hnorm, hint.congr hae, by unfold magNeumannForm; exact integral_congr_ae hae⟩
  · have hae := magGradSq_congr_ae hb.symm (v₁ := v) (v₂ := v) (g₁ := weakGradOn Q v)
      (g₂ := weakGradOn Q v) EventuallyEq.rfl EventuallyEq.rfl
    exact ⟨v, hv, hnorm, hint.congr hae, by unfold magNeumannForm; exact integral_congr_ae hae⟩

/-- Constant trial function upper bound on any open cube `Q = openCube c s` (`s > 0`):
`E0Neumann (openCube c s) b ≤ (s ^ 3)⁻¹ * ∫_Q ‖b x‖²`. -/
theorem E0Neumann_le_L2_div_vol {c : Vec3} {s : ℝ} (hs : 0 < s) {b : Vec3 → Vec3}
    (hb : MemLp b 2 (volume.restrict (openCube c s))) :
    E0Neumann (openCube c s) b ≤ (s ^ 3)⁻¹ * ∫ x in openCube c s, ‖b x‖ ^ 2 := by
  let Q := openCube c s
  have hvol : volume Q = ENNReal.ofReal (s ^ 3) := volume_openCube c hs.le
  have hfin : volume Q < ⊤ := volume_openCube_lt_top c s
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  set κ : ℝ := (Real.sqrt (s ^ 3))⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hs 3))
  have hκ_sq : κ ^ 2 = (s ^ 3)⁻¹ := by simp only [κ, inv_pow, Real.sq_sqrt (pow_pos hs 3).le]
  let v : Vec3 → ℂ := fun _ => (κ : ℂ)
  have hv : HasWeakGradOn Q v 0 := by
    have h0 := (HasWeakGradOn.zero Q).sub_const_of_volume_lt_top (isOpen_openCube c s) hfin (-(κ : ℂ))
    simpa only [Pi.zero_apply, zero_sub, neg_neg] using h0
  have hnorm : ∫ x in Q, ‖v x‖ ^ 2 = 1 := by
    have hpt : (fun x : Vec3 => ‖v x‖ ^ 2) = fun _ => κ ^ 2 := by
      ext x; simp only [v, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
    rw [hpt, setIntegral_const, smul_eq_mul, Measure.real, hvol,
      ENNReal.toReal_ofReal (pow_nonneg hs.le 3), hκ_sq, mul_inv_cancel₀ (pow_pos hs 3).ne']
  have hmag_eq : magGradSq b v 0 = fun x => κ ^ 2 * ‖b x‖ ^ 2 := by
    ext x
    unfold magGradSq
    rw [norm_sq_vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, Pi.zero_apply, PiLp.zero_apply, zero_add, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, abs_of_pos hκ_pos]
    ring
  have hint : Integrable (magGradSq b v 0) (volume.restrict Q) := by
    rw [hmag_eq]; exact hb.norm.integrable_sq.const_mul (κ ^ 2)
  have hle := E0Neumann_le_of_hasWeakGradOn (isOpen_openCube c s) b hv hnorm hint
  rwa [hmag_eq, integral_const_mul, hκ_sq] at hle

/-- Zero-field Neumann ground-state energy on any open cube vanishes: `E0Neumann (openCube c s) 0 = 0`. -/
theorem E0Neumann_zero_eq_zero {c : Vec3} {s : ℝ} (hs : 0 < s) :
    E0Neumann (openCube c s) 0 = 0 := by
  refine le_antisymm ?_ (E0Neumann_nonneg _ _)
  have hle := E0Neumann_le_L2_div_vol (c := c) hs (b := 0) MemLp.zero
  simpa using hle

/-- Complex conjugation preserves `HasWeakGradOn` with conjugated weak gradient. -/
private lemma hasWeakGradOn_conj_aux {d : ℕ} {Ω : Set (Vec d)}
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn Ω u g) :
    HasWeakGradOn Ω (fun x => starRingEnd ℂ (u x))
      (fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (g x i)) := by
  have h1 : MemLp (fun x => starRingEnd ℂ (u x)) 2 (volume.restrict Ω) :=
    h.1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  have h2 : MemLp (fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (g x i)) 2 (volume.restrict Ω) := by
    have hmeas : AEStronglyMeasurable (fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (g x i))
        (volume.restrict Ω) := by
      have hcont : Continuous (fun v : VecC d => WithLp.toLp 2 fun i : Fin d => starRingEnd ℂ (v i)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
          (continuous_pi fun i => Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) i).continuous)
      exact hcont.comp_aestronglyMeasurable h.2.1.aestronglyMeasurable
    refine h.2.1.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
    have hsq : ‖(WithLp.toLp 2 fun i : Fin d => starRingEnd ℂ (g x i))‖ ^ 2 = ‖g x‖ ^ 2 := by
      rw [norm_sq_vecC, norm_sq_vecC]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hn1 := norm_nonneg (WithLp.toLp 2 fun i : Fin d => starRingEnd ℂ (g x i))
    have hn2 := norm_nonneg (g x)
    nlinarith
  refine ⟨h1, h2, fun φ hφ hcs hsupp i => ?_⟩
  have hconj := congrArg (starRingEnd ℂ) (h.2.2 φ hφ hcs hsupp i)
  rw [← integral_conj, map_neg, ← integral_conj] at hconj
  have hL : (fun x => starRingEnd ℂ ((fderiv ℝ φ x (stdBasis i) : ℂ) * u x)) =
      fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * starRingEnd ℂ (u x) := by
    ext x; simp
  have hR : (fun x => starRingEnd ℂ ((φ x : ℂ) * g x i)) =
      fun x => (φ x : ℂ) * (WithLp.toLp 2 fun j => starRingEnd ℂ (g x j)) i := by
    ext x; simp
  rw [hL, hR] at hconj
  exact hconj

/-- Time-reversal invariance (complex conjugation symmetry): `E0Neumann Q (-b) = E0Neumann Q b`
for any open `Q ⊆ ℝ³`. -/
theorem E0Neumann_neg {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3) :
    E0Neumann Q (-b) = E0Neumann Q b := by
  rw [E0Neumann_eq_sInf_hasWeakGradOn hQ (-b), E0Neumann_eq_sInf_hasWeakGradOn hQ b]
  congr 1
  ext E
  have himp : ∀ a : Vec3 → Vec3,
      (∃ (v : Vec3 → ℂ) (gv : Vec3 → Vec3C), HasWeakGradOn Q v gv ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
        Integrable (magGradSq a v gv) (volume.restrict Q) ∧ E = ∫ x in Q, magGradSq a v gv x) →
      (∃ (v : Vec3 → ℂ) (gv : Vec3 → Vec3C), HasWeakGradOn Q v gv ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
        Integrable (magGradSq (-a) v gv) (volume.restrict Q) ∧ E = ∫ x in Q, magGradSq (-a) v gv x) := by
    rintro a ⟨v, gv, hv, hnorm, hint, rfl⟩
    let vc : Vec3 → ℂ := fun x => starRingEnd ℂ (v x)
    let gvc : Vec3 → Vec3C := fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (gv x i)
    have hmag : magGradSq (-a) vc gvc = magGradSq a v gv := by
      ext x
      unfold magGradSq
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconj : gvc x i + Complex.I * ((-a) x i : ℂ) * vc x =
          starRingEnd ℂ (gv x i + Complex.I * (a x i : ℂ) * v x) := by
        simp only [vc, gvc, Pi.neg_apply, PiLp.neg_apply, Complex.ofReal_neg, map_add, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hconj, Complex.norm_conj]
    refine ⟨vc, gvc, hasWeakGradOn_conj_aux hv, ?_, by rwa [hmag], by rw [hmag]⟩
    simpa only [vc, Complex.norm_conj] using hnorm
  exact ⟨fun h => by simpa using himp (-b) h, himp b⟩

/-! ### Section 2: `L³` Integrability of Magnetic Energy on Open Cubes -/

/-- Algebraic Young inequality for `L³ × L⁶ → L²`: `3 a² c² ≤ 2 a³ + c⁶` for `a ≥ 0`. -/
lemma three_mul_sq_mul_sq_le {a c : ℝ} (ha : 0 ≤ a) (_hc : 0 ≤ c) :
    3 * a ^ 2 * c ^ 2 ≤ 2 * a ^ 3 + c ^ 6 := by
  have hid : 2 * a ^ 3 + c ^ 6 - 3 * a ^ 2 * c ^ 2 = (a - c ^ 2) ^ 2 * (2 * a + c ^ 2) := by ring
  have hnn : 0 ≤ (a - c ^ 2) ^ 2 * (2 * a + c ^ 2) := by positivity
  linarith

/-- Scaled Young inequality for `L³ × L⁶ → L²`:
for `0 < δ`, `a ≥ 0`, `c ≥ 0`, `a² c² ≤ (2/3) δ³ a³ + (1/3) δ⁻⁶ c⁶`. -/
lemma sq_mul_sq_le_scaled_young {a c δ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hδ : 0 < δ) :
    a ^ 2 * c ^ 2 ≤ (2 / 3 : ℝ) * δ ^ 3 * a ^ 3 + (1 / 3 : ℝ) * δ⁻¹ ^ 6 * c ^ 6 := by
  have h1 := three_mul_sq_mul_sq_le (a := δ * a) (c := δ⁻¹ * c) (by positivity) (by positivity)
  have hL : 3 * (δ * a) ^ 2 * (δ⁻¹ * c) ^ 2 = 3 * a ^ 2 * c ^ 2 := by
    have hmul : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
    calc 3 * (δ * a) ^ 2 * (δ⁻¹ * c) ^ 2
        = 3 * (δ * δ⁻¹) ^ 2 * a ^ 2 * c ^ 2 := by ring
      _ = 3 * a ^ 2 * c ^ 2 := by rw [hmul]; ring
  rw [hL] at h1
  have hR : 2 * (δ * a) ^ 3 + (δ⁻¹ * c) ^ 6 = 2 * δ ^ 3 * a ^ 3 + δ⁻¹ ^ 6 * c ^ 6 := by ring
  rw [hR] at h1
  linarith

/-- If `f ∈ L³(Ω; E)` and `u ∈ L⁶(Ω; ℂ)`, then `x ↦ u x • f x` belongs to `L²(Ω; E)` with the
explicit scaled Young bound
`∫_Ω ‖u x • f x‖² ≤ (2/3) δ³ ∫_Ω ‖f x‖³ + (1/3) δ⁻⁶ ∫_Ω ‖u x‖⁶` for every `δ > 0`. -/
lemma memLp_two_smul_of_memLp_three_six {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set Vec3} {f : Vec3 → E} {u : Vec3 → ℂ}
    (hf : MemLp f 3 (volume.restrict Ω)) (hu : MemLp u 6 (volume.restrict Ω)) :
    MemLp (fun x => u x • f x) 2 (volume.restrict Ω) ∧
    ∀ {δ : ℝ}, 0 < δ →
      ∫ x in Ω, ‖u x • f x‖ ^ 2 ≤
        (2 / 3 : ℝ) * δ ^ 3 * (∫ x in Ω, ‖f x‖ ^ 3) +
        (1 / 3 : ℝ) * δ⁻¹ ^ 6 * (∫ x in Ω, ‖u x‖ ^ 6) := by
  have hf3 : Integrable (fun x => ‖f x‖ ^ 3) (volume.restrict Ω) := by
    have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hu6 : Integrable (fun x => ‖u x‖ ^ 6) (volume.restrict Ω) := by
    have h := hu.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hmeas : AEStronglyMeasurable (fun x => u x • f x) (volume.restrict Ω) :=
    hu.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hsq_int : Integrable (fun x => ‖u x • f x‖ ^ 2) (volume.restrict Ω) := by
    have hdom : Integrable (fun x => (2 / 3 : ℝ) * 1 ^ 3 * ‖f x‖ ^ 3 + (1 / 3 : ℝ) * 1⁻¹ ^ 6 * ‖u x‖ ^ 6)
        (volume.restrict Ω) :=
      (hf3.const_mul _).add (hu6.const_mul _)
    refine hdom.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, mul_comm (‖u x‖ ^ 2)]
    exact sq_mul_sq_le_scaled_young (norm_nonneg _) (norm_nonneg _) one_pos
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int, fun {δ} hδ => ?_⟩
  have hdom : Integrable (fun x => (2 / 3 : ℝ) * δ ^ 3 * ‖f x‖ ^ 3 + (1 / 3 : ℝ) * δ⁻¹ ^ 6 * ‖u x‖ ^ 6)
      (volume.restrict Ω) :=
    (hf3.const_mul _).add (hu6.const_mul _)
  have hle := integral_mono hsq_int hdom fun x => by
    rw [norm_smul, mul_pow, mul_comm (‖u x‖ ^ 2)]
    exact sq_mul_sq_le_scaled_young (norm_nonneg _) (norm_nonneg _) hδ
  rwa [integral_add (hf3.const_mul _) (hu6.const_mul _), integral_const_mul, integral_const_mul] at hle

/-- **Integrability of `magGradSq` on Open Cubes for `b ∈ L³(Q; ℝ³)`**:
for any `v ∈ H¹(openCube c s)` and `b ∈ L³(openCube c s; ℝ³)`, the magnetic gradient density
`magGradSq b v gv` is integrable on `openCube c s`. -/
theorem integrable_magGradSq_of_memLp_three {c : Vec3} {s : ℝ} (hs : 0 < s)
    {b : Vec3 → Vec3} (hb : MemLp b 3 (volume.restrict (openCube c s)))
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn (openCube c s) v gv) :
    Integrable (magGradSq b v gv) (volume.restrict (openCube c s)) := by
  let Q := openCube c s
  have hv6 : MemLp v 6 (volume.restrict Q) := (sobolev_poincare_openCube hs hv).1
  have hbv : MemLp (fun x => (Complex.I * v x) • vecToComplex 3 (b x)) 2 (volume.restrict Q) := by
    have hbC : MemLp (fun x => vecToComplex 3 (b x)) 3 (volume.restrict Q) :=
      (vecToComplex 3).toContinuousLinearMap.comp_memLp' hb
    exact (memLp_two_smul_of_memLp_three_six hbC (hv6.const_mul Complex.I)).1
  have hsum : MemLp (fun x => gv x + (Complex.I * v x) • vecToComplex 3 (b x)) 2 (volume.restrict Q) :=
    hv.2.1.add hbv
  have hnorm_eq : magGradSq b v gv = fun x => ‖gv x + (Complex.I * v x) • vecToComplex 3 (b x)‖ ^ 2 := by
    ext x
    rw [norm_sq_vecC]
    unfold magGradSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
    congr 2; ring
  rw [hnorm_eq]
  exact hsum.norm.integrable_sq

/-- Corollary: `b ∈ L⁶(openCube c s; ℝ³)` implies `magGradSq b v gv` is integrable on `openCube c s`. -/
theorem integrable_magGradSq_of_memLp_six {c : Vec3} {s : ℝ} (hs : 0 < s)
    {b : Vec3 → Vec3} (hb : MemLp b 6 (volume.restrict (openCube c s)))
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn (openCube c s) v gv) :
    Integrable (magGradSq b v gv) (volume.restrict (openCube c s)) := by
  have : IsFiniteMeasure (volume.restrict (openCube c s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top c s⟩
  exact integrable_magGradSq_of_memLp_three hs (hb.mono_exponent (by norm_num)) hv

/-- Corollary: bounded measurable `b` on any set `Q` implies `magGradSq b v gv` is integrable. -/
theorem integrable_magGradSq_of_bounded {Q : Set Vec3} {b : Vec3 → Vec3} {M : ℝ}
    (hb_meas : AEStronglyMeasurable b (volume.restrict Q))
    (hb_bd : ∀ᵐ x ∂(volume.restrict Q), ‖b x‖ ≤ M)
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn Q v gv) :
    Integrable (magGradSq b v gv) (volume.restrict Q) := by
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hbv : MemLp (fun x => (Complex.I * v x) • vecToComplex 3 (b x)) 2 (volume.restrict Q) := by
    have hmeas : AEStronglyMeasurable (fun x => (Complex.I * v x) • vecToComplex 3 (b x)) (volume.restrict Q) :=
      (hv.1.aestronglyMeasurable.const_mul Complex.I).smul
        ((vecToComplex 3).continuous.comp_aestronglyMeasurable hb_meas)
    refine (hv.1.norm.const_mul (max M 0)).mono' hmeas ?_
    filter_upwards [hb_bd] with x hx
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, LinearIsometry.norm_map, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (norm_nonneg _)
  have hsum := hv.2.1.add hbv
  have hnorm_eq : magGradSq b v gv = fun x => ‖gv x + (Complex.I * v x) • vecToComplex 3 (b x)‖ ^ 2 := by
    ext x
    rw [norm_sq_vecC]
    unfold magGradSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
    congr 2; ring
  rw [hnorm_eq]
  exact hsum.norm.integrable_sq

/-! ### Section 3: Magnetic Phase Factor `e^{i χ}` and `H¹` Product Rule on Open Cubes -/

private def phaseExpShift (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (z.re : ℂ)) - 1

private lemma hasFDerivAt_phaseExpShift (z : ℂ) :
    HasFDerivAt phaseExpShift
      ((Complex.I * Complex.exp (Complex.I * (z.re : ℂ))) •
        (Complex.ofRealCLM.comp Complex.reCLM)) z := by
  have hlin : HasFDerivAt (fun w : ℂ => Complex.I * (w.re : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp Complex.reCLM)) z := by
    have h1 : HasFDerivAt (fun w : ℂ => (w.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM) z :=
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
    exact h1.const_mul Complex.I
  have hexp : HasFDerivAt (fun w : ℂ => Complex.exp (Complex.I * (w.re : ℂ)))
      ((Complex.exp (Complex.I * (z.re : ℂ))) • (Complex.I • (Complex.ofRealCLM.comp Complex.reCLM))) z := by
    have hce := (Complex.hasDerivAt_exp (Complex.I * (z.re : ℂ))).hasFDerivAt.restrictScalars ℝ
    have hc : HasFDerivAt (fun w : ℂ => Complex.exp (Complex.I * (w.re : ℂ))) _ z := hce.comp z hlin
    convert hc using 1
    ext h
    change Complex.exp (Complex.I * (z.re : ℂ)) * (Complex.I * (h.re : ℂ)) =
      (Complex.I * (h.re : ℂ)) * Complex.exp (Complex.I * (z.re : ℂ))
    ring
  have hsub : HasFDerivAt phaseExpShift _ z := hexp.sub_const (1 : ℂ)
  convert hsub using 1
  ext h
  change (Complex.I * Complex.exp (Complex.I * (z.re : ℂ))) * (h.re : ℂ) =
    Complex.exp (Complex.I * (z.re : ℂ)) * (Complex.I * (h.re : ℂ))
  ring

private lemma contDiff_phaseExpShift : ContDiff ℝ 1 phaseExpShift := by
  unfold phaseExpShift
  have hre : ContDiff ℝ 1 (fun z : ℂ => (z.re : ℂ)) :=
    (Complex.ofRealCLM.comp Complex.reCLM).contDiff
  have hmul : ContDiff ℝ 1 (fun z : ℂ => Complex.I * (z.re : ℂ)) :=
    contDiff_const.mul hre
  have hexpC : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
  exact ((hexpC.restrict_scalars ℝ).comp hmul).sub contDiff_const

private lemma norm_fderiv_phaseExpShift_le (z : ℂ) :
    ‖fderiv ℝ phaseExpShift z‖ ≤ 1 := by
  rw [(hasFDerivAt_phaseExpShift z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm h

/-- **Unit-Modulus Phase Factor in `H¹(Q)`**:
for any real-valued `χ ∈ H¹(openCube c s)` with weak gradient `vecToComplex 3 ∘ gχ`,
the phase factor `x ↦ exp(i χ(x))` belongs to `H¹(openCube c s)` with exact weak gradient
`x ↦ (i exp(i χ(x))) • vecToComplex 3 (gχ x)`. -/
theorem hasWeakGradOn_cexp_I {c : Vec3} {s : ℝ} (_hs : 0 < s)
    {χ : Vec3 → ℝ} {gχ : Vec3 → Vec3}
    (hχ : HasWeakGradOn (openCube c s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x))) :
    HasWeakGradOn (openCube c s)
      (fun x => Complex.exp (Complex.I * (χ x : ℂ)))
      (fun x => (Complex.I * Complex.exp (Complex.I * (χ x : ℂ))) • vecToComplex 3 (gχ x)) := by
  let Q := openCube c s
  have hF0 : phaseExpShift 0 = 0 := by simp [phaseExpShift]
  have hshift := HasWeakGradOn.comp_contDiff_lipschitz (isOpen_openCube c s) hχ
    contDiff_phaseExpShift hF0 zero_le_one norm_fderiv_phaseExpShift_le
  have hadd1 := hshift.sub_const_of_volume_lt_top (isOpen_openCube c s) (volume_openCube_lt_top c s) (-1)
  have hu_eq : (fun x => phaseExpShift (χ x : ℂ) - (-1)) =
      fun x => Complex.exp (Complex.I * (χ x : ℂ)) := by
    ext x; simp [phaseExpShift]
  have hg_eq : (fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
        fderiv ℝ phaseExpShift (χ x : ℂ) (vecToComplex 3 (gχ x) i)) =
      fun x => (Complex.I * Complex.exp (Complex.I * (χ x : ℂ))) • vecToComplex 3 (gχ x) := by
    ext x i
    rw [(hasFDerivAt_phaseExpShift (χ x : ℂ)).fderiv]
    simp only [WithLp.equiv_symm_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re, vecToComplex_apply,
      PiLp.smul_apply, smul_eq_mul]
  rw [hu_eq, hg_eq] at hadd1
  exact hadd1

/-- **Smooth-by-`H¹` Product Rule on Any Set `Ω`**:
if `HasWeakGradOn Ω w gw` and `ψ ∈ C^∞(ℝ³; ℂ)`, then for every real test function
`φ ∈ C_c^∞(Ω)` and every coordinate `i : Fin 3`,
`∫_Ω (∂_i φ) (w ψ) = -∫_Ω φ (ψ gw_i + w ∂_i ψ)`. -/
private lemma weakGrad_mul_smooth_test {Ω : Set Vec3}
    {w : Vec3 → ℂ} {gw : Vec3 → Vec3C} (hw : HasWeakGradOn Ω w gw)
    {ψ : Vec3 → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ω)
    (i : Fin 3) :
    ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x) =
      -∫ x in Ω, (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i) := by
  -- Real case: `η : Vec3 → ℝ` smooth, apply `hw.2.2` to `φ * η`.
  have hreal : ∀ (η : Vec3 → ℝ), ContDiff ℝ ∞ η →
      ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (η x : ℂ)) =
        -∫ x in Ω, (φ x : ℂ) * ((η x : ℂ) * gw x i + w x * (fderiv ℝ η x (stdBasis i) : ℂ)) := by
    intro η hη
    have hprod_cd : ContDiff ℝ ∞ (fun x => φ x * η x) := hφ.mul hη
    have hprod_cs : HasCompactSupport (fun x => φ x * η x) := hφ_cs.mul_right
    have hprod_supp : tsupport (fun x => φ x * η x) ⊆ Ω :=
      (closure_mono (Function.support_mul_subset_left φ η)).trans hφ_supp
    have htest := hw.2.2 (fun x => φ x * η x) hprod_cd hprod_cs hprod_supp i
    have hfd_prod : ∀ x : Vec3,
        fderiv ℝ (fun y => φ y * η y) x (stdBasis i) =
          fderiv ℝ φ x (stdBasis i) * η x + φ x * fderiv ℝ η x (stdBasis i) := fun x => by
      have h1 := ((hφ.differentiable (by simp) x).hasFDerivAt.mul
        (hη.differentiable (by simp) x).hasFDerivAt).fderiv
      have h2 := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) h1
      simp only [add_apply, smul_apply, smul_eq_mul] at h2
      change fderiv ℝ (φ * η) x (stdBasis i) = _
      rw [h2]; ring
    have hL1_int : Integrable (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (η x : ℂ)))
        (volume.restrict Ω) := by
      have hcont : Continuous (fun x => fderiv ℝ φ x (stdBasis i) * η x) :=
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hη.continuous
      have hcs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i) * η x) :=
        ((hφ_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) (by simp)).mul_right
      exact (integrable_contDiff_mul_memLp hw.1 hcont hcs).congr (Eventually.of_forall fun x => by
        push_cast; ring)
    have hL2_int : Integrable (fun x => (φ x : ℂ) * (w x * (fderiv ℝ η x (stdBasis i) : ℂ)))
        (volume.restrict Ω) := by
      have hcont : Continuous (fun x => φ x * fderiv ℝ η x (stdBasis i)) :=
        hφ.continuous.mul ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs : HasCompactSupport (fun x => φ x * fderiv ℝ η x (stdBasis i)) := hφ_cs.mul_right
      exact (integrable_contDiff_mul_memLp hw.1 hcont hcs).congr (Eventually.of_forall fun x => by
        push_cast; ring)
    have hR1_int : Integrable (fun x => (φ x : ℂ) * ((η x : ℂ) * gw x i)) (volume.restrict Ω) := by
      have hcont : Continuous (fun x => φ x * η x) := hφ.continuous.mul hη.continuous
      have hcs : HasCompactSupport (fun x => φ x * η x) := hφ_cs.mul_right
      exact (integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hw.2.1 i) hcont hcs).congr
        (Eventually.of_forall fun x => by push_cast; ring)
    have hL_split : ∫ x in Ω, (fderiv ℝ (fun y => φ y * η y) x (stdBasis i) : ℂ) * w x =
        (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (η x : ℂ))) +
        ∫ x in Ω, (φ x : ℂ) * (w x * (fderiv ℝ η x (stdBasis i) : ℂ)) := by
      have heq : (fun x => (fderiv ℝ (fun y => φ y * η y) x (stdBasis i) : ℂ) * w x) =
          fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (η x : ℂ)) +
            (φ x : ℂ) * (w x * (fderiv ℝ η x (stdBasis i) : ℂ)) := by
        ext x; rw [hfd_prod x]; push_cast; ring
      rw [heq, integral_add hL1_int hL2_int]
    have hR_split : ∫ x in Ω, (φ x : ℂ) * ((η x : ℂ) * gw x i + w x * (fderiv ℝ η x (stdBasis i) : ℂ)) =
        (∫ x in Ω, ((φ x * η x : ℝ) : ℂ) * gw x i) +
        ∫ x in Ω, (φ x : ℂ) * (w x * (fderiv ℝ η x (stdBasis i) : ℂ)) := by
      have heq : (fun x => (φ x : ℂ) * ((η x : ℂ) * gw x i + w x * (fderiv ℝ η x (stdBasis i) : ℂ))) =
          fun x => (φ x : ℂ) * ((η x : ℂ) * gw x i) +
            (φ x : ℂ) * (w x * (fderiv ℝ η x (stdBasis i) : ℂ)) := by
        ext x; ring
      rw [heq, integral_add hR1_int hL2_int]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => by push_cast; ring)
    rw [hL_split] at htest
    rw [hR_split]
    linear_combination htest
  -- Combine real and imaginary parts of `ψ`.
  let ψR : Vec3 → ℝ := fun x => (ψ x).re
  let ψI : Vec3 → ℝ := fun x => (ψ x).im
  have hψR_cd : ContDiff ℝ ∞ ψR := Complex.reCLM.contDiff.comp hψ
  have hψI_cd : ContDiff ℝ ∞ ψI := Complex.imCLM.contDiff.comp hψ
  have h1 := hreal ψR hψR_cd
  have h2 := hreal ψI hψI_cd
  have hval : ∀ x : Vec3, ψ x = (ψR x : ℂ) + Complex.I * (ψI x : ℂ) := fun x => by
    dsimp only [ψR, ψI]; rw [mul_comm Complex.I, Complex.re_add_im]
  have hgrad : ∀ x : Vec3, gradCComplex ψ x i =
      (fderiv ℝ ψR x (stdBasis i) : ℂ) + Complex.I * (fderiv ℝ ψI x (stdBasis i) : ℂ) := fun x => by
    have hdiff := (hψ.differentiable (by simp) x).hasFDerivAt
    have hr : fderiv ℝ ψR x (stdBasis i) = (fderiv ℝ ψ x (stdBasis i)).re :=
      congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) (Complex.reCLM.hasFDerivAt.comp x hdiff).fderiv
    have hi : fderiv ℝ ψI x (stdBasis i) = (fderiv ℝ ψ x (stdBasis i)).im :=
      congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) (Complex.imCLM.hasFDerivAt.comp x hdiff).fderiv
    rw [gradCComplex_apply, hr, hi, mul_comm Complex.I, Complex.re_add_im]
  have hL_int : ∀ (η : Vec3 → ℝ), ContDiff ℝ ∞ η →
      Integrable (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (η x : ℂ))) (volume.restrict Ω) :=
    fun η hη =>
      (integrable_contDiff_mul_memLp hw.1
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hη.continuous)
        (((hφ_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) (by simp)).mul_right)).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Complex.ofReal_mul]; ring)
  have hR_int : ∀ (η : Vec3 → ℝ), ContDiff ℝ ∞ η →
      Integrable (fun x => (φ x : ℂ) * ((η x : ℂ) * gw x i + w x * (fderiv ℝ η x (stdBasis i) : ℂ)))
        (volume.restrict Ω) := fun η hη => by
    have ha : Integrable (fun x => (φ x : ℂ) * ((η x : ℂ) * gw x i)) (volume.restrict Ω) :=
      (integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hw.2.1 i)
        (hφ.continuous.mul hη.continuous) hφ_cs.mul_right).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Complex.ofReal_mul]; ring)
    have hb : Integrable (fun x => (φ x : ℂ) * (w x * (fderiv ℝ η x (stdBasis i) : ℂ))) (volume.restrict Ω) :=
      (integrable_contDiff_mul_memLp hw.1
        (hφ.continuous.mul ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)) hφ_cs.mul_right).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Complex.ofReal_mul]; ring)
    exact (ha.add hb).congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
  have hL_eq : (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)) =
      fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (ψR x : ℂ)) +
        Complex.I * ((fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * (ψI x : ℂ))) := by
    ext x; rw [hval x]; ring
  have hR_eq : (fun x => (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)) =
      fun x => (φ x : ℂ) * ((ψR x : ℂ) * gw x i + w x * (fderiv ℝ ψR x (stdBasis i) : ℂ)) +
        Complex.I * ((φ x : ℂ) * ((ψI x : ℂ) * gw x i + w x * (fderiv ℝ ψI x (stdBasis i) : ℂ))) := by
    ext x; rw [hval x, hgrad x]; ring
  rw [hL_eq, hR_eq,
    integral_add (hL_int ψR hψR_cd) ((hL_int ψI hψI_cd).const_mul Complex.I),
    integral_add (hR_int ψR hψR_cd) ((hR_int ψI hψI_cd).const_mul Complex.I),
    integral_const_mul, integral_const_mul, h1, h2]
  ring

/-- **Product Rule on Open Cubes (`L^∞ ∩ W^{1,3} × H¹ → H¹`)**:
if `HasWeakGradOn (openCube c s) w gw`, `‖w x‖ ≤ 1` everywhere, `gw ∈ L³(openCube c s)`,
and `HasWeakGradOn (openCube c s) v gv`, then `w * v ∈ H¹(openCube c s)` with weak gradient
`v • gw + w • gv`. -/
theorem hasWeakGradOn_mul_of_bounded_memLp_three {c : Vec3} {s : ℝ} (hs : 0 < s)
    {w : Vec3 → ℂ} {gw : Vec3 → Vec3C} (hw : HasWeakGradOn (openCube c s) w gw)
    (hw_bd : ∀ x : Vec3, ‖w x‖ ≤ 1)
    (hgw3 : MemLp gw 3 (volume.restrict (openCube c s)))
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn (openCube c s) v gv) :
    HasWeakGradOn (openCube c s) (fun x => w x * v x) (fun x => v x • gw x + w x • gv x) := by
  let Q := openCube c s
  have hvol : volume Q = ENNReal.ofReal (s ^ 3) := volume_openCube c hs.le
  have hfin : volume Q < ⊤ := volume_openCube_lt_top c s
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hv6 : MemLp v 6 (volume.restrict Q) := (sobolev_poincare_openCube hs hv).1
  have hmem_wv : MemLp (fun x => w x * v x) 2 (volume.restrict Q) := by
    refine hv.1.norm.mono' (hw.1.aestronglyMeasurable.mul hv.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    calc ‖w x‖ * ‖v x‖ ≤ 1 * ‖v x‖ := mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
  have hmem_vgw : MemLp (fun x => v x • gw x) 2 (volume.restrict Q) :=
    (memLp_two_smul_of_memLp_three_six hgw3 hv6).1
  have hmem_wgv : MemLp (fun x => w x • gv x) 2 (volume.restrict Q) := by
    refine hv.2.1.norm.mono' (hw.1.aestronglyMeasurable.smul hv.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    calc ‖w x‖ * ‖gv x‖ ≤ 1 * ‖gv x‖ := mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
      _ = ‖gv x‖ := one_mul _
  have hmem_g : MemLp (fun x => v x • gw x + w x • gv x) 2 (volume.restrict Q) :=
    hmem_vgw.add hmem_wgv
  refine ⟨hmem_wv, hmem_g, fun φ hφ hφ_cs hφ_supp i => ?_⟩
  -- Prove `‖LHS - (-RHS)‖ < ε` for every `ε > 0` by approximating `v` by `ψ ∈ C_c^∞(ℝ³; ℂ)`.
  suffices hzero : ∀ ε : ℝ, 0 < ε →
      ‖(∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) +
        ∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i)‖ < ε by
    have hsum0 : (∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) +
        ∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i) = 0 := by
      by_contra hne
      linarith [hzero _ (norm_pos_iff.mpr hne)]
    have heq_coord : (fun x => (φ x : ℂ) * (v x • gw x + w x • gv x) i) =
        fun x => (φ x : ℂ) * (v x * gw x i + w x * gv x i) := by
      ext x; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [heq_coord]
    exact eq_neg_of_add_eq_zero_left hsum0
  intro ε hε
  -- Uniform bound `M ≥ 1` on `|φ|` and `|∂_i φ|`
  have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  obtain ⟨M1, hM1⟩ := hφ.continuous.bounded_above_of_compact_support hφ_cs
  obtain ⟨M2, hM2⟩ := hdφ_cont.bounded_above_of_compact_support hdφ_cs
  let M : ℝ := max (max M1 M2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le : ∀ x : Vec3, ‖(φ x : ℂ)‖ ≤ M := fun x => by
    rw [Complex.norm_real]
    exact (hM1 x).trans ((le_max_left M1 M2).trans (le_max_left _ 1))
  have hdφ_le : ∀ x : Vec3, ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ ≤ M := fun x => by
    rw [Complex.norm_real]
    exact (hM2 x).trans ((le_max_right M1 M2).trans (le_max_left _ 1))
  let V : ℝ := s ^ 3
  have hV_pos : 0 < V := pow_pos hs 3
  have hvolQ : volume.real Q = V := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hV_pos.le]
  -- Cauchy–Schwarz on `Q` for nonnegative `L²(Q)` functions: `∫_Q f ≤ √V * √(∫_Q f²)`
  have hCS_Q : ∀ {f : Vec3 → ℝ}, MemLp f 2 (volume.restrict Q) → (∀ x, 0 ≤ f x) →
      ∫ x in Q, f x ≤ Real.sqrt V * Real.sqrt (∫ x in Q, f x ^ 2) := by
    intro f hf2 hf_nn
    have hf1 : Integrable f (volume.restrict Q) := memLp_one_iff_integrable.mp (hf2.mono_exponent one_le_two)
    have hf_sq : Integrable (fun x => f x ^ 2) (volume.restrict Q) := by
      simpa only [Real.norm_of_nonneg (hf_nn _)] using hf2.norm.integrable_sq
    let I1 := ∫ x in Q, f x
    let I2 := ∫ x in Q, f x ^ 2
    have hq : 0 ≤ ∫ x in Q, (V * f x - I1) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hexp : ∫ x in Q, (V * f x - I1) ^ 2 = V ^ 2 * I2 - V * I1 ^ 2 := by
      have heq : (fun x => (V * f x - I1) ^ 2) = fun x => (V ^ 2 * f x ^ 2 - 2 * V * I1 * f x) + I1 ^ 2 := by
        ext x; ring
      have hsub_int : Integrable (fun x => V ^ 2 * f x ^ 2 - 2 * V * I1 * f x) (volume.restrict Q) :=
        (hf_sq.const_mul (V ^ 2)).sub (hf1.const_mul (2 * V * I1))
      have hconst_int : Integrable (fun _ : Vec3 => I1 ^ 2) (volume.restrict Q) :=
        integrableOn_const (C := I1 ^ 2) (hs := hfin.ne)
      rw [heq, integral_add hsub_int hconst_int,
        integral_sub (hf_sq.const_mul (V ^ 2)) (hf1.const_mul (2 * V * I1)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, hvolQ]
      dsimp only [I1, I2]; ring
    rw [hexp] at hq
    have hsq : I1 ^ 2 ≤ V * I2 := by nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    have hI1_nn : 0 ≤ I1 := integral_nonneg hf_nn
    rwa [Real.sqrt_sq hI1_nn, Real.sqrt_mul hV_pos.le] at hrt
  -- Choose Young parameter `δ > 0` and approximation accuracy `η > 0`.
  let Igw3 : ℝ := ∫ x in Q, ‖gw x‖ ^ 3
  have hIgw3_nn : 0 ≤ Igw3 := integral_nonneg fun _ => by positivity
  let target : ℝ := ε / (6 * M * Real.sqrt V)
  have htarget_pos : 0 < target := div_pos hε (by positivity)
  let δ : ℝ := min 1 (target ^ 2 / (2 * (Igw3 + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (sq_pos_of_pos htarget_pos) (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_term : (2 / 3 : ℝ) * δ ^ 3 * Igw3 < target ^ 2 / 2 := by
    have hδ3 : δ ^ 3 ≤ δ := by
      have : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hδ_bd : δ ≤ target ^ 2 / (2 * (Igw3 + 1)) := min_le_right _ _
    have h1 : δ * Igw3 ≤ (target ^ 2 / (2 * (Igw3 + 1))) * Igw3 :=
      mul_le_mul_of_nonneg_right hδ_bd hIgw3_nn
    have h2 : (target ^ 2 / (2 * (Igw3 + 1))) * Igw3 < target ^ 2 / 2 := by
      have hfrac : Igw3 / (Igw3 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc (target ^ 2 / (2 * (Igw3 + 1))) * Igw3
          = (target ^ 2 / 2) * (Igw3 / (Igw3 + 1)) := by field_simp
        _ < (target ^ 2 / 2) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
        _ = target ^ 2 / 2 := mul_one _
    have h3 : (2 / 3 : ℝ) * δ ^ 3 * Igw3 ≤ δ * Igw3 := by nlinarith
    linarith
  let K : ℝ := cubeSobolevPoincareConst + s⁻¹
  have hK_pos : 0 < K := add_pos cubeSobolevPoincareConst_pos (inv_pos.mpr hs)
  let η : ℝ := min (target ^ 2) ((target ^ 2 / (2 * (δ⁻¹ ^ 6 * K ^ 6 + 1))) ^ ((1 : ℝ) / 3))
  have hη_pos : 0 < η := lt_min (sq_pos_of_pos htarget_pos)
    (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos htarget_pos) (by positivity)) _)
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_L2, hψ_G2⟩ := exists_contDiff_approx_H1_openCubeD (c := c) hs hv hη_pos
  have hψ_wg : HasWeakGradOn Q ψ (gradCComplex ψ) :=
    HasWeakGradOn.of_contDiff_hasCompactSupport (hψ_cd.of_le (by simp)) hψ_cs
  have hdiff_wg : HasWeakGradOn Q (fun x => ψ x - v x) (fun x => gradCComplex ψ x - gv x) :=
    hψ_wg.sub hv
  -- Bound `∫_Q ‖ψ - v‖⁶` from `L6_le_openCube`
  have hdiff_L6_mem : MemLp (fun x => ψ x - v x) 6 (volume.restrict Q) :=
    (sobolev_poincare_openCube hs hdiff_wg).1
  have hdiff_L6_bd : ∫ x in Q, ‖ψ x - v x‖ ^ 6 ≤ K ^ 6 * η ^ 3 := by
    have h6 := L6_le_openCube hs hdiff_wg
    have hrt1 : Real.sqrt (∫ x in Q, ‖gradCComplex ψ x - gv x‖ ^ 2) ≤ Real.sqrt η :=
      Real.sqrt_le_sqrt hψ_G2.le
    have hrt2 : Real.sqrt (∫ x in Q, ‖ψ x - v x‖ ^ 2) ≤ Real.sqrt η :=
      Real.sqrt_le_sqrt hψ_L2.le
    have hcomb : (∫ x in Q, ‖ψ x - v x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤ K * Real.sqrt η := by
      calc (∫ x in Q, ‖ψ x - v x‖ ^ 6) ^ ((1 : ℝ) / 6)
          ≤ cubeSobolevPoincareConst * Real.sqrt (∫ x in Q, ‖gradCComplex ψ x - gv x‖ ^ 2) +
            s⁻¹ * Real.sqrt (∫ x in Q, ‖ψ x - v x‖ ^ 2) := h6
        _ ≤ cubeSobolevPoincareConst * Real.sqrt η + s⁻¹ * Real.sqrt η :=
            add_le_add (mul_le_mul_of_nonneg_left hrt1 cubeSobolevPoincareConst_pos.le)
              (mul_le_mul_of_nonneg_left hrt2 (inv_nonneg.mpr hs.le))
        _ = K * Real.sqrt η := by dsimp only [K]; ring
    have hnn : 0 ≤ ∫ x in Q, ‖ψ x - v x‖ ^ 6 := integral_nonneg fun _ => by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hcomb (by norm_num : (0 : ℝ) ≤ 6)
    rw [← Real.rpow_mul hnn, one_div_mul_cancel (by norm_num), Real.rpow_one,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    refine hpow.trans_eq ?_
    rw [mul_pow]
    congr 1
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hη_pos.le]
  -- Smooth identity `∫ (∂_i φ) w ψ + ∫ φ (ψ gw_i + w ∂_i ψ) = 0`
  have hsmooth_zero :
      (∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)) +
      (∫ x in Q, (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)) = 0 := by
    rw [weakGrad_mul_smooth_test hw hψ_cd hφ hφ_cs hφ_supp i, neg_add_cancel]
  -- Integrability of the 4 integrals being subtracted
  have hI_L : Integrable (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) (volume.restrict Q) :=
    integrable_contDiff_mul_memLp hmem_wv hdφ_cont hdφ_cs
  have hI_Lψ : Integrable (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)) (volume.restrict Q) := by
    have hmem_wψ : MemLp (fun x => w x * ψ x) 2 (volume.restrict Q) := by
      refine hψ_wg.1.norm.mono' (hw.1.aestronglyMeasurable.mul hψ_wg.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      calc ‖w x‖ * ‖ψ x‖ ≤ 1 * ‖ψ x‖ := mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
        _ = ‖ψ x‖ := one_mul _
    exact integrable_contDiff_mul_memLp hmem_wψ hdφ_cont hdφ_cs
  have hI_R : Integrable (fun x => (φ x : ℂ) * (v x * gw x i + w x * gv x i)) (volume.restrict Q) := by
    have h1 := integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hmem_g i) hφ.continuous hφ_cs
    exact h1.congr (Eventually.of_forall fun x => by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul])
  have hI_Rψ : Integrable (fun x => (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i))
      (volume.restrict Q) := by
    have hmem_ψgw : MemLp (fun x => ψ x • gw x) 2 (volume.restrict Q) :=
      (memLp_two_smul_of_memLp_three_six hgw3 (sobolev_poincare_openCube hs hψ_wg).1).1
    have hmem_wgψ : MemLp (fun x => w x • gradCComplex ψ x) 2 (volume.restrict Q) := by
      refine hψ_wg.2.1.norm.mono' (hw.1.aestronglyMeasurable.smul hψ_wg.2.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      calc ‖w x‖ * ‖gradCComplex ψ x‖ ≤ 1 * ‖gradCComplex ψ x‖ :=
            mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
        _ = ‖gradCComplex ψ x‖ := one_mul _
    have h1 := integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp (hmem_ψgw.add hmem_wgψ) i)
      hφ.continuous hφ_cs
    exact h1.congr (Eventually.of_forall fun x => by
      simp only [Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul])
  -- Bound the two subtracted integrals:
  -- Term 1: `‖∫_Q (∂_i φ) w (v - ψ)‖ ≤ M * √V * √η`
  have hE1 : ‖(∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) -
      ∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)‖ ≤ M * Real.sqrt V * Real.sqrt η := by
    rw [← integral_sub hI_L hI_Lψ]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x in Q, ‖(fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x) -
          (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)‖ ≤
        M * ∫ x in Q, ‖ψ x - v x‖ := by
      rw [← integral_const_mul]
      have hdiff1 : Integrable (fun x => ‖ψ x - v x‖) (volume.restrict Q) :=
        memLp_one_iff_integrable.mp (hdiff_wg.1.norm.mono_exponent one_le_two)
      refine integral_mono (hI_L.sub hI_Lψ).norm (hdiff1.const_mul M) fun x => ?_
      have hfac : (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x) -
            (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x) =
          -((fderiv ℝ φ x (stdBasis i) : ℂ) * w x * (ψ x - v x)) := by ring
      rw [hfac, norm_neg, norm_mul, norm_mul]
      calc ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ * ‖w x‖ * ‖ψ x - v x‖
          ≤ M * 1 * ‖ψ x - v x‖ := by
            gcongr
            · exact hdφ_le x
            · exact hw_bd x
        _ = M * ‖ψ x - v x‖ := by ring
    have hcs := hCS_Q hdiff_wg.1.norm (fun _ => norm_nonneg _)
    calc ∫ x in Q, ‖(fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x) -
            (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)‖
        ≤ M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖ψ x - v x‖ ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hcs hM_pos.le)
      _ ≤ M * (Real.sqrt V * Real.sqrt η) := by gcongr; exact hψ_L2.le
      _ = M * Real.sqrt V * Real.sqrt η := by ring
  -- Term 2: `‖∫_Q φ ((v - ψ) gw_i + w (gv_i - ∂_i ψ))‖ ≤ M * √V * (target + √η)`
  have hE2 : ‖(∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i)) -
      ∫ x in Q, (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)‖ ≤
      M * Real.sqrt V * target + M * Real.sqrt V * Real.sqrt η := by
    rw [← integral_sub hI_R hI_Rψ]
    refine (norm_integral_le_integral_norm _).trans ?_
    obtain ⟨hmem_prod, hbd_prod⟩ := memLp_two_smul_of_memLp_three_six hgw3 hdiff_L6_mem
    have hprod1 : Integrable (fun x => ‖(ψ x - v x) • gw x‖) (volume.restrict Q) :=
      memLp_one_iff_integrable.mp (hmem_prod.norm.mono_exponent one_le_two)
    have hgrad1 : Integrable (fun x => ‖gradCComplex ψ x - gv x‖) (volume.restrict Q) :=
      memLp_one_iff_integrable.mp (hdiff_wg.2.1.norm.mono_exponent one_le_two)
    have hmono : ∫ x in Q, ‖(φ x : ℂ) * (v x * gw x i + w x * gv x i) -
          (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)‖ ≤
        M * (∫ x in Q, ‖(ψ x - v x) • gw x‖) + M * (∫ x in Q, ‖gradCComplex ψ x - gv x‖) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hprod1.const_mul M) (hgrad1.const_mul M)]
      refine integral_mono (hI_R.sub hI_Rψ).norm ((hprod1.const_mul M).add (hgrad1.const_mul M)) fun x => ?_
      have hfac : (φ x : ℂ) * (v x * gw x i + w x * gv x i) -
            (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i) =
          -((φ x : ℂ) * ((ψ x - v x) * gw x i + w x * (gradCComplex ψ x i - gv x i))) := by ring
      rw [hfac, norm_neg, norm_mul]
      have htri : ‖(ψ x - v x) * gw x i + w x * (gradCComplex ψ x i - gv x i)‖ ≤
          ‖(ψ x - v x) • gw x‖ + ‖gradCComplex ψ x - gv x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_smul]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (gw x) i) (norm_nonneg _)
        · rw [norm_mul]
          calc ‖w x‖ * ‖gradCComplex ψ x i - gv x i‖
              ≤ 1 * ‖(gradCComplex ψ x - gv x) i‖ :=
                mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
            _ = ‖(gradCComplex ψ x - gv x) i‖ := one_mul _
            _ ≤ ‖gradCComplex ψ x - gv x‖ := PiLp.norm_apply_le _ i
      calc ‖(φ x : ℂ)‖ * ‖(ψ x - v x) * gw x i + w x * (gradCComplex ψ x i - gv x i)‖
          ≤ M * (‖(ψ x - v x) • gw x‖ + ‖gradCComplex ψ x - gv x‖) :=
            mul_le_mul (hφ_le x) htri (norm_nonneg _) hM_pos.le
        _ = M * ‖(ψ x - v x) • gw x‖ + M * ‖gradCComplex ψ x - gv x‖ := by ring
    have hcs1 := hCS_Q hmem_prod.norm (fun _ => norm_nonneg _)
    have hcs2 := hCS_Q hdiff_wg.2.1.norm (fun _ => norm_nonneg _)
    -- Bound `∫ ‖(ψ - v) • gw‖² ≤ target²` via `hbd_prod` + `hδ_term` + `hdiff_L6_bd`!
    have hprod_sq_le : ∫ x in Q, ‖(ψ x - v x) • gw x‖ ^ 2 ≤ target ^ 2 := by
      have h1 := hbd_prod hδ_pos
      have hη3_le : η ^ 3 ≤ target ^ 2 / (2 * (δ⁻¹ ^ 6 * K ^ 6 + 1)) := by
        have hη_le : η ≤ (target ^ 2 / (2 * (δ⁻¹ ^ 6 * K ^ 6 + 1))) ^ ((1 : ℝ) / 3) := min_le_right _ _
        have hpow := Real.rpow_le_rpow hη_pos.le hη_le (by norm_num : (0 : ℝ) ≤ 3)
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num), Real.rpow_one,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
        exact hpow
      have h2 : (1 / 3 : ℝ) * δ⁻¹ ^ 6 * ∫ x in Q, ‖ψ x - v x‖ ^ 6 ≤ target ^ 2 / 2 := by
        have ha : (1 / 3 : ℝ) * δ⁻¹ ^ 6 * ∫ x in Q, ‖ψ x - v x‖ ^ 6 ≤
            (1 / 3 : ℝ) * (δ⁻¹ ^ 6 * K ^ 6 * η ^ 3) := by
          calc (1 / 3 : ℝ) * δ⁻¹ ^ 6 * ∫ x in Q, ‖ψ x - v x‖ ^ 6
              ≤ (1 / 3 : ℝ) * δ⁻¹ ^ 6 * (K ^ 6 * η ^ 3) :=
                mul_le_mul_of_nonneg_left hdiff_L6_bd (by positivity)
            _ = (1 / 3 : ℝ) * (δ⁻¹ ^ 6 * K ^ 6 * η ^ 3) := by ring
        have hb : δ⁻¹ ^ 6 * K ^ 6 * η ^ 3 ≤ target ^ 2 / 2 := by
          calc δ⁻¹ ^ 6 * K ^ 6 * η ^ 3
              ≤ δ⁻¹ ^ 6 * K ^ 6 * (target ^ 2 / (2 * (δ⁻¹ ^ 6 * K ^ 6 + 1))) :=
                mul_le_mul_of_nonneg_left hη3_le (by positivity)
            _ = (target ^ 2 / 2) * ((δ⁻¹ ^ 6 * K ^ 6) / (δ⁻¹ ^ 6 * K ^ 6 + 1)) := by field_simp
            _ ≤ (target ^ 2 / 2) * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
            _ = target ^ 2 / 2 := mul_one _
        have hpos_rhs : 0 ≤ δ⁻¹ ^ 6 * K ^ 6 * η ^ 3 := by positivity
        linarith
      linarith
    have hrt_prod : Real.sqrt (∫ x in Q, ‖(ψ x - v x) • gw x‖ ^ 2) ≤ target := by
      have := Real.sqrt_le_sqrt hprod_sq_le
      rwa [Real.sqrt_sq htarget_pos.le] at this
    have hrt_grad : Real.sqrt (∫ x in Q, ‖gradCComplex ψ x - gv x‖ ^ 2) ≤ Real.sqrt η :=
      Real.sqrt_le_sqrt hψ_G2.le
    calc ∫ x in Q, ‖(φ x : ℂ) * (v x * gw x i + w x * gv x i) -
            (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)‖
        ≤ M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖(ψ x - v x) • gw x‖ ^ 2)) +
          M * (Real.sqrt V * Real.sqrt (∫ x in Q, ‖gradCComplex ψ x - gv x‖ ^ 2)) :=
          hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hcs1 hM_pos.le)
            (mul_le_mul_of_nonneg_left hcs2 hM_pos.le))
      _ ≤ M * (Real.sqrt V * target) + M * (Real.sqrt V * Real.sqrt η) := by gcongr
      _ = M * Real.sqrt V * target + M * Real.sqrt V * Real.sqrt η := by ring
  -- Combine `hE1`, `hE2`, `hsmooth_zero`, and `√η ≤ target`!
  have hrt_η : Real.sqrt η ≤ target := by
    have hη_le : η ≤ target ^ 2 := min_le_left _ _
    have h1 := Real.sqrt_le_sqrt hη_le
    rwa [Real.sqrt_sq htarget_pos.le] at h1
  have hsplit : (∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) +
        (∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i)) =
      ((∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) -
        ∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)) +
      ((∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i)) -
        ∫ x in Q, (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)) := by
    linear_combination hsmooth_zero
  rw [hsplit]
  calc ‖((∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) -
          ∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)) +
        ((∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i)) -
          ∫ x in Q, (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i))‖
      ≤ ‖(∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * v x)) -
          ∫ x in Q, (fderiv ℝ φ x (stdBasis i) : ℂ) * (w x * ψ x)‖ +
        ‖(∫ x in Q, (φ x : ℂ) * (v x * gw x i + w x * gv x i)) -
          ∫ x in Q, (φ x : ℂ) * (ψ x * gw x i + w x * gradCComplex ψ x i)‖ :=
        norm_add_le _ _
    _ ≤ M * Real.sqrt V * Real.sqrt η + (M * Real.sqrt V * target + M * Real.sqrt V * Real.sqrt η) :=
        add_le_add hE1 hE2
    _ ≤ M * Real.sqrt V * target + (M * Real.sqrt V * target + M * Real.sqrt V * target) := by gcongr
    _ = ε / 2 := by
        dsimp only [target]
        have hrtV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
        field_simp [hM_pos.ne', hrtV]; ring
    _ < ε := by linarith

/-- **Magnetic Phase Gauge Transformation in `H¹(openCube c s)`**:
for any real `χ ∈ H¹(openCube c s)` with `∇χ = gχ ∈ L³(openCube c s; ℝ³)` and any
`v ∈ H¹(openCube c s)`, the gauge-transformed wavefunction `u x = exp(i χ(x)) * v x` lies in
`H¹(openCube c s)` with exact weak gradient `exp(i χ) • (gv + (i v) • ∇χ)`. -/
theorem hasWeakGradOn_cexp_I_mul {c : Vec3} {s : ℝ} (hs : 0 < s)
    {χ : Vec3 → ℝ} {gχ : Vec3 → Vec3}
    (hχ : HasWeakGradOn (openCube c s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (hgχ3 : MemLp gχ 3 (volume.restrict (openCube c s)))
    {v : Vec3 → ℂ} {gv : Vec3 → Vec3C} (hv : HasWeakGradOn (openCube c s) v gv) :
    HasWeakGradOn (openCube c s)
      (fun x => Complex.exp (Complex.I * (χ x : ℂ)) * v x)
      (fun x => Complex.exp (Complex.I * (χ x : ℂ)) • (gv x + (Complex.I * v x) • vecToComplex 3 (gχ x))) := by
  let Q := openCube c s
  have hw := hasWeakGradOn_cexp_I hs hχ
  have hw_bd : ∀ x : Vec3, ‖Complex.exp (Complex.I * (χ x : ℂ))‖ ≤ 1 := fun x => by
    rw [Complex.norm_exp_I_mul_ofReal]
  have hgw3 : MemLp (fun x => (Complex.I * Complex.exp (Complex.I * (χ x : ℂ))) • vecToComplex 3 (gχ x))
      3 (volume.restrict Q) := by
    have hmeas : AEStronglyMeasurable
        (fun x => (Complex.I * Complex.exp (Complex.I * (χ x : ℂ))) • vecToComplex 3 (gχ x))
        (volume.restrict Q) :=
      (hw.1.aestronglyMeasurable.const_mul Complex.I).smul
        ((vecToComplex 3).continuous.comp_aestronglyMeasurable hgχ3.aestronglyMeasurable)
    refine hgχ3.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      LinearIsometry.norm_map]
  have hprod := hasWeakGradOn_mul_of_bounded_memLp_three hs hw hw_bd hgw3 hv
  have hg_eq : (fun x => v x • ((Complex.I * Complex.exp (Complex.I * (χ x : ℂ))) • vecToComplex 3 (gχ x)) +
        Complex.exp (Complex.I * (χ x : ℂ)) • gv x) =
      fun x => Complex.exp (Complex.I * (χ x : ℂ)) • (gv x + (Complex.I * v x) • vecToComplex 3 (gχ x)) := by
    ext x i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rwa [hg_eq] at hprod

/-! ### Section 4: Exact Gauge Invariance and Diamagnetic Lower Bound on Open Cubes -/

/-- Exact pointwise magnetic gradient identity under a phase gauge transformation `u = e^{iχ} v`:
whenever `a x = a' x + gχ x`, `|(∇ + i a') u|² = |(∇ + i a) v|²`. -/
lemma magGradSq_cexp_I_mul (a a' gχ : Vec3 → Vec3) (χ : Vec3 → ℝ)
    (v : Vec3 → ℂ) (gv : Vec3 → Vec3C) {x : Vec3} (hx : a x = a' x + gχ x) :
    magGradSq a'
      (fun y => Complex.exp (Complex.I * (χ y : ℂ)) * v y)
      (fun y => Complex.exp (Complex.I * (χ y : ℂ)) • (gv y + (Complex.I * v y) • vecToComplex 3 (gχ y)))
      x = magGradSq a v gv x := by
  unfold magGradSq
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi : a x i = a' x i + gχ x i := by
    simpa only [PiLp.add_apply] using congrArg (fun u : Vec3 => u i) hx
  have hfac : (Complex.exp (Complex.I * (χ x : ℂ)) •
        (gv x + (Complex.I * v x) • vecToComplex 3 (gχ x))) i +
      Complex.I * (a' x i : ℂ) * (Complex.exp (Complex.I * (χ x : ℂ)) * v x) =
      Complex.exp (Complex.I * (χ x : ℂ)) * (gv x i + Complex.I * (a x i : ℂ) * v x) := by
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vecToComplex_apply, hxi, Complex.ofReal_add]
    ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- **Exact Gauge Invariance of `E0Neumann` on Open Cubes**:
if `a, a', gχ ∈ L³(openCube c s; ℝ³)`, `χ : ℝ³ → ℝ` has weak gradient `gχ` on `openCube c s`,
and `a =ᵐ a' + gχ` on `openCube c s`, then
`E0Neumann (openCube c s) a = E0Neumann (openCube c s) a'`. -/
theorem E0Neumann_gauge_invariant {c : Vec3} {s : ℝ} (hs : 0 < s)
    {a a' gχ : Vec3 → Vec3} {χ : Vec3 → ℝ}
    (ha : MemLp a 3 (volume.restrict (openCube c s)))
    (ha' : MemLp a' 3 (volume.restrict (openCube c s)))
    (hgχ3 : MemLp gχ 3 (volume.restrict (openCube c s)))
    (hχ : HasWeakGradOn (openCube c s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (hgauge : a =ᵐ[volume.restrict (openCube c s)] fun x => a' x + gχ x) :
    E0Neumann (openCube c s) a = E0Neumann (openCube c s) a' := by
  let Q := openCube c s
  -- Helper: one-sided set inclusion under `a₁ =ᵐ a₂ + gη`.
  have hsub : ∀ {a₁ a₂ gη : Vec3 → Vec3} {η : Vec3 → ℝ},
      MemLp a₂ 3 (volume.restrict Q) →
      MemLp gη 3 (volume.restrict Q) →
      HasWeakGradOn Q (fun x => (η x : ℂ)) (fun x => vecToComplex 3 (gη x)) →
      (a₁ =ᵐ[volume.restrict Q] fun x => a₂ x + gη x) →
      ∀ E : ℝ,
        (∃ (v : Vec3 → ℂ) (gv : Vec3 → Vec3C), HasWeakGradOn Q v gv ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
          Integrable (magGradSq a₁ v gv) (volume.restrict Q) ∧ E = ∫ x in Q, magGradSq a₁ v gv x) →
        (∃ (u : Vec3 → ℂ) (gu : Vec3 → Vec3C), HasWeakGradOn Q u gu ∧ (∫ x in Q, ‖u x‖ ^ 2 = 1) ∧
          Integrable (magGradSq a₂ u gu) (volume.restrict Q) ∧ E = ∫ x in Q, magGradSq a₂ u gu x) := by
    rintro a₁ a₂ gη η ha₂ hgη3 hη hgauge₁ E ⟨v, gv, hv, hnorm, -, rfl⟩
    let u : Vec3 → ℂ := fun x => Complex.exp (Complex.I * (η x : ℂ)) * v x
    let gu : Vec3 → Vec3C := fun x =>
      Complex.exp (Complex.I * (η x : ℂ)) • (gv x + (Complex.I * v x) • vecToComplex 3 (gη x))
    have hu : HasWeakGradOn Q u gu := hasWeakGradOn_cexp_I_mul hs hη hgη3 hv
    have hunorm : ∫ x in Q, ‖u x‖ ^ 2 = 1 := by
      have hpt : (fun x => ‖u x‖ ^ 2) = fun x => ‖v x‖ ^ 2 := by
        ext x; simp only [u, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      rwa [hpt]
    have huint : Integrable (magGradSq a₂ u gu) (volume.restrict Q) :=
      integrable_magGradSq_of_memLp_three hs ha₂ hu
    have hae_mag : magGradSq a₂ u gu =ᵐ[volume.restrict Q] magGradSq a₁ v gv := by
      filter_upwards [hgauge₁] with x hx
      exact magGradSq_cexp_I_mul a₁ a₂ gη η v gv hx
    exact ⟨u, gu, hu, hunorm, huint, (integral_congr_ae hae_mag).symm⟩
  -- Reverse gauge relation `a' =ᵐ a + (-gχ)` via `-χ`
  have hχ_neg : HasWeakGradOn Q (fun x => ((-χ x : ℝ) : ℂ)) (fun x => vecToComplex 3 (-gχ x)) :=
    hχ.neg.congr_ae
      (Eventually.of_forall fun x => by simp)
      (Eventually.of_forall fun x => by ext i; simp [vecToComplex_apply])
  have hgauge_rev : a' =ᵐ[volume.restrict Q] fun x => a x + (-gχ) x := by
    filter_upwards [hgauge] with x hx
    simp only [Pi.neg_apply, hx, add_neg_cancel_right]
  rw [E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openCube c s) a,
    E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openCube c s) a']
  congr 1
  ext E
  exact ⟨hsub ha' hgχ3 hχ hgauge E, hsub ha hgχ3.neg hχ_neg hgauge_rev E⟩

/-- **Magnetic Diamagnetic Lower Bound for `magNeumannForm`**:
on any open `Q ⊆ ℝ³`, `∫_Q |∇|v||² ≤ magNeumannForm Q b v` whenever `v ∈ H¹(Q)` and
`magGradSq b v (weakGradOn Q v)` is integrable on `Q`. -/
theorem diamagnetic_le_magNeumannForm {Q : Set Vec3} (hQ : IsOpen Q) (b : Vec3 → Vec3)
    {v : Vec3 → ℂ} (hv : InH1On Q v)
    (hint : Integrable (magGradSq b v (weakGradOn Q v)) (volume.restrict Q)) :
    ∫ x in Q, ‖weakGradOn Q (fun y => (‖v y‖ : ℂ)) x‖ ^ 2 ≤ magNeumannForm Q b v :=
  diamagnetic_integral_le hQ hv.hasWeakGradOn_weakGradOn b hint

end PauliFierzUV.Foundations.Analysis
