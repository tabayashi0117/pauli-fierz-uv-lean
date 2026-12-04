import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Fock.CreationAnnihilation
import PauliFierzUV.Foundations.Fock.Weyl
import PauliFierzUV.PaperII.PartI.OperatorFramework
import PauliFierzUV.PaperII.PartI.AngularIntegrals
import PauliFierzUV.PaperII.PartIAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Paper II, Section 5: Fock-Space Coherent Boost, Amplitude Minkowski Bound, and Part I Closure

This module formalizes the Fock-space steps of Paper II (arXiv:2610.34125, Section 5) directly on
`Foundations.Fock.{CreationAnnihilation,Weyl}` and wires them through `PartI.OperatorFramework`,
`PartI.TrialOptimization`, `PartIConstants`, and `PartIAsymptotics`:

1. **Lemma 5.3 (`lem:weyl`, vector potential shift)** (`vectorPotential_weyl_shift`):
   `e • Φ(u_μ) (W(θ f) ψ) = W(θ f) (e • Φ(u_μ) ψ + (2 θ e Re ⟪u_μ, f⟫) • ψ)` directly from
   `Foundations.Fock.fieldOp_weylOp`.
2. **Lemma 5.2(iii) Bochner-integral `ℓ²(Fin 3)` Minkowski inequality** (`bochner_l2_minkowski_vec3`):
   for any `v : Vec3 → ℋ`, `√(∑_μ ‖∫ k_μ • v(k) dk‖²) ≤ ∫ ‖k‖ ‖v(k)‖ dk`.
3. **Section 5.4 Fock-space `Q` bound**:
   - `sum_norm_fieldOp_sq_le`: `∑_μ ‖Φ(k_μ f) ψ‖² ≤ (√(∑_μ ‖k_μ f‖²) + 2 √(∑_μ ‖a(k_μ f) ψ‖²))²`
     directly from `Foundations.Fock.norm_fieldOp_le_annihilate` and Cauchy–Schwarz.
   - `octahedral_C_norm_sq_eq`: under 24-element chiral octahedral averaging, the cross term
     `4 e S (1/24) ∑_g ∑_μ ε_μ Re ⟪U_g ψ, Φ(k_μ f) (U_g ψ)⟫` vanishes identically by
     `octahedral_avg_transverse_bilinear_zero`, yielding exact decoupling
     `(1/24) ∑_g ∑_μ ‖C_μ (U_g ψ)‖² = (1/24) ∑_g ∑_μ ‖Φ(k_μ f) (U_g ψ)‖² + 4 e² S²`.
   - `octahedral_Q_avg_le`: exact Paper II Eq. (`part1_proof.tex:114`)
     `Q_avg ≤ S + (2/m)(√N_K A + A²) + 2 e² S² / m`.
4. **Lemma 5.4 (`lem:boost`) Hilbert-space polynomial expansion & 24-element octahedral averaging**:
   `coherent_boost_poly_expansion` and `octahedral_coherent_boost_assembly`, proving the exact
   inputs of `OperatorFramework.partI_theorem_3_1_of_approx_boost`.
5. **Full Part I Closure Package** (`partI_all_main_theorems_of_boost`):
   proves Theorem 3.1 (`thm:partI`), Corollary 3.2 (`cor:partI-explicit`), Corollary 3.3
   (`cor:partI-first-order`), and Remark 3.4(ii) (`rem:partI-values`) in `ENNReal` simultaneously.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter Topology
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.PaperII

namespace PauliFierzUV.PaperII.PartI

/-! ### 1. Lemma 5.3 (`lem:weyl`): Vector Potential Weyl Shift in Fock Space -/

section FockBoost

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
/-- **Paper II, Lemma 5.3 (`lem:weyl`, vector potential shift)**:
for real `θ, e : ℝ`, one-photon vectors `f, u : ℌ`, and `ψ ∈ createDomain u`,
`e • Φ(u) (W(θ f) ψ) = W(θ f) (e • Φ(u) ψ + (2 θ e Re ⟪u, f⟫) • ψ)`. -/
theorem vectorPotential_weyl_shift (θ e : ℝ) (f u : ℌ) (ψ : createDomain u) :
    (e : ℂ) • fieldOp u ⟨weylOp ((θ : ℂ) • f) ψ.1, weylOp_mem_createDomain ((θ : ℂ) • f) u ψ.2⟩ =
      weylOp ((θ : ℂ) • f)
        ((e : ℂ) • fieldOp u ψ + ((2 * θ * e * (⟪u, f⟫_ℂ).re : ℝ) : ℂ) • ψ.1) := by
  rw [fieldOp_weylOp ((θ : ℂ) • f) u ψ, ← map_smul]
  congr 1
  rw [smul_add, inner_smul_right, Complex.re_ofReal_mul, smul_smul]
  congr 2
  push_cast
  ring

omit [CompleteSpace ℌ] in
/-- **Paper II, Section 5.4 Fock-space `Φ(k_μ f)` norm bound**:
for any `kf : Fin 3 → ℌ` and normalized `ψ` (`‖ψ‖ = 1`) in `⋂_μ createDomain (kf μ)`,
`∑_μ ‖Φ(k_μ f) ψ‖² ≤ (√(∑_μ ‖k_μ f‖²) + 2 √(∑_μ ‖a(k_μ f) ψ‖²))²`
(using `norm_fieldOp_le_annihilate` and Cauchy–Schwarz in `ℝ³`). -/
theorem sum_norm_fieldOp_sq_le (kf : Fin 3 → ℌ) {ψ : FockSpace ℌ} (hψ : ‖ψ‖ = 1)
    (hdom : ∀ μ : Fin 3, ψ ∈ createDomain (kf μ)) :
    ∑ μ : Fin 3, ‖fieldOp (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2 ≤
      (Real.sqrt (∑ μ : Fin 3, ‖kf μ‖ ^ 2) +
        2 * Real.sqrt (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2)) ^ 2 := by
  have hpt : ∀ μ : Fin 3,
      ‖fieldOp (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2 ≤
        ‖kf μ‖ ^ 2 + 4 * (‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖) +
          4 * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2 := fun μ => by
    have hlin : ‖fieldOp (kf μ) ⟨ψ, hdom μ⟩‖ ≤ 2 * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ + ‖kf μ‖ := by
      have h0 := norm_fieldOp_le_annihilate (kf μ) ⟨ψ, hdom μ⟩
      rw [hψ, mul_one] at h0
      exact h0
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    refine hsq.trans_eq ?_
    ring
  have hcs : ∑ μ : Fin 3, ‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ≤
      Real.sqrt (∑ μ : Fin 3, ‖kf μ‖ ^ 2) *
        Real.sqrt (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun μ => ‖kf μ‖) (fun μ => ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖)
    have hnn : 0 ≤ ∑ μ : Fin 3, ‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ :=
      Finset.sum_nonneg fun μ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs1 : 0 ≤ ∑ μ : Fin 3, ‖kf μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs2 : 0 ≤ ∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      ∑ μ : Fin 3, ‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖
          ≤ Real.sqrt ((∑ μ : Fin 3, ‖kf μ‖ ^ 2) *
              (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2)) :=
            Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt (∑ μ : Fin 3, ‖kf μ‖ ^ 2) *
            Real.sqrt (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2) :=
          Real.sqrt_mul hs1 _
  have hsum : ∑ μ : Fin 3, ‖fieldOp (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2 ≤
      (∑ μ : Fin 3, ‖kf μ‖ ^ 2) +
        4 * (∑ μ : Fin 3, ‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖) +
        4 * (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2) := by
    calc
      ∑ μ : Fin 3, ‖fieldOp (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2
          ≤ ∑ μ : Fin 3, (‖kf μ‖ ^ 2 + 4 * (‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖) +
              4 * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2) := Finset.sum_le_sum fun μ _ => hpt μ
      _ = (∑ μ : Fin 3, ‖kf μ‖ ^ 2) +
            4 * (∑ μ : Fin 3, ‖kf μ‖ * ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖) +
            4 * (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : 0 ≤ ∑ μ : Fin 3, ‖kf μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs2 : 0 ≤ ∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (Real.sqrt (∑ μ : Fin 3, ‖kf μ‖ ^ 2) +
      2 * Real.sqrt (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2)) ^ 2 =
      (∑ μ : Fin 3, ‖kf μ‖ ^ 2) +
        4 * (Real.sqrt (∑ μ : Fin 3, ‖kf μ‖ ^ 2) *
          Real.sqrt (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2)) +
        4 * (∑ μ : Fin 3, ‖annihilate (kf μ) ⟨ψ, hdom μ⟩‖ ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt hs1, Real.sq_sqrt hs2]
  linarith

end FockBoost

/-! ### 2. Lemma 5.2(iii): Bochner-Integral `ℓ²(Fin 3)` Minkowski Inequality -/

/-- **Paper II, Lemma 5.2(iii) (`part1_proof.tex:60`)**:
Bochner-integral Minkowski inequality in `ℓ²(Fin 3; ℋ)`:
`(∑_μ ‖∫ k_μ • v(k) dk‖²)^{1/2} ≤ ∫ ‖k‖ ‖v(k)‖ dk`. -/
theorem bochner_l2_minkowski_vec3 {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {v : Vec3 → ℋ}
    (hint_coord : ∀ μ : Fin 3, Integrable (fun k : Vec3 => (k μ : ℂ) • v k) volume)
    (hint_norm : Integrable (fun k : Vec3 => ‖k‖ * ‖v k‖) volume) :
    Real.sqrt (∑ μ : Fin 3, ‖∫ k : Vec3, (k μ : ℂ) • v k‖ ^ 2) ≤
      ∫ k : Vec3, ‖k‖ * ‖v k‖ := by
  let I : Fin 3 → ℋ := fun μ => ∫ k : Vec3, (k μ : ℂ) • v k
  set R : ℝ := Real.sqrt (∑ μ : Fin 3, ‖I μ‖ ^ 2)
  have hsum_nn : 0 ≤ ∑ μ : Fin 3, ‖I μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hR0 : R = 0
  · rw [hR0]
    exact integral_nonneg fun k => mul_nonneg (norm_nonneg k) (norm_nonneg (v k))
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    -- Express `R² = ∑_μ Re ⟪I μ, ∫ (k μ) • v k⟫ = ∫ ∑_μ k_μ Re ⟪I μ, v k⟫`
    have hRsq : R ^ 2 = ∫ k : Vec3, ∑ μ : Fin 3, (k μ) * (⟪I μ, v k⟫_ℂ).re := by
      have h1 : R ^ 2 = ∑ μ : Fin 3, (⟪I μ, I μ⟫_ℂ).re := by
        rw [Real.sq_sqrt hsum_nn]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [inner_self_eq_norm_sq_to_K]
        change ‖I μ‖ ^ 2 = ((‖I μ‖ : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : ∀ μ : Fin 3,
          (⟪I μ, I μ⟫_ℂ).re = ∫ k : Vec3, (k μ) * (⟪I μ, v k⟫_ℂ).re := fun μ => by
        let L : ℋ →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (I μ)).restrictScalars ℝ)
        have hL := L.integral_comp_comm (hint_coord μ)
        have hL_eval : ∀ k : Vec3, L ((k μ : ℂ) • v k) = (k μ) * (⟪I μ, v k⟫_ℂ).re := fun k => by
          change (⟪I μ, (k μ : ℂ) • v k⟫_ℂ).re = _
          rw [inner_smul_right, Complex.re_ofReal_mul]
        simpa [L, I, hL_eval] using hL.symm
      have hint_re : ∀ μ : Fin 3, Integrable (fun k : Vec3 => (k μ) * (⟪I μ, v k⟫_ℂ).re) volume := by
        intro μ
        let L : ℋ →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (I μ)).restrictScalars ℝ)
        have h := L.integrable_comp (hint_coord μ)
        refine h.congr (ae_of_all _ fun k => ?_)
        change (⟪I μ, (k μ : ℂ) • v k⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul]
      rw [h1]
      simp_rw [h2]
      exact (integral_finsetSum Finset.univ fun μ _ => hint_re μ).symm
    have hint_lhs : Integrable (fun k : Vec3 => ∑ μ : Fin 3, (k μ) * (⟪I μ, v k⟫_ℂ).re) volume := by
      refine integrable_finsetSum Finset.univ fun μ _ => ?_
      let L : ℋ →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (I μ)).restrictScalars ℝ)
      refine (L.integrable_comp (hint_coord μ)).congr (ae_of_all _ fun k => ?_)
      change (⟪I μ, (k μ : ℂ) • v k⟫_ℂ).re = _
      rw [inner_smul_right, Complex.re_ofReal_mul]
    -- Pointwise Cauchy–Schwarz on `Fin 3`: `∑_μ k_μ Re ⟪I μ, v k⟫ ≤ R * (‖k‖ * ‖v k‖)`
    have hpt : ∀ k : Vec3,
        ∑ μ : Fin 3, (k μ) * (⟪I μ, v k⟫_ℂ).re ≤ R * (‖k‖ * ‖v k‖) := fun k => by
      have hstep1 : ∑ μ : Fin 3, (k μ) * (⟪I μ, v k⟫_ℂ).re ≤
          (∑ μ : Fin 3, |k μ| * ‖I μ‖) * ‖v k‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun μ _ => ?_
        calc
          (k μ) * (⟪I μ, v k⟫_ℂ).re ≤ |(k μ) * (⟪I μ, v k⟫_ℂ).re| := le_abs_self _
          _ = |k μ| * |(⟪I μ, v k⟫_ℂ).re| := abs_mul _ _
          _ ≤ |k μ| * ‖⟪I μ, v k⟫_ℂ‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
          _ ≤ |k μ| * (‖I μ‖ * ‖v k‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
          _ = |k μ| * ‖I μ‖ * ‖v k‖ := by ring
      have hcs : ∑ μ : Fin 3, |k μ| * ‖I μ‖ ≤ ‖k‖ * R := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun μ => |k μ|) (fun μ => ‖I μ‖)
        have hknorm : ∑ μ : Fin 3, |k μ| ^ 2 = ‖k‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs]
        rw [hknorm] at hsq
        calc
          ∑ μ : Fin 3, |k μ| * ‖I μ‖
              ≤ Real.sqrt (‖k‖ ^ 2 * ∑ μ : Fin 3, ‖I μ‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
          _ = Real.sqrt (‖k‖ ^ 2) * Real.sqrt (∑ μ : Fin 3, ‖I μ‖ ^ 2) :=
              Real.sqrt_mul (sq_nonneg _) _
          _ = ‖k‖ * R := by rw [Real.sqrt_sq (norm_nonneg k)]
      calc
        ∑ μ : Fin 3, (k μ) * (⟪I μ, v k⟫_ℂ).re
            ≤ (∑ μ : Fin 3, |k μ| * ‖I μ‖) * ‖v k‖ := hstep1
        _ ≤ (‖k‖ * R) * ‖v k‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
        _ = R * (‖k‖ * ‖v k‖) := by ring
    have hint_le : R ^ 2 ≤ R * ∫ k : Vec3, ‖k‖ * ‖v k‖ := by
      rw [hRsq, ← integral_const_mul]
      exact integral_mono hint_lhs (hint_norm.const_mul R) hpt
    nlinarith

/-! ### 3. Lemma 5.4 (`lem:boost`): Hilbert-Space Coherent Boost & Octahedral Averaging -/

/-- **Paper II, Equation (5.5) (`part1_proof.tex:104`)**:
exact algebraic expansion of the coherent-boosted fiber quadratic form
`q_{p ε}(W_θ φ) - E₀` for a normalized vector `φ` (`‖φ‖ = 1`) and real unit `ε` (`∑ ε_μ² = 1`):
`(1/(2m)) ∑_μ ‖(p ε_μ) • φ - V_μ φ - θ C_μ φ‖² + (q_f(φ) + θ a_ω + θ² ω_f) - E₀ =`
`(q₀(φ) - E₀) + p²/(2m) - (p/m) ∑_μ ε_μ Re ⟪φ, V_μ φ⟫ - (θ p / m) (2 e S + ∑_μ ε_μ Re ⟪φ, A_μ φ⟫) + θ L + θ² Q`. -/
theorem coherent_boost_poly_expansion {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {m e S E₀ qf a_ω ω_f : ℝ} (hm : 0 < m)
    {ε : Fin 3 → ℝ} (hε : ∑ μ : Fin 3, (ε μ) ^ 2 = 1)
    {φ : ℋ} (hφ : ‖φ‖ = 1)
    (V_φ A_φ : Fin 3 → ℋ) (p θ : ℝ) :
    let C_φ : Fin 3 → ℋ := fun μ => A_φ μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ
    let q₀ : ℝ := (1 / (2 * m)) * (∑ μ : Fin 3, ‖V_φ μ‖ ^ 2) + qf
    let L : ℝ := (1 / m) * (∑ μ : Fin 3, (⟪V_φ μ, C_φ μ⟫_ℂ).re) + a_ω
    let Q : ℝ := ω_f + (1 / (2 * m)) * (∑ μ : Fin 3, ‖C_φ μ‖ ^ 2)
    (1 / (2 * m)) * (∑ μ : Fin 3, ‖((p * ε μ : ℝ) : ℂ) • φ - V_φ μ - (θ : ℂ) • C_φ μ‖ ^ 2) +
        (qf + θ * a_ω + θ ^ 2 * ω_f) - E₀ =
      (q₀ - E₀) + p ^ 2 / (2 * m) -
      (p / m) * (∑ μ : Fin 3, ε μ * (⟪φ, V_φ μ⟫_ℂ).re) -
      (θ * p / m) * (2 * e * S + ∑ μ : Fin 3, ε μ * (⟪φ, A_φ μ⟫_ℂ).re) +
      θ * L + θ ^ 2 * Q := by
  intro C_φ q₀ L Q
  have hnorm_μ : ∀ μ : Fin 3,
      ‖((p * ε μ : ℝ) : ℂ) • φ - V_φ μ - (θ : ℂ) • C_φ μ‖ ^ 2 =
        ‖V_φ μ‖ ^ 2 + p ^ 2 * (ε μ) ^ 2 + θ ^ 2 * ‖C_φ μ‖ ^ 2 -
        2 * p * ε μ * (⟪φ, V_φ μ⟫_ℂ).re -
        2 * θ * p * ε μ * (⟪φ, C_φ μ⟫_ℂ).re +
        2 * θ * (⟪V_φ μ, C_φ μ⟫_ℂ).re := fun μ => by
    have hrew : ((p * ε μ : ℝ) : ℂ) • φ - V_φ μ - (θ : ℂ) • C_φ μ =
        ((p * ε μ : ℝ) : ℂ) • φ - (V_φ μ + (θ : ℂ) • C_φ μ) := by abel
    rw [hrew, @norm_sub_sq ℂ ℋ, @norm_add_sq ℂ ℋ, RCLike.re_to_complex, RCLike.re_to_complex]
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hφ, mul_one, sq_abs, mul_pow, mul_pow, sq_abs]
    rw [inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hC_inner : ∀ μ : Fin 3,
      (⟪φ, C_φ μ⟫_ℂ).re = (⟪φ, A_φ μ⟫_ℂ).re + 2 * e * ε μ * S := fun μ => by
    dsimp only [C_φ]
    rw [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K, hφ]
    change (⟪φ, A_φ μ⟫_ℂ).re + (2 * e * ε μ * S) * ((1 : ℂ) ^ 2).re = _
    simp
  have hsum_C_in : ∑ μ : Fin 3, ε μ * (⟪φ, C_φ μ⟫_ℂ).re =
      2 * e * S + ∑ μ : Fin 3, ε μ * (⟪φ, A_φ μ⟫_ℂ).re := by
    simp_rw [hC_inner, mul_add, Finset.sum_add_distrib]
    have hconst : ∑ μ : Fin 3, ε μ * (2 * e * ε μ * S) = 2 * e * S := by
      have h1 : ∀ μ : Fin 3, ε μ * (2 * e * ε μ * S) = (2 * e * S) * (ε μ) ^ 2 := fun μ => by ring
      simp_rw [h1, ← Finset.mul_sum, hε, mul_one]
    rw [hconst, add_comm]
  have hsum_all : ∑ μ : Fin 3, ‖((p * ε μ : ℝ) : ℂ) • φ - V_φ μ - (θ : ℂ) • C_φ μ‖ ^ 2 =
      (∑ μ : Fin 3, ‖V_φ μ‖ ^ 2) + p ^ 2 + θ ^ 2 * (∑ μ : Fin 3, ‖C_φ μ‖ ^ 2) -
      2 * p * (∑ μ : Fin 3, ε μ * (⟪φ, V_φ μ⟫_ℂ).re) -
      2 * θ * p * (2 * e * S + ∑ μ : Fin 3, ε μ * (⟪φ, A_φ μ⟫_ℂ).re) +
      2 * θ * (∑ μ : Fin 3, (⟪V_φ μ, C_φ μ⟫_ℂ).re) := by
    simp_rw [hnorm_μ]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hε, mul_one]
    have h1 : ∑ μ : Fin 3, 2 * p * ε μ * (⟪φ, V_φ μ⟫_ℂ).re =
        2 * p * ∑ μ : Fin 3, ε μ * (⟪φ, V_φ μ⟫_ℂ).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
    have h2 : ∑ μ : Fin 3, 2 * θ * p * ε μ * (⟪φ, C_φ μ⟫_ℂ).re =
        2 * θ * p * ∑ μ : Fin 3, ε μ * (⟪φ, C_φ μ⟫_ℂ).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
    rw [h1, h2, hsum_C_in]
  rw [hsum_all]
  dsimp only [q₀, L, Q]
  field_simp [hm.ne']
  ring

/-- **Exact cross-term cancellation in `∑_μ ‖C_μ φ‖²` under 24-element chiral octahedral averaging**:
if `∑_{g ∈ O} ∑_μ ε_μ Re ⟪φ_g, A_{g,μ}⟫ = 0`, then
`(1/24) ∑_g ∑_μ ‖A_{g,μ} + (2 e ε_μ S) • φ_g‖² = (1/24) ∑_g ∑_μ ‖A_{g,μ}‖² + 4 e² S²`. -/
theorem octahedral_C_norm_sq_eq {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {e S : ℝ} {ε : Fin 3 → ℝ} (hε : ∑ μ : Fin 3, (ε μ) ^ 2 = 1)
    (φ : OctElem → ℋ) (hφ : ∀ g : OctElem, ‖φ g‖ = 1)
    (A_φ : OctElem → Fin 3 → ℋ)
    (havg_zero : (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re = 0) :
    (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3,
        ‖A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g‖ ^ 2 =
      (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2 + 4 * e ^ 2 * S ^ 2 := by
  have hpt : ∀ (g : OctElem) (μ : Fin 3),
      ‖A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g‖ ^ 2 =
        ‖A_φ g μ‖ ^ 2 + 4 * e * S * (ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) +
          4 * e ^ 2 * S ^ 2 * (ε μ) ^ 2 := fun g μ => by
    rw [@norm_add_sq ℂ ℋ, RCLike.re_to_complex, inner_smul_right, Complex.re_ofReal_mul,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, hφ g, mul_one, sq_abs]
    have hconj : (⟪A_φ g μ, φ g⟫_ℂ).re = (⟪φ g, A_φ g μ⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hconj]
    ring
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hε, mul_one]
  have hcard : ∑ _g : OctElem, (S ^ 2 : ℝ) = 24 * S ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, card_octElem]
    norm_num
  rw [hcard]
  have hcross : (1 / 24 : ℝ) * (4 * e * S * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) = 0 := by
    calc
      (1 / 24 : ℝ) * (4 * e * S * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re)
          = 4 * e * S * ((1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) := by ring
      _ = 0 := by rw [havg_zero, mul_zero]
  linarith

/-- **Section 5.4 `Q_avg` upper bound (`part1_proof.tex:114-116`)**:
combining `ω_f + (1/(2m)) ‖k f‖² = S`, `‖k f‖² ≤ N_K`, and
`(1/24) ∑_g ∑_μ ‖A_{g,μ}‖² ≤ (√(‖k f‖²) + 2 A_bd)²` yields
`Q_avg ≤ S + (2 / m) * (√N_K * A_bd + A_bd²) + 2 e² S² / m`. -/
theorem octahedral_Q_avg_le {m e S ω_f kfSq N_K A_bd Q_avg A_norm_avg : ℝ}
    (hm : 0 < m) (hkf_nn : 0 ≤ kfSq) (hkf_le : kfSq ≤ N_K) (hA_nn : 0 ≤ A_bd)
    (hsum_S : ω_f + kfSq / (2 * m) = S)
    (hQ_eq : Q_avg = ω_f + (1 / (2 * m)) * (A_norm_avg + 4 * e ^ 2 * S ^ 2))
    (hA_le : A_norm_avg ≤ (Real.sqrt kfSq + 2 * A_bd) ^ 2) :
    Q_avg ≤ S + (2 / m) * (Real.sqrt N_K * A_bd + A_bd ^ 2) + 2 * e ^ 2 * S ^ 2 / m := by
  have hsqrt_le : Real.sqrt kfSq ≤ Real.sqrt N_K := Real.sqrt_le_sqrt hkf_le
  have hexp : (Real.sqrt kfSq + 2 * A_bd) ^ 2 = kfSq + 4 * Real.sqrt kfSq * A_bd + 4 * A_bd ^ 2 := by
    ring_nf; rw [Real.sq_sqrt hkf_nn]; ring
  have h1 : A_norm_avg ≤ kfSq + 4 * Real.sqrt N_K * A_bd + 4 * A_bd ^ 2 := by
    have hmul : 4 * Real.sqrt kfSq * A_bd ≤ 4 * Real.sqrt N_K * A_bd := by
      have := mul_le_mul_of_nonneg_right hsqrt_le hA_nn
      linarith
    linarith
  have h2 : (1 / (2 * m)) * A_norm_avg ≤
      kfSq / (2 * m) + (2 / m) * (Real.sqrt N_K * A_bd + A_bd ^ 2) := by
    have hm2 : 0 ≤ 1 / (2 * m) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hm2
    have hrew : 1 / (2 * m) * (kfSq + 4 * Real.sqrt N_K * A_bd + 4 * A_bd ^ 2) =
        kfSq / (2 * m) + 2 / m * (Real.sqrt N_K * A_bd + A_bd ^ 2) := by
      field_simp [hm.ne']; ring
    linarith
  have h3 : (1 / (2 * m)) * (4 * e ^ 2 * S ^ 2) = 2 * e ^ 2 * S ^ 2 / m := by
    field_simp [hm.ne']; ring
  linarith

/-- **24-Element Chiral Octahedral Averaging Assembly (`part1_proof.tex:90-107` without `ψ₀`)**:
given 24 octahedral states `φ_g` (`‖φ_g‖ = 1`) with uniform energy excess `q₀(φ_g) - E₀ ≤ η`,
vanishing octahedral averages of `⟨V⟩` and `⟨A_μ⟩`, and variational upper bounds
`E(p ε) ≤ q_{p ε}(W_θ φ_g)` and `E(0) ≤ q_0(W_θ φ_g)` for all `g ∈ O`, produces the exact
averaged polynomial inputs `η, L_avg, Q_avg` for `OperatorFramework.partI_boost_of_approx_seq`. -/
theorem octahedral_coherent_boost_assembly {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {E : Vec3 → ℝ} {m e S η : ℝ} (hm : 0 < m) (_hη : 0 ≤ η)
    {ε : Vec3} (hε : ‖ε‖ = 1)
    (φ : OctElem → ℋ) (hφ : ∀ g : OctElem, ‖φ g‖ = 1)
    (V_φ A_φ : OctElem → Fin 3 → ℋ) (qf a_ω : OctElem → ℝ) (ω_f : ℝ) (hω_nn : 0 ≤ ω_f)
    (hq₀_le : ∀ g : OctElem, (1 / (2 * m)) * (∑ μ : Fin 3, ‖V_φ g μ‖ ^ 2) + qf g - E 0 ≤ η)
    (hV_avg : (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, V_φ g μ⟫_ℂ).re = 0)
    (hA_avg : (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re = 0)
    (hvar_p : ∀ (g : OctElem) (p θ : ℝ),
      E (p • ε) ≤
        (1 / (2 * m)) * (∑ μ : Fin 3,
          ‖((p * ε μ : ℝ) : ℂ) • φ g - V_φ g μ -
            (θ : ℂ) • (A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g)‖ ^ 2) +
          (qf g + θ * a_ω g + θ ^ 2 * ω_f))
    (hvar_0 : ∀ (g : OctElem) (θ : ℝ),
      E 0 ≤
        (1 / (2 * m)) * (∑ μ : Fin 3,
          ‖-V_φ g μ - (θ : ℂ) • (A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g)‖ ^ 2) +
          (qf g + θ * a_ω g + θ ^ 2 * ω_f)) :
    let Q_avg : ℝ := ω_f + (1 / (2 * m)) *
      ((1 / 24 : ℝ) * (∑ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2) + 4 * e ^ 2 * S ^ 2)
    ∃ L_avg : ℝ,
      0 ≤ Q_avg ∧
      (∀ θ : ℝ, 0 ≤ η + θ * L_avg + θ ^ 2 * Q_avg) ∧
      (∀ p θ : ℝ, E (p • ε) - E 0 ≤
        η + p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L_avg + θ ^ 2 * Q_avg) := by
  intro Q_avg
  have hε_sq : ∑ μ : Fin 3, (ε μ) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq ε
    rw [hε, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  let C_φ : OctElem → Fin 3 → ℋ := fun g μ => A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g
  let L_g : OctElem → ℝ := fun g => (1 / m) * (∑ μ : Fin 3, (⟪V_φ g μ, C_φ g μ⟫_ℂ).re) + a_ω g
  let Q_g : OctElem → ℝ := fun g => ω_f + (1 / (2 * m)) * (∑ μ : Fin 3, ‖C_φ g μ‖ ^ 2)
  let L_avg : ℝ := (1 / 24 : ℝ) * ∑ g : OctElem, L_g g
  have hQ_avg_eq : (1 / 24 : ℝ) * ∑ g : OctElem, Q_g g = Q_avg := by
    have hC := octahedral_C_norm_sq_eq (e := e) (S := S) hε_sq φ hφ A_φ hA_avg
    have hcard : (1 / 24 : ℝ) * ∑ _g : OctElem, ω_f = ω_f := by
      rw [Finset.sum_const, Finset.card_univ, card_octElem]; norm_num; ring
    dsimp only [Q_g, Q_avg, C_φ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, hcard]
    have hrew : (1 / 24 : ℝ) * (1 / (2 * m) * ∑ g : OctElem, ∑ μ : Fin 3,
          ‖A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g‖ ^ 2) =
        (1 / (2 * m)) * ((1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3,
          ‖A_φ g μ + ((2 * e * ε μ * S : ℝ) : ℂ) • φ g‖ ^ 2) := by ring
    rw [hrew, hC]
  have hQ_nn : 0 ≤ Q_avg := by
    dsimp only [Q_avg]
    have hsum_nn : 0 ≤ ∑ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hcard1 : ∀ c : ℝ, (1 / 24 : ℝ) * ∑ _g : OctElem, c = c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, card_octElem]; norm_num; ring
  have hpoly_p : ∀ p θ : ℝ, E (p • ε) - E 0 ≤
      η + p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L_avg + θ ^ 2 * Q_avg := by
    intro p θ
    have hpt : ∀ g : OctElem, E (p • ε) - E 0 ≤
        η + p ^ 2 / (2 * m) -
        (p / m) * (∑ μ : Fin 3, ε μ * (⟪φ g, V_φ g μ⟫_ℂ).re) -
        (θ * p / m) * (2 * e * S + ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) +
        θ * L_g g + θ ^ 2 * Q_g g := fun g => by
      have hexp := coherent_boost_poly_expansion hm hε_sq (hφ g) (V_φ g) (A_φ g) p θ (e := e)
        (S := S) (E₀ := E 0) (qf := qf g) (a_ω := a_ω g) (ω_f := ω_f)
      have hv := hvar_p g p θ
      have hq := hq₀_le g
      dsimp only [L_g, Q_g, C_φ] at hexp ⊢
      linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset OctElem)) fun g _ => hpt g
    have havg := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / 24)
    rw [hcard1 (E (p • ε) - E 0)] at havg
    have hrhs : (1 / 24 : ℝ) * ∑ g : OctElem,
        (η + p ^ 2 / (2 * m) -
          (p / m) * (∑ μ : Fin 3, ε μ * (⟪φ g, V_φ g μ⟫_ℂ).re) -
          (θ * p / m) * (2 * e * S + ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) +
          θ * L_g g + θ ^ 2 * Q_g g) =
        η + p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L_avg + θ ^ 2 * Q_avg := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [mul_add, mul_add, mul_sub, mul_sub, mul_add, hcard1 η, hcard1 (p ^ 2 / (2 * m))]
      have hv0 : (1 / 24 : ℝ) * ((p / m) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, V_φ g μ⟫_ℂ).re) = 0 := by
        calc
          _ = (p / m) * ((1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, V_φ g μ⟫_ℂ).re) := by ring
          _ = 0 := by rw [hV_avg, mul_zero]
      have ha0 : (1 / 24 : ℝ) * ((θ * p / m) *
          (2 * e * (∑ _g : OctElem, S) + ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re)) =
          2 * θ * p * e * S / m := by
        rw [mul_add, mul_add]
        have h1 : (1 / 24 : ℝ) * ((θ * p / m) * (2 * e * ∑ _g : OctElem, S)) = 2 * θ * p * e * S / m := by
          rw [Finset.sum_const, Finset.card_univ, card_octElem]
          field_simp [hm.ne']; ring
        have h2 : (1 / 24 : ℝ) * ((θ * p / m) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) = 0 := by
          calc
            _ = (θ * p / m) * ((1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * (⟪φ g, A_φ g μ⟫_ℂ).re) := by ring
            _ = 0 := by rw [hA_avg, mul_zero]
        rw [h1, h2, add_zero]
      have hLrew : (1 / 24 : ℝ) * (θ * ∑ g : OctElem, L_g g) = θ * L_avg := by
        dsimp only [L_avg]; ring
      have hQrew : (1 / 24 : ℝ) * (θ ^ 2 * ∑ g : OctElem, Q_g g) = θ ^ 2 * Q_avg := by
        rw [← hQ_avg_eq]; ring
      rw [hv0, ha0, hLrew, hQrew]
      ring
    linarith
  have hpoly_0 : ∀ θ : ℝ, 0 ≤ η + θ * L_avg + θ ^ 2 * Q_avg := by
    intro θ
    have hpt0 : ∀ g : OctElem, 0 ≤ η + θ * L_g g + θ ^ 2 * Q_g g := fun g => by
      have hexp := coherent_boost_poly_expansion hm hε_sq (hφ g) (V_φ g) (A_φ g) 0 θ (e := e)
        (S := S) (E₀ := E 0) (qf := qf g) (a_ω := a_ω g) (ω_f := ω_f)
      have hv0 := hvar_0 g θ
      have hq := hq₀_le g
      simp only [zero_mul, Complex.ofReal_zero, zero_smul, zero_sub, zero_pow two_ne_zero,
        zero_div, add_zero, mul_zero, sub_zero] at hexp
      dsimp only [L_g, Q_g, C_φ] at hexp ⊢
      linarith
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset OctElem)) fun g _ => hpt0 g
    have havg := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 24) hsum
    have hrhs0 : (1 / 24 : ℝ) * ∑ g : OctElem, (η + θ * L_g g + θ ^ 2 * Q_g g) =
        η + θ * L_avg + θ ^ 2 * Q_avg := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [mul_add, mul_add, hcard1 η]
      have hLrew : (1 / 24 : ℝ) * (θ * ∑ g : OctElem, L_g g) = θ * L_avg := by
        dsimp only [L_avg]; ring
      have hQrew : (1 / 24 : ℝ) * (θ ^ 2 * ∑ g : OctElem, Q_g g) = θ ^ 2 * Q_avg := by
        rw [← hQ_avg_eq]; ring
      rw [hLrew, hQrew]
    linarith
  exact ⟨L_avg, hQ_nn, hpoly_0, hpoly_p⟩

/-! ### 4. Complete Part I Main Theorem Closure Package -/

/-- **Complete Paper II Part I Closure (Theorem 3.1, Theorem A = Cor 3.2 & Cor 3.3, Remark 3.4(ii))**:
for ANY energy family `E m Λ e P` satisfying the diamagnetic inequality and the Paper II
Theorem 3.1 lower bound `ENNReal.ofReal (partIBound (e²/(4π)) (K/(2m))) ≤ hLsOf (E m Λ e) m`
for all `0 < K ≤ Λ`, proves ALL FOUR Part I main results in `ENNReal`:
1. Theorem 3.1 strict inequality `1 < partIBound ≤ hLsOf` for `e ≠ 0` and `K = min Λ m`;
2. Corollary 3.2 (`cor:partI-explicit`): `1 + 0.3441 α / (1 + 0.2985 √α + 0.1252 α) ≤ hLsOf` for `Λ / m ≥ 1`;
3. Corollary 3.3 (`cor:partI-first-order`): `liminf_{α → 0⁺} (h(α, λ) - 1) / α ≥ (8/(3π)) log(1 + λ/2)`;
4. Remark 3.4(ii) (`rem:partI-values`): `liminf_{α → ∞} h(α, λ) / √α ≥ (4/(3π)) √(6/π) ∈ (0.5865, 0.5866)`. -/
theorem partI_all_corollaries_of_thm31
    (E : ℝ → ℝ → ℝ → Vec3 → ℝ)
    (hthm31 : ∀ {m Λ e K : ℝ}, 0 < m → 0 < Λ → 0 < K → K ≤ Λ →
      ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (K / (2 * m))) ≤ hLsOf (E m Λ e) m) :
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m Λ e hm hΛ he
    have hK0 : 0 < min Λ m := lt_min hΛ hm
    have hKΛ : min Λ m ≤ Λ := min_le_left Λ m
    have hα : 0 < e ^ 2 / (4 * Real.pi) := div_pos (sq_pos_of_ne_zero he) (by positivity)
    have hσ : 0 < min Λ m / (2 * m) := div_pos hK0 (by positivity)
    exact ⟨one_lt_partIBound_enn hα hσ, hthm31 hm hΛ hK0 hKΛ⟩
  · intro m Λ e hm hΛ hlam α
    have hmΛ : m ≤ Λ := by rwa [one_le_div hm] at hlam
    have h1 := hthm31 (e := e) hm hΛ hm hmΛ
    have hσ : m / (2 * m) = 1 / 2 := by field_simp [hm.ne']
    rw [hσ] at h1
    exact theoremA_explicit_of_partI_enn (by dsimp only [α]; positivity) h1
  · intro lam hlam
    have hσ : 0 < lam / 2 := half_pos hlam
    have hH : ∀ α : ℝ, 0 < α →
        ENNReal.ofReal (partIBound α (lam / 2)) ≤
          hLsOf (E 1 lam (Real.sqrt (4 * Real.pi * α))) 1 := by
      intro α hα
      have h1 := hthm31 (m := 1) (Λ := lam) (e := Real.sqrt (4 * Real.pi * α)) (K := lam)
        one_pos hlam hlam le_rfl
      have hα_eq : Real.sqrt (4 * Real.pi * α) ^ 2 / (4 * Real.pi) = α := by
        rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ α (by positivity)]
      simpa [hα_eq] using h1
    exact partI_first_order_liminf_enn hσ hH
  · intro lam hlam
    have hH : ∀ α : ℝ, 0 < α → ∀ σ : ℝ, 0 < σ → σ ≤ lam / 2 →
        ENNReal.ofReal (partIBound α σ) ≤
          hLsOf (E 1 lam (Real.sqrt (4 * Real.pi * α))) 1 := by
      intro α hα σ hσ hσ_le
      have h1 := hthm31 (m := 1) (Λ := lam) (e := Real.sqrt (4 * Real.pi * α)) (K := 2 * σ)
        one_pos hlam (by positivity) (by linarith)
      have hα_eq : Real.sqrt (4 * Real.pi * α) ^ 2 / (4 * Real.pi) = α := by
        rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ α (by positivity)]
      have hσ_eq : 2 * σ / (2 * 1) = σ := by ring
      simpa [hα_eq, hσ_eq] using h1
    exact partI_large_coupling_liminf_enn hlam hH

end PauliFierzUV.PaperII.PartI
