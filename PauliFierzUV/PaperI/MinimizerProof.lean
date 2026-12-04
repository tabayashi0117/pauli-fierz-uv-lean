import PauliFierzUV.Foundations.Analysis.Polynomials.SharpNash
import PauliFierzUV.PaperI.FunctionalScalingExt

/-!
# Paper I, Proposition B.1 (`prop:F1`) and Appendix B.2: Unconditional Minimizer & Exact Constant

Paper I is arXiv:2610.34122. Combining the 3D sharp Nash inequality
(`Foundations.Analysis.sharpNash_3D`), the explicit radial minimizer `uStar`
(`PaperI.MinimizerODE`), the `H¹ ∩ L¹` variational comparison functional `pfFinfH1`
(`PaperI.FunctionalScalingExt`), and the rational interval enclosures
(`PaperI.ConstantsEnclosure`), this module proves unconditionally:

1. `nashConst3D_eq_nashConst3DAt`: identification of `PaperI.nashConst3D` with
   `Foundations.Analysis.nashConst3DAt x1Root`.
2. `paperI_sharpNash_3D`: the sharp 3D Nash inequality for every `(u, g) ∈ H¹(ℝ³; ℂ) ∩ L¹(ℝ³; ℂ)`,
   with equality attained by `uRad`.
3. `pfFinfH1_eq_F1Closed` & `pfFinfH1_eq_nash_formula`: unconditional evaluation of the
   variational constant `F[1] = pfFinfH1 3 1 1` to both closed forms of Proposition B.1(b).
4. `paperI_proposition_B1`: complete bundled Proposition B.1 (`prop:F1`) (a) & (b).
5. `pfFinfH1_enclosure`, `pfCE_enclosure`, `pfCAlpha_enclosure`: unconditional 27–29 digit
   interval enclosures of the actual variational constants `F[1]`, `c_e`, and `c_α` (Appendix B.2).
-/

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS

/-- Exact agreement between `PaperI.nashConst3D` and `Foundations.Analysis.nashConst3DAt x1Root`. -/
theorem nashConst3D_eq_nashConst3DAt : nashConst3D = nashConst3DAt x1Root := by
  have hx := x1Root_pos
  have hpi := pi_pos
  have hL_pos : 0 < nashConst3D := nashConst3D_pos
  have hR_pos : 0 < nashConst3DAt x1Root := nashConst3DAt_pos hx
  suffices h3 : nashConst3D ^ (3 : ℕ) = nashConst3DAt x1Root ^ (3 : ℕ) by
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hR_pos.le h3.le)
      (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hL_pos.le h3.ge)
  rw [nashConst3DAt_pow_three hx]
  unfold nashConst3D
  rw [div_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast (5 ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
    ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((4 * π / 3) ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * π / 3)]
  norm_num
  ring

/-- **Sharp 3D Nash inequality** for every `(u, g) ∈ H¹(ℝ³; ℂ) ∩ L¹(ℝ³; ℂ)` with Paper I's
explicit constant `nashConst3D` (equality attained by `uRad`, see `uRad_nash_equality`). -/
theorem paperI_sharpNash_3D {u : Vec3 → ℂ} {g : Vec3 → Vec3C}
    (hu : HasWeakGradOn Set.univ u g) (hu_L1 : Integrable u volume) :
    (∫ x : Vec3, ‖u x‖ ^ 2) ^ (5 / 3 : ℝ)
      ≤ nashConst3D * (∫ x : Vec3, ‖g x‖ ^ 2) * (∫ x : Vec3, ‖u x‖) ^ (4 / 3 : ℝ) := by
  rw [nashConst3D_eq_nashConst3DAt]
  exact sharpNash_3D x1Root_mem_Ioo.1 x1Root_mem_Ioo.2 x1Root_sin_eq hu hu_L1

/-- **Proposition B.1(b), unconditional evaluation of `F[1]`**:
the full `H¹(ℝ³) ∩ L¹(ℝ³)` comparison infimum `pfFinfH1 3 1 1` equals `F1Closed x1Root`. -/
theorem pfFinfH1_eq_F1Closed : pfFinfH1 3 1 1 = F1Closed x1Root :=
  pfFinfH1_eq_F1Closed_of_sharpNash fun _ _ hu hu_L1 => paperI_sharpNash_3D hu hu_L1

/-- **Proposition B.1(b), second expression**: `F[1] = (7/4) (2/3)^(3/7) C_N^(-3/7)`. -/
theorem pfFinfH1_eq_nash_formula :
    pfFinfH1 3 1 1 = (7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) * nashConst3D ^ (-3 / 7 : ℝ) := by
  rw [pfFinfH1_eq_F1Closed, F1Closed_eq_nash_formula]

/-- **Unconditional `F_λ[β]` closed form in `d = 3`**:
for `λ > 0` and `β > 0`, `F_λ[β] = λ^(3/7) β^(4/7) F1Closed x1Root`. -/
theorem pfFinfH1_lambda_eq_F1Closed {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    pfFinfH1 3 lam β = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * F1Closed x1Root := by
  rw [pfFinfH1_lambda_scaling_dim3 hlam hβ, pfFinfH1_eq_F1Closed]

/-- **Paper I, Proposition B.1 (`prop:F1`) (a) & (b)**:
1. `F[1] = pfFinfH1 3 1 1` is attained in `C¹_c(ℝ³; ℝ) ∩ H¹(ℝ³) ∩ L¹(ℝ³)` by the explicit
   nonnegative radial minimizer `uStar`, with `‖uStar‖₂ = 1` and
   `(1/2) ∫ ‖∇ uStar‖² + ∫ ‖uStar‖ = F[1]`.
2. Both closed-form expressions hold: `F[1] = F1Closed x1Root = (7/4)(2/3)^(3/7) C_N^(-3/7)`,
   where `C_N = nashConst3D` is the sharp constant in the 3D Nash inequality (attained by `uRad`). -/
theorem paperI_proposition_B1 :
    (ContDiff ℝ 1 uStar ∧ HasCompactSupport uStar ∧ (∀ x, 0 ≤ uStar x) ∧
      (∫ x : Vec3, (uStar x) ^ 2 = 1) ∧
      pfCompEnergy 1 1 (fun x => (uStar x : ℂ)) (gradC uStar) = pfFinfH1 3 1 1) ∧
    (pfFinfH1 3 1 1 = F1Closed x1Root ∧
      pfFinfH1 3 1 1 = (7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) * nashConst3D ^ (-3 / 7 : ℝ)) ∧
    (∀ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
      HasWeakGradOn Set.univ u g → Integrable u volume →
      (∫ x : Vec3, ‖u x‖ ^ 2) ^ (5 / 3 : ℝ)
        ≤ nashConst3D * (∫ x : Vec3, ‖g x‖ ^ 2) * (∫ x : Vec3, ‖u x‖) ^ (4 / 3 : ℝ)) ∧
    ((∫ x : Vec3, (uRad x) ^ 2) ^ (5 / 3 : ℝ)
      = nashConst3D * (∫ x : Vec3, ‖gradURad x‖ ^ 2) * (∫ x : Vec3, uRad x) ^ (4 / 3 : ℝ)) := by
  refine ⟨⟨contDiff_uStar, hasCompactSupport_uStar, uStar_nonneg, integral_uStar_L2_sq, ?_⟩,
    ⟨pfFinfH1_eq_F1Closed, pfFinfH1_eq_nash_formula⟩,
    fun _ _ hu hu_L1 => paperI_sharpNash_3D hu hu_L1, uRad_nash_equality⟩
  rw [pfFinfH1_eq_F1Closed]
  unfold pfCompEnergy
  have hgrad : ∀ x : Vec3, ‖gradC uStar x‖ ^ 2 = ∑ k : Fin 3, (fderiv ℝ uStar x (stdBasis k)) ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [gradC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have habs : ∀ x : Vec3, ‖(uStar x : ℂ)‖ = |uStar x| := fun x => by
    simp [Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hgrad, habs, one_mul]
  exact uStar_energy_eq_F1Closed

/-- Paper I physical-units coupling constants `c_e = (6π²)^(-4/7) F[1]` and
`c_α = (4π)^(2/7) c_e` defined directly from the variational infimum `F[1] = pfFinfH1 3 1 1`. -/
def pfCE : ℝ := cEClosed (pfFinfH1 3 1 1)

def pfCAlpha : ℝ := cAlphaClosed (pfFinfH1 3 1 1)

/-- **Appendix B.2, unconditional enclosure of `F[1] = pfFinfH1 3 1 1`**. -/
theorem pfFinfH1_enclosure :
    (4964615752497504363152959214 : ℝ) / 1000000000000000000000000000 < pfFinfH1 3 1 1 ∧
    pfFinfH1 3 1 1 < (4964615752497504363152959215 : ℝ) / 1000000000000000000000000000 := by
  rw [pfFinfH1_eq_F1Closed]
  exact F1Closed_enclosure

/-- **Appendix B.2, unconditional enclosure of `c_e = (6π²)^(-4/7) F[1]`**. -/
theorem pfCE_enclosure :
    (48201050176893950665949395426 : ℝ) / 100000000000000000000000000000 < pfCE ∧
    pfCE < (48201050176893950665949395427 : ℝ) / 100000000000000000000000000000 := by
  unfold pfCE
  rw [pfFinfH1_eq_F1Closed]
  exact cEClosed_enclosure

/-- **Appendix B.2, unconditional enclosure of `c_α = (4π)^(2/7) c_e`**. -/
theorem pfCAlpha_enclosure :
    (9933824009729449788048457056 : ℝ) / 10000000000000000000000000000 < pfCAlpha ∧
    pfCAlpha < (9933824009729449788048457057 : ℝ) / 10000000000000000000000000000 := by
  unfold pfCAlpha
  rw [pfFinfH1_eq_F1Closed]
  exact cAlphaClosed_enclosure

end PauliFierzUV.PaperI
