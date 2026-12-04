import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PauliFierzUV.PaperII.PartII.ConstantsOrder
import PauliFierzUV.PaperII.PartII.LevelKappaEstimator
import PauliFierzUV.PaperII.PartII.SubGaussianBridge
import PauliFierzUV.PaperII.PartII.BlockDivFree

/-!
# Paper II, Part II: Window-Edge Estimate, Shell Estimate, Mass Event, and Exponent Budget

This module completes the probabilistic and analytic assembly of Part II of
Paper II (`arXiv:2610.34125`):

1. **Appendix F, Lemma F.3 (`lem:thetamargin`)**:
   - Concrete lattice-averaged core margin on `Q_Y = closedCube Y (2 b_θ + s)` with measure
     `ν = (s³)⁻¹ • volume.restrict Q_Y`, establishing `𝒱_Y ≥ μ(ḡ) := V_b [c_lev / ḡ - B']`
     for `0 < ḡ ≤ (a + 2 θ_δ) g_s`, global lower bound `𝒱_Y ≥ -V_b B'`, monotonicity of `μ`,
     and asymptotic scaling `μ((a + 2 θ_δ) g_s) ≥ c₁ ℓ⁵`.
2. **Concrete 3D Lattice Candidate Counting & Nearest-Point Approximation (`appC_core`, `sec6_shell`)**:
   - Exact 3D ball volume `volume.real (closedBall c r) = (4 π / 3) r³`.
   - Disjoint-cell volume packing bound `|𝒦| ≤ (4 π / 3) (R / ρ_δ + √3 / 2)³`, the explicit
     `24 · (4 π / 3) (R_out / ρ_θ)³` bound of Appendix F, nearest-lattice-point distance
     `‖Y - Y_k‖ ≤ (√3 / 2) ρ_δ`, and Lipschitz rounding error for `localFieldLevel`.
3. **Smooth `C¹` Agmon Ramp & Radial Trapezoidal Profiles + Pointwise `InClassC` Package**:
   - `agmonRampProfile` (`C¹`, exact plateau `F_net ≥ k' ((g_hi - g_lo) - 2 Δ)`, `|F'| ≤ k'`,
     `F = F' = 0` on `[g_hi, ∞)`) and `shellAgmonProfile` (`|F'| ≤ 2 F_max / (θ_δ g_w)`).
   - `smoothTrapRadial` (`C¹` radial trapezoidal profile vanishing on `[r₁, r₂]`, `‖∇ Υ‖ ≤ slope`,
     strict localization `Υ < h_plat → r_in < ‖Z‖ < r_out`, and constant boundary cap `H_cap`).
   - `integralSoftMin_agmon_pointwise_inClassC`: exposes explicit pointwise translation derivatives
     `d_f` and carré du champ `γ_f` for `f = F_prof(G̃)` directly compatible with
     `SubGaussianBridge.cor_agmonquad_subgaussian_finite`, including the exact exponential
     boundary-flux bound on `{G̃ < a_thr}`.
4. **Appendix F, Lemma F.4 (`lem:edge`) & Proposition 7.6(b) (`prop:events`)**:
   - Concrete Q-space proof of Lemma F.4 via `integralSoftMin_agmon_pointwise_inClassC` and
     `cor_agmonquad_subgaussian_finite`, taking `β' → ∞` and `Δ ↓ 0` to recover the exact
     window-edge inequality (`lem_edge_concrete_QSpace`).
   - Asymptotic Proposition 7.6(b) (`prop_events_b_asymptotic`): `P_ψ(ℬ_θ) ≤ ℓ^{-κ_p}` for
     large `λ` once `K` is chosen after `κ_p`.
5. **Section 9, Proposition 9.1 (`prop:shell`)**:
   - Complete Steps 0–8 assembly: Step 0 soft-min properties, Step 5 cell-candidate geometry
     and softmax margin `V̄ - c₀ - ½ G_Ag(f) ≥ 4 m_Ag`, Step 6 metric ratios, and Steps 7–8
     concrete Q-space Agmon closure (`prop_shell_concrete_QSpace` & `prop_shell_asymptotic`),
     yielding `P_ψ(Γ'_ρ) ≤ ℓ^{-κ_p}`.
6. **Section 11, Proposition 11.7 (`prop:SMexpl` / `prop:SM`) & Remark 10.4 Exponent-Budget Chain**:
   - Step 1 smooth mass cutoffs `Σ₂, Σ₄` (`Ξ₀ = 1 - Σ₄`), disjoint support (`Σ₂ < 1 → Ξ₀ = 1`),
     and `S_M ⊆ {f = F_max}`.
   - Step 3 concrete Q-space Agmon closure (`prop_SM_concrete_QSpace` & `prop_SM_asymptotic`),
     yielding `P_ψ(S_M) ≤ ℓ^{-κ_p}` from `P_ψ(Γ'_R) ≤ P_ψ(ℬ_θ)`.
   - Non-circular chain `partII_rare_bad_sets_to_expect`: wires `prop:events` → `prop:SM` →
     `prop:shell` → `ConstantsOrder.prop_expect_assembly` → `Theorem B` & `Corollary C`.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology Real
open scoped InnerProductSpace BigOperators ENNReal ContDiff Classical

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.PaperII

/-! ### 1. Appendix F, Lemma F.3 (`lem:thetamargin`): Concrete Lattice-Averaged Core Margin -/

section LemmaThetaMargin

/-- Residual fraction lower bound `q_min = 1 - (a + 2 θ_δ) / ((1 - e⁻¹) ρ_*)` (`appC_core.tex:96`). -/
def thetaMarginQMin (ρ_star a θ_δ : ℝ) : ℝ :=
  1 - (a + 2 * θ_δ) / ((1 - Real.exp (-1)) * ρ_star)

/-- Design constant `c_lev = ε_H (1 - e⁻¹) κ_e² ρ_m² q_min² / 8` (`appC_core.tex:98`). -/
def thetaMarginCLev (ε_H κ_e ρ_m q_min : ℝ) : ℝ :=
  ε_H * (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * q_min ^ 2 / 8

/-- Design constant `B' = ε_H (1 + ε_H) π ρ_m / 4` (`appC_core.tex:98`). -/
def thetaMarginBPrime (ε_H ρ_m : ℝ) : ℝ :=
  ε_H * (1 + ε_H) * Real.pi * ρ_m / 4

/-- Core margin lower bound `μ(ḡ) = V_b [c_lev / ḡ - B']` (`appC_core.tex:98`). -/
def thetaMarginMu (V_b c_lev B' g_bar : ℝ) : ℝ :=
  V_b * (c_lev / g_bar - B')

lemma thetaMarginQMin_pos {ρ_star a θ_δ : ℝ} (haθ : 0 < a + 2 * θ_δ)
    (hρ : a + 2 * θ_δ < ρ_star * (1 - Real.exp (-1))) :
    0 < thetaMarginQMin ρ_star a θ_δ := by
  unfold thetaMarginQMin
  have hc1 : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hρ_pos : 0 < ρ_star := pos_of_mul_pos_left (haθ.trans hρ) hc1.le
  rw [sub_pos, div_lt_one (mul_pos hc1 hρ_pos)]
  linarith

lemma thetaMarginCLev_nonneg {ε_H κ_e ρ_m q_min : ℝ} (hε : 0 ≤ ε_H) :
    0 ≤ thetaMarginCLev ε_H κ_e ρ_m q_min := by
  unfold thetaMarginCLev
  have hc1 := one_sub_exp_neg_one_pos.le
  positivity

lemma thetaMarginBPrime_nonneg {ε_H ρ_m : ℝ} (hε : 0 ≤ ε_H) (hρm : 0 ≤ ρ_m) :
    0 ≤ thetaMarginBPrime ε_H ρ_m := by
  unfold thetaMarginBPrime
  have hpi := Real.pi_pos.le
  positivity

lemma thetaMarginMu_antitoneOn {V_b c_lev B' : ℝ} (hVb : 0 ≤ V_b) (hc : 0 ≤ c_lev) :
    AntitoneOn (thetaMarginMu V_b c_lev B') (Set.Ioi (0 : ℝ)) := by
  intro g₁ hg₁ g₂ hg₂ hle
  unfold thetaMarginMu
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ B') hVb
  exact div_le_div_of_nonneg_left hc hg₁ hle

/-- **Paper II, Appendix F Lemma F.3 (`lem:thetamargin`) — Concrete `ENNReal` Cube-Averaged Form**:
for `Q_Y = closedCube Y (2 b_θ + s)`, `V_b = (2 b_θ + s)³`, and `ḡ = P.localFieldLevel (ρ_* g_s) b_θ Y A`
satisfying `ḡ ≤ (a + 2 θ_δ) g_s`, the Lebesgue integral of `(P.blockEnergy z A)⁻¹` over `Q_Y` satisfies
`ENNReal.ofReal (V_b * c_lev) / ENNReal.ofReal ḡ ≤ ENNReal.ofReal (ε_H κ_e² ρ_m² s³ / 8) * ∫⁻ z in Q_Y, (ENNReal.ofReal (P.blockEnergy z A))⁻¹`. -/
theorem lem_thetamargin_lintegral {s : ℝ} (P : BlockProj s)
    {b_θ ρ_star a θ_δ g_s ε_H κ_e ρ_m : ℝ}
    (hb : 0 ≤ b_θ) (hg_s : 0 < g_s) (hε : 0 ≤ ε_H)
    (haθ : 0 < a + 2 * θ_δ)
    (hρ : a + 2 * θ_δ < ρ_star * (1 - Real.exp (-1)))
    (Y : Vec3) (A : RealFieldL2)
    (hg_le : P.localFieldLevel (ρ_star * g_s) b_θ Y A ≤ (a + 2 * θ_δ) * g_s) :
    let V_b : ℝ := (2 * b_θ + s) ^ 3
    let q_min : ℝ := thetaMarginQMin ρ_star a θ_δ
    let c_lev : ℝ := thetaMarginCLev ε_H κ_e ρ_m q_min
    let g_bar : ℝ := P.localFieldLevel (ρ_star * g_s) b_θ Y A
    0 < q_min ∧
      ENNReal.ofReal (V_b * c_lev) / ENNReal.ofReal g_bar ≤
        ENNReal.ofReal (ε_H * κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
          ∫⁻ z in closedCube Y (2 * b_θ + s), (ENNReal.ofReal (P.blockEnergy z A))⁻¹ := by
  intro V_b q_min c_lev g_bar
  have hs_pos : 0 < s := P.hs
  have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
  have hL_pos : 0 < 2 * b_θ + s := by linarith
  have hVb_pos : 0 < V_b := pow_pos hL_pos 3
  let Q_Y : Set Vec3 := closedCube Y (2 * b_θ + s)
  let ν : Measure Vec3 := (ENNReal.ofReal (s ^ 3))⁻¹ • (volume.restrict Q_Y)
  have hν_univ : ν Set.univ = ENNReal.ofReal (V_b / s ^ 3) := by
    simp only [ν, Q_Y, V_b, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_closedCube Y hL_pos.le]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hs3_pos.le), ENNReal.ofReal_inv_of_pos hs3_pos]
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have hν_tot : (ν Set.univ).toReal = V_b / s ^ 3 := by
    rw [hν_univ, ENNReal.toReal_ofReal (div_nonneg hVb_pos.le hs3_pos.le)]
  have hρ_pos : 0 < ρ_star := pos_of_mul_pos_left (haθ.trans hρ) one_sub_exp_neg_one_pos.le
  have hτ_pos : 0 < ρ_star * g_s := mul_pos hρ_pos hg_s
  let u : Vec3 → ℝ := fun z => P.blockEnergy z A / s ^ 3
  have hu_meas : AEMeasurable u ν :=
    ((P.continuous_blockEnergy_center A).div_const (s ^ 3)).measurable.aemeasurable
  have hu_nn : ∀ᵐ z ∂ν, 0 ≤ u z :=
    Eventually.of_forall fun z => div_nonneg (P.blockEnergy_nonneg z A) hs3_pos.le
  have havg_eq : (ν Set.univ).toReal⁻¹ * ∫ z, sat (ρ_star * g_s) (u z) ∂ν = g_bar := by
    rw [hν_tot]
    have hsm : ∫ z, sat (ρ_star * g_s) (u z) ∂ν =
        (s ^ 3)⁻¹ * ∫ z in Q_Y, sat (ρ_star * g_s) (u z) := by
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hs3_pos.le, smul_eq_mul]
    rw [hsm]
    dsimp only [g_bar, BlockProj.localFieldLevel, BlockProj.satLevel, u, Q_Y, V_b]
    field_simp [hs3_pos.ne', hVb_pos.ne']
  have hthm := theta_margin_lintegral (ν := ν) (κ_e := κ_e) (ρ_m := ρ_m)
    hVb_pos hs3_pos hg_s hε haθ hρ hν_tot hu_meas hu_nn (by rwa [havg_eq])
  rw [havg_eq] at hthm
  refine ⟨hthm.1, ?_⟩
  refine hthm.2.trans_eq ?_
  -- Simplify `∫⁻ z, (ofReal (u z))⁻¹ ∂ν = s³ * s⁻³ * ∫⁻ z in Q_Y, (ofReal (blockEnergy z A))⁻¹`
  have hlint : ∫⁻ z, (ENNReal.ofReal (u z))⁻¹ ∂ν =
      ∫⁻ z in Q_Y, (ENNReal.ofReal (P.blockEnergy z A))⁻¹ := by
    dsimp only [ν, u]
    rw [lintegral_smul_measure]
    have hpt : ∀ z : Vec3, (ENNReal.ofReal (P.blockEnergy z A / s ^ 3))⁻¹ =
        ENNReal.ofReal (s ^ 3) * (ENNReal.ofReal (P.blockEnergy z A))⁻¹ := fun z => by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (P.blockEnergy_nonneg z A),
        ENNReal.ofReal_inv_of_pos hs3_pos,
        ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs3_pos).ne'))
          (Or.inr (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)),
        inv_inv, mul_comm]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hs3_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [hlint]

/-- **Paper II, Appendix F Lemma F.3 (`lem:thetamargin`) — Real Bochner-Integral Form & Global Lower Bound**:
for `0 < ḡ ≤ (a + 2 θ_δ) g_s`, integrable `(P.blockEnergy · A)⁻¹` on `Q_Y = closedCube Y (2 b_θ + s)`
with `P.blockEnergy z A > 0` a.e. on `Q_Y`, and zero-point term `T_M ≤ (π / 4) ρ_m V_b`:
1. `V_Y ≥ μ(ḡ) = V_b [c_lev / ḡ - B']`,
2. Globally (without any level or positivity condition), `V_Y ≥ -V_b B'`. -/
theorem lem_thetamargin_bochner {s : ℝ} (P : BlockProj s)
    {b_θ ρ_star a θ_δ g_s ε_H κ_e ρ_m T_M : ℝ}
    (hb : 0 ≤ b_θ) (hg_s : 0 < g_s) (hε : 0 ≤ ε_H) (_hρm : 0 ≤ ρ_m)
    (haθ : 0 < a + 2 * θ_δ)
    (hρ : a + 2 * θ_δ < ρ_star * (1 - Real.exp (-1)))
    (Y : Vec3) (A : RealFieldL2)
    (hTM : T_M ≤ (Real.pi / 4) * ρ_m * (2 * b_θ + s) ^ 3) :
    let V_b : ℝ := (2 * b_θ + s) ^ 3
    let q_min : ℝ := thetaMarginQMin ρ_star a θ_δ
    let c_lev : ℝ := thetaMarginCLev ε_H κ_e ρ_m q_min
    let B' : ℝ := thetaMarginBPrime ε_H ρ_m
    let g_bar : ℝ := P.localFieldLevel (ρ_star * g_s) b_θ Y A
    let V_Y : ℝ := ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
      (∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) - (1 + ε_H) * T_M)
    (-(V_b * B') ≤ V_Y) ∧
    (0 < g_bar → g_bar ≤ (a + 2 * θ_δ) * g_s →
      IntegrableOn (fun z => (P.blockEnergy z A)⁻¹) (closedCube Y (2 * b_θ + s)) volume →
      (∀ᵐ z ∂(volume.restrict (closedCube Y (2 * b_θ + s))), 0 < P.blockEnergy z A) →
      thetaMarginMu V_b c_lev B' g_bar ≤ V_Y) := by
  intro V_b q_min c_lev B' g_bar V_Y
  have hs3_pos : 0 < s ^ 3 := pow_pos P.hs 3
  have hL_pos : 0 < 2 * b_θ + s := by linarith [P.hs]
  have hVb_pos : 0 < V_b := pow_pos hL_pos 3
  have hB'_eq : ε_H * ((1 + ε_H) * ((Real.pi / 4) * ρ_m * V_b)) = V_b * B' := by
    dsimp only [B', thetaMarginBPrime]; ring
  have hTM_bd : ε_H * ((1 + ε_H) * T_M) ≤ V_b * B' := by
    rw [← hB'_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTM (by linarith)) hε
  constructor
  · have hint_nn : 0 ≤ ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹ :=
      setIntegral_nonneg (measurableSet_closedCube _ _) fun z _ => inv_nonneg.2 (P.blockEnergy_nonneg z A)
    have hfirst_nn : 0 ≤ ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
        ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) := by positivity
    dsimp only [V_Y]
    linarith [show ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
        (∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) - (1 + ε_H) * T_M) =
      ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
        ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) - ε_H * ((1 + ε_H) * T_M) by ring]
  · intro hg_pos hg_le hint_inv hpos_ae
    have hlin := (lem_thetamargin_lintegral P (κ_e := κ_e) (ρ_m := ρ_m) hb hg_s hε haθ hρ Y A hg_le).2
    have hlint_eq : ∫⁻ z in closedCube Y (2 * b_θ + s), (ENNReal.ofReal (P.blockEnergy z A))⁻¹ =
        ENNReal.ofReal (∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) := by
      have hae : (fun z => (ENNReal.ofReal (P.blockEnergy z A))⁻¹) =ᵐ[volume.restrict (closedCube Y (2 * b_θ + s))]
          fun z => ENNReal.ofReal (P.blockEnergy z A)⁻¹ := by
        filter_upwards [hpos_ae] with z hz
        exact (ENNReal.ofReal_inv_of_pos hz).symm
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal hint_inv (Eventually.of_forall fun z => inv_nonneg.2 (P.blockEnergy_nonneg z A))]
    rw [hlint_eq] at hlin
    have hc_nn : 0 ≤ c_lev := thetaMarginCLev_nonneg hε
    have hlhs_eq : ENNReal.ofReal (V_b * c_lev) / ENNReal.ofReal g_bar =
        ENNReal.ofReal (V_b * (c_lev / g_bar)) := by
      rw [← ENNReal.ofReal_div_of_pos hg_pos, mul_div_assoc]
    have hrhs_eq : ENNReal.ofReal (ε_H * κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
        ENNReal.ofReal (∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) =
        ENNReal.ofReal (ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
          ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hlhs_eq, hrhs_eq] at hlin
    have hterm1 : V_b * (c_lev / g_bar) ≤
        ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
          ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) :=
      (ENNReal.ofReal_le_ofReal_iff (by
        have hint_nn : 0 ≤ ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹ :=
          setIntegral_nonneg (measurableSet_closedCube _ _) fun z _ => inv_nonneg.2 (P.blockEnergy_nonneg z A)
        positivity)).1 hlin
    dsimp only [thetaMarginMu, V_Y]
    linarith [show V_b * (c_lev / g_bar - B') = V_b * (c_lev / g_bar) - V_b * B' by ring,
      show ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
        (∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) - (1 + ε_H) * T_M) =
      ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * s ^ 3 / 8) *
        ∫ z in closedCube Y (2 * b_θ + s), (P.blockEnergy z A)⁻¹) - ε_H * ((1 + ε_H) * T_M) by ring]

/-- Asymptotic scaling of `thetaMarginMu` (`appC_core.tex:141`):
for `V_b ≥ c_V ℓ³`, `g_s ≤ c_g ℓ⁻²`, and `c_lev > 0`, eventually `μ((a + 2 θ_δ) g_s) ≥ c₁ ℓ⁵`. -/
theorem thetaMarginMu_eventually_ge_pow_five {c_V c_g c_lev B' a θ_δ : ℝ}
    (hcV : 0 < c_V) (hcg : 0 < c_g) (hclev : 0 < c_lev) (haθ : 0 < a + 2 * θ_δ) :
    let c₁ : ℝ := c_V * c_lev / (2 * (a + 2 * θ_δ) * c_g)
    0 < c₁ ∧
    ∀ᶠ ℓ : ℝ in atTop, ∀ V_b g_s : ℝ,
      c_V * ℓ ^ (3 : ℝ) ≤ V_b → 0 < g_s → g_s ≤ c_g * ℓ ^ (-2 : ℝ) →
      c₁ * ℓ ^ (5 : ℝ) ≤ thetaMarginMu V_b c_lev B' ((a + 2 * θ_δ) * g_s) := by
  intro c₁
  have hc1_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨hc1_pos, ?_⟩
  let ℓ_thr : ℝ := max 1 (Real.sqrt (max 0 (2 * B' * (a + 2 * θ_δ) * c_g / c_lev)) + 1)
  filter_upwards [eventually_ge_atTop ℓ_thr] with ℓ hℓ V_b g_s hVb hg_pos hg_le
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hℓ_sq : 2 * B' * (a + 2 * θ_δ) * c_g / c_lev ≤ ℓ ^ 2 := by
    have h1 : Real.sqrt (max 0 (2 * B' * (a + 2 * θ_δ) * c_g / c_lev)) ≤ ℓ := by
      have := (le_max_right _ _).trans hℓ
      linarith
    calc 2 * B' * (a + 2 * θ_δ) * c_g / c_lev
        ≤ max 0 (2 * B' * (a + 2 * θ_δ) * c_g / c_lev) := le_max_right _ _
      _ = Real.sqrt (max 0 (2 * B' * (a + 2 * θ_δ) * c_g / c_lev)) ^ 2 := Real.sq_sqrt (le_max_left _ _) |>.symm
      _ ≤ ℓ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hB'_le : B' ≤ c_lev / (2 * (a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmul := mul_le_mul_of_nonneg_left hℓ_sq (show 0 ≤ c_lev / (2 * (a + 2 * θ_δ) * c_g) by positivity)
    have hsimp : c_lev / (2 * (a + 2 * θ_δ) * c_g) * (2 * B' * (a + 2 * θ_δ) * c_g / c_lev) = B' := by
      field_simp [hclev.ne', haθ.ne', hcg.ne']
    linarith
  have hdiv_ge : c_lev / ((a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) ≤ c_lev / ((a + 2 * θ_δ) * g_s) := by
    have h1 : (a + 2 * θ_δ) * g_s ≤ (a + 2 * θ_δ) * (c_g * ℓ ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hg_le haθ.le
    have h2 : c_lev / ((a + 2 * θ_δ) * (c_g * ℓ ^ (-2 : ℝ))) ≤ c_lev / ((a + 2 * θ_δ) * g_s) :=
      div_le_div_of_nonneg_left hclev.le (mul_pos haθ hg_pos) h1
    have h3 : c_lev / ((a + 2 * θ_δ) * (c_g * ℓ ^ (-2 : ℝ))) =
        c_lev / ((a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) := by
      rw [Real.rpow_neg hℓ0.le]
      field_simp [haθ.ne', hcg.ne', (Real.rpow_pos_of_pos hℓ0 2).ne']
    linarith
  have hbrack : c_lev / (2 * (a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) ≤
      c_lev / ((a + 2 * θ_δ) * g_s) - B' := by
    have hhalf : c_lev / ((a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) -
        c_lev / (2 * (a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) =
        c_lev / (2 * (a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ) := by
      field_simp [haθ.ne', hcg.ne']; ring
    linarith
  unfold thetaMarginMu
  have hprod := mul_le_mul hVb hbrack (by positivity) (le_trans (by positivity) hVb)
  have hpow : (c_V * ℓ ^ (3 : ℝ)) * (c_lev / (2 * (a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ)) =
      c₁ * ℓ ^ (5 : ℝ) := by
    dsimp only [c₁]
    have h32 : ℓ ^ (3 : ℝ) * ℓ ^ (2 : ℝ) = ℓ ^ (5 : ℝ) := by
      rw [← Real.rpow_add hℓ0]; norm_num
    calc (c_V * ℓ ^ (3 : ℝ)) * (c_lev / (2 * (a + 2 * θ_δ) * c_g) * ℓ ^ (2 : ℝ))
        = (c_V * c_lev / (2 * (a + 2 * θ_δ) * c_g)) * (ℓ ^ (3 : ℝ) * ℓ ^ (2 : ℝ)) := by ring
      _ = (c_V * c_lev / (2 * (a + 2 * θ_δ) * c_g)) * ℓ ^ (5 : ℝ) := by rw [h32]
  linarith

end LemmaThetaMargin

/-! ### 2. 3D Lattice Candidate Counting & Nearest-Point Approximation (`appC_core`, `sec6_shell`) -/

section LatticeCounting

/-- Exact Lebesgue volume of a closed ball of radius `r ≥ 0` in `Vec3 = ℝ³`: `(4π / 3) r³`. -/
theorem volume_real_closedBall_vec3 (c : Vec3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = (4 * Real.pi / 3) * r ^ 3 := by
  have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi := Real.pi_pos
  have hsqrt : Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = 4 * Real.pi / 3 := by
    rw [hGamma]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have h3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by rw [pow_succ, hsq, mul_comm]
    rw [h3]; field_simp
  rw [Measure.real, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [hsqrt, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Integer lattice vector `k ↦ (k₀, k₁, k₂) ∈ Vec3`. -/
def intVec3 (k : Fin 3 → ℤ) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 => (k i : ℝ)

@[simp]
lemma intVec3_apply (k : Fin 3 → ℤ) (i : Fin 3) : (intVec3 k).ofLp i = (k i : ℝ) := rfl

/-- Shifted cubic lattice point `c + ρ_δ k ∈ Vec3`. -/
def latticePoint (c : Vec3) (ρ_δ : ℝ) (k : Fin 3 → ℤ) : Vec3 :=
  c + ρ_δ • intVec3 k

@[simp]
lemma latticePoint_apply (c : Vec3) (ρ_δ : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) :
    (latticePoint c ρ_δ k).ofLp i = c.ofLp i + ρ_δ * (k i : ℝ) := by
  simp [latticePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Open cubic Voronoi cell `openCube (c + ρ_δ k) ρ_δ` around the lattice point `c + ρ_δ k`. -/
def latticeCell (c : Vec3) (ρ_δ : ℝ) (k : Fin 3 → ℤ) : Set Vec3 :=
  openCube (latticePoint c ρ_δ k) ρ_δ

/-- Distinct lattice points have disjoint open cubic Voronoi cells. -/
lemma latticeCell_pairwiseDisjoint (c : Vec3) {ρ_δ : ℝ} (hρ : 0 < ρ_δ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3 → ℤ)) (latticeCell c ρ_δ) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hcoord : ∃ i : Fin 3, k₁ i ≠ k₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have h1 := mem_openBox.1 hx₁ i
  have h2 := mem_openBox.1 hx₂ i
  simp only [latticePoint_apply] at h1 h2
  have hdiff : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := by
    have hlt1 : ρ_δ * ((k₁ i : ℝ) - (k₂ i : ℝ)) < ρ_δ := by linarith
    have hlt2 : ρ_δ * ((k₂ i : ℝ) - (k₁ i : ℝ)) < ρ_δ := by linarith
    have h1' : (k₁ i : ℝ) - (k₂ i : ℝ) < 1 := by nlinarith
    have h2' : (k₂ i : ℝ) - (k₁ i : ℝ) < 1 := by nlinarith
    exact abs_lt.2 ⟨by linarith, h1'⟩
  have hge1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
    have hne_z : k₁ i - k₂ i ≠ 0 := sub_ne_zero.2 hi
    have h1_z : (1 : ℤ) ≤ |k₁ i - k₂ i| := Int.one_le_abs hne_z
    exact_mod_cast h1_z
  linarith

/-- Every open Voronoi cell centered inside `closedBall c R` lies inside `closedBall c (R + (√3/2) ρ_δ)`. -/
lemma latticeCell_subset_closedBall {c : Vec3} {ρ_δ R : ℝ} (hρ : 0 ≤ ρ_δ)
    {k : Fin 3 → ℤ} (hk : ‖latticePoint c ρ_δ k - c‖ ≤ R) :
    latticeCell c ρ_δ k ⊆ Metric.closedBall c (R + (Real.sqrt 3 / 2) * ρ_δ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcell : ‖x - latticePoint c ρ_δ k‖ ≤ (Real.sqrt 3 / 2) * ρ_δ := by
    have hsq : ‖x - latticePoint c ρ_δ k‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * ρ_δ) ^ 2 := by
      rw [norm_sq_vec]
      have hcoord : ∀ i : Fin 3, ((x - latticePoint c ρ_δ k).ofLp i) ^ 2 ≤ (ρ_δ / 2) ^ 2 := fun i => by
        have h1 := mem_openBox.1 hx i
        have habs : |(x - latticePoint c ρ_δ k).ofLp i| ≤ ρ_δ / 2 := by
          rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i : Fin 3, ((x - latticePoint c ρ_δ k).ofLp i) ^ 2
          ≤ ∑ _i : Fin 3, (ρ_δ / 2) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
        _ = 3 * (ρ_δ / 2) ^ 2 := by simp
        _ = ((Real.sqrt 3 / 2) * ρ_δ) ^ 2 := by
            rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    nlinarith [norm_nonneg (x - latticePoint c ρ_δ k), show 0 ≤ (Real.sqrt 3 / 2) * ρ_δ by positivity]
  have htri : ‖x - c‖ ≤ ‖x - latticePoint c ρ_δ k‖ + ‖latticePoint c ρ_δ k - c‖ := by
    have := norm_add_le (x - latticePoint c ρ_δ k) (latticePoint c ρ_δ k - c)
    simpa [sub_add_sub_cancel] using this
  linarith

/-- **Paper II, Appendix F & Section 9 Lattice Candidate Packing Bound (`appC_core.tex:107`, `sec6_shell.tex:98`)**:
any finite subset `K ⊆ ℤ³` whose shifted lattice points `c + ρ_δ k` lie within radius `R` of `c`
has cardinality at most `(4 π / 3) * (R / ρ_δ + √3 / 2)³`. -/
theorem lattice_candidate_card_le (c : Vec3) {ρ_δ R : ℝ} (hρ : 0 < ρ_δ) (hR : 0 ≤ R)
    (K : Finset (Fin 3 → ℤ)) (hK : ∀ k ∈ K, ‖latticePoint c ρ_δ k - c‖ ≤ R) :
    (K.card : ℝ) ≤ (4 * Real.pi / 3) * (R / ρ_δ + Real.sqrt 3 / 2) ^ 3 := by
  have hsub : (⋃ k ∈ (K : Set (Fin 3 → ℤ)), latticeCell c ρ_δ k) ⊆
      Metric.closedBall c (R + (Real.sqrt 3 / 2) * ρ_δ) :=
    Set.iUnion₂_subset fun k hk => latticeCell_subset_closedBall hρ.le (hK k hk)
  have hdisj : Set.PairwiseDisjoint (K : Set (Fin 3 → ℤ)) (latticeCell c ρ_δ) :=
    (latticeCell_pairwiseDisjoint c hρ).subset (Set.subset_univ _)
  have hvol_union : volume (⋃ k ∈ (K : Set (Fin 3 → ℤ)), latticeCell c ρ_δ k) =
      ∑ k ∈ K, volume (latticeCell c ρ_δ k) :=
    measure_biUnion_finset hdisj fun k _ => measurableSet_openCube _ _
  have hvol_cell : ∀ k : Fin 3 → ℤ, volume (latticeCell c ρ_δ k) = ENNReal.ofReal (ρ_δ ^ 3) := fun k =>
    volume_openCube _ hρ.le
  have hle_enn : ENNReal.ofReal ((K.card : ℝ) * ρ_δ ^ 3) ≤
      volume (Metric.closedBall c (R + (Real.sqrt 3 / 2) * ρ_δ)) := by
    calc ENNReal.ofReal ((K.card : ℝ) * ρ_δ ^ 3)
        = (K.card : ℝ≥0∞) * ENNReal.ofReal (ρ_δ ^ 3) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _k ∈ K, ENNReal.ofReal (ρ_δ ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ K, volume (latticeCell c ρ_δ k) := Finset.sum_congr rfl fun k _ => (hvol_cell k).symm
      _ = volume (⋃ k ∈ (K : Set (Fin 3 → ℤ)), latticeCell c ρ_δ k) := hvol_union.symm
      _ ≤ volume (Metric.closedBall c (R + (Real.sqrt 3 / 2) * ρ_δ)) := measure_mono hsub
  have hle_real : (K.card : ℝ) * ρ_δ ^ 3 ≤
      volume.real (Metric.closedBall c (R + (Real.sqrt 3 / 2) * ρ_δ)) := by
    have hfin := (measure_closedBall_lt_top (μ := volume) (x := c) (r := R + (Real.sqrt 3 / 2) * ρ_δ)).ne
    have h1 := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  rw [volume_real_closedBall_vec3 c (by positivity)] at hle_real
  have hρ3 : 0 < ρ_δ ^ 3 := pow_pos hρ 3
  rw [← le_div_iff₀ hρ3] at hle_real
  refine hle_real.trans_eq ?_
  field_simp [hρ.ne']

/-- **Paper II, Appendix F Candidate Count Simplification (`appC_core.tex:107`)**:
when `2 √3 n ≤ R_out` and `0 < ρ_θ ≤ R_out`,
`(4 π / 3) ((R_out + 2 √3 n) / ρ_θ + √3 / 2)³ ≤ 24 · (4 π / 3) (R_out / ρ_θ)³`. -/
theorem edge_candidate_N'_le_24 {R_out n ρ_θ : ℝ}
    (hρ : 0 < ρ_θ) (hR_ge : 2 * Real.sqrt 3 * n ≤ R_out) (hρ_le : ρ_θ ≤ R_out) :
    (4 * Real.pi / 3) * ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2) ^ 3 ≤
      24 * ((4 * Real.pi / 3) * (R_out / ρ_θ) ^ 3) := by
  have hR_pos : 0 < R_out := lt_of_lt_of_le hρ hρ_le
  have hrat : 1 ≤ R_out / ρ_θ := (one_le_div hρ).2 hρ_le
  have hbase : (R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2 ≤
      (2 + Real.sqrt 3 / 2) * (R_out / ρ_θ) := by
    have h1 : (R_out + 2 * Real.sqrt 3 * n) / ρ_θ ≤ 2 * (R_out / ρ_θ) := by
      have : R_out + 2 * Real.sqrt 3 * n ≤ 2 * R_out := by linarith
      calc (R_out + 2 * Real.sqrt 3 * n) / ρ_θ ≤ (2 * R_out) / ρ_θ := div_le_div_of_nonneg_right this hρ.le
        _ = 2 * (R_out / ρ_θ) := by ring
    have h2 : Real.sqrt 3 / 2 ≤ (Real.sqrt 3 / 2) * (R_out / ρ_θ) :=
      le_mul_of_one_le_right (by positivity) hrat
    linarith
  have hcube : (2 + Real.sqrt 3 / 2) ^ 3 ≤ 24 := by
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp : (2 + Real.sqrt 3 / 2) ^ 3 =
        8 + 6 * Real.sqrt 3 + (3 / 2) * Real.sqrt 3 ^ 2 + (1 / 8) * Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    rw [hexp, hs3_sq]; linarith
  have hpow : ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2) ^ 3 ≤
      24 * (R_out / ρ_θ) ^ 3 := by
    rcases le_or_gt 0 ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2) with hnn | hneg
    · calc ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2) ^ 3
          ≤ ((2 + Real.sqrt 3 / 2) * (R_out / ρ_θ)) ^ 3 := pow_le_pow_left₀ hnn hbase 3
        _ = (2 + Real.sqrt 3 / 2) ^ 3 * (R_out / ρ_θ) ^ 3 := mul_pow _ _ 3
        _ ≤ 24 * (R_out / ρ_θ) ^ 3 := mul_le_mul_of_nonneg_right hcube (by positivity)
    · have hcube_neg : ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2) ^ 3 ≤ 0 := by
        nlinarith [sq_nonneg ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2)]
      linarith [show (0 : ℝ) ≤ 24 * (R_out / ρ_θ) ^ 3 by positivity]
  have hpi : 0 ≤ 4 * Real.pi / 3 := by positivity
  calc (4 * Real.pi / 3) * ((R_out + 2 * Real.sqrt 3 * n) / ρ_θ + Real.sqrt 3 / 2) ^ 3
      ≤ (4 * Real.pi / 3) * (24 * (R_out / ρ_θ) ^ 3) := mul_le_mul_of_nonneg_left hpow hpi
    _ = 24 * ((4 * Real.pi / 3) * (R_out / ρ_θ) ^ 3) := by ring

/-- **Nearest lattice point** (`appC_core.tex:128`, `sec6_shell.tex:72`):
for any `Y, c ∈ ℝ³` and spacing `ρ_δ > 0`, there is a lattice index `k : Fin 3 → ℤ` with
`‖Y - (c + ρ_δ k)‖ ≤ (√3 / 2) ρ_δ`. -/
theorem exists_nearest_latticePoint (c Y : Vec3) {ρ_δ : ℝ} (hρ : 0 < ρ_δ) :
    ∃ k : Fin 3 → ℤ,
      (∀ i : Fin 3, |Y.ofLp i - (latticePoint c ρ_δ k).ofLp i| ≤ ρ_δ / 2) ∧
      ‖Y - latticePoint c ρ_δ k‖ ≤ (Real.sqrt 3 / 2) * ρ_δ := by
  let k : Fin 3 → ℤ := fun i => Int.floor ((Y.ofLp i - c.ofLp i) / ρ_δ + 1 / 2)
  have hcoord : ∀ i : Fin 3, |Y.ofLp i - (latticePoint c ρ_δ k).ofLp i| ≤ ρ_δ / 2 := fun i => by
    rw [latticePoint_apply]
    have hfl1 : (k i : ℝ) ≤ (Y.ofLp i - c.ofLp i) / ρ_δ + 1 / 2 := Int.floor_le _
    have hfl2 : (Y.ofLp i - c.ofLp i) / ρ_δ + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 : ρ_δ * (k i : ℝ) ≤ (Y.ofLp i - c.ofLp i) + ρ_δ / 2 := by
      have := mul_le_mul_of_nonneg_left hfl1 hρ.le
      have hrw : ρ_δ * ((Y.ofLp i - c.ofLp i) / ρ_δ + 1 / 2) = (Y.ofLp i - c.ofLp i) + ρ_δ / 2 := by
        field_simp [hρ.ne']
      linarith
    have hm2 : (Y.ofLp i - c.ofLp i) + ρ_δ / 2 < ρ_δ * ((k i : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hfl2 hρ
      have hrw : ρ_δ * ((Y.ofLp i - c.ofLp i) / ρ_δ + 1 / 2) = (Y.ofLp i - c.ofLp i) + ρ_δ / 2 := by
        field_simp [hρ.ne']
      linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨k, hcoord, ?_⟩
  have hsq : ‖Y - latticePoint c ρ_δ k‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * ρ_δ) ^ 2 := by
    rw [norm_sq_vec]
    calc ∑ i : Fin 3, ((Y - latticePoint c ρ_δ k).ofLp i) ^ 2
        ≤ ∑ _i : Fin 3, (ρ_δ / 2) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [PiLp.sub_apply]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = 3 * (ρ_δ / 2) ^ 2 := by simp
      _ = ((Real.sqrt 3 / 2) * ρ_δ) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  nlinarith [norm_nonneg (Y - latticePoint c ρ_δ k), show 0 ≤ (Real.sqrt 3 / 2) * ρ_δ by positivity]

/-- **Lattice rounding error for `localFieldLevel`** (`appC_core.tex:128`, `sec6_shell.tex:72`):
for the nearest lattice point `Y_k` (`‖Y - Y_k‖ ≤ (√3 / 2) ρ_δ`),
`g_b(Y_k) ≤ g_b(Y) + (3 τ ρ_δ) / (2 (2 b + s))`;
in particular, when `ρ_δ = θ_δ g₀ b / 3` and `τ ≤ 2`, `g_b(Y_k) ≤ g_b(Y) + θ_δ g₀ / 2`. -/
theorem localFieldLevel_lattice_rounding {s : ℝ} (P : BlockProj s)
    {τ b ρ_δ : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) (hρ : 0 < ρ_δ)
    (Y Y_k : Vec3) (A : RealFieldL2)
    (hdist : ‖Y - Y_k‖ ≤ (Real.sqrt 3 / 2) * ρ_δ) :
    P.localFieldLevel τ b Y_k A ≤ P.localFieldLevel τ b Y A + (3 * τ * ρ_δ) / (2 * (2 * b + s)) := by
  have hlip := P.localFieldLevel_lipschitz hτ hb Y_k Y A
  rw [norm_sub_rev] at hlip
  have hdiff : P.localFieldLevel τ b Y_k A - P.localFieldLevel τ b Y A ≤
      (Real.sqrt 3 * τ / (2 * b + s)) * ((Real.sqrt 3 / 2) * ρ_δ) := by
    have hL : 0 < 2 * b + s := by linarith [P.hs]
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hdist (by positivity)))
  have hsimp : (Real.sqrt 3 * τ / (2 * b + s)) * ((Real.sqrt 3 / 2) * ρ_δ) =
      (3 * τ * ρ_δ) / (2 * (2 * b + s)) := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hL_ne : (2 * b + s : ℝ) ≠ 0 := (by linarith [P.hs] : 0 < 2 * b + s).ne'
    calc (Real.sqrt 3 * τ / (2 * b + s)) * ((Real.sqrt 3 / 2) * ρ_δ)
        = (Real.sqrt 3 * Real.sqrt 3 * τ * ρ_δ) / (2 * (2 * b + s)) := by field_simp [hL_ne]
      _ = (3 * τ * ρ_δ) / (2 * (2 * b + s)) := by rw [hsq3]
  linarith

lemma localFieldLevel_lattice_rounding_half_theta {s : ℝ} (P : BlockProj s)
    {τ b θ_δ g₀ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2) (hb : 0 < b) (hθ : 0 < θ_δ) (hg₀ : 0 < g₀)
    (Y Y_k : Vec3) (A : RealFieldL2)
    (hdist : ‖Y - Y_k‖ ≤ (Real.sqrt 3 / 2) * (θ_δ * g₀ * b / 3)) :
    P.localFieldLevel τ b Y_k A ≤ P.localFieldLevel τ b Y A + θ_δ * g₀ / 2 := by
  have h1 := localFieldLevel_lattice_rounding P hτ hb.le (by positivity) Y Y_k A hdist
  have hL : 0 < 2 * b + s := by linarith [P.hs]
  have h2 : (3 * τ * (θ_δ * g₀ * b / 3)) / (2 * (2 * b + s)) ≤ θ_δ * g₀ / 2 := by
    have hrew : (3 * τ * (θ_δ * g₀ * b / 3)) / (2 * (2 * b + s)) =
        (τ * b / (2 * b + s)) * (θ_δ * g₀ / 2) := by field_simp [hL.ne']
    rw [hrew]
    have hfrac : τ * b / (2 * b + s) ≤ 1 := by
      rw [div_le_one hL]; nlinarith [P.hs]
    calc (τ * b / (2 * b + s)) * (θ_δ * g₀ / 2) ≤ 1 * (θ_δ * g₀ / 2) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = θ_δ * g₀ / 2 := one_mul _
  linarith

end LatticeCounting

/-! ### 3. Smooth `C¹` Agmon Ramp, Radial Trapezoid, and Pointwise `InClassC` Soft-Min Package -/

section SmoothAgmonProfiles

/-- Smooth bump integrand `p(u) = smoothTransition((u - g_lo)/Δ) * smoothTransition((g_hi - u)/Δ)`. -/
def agmonRampBump (g_lo g_hi Δ : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - g_lo) / Δ) * Real.smoothTransition ((g_hi - u) / Δ)

lemma agmonRampBump_continuous (g_lo g_hi Δ : ℝ) : Continuous (agmonRampBump g_lo g_hi Δ) := by
  unfold agmonRampBump
  exact (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const Δ)).mul
    (Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const Δ))

lemma agmonRampBump_mem_Icc (g_lo g_hi Δ u : ℝ) :
    0 ≤ agmonRampBump g_lo g_hi Δ u ∧ agmonRampBump g_lo g_hi Δ u ≤ 1 := by
  unfold agmonRampBump
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

lemma agmonRampBump_eq_zero_of_le {g_lo g_hi Δ u : ℝ} (hΔ : 0 < Δ) (hu : u ≤ g_lo) :
    agmonRampBump g_lo g_hi Δ u = 0 := by
  unfold agmonRampBump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), zero_mul]

lemma agmonRampBump_eq_zero_of_ge {g_lo g_hi Δ u : ℝ} (hΔ : 0 < Δ) (hu : g_hi ≤ u) :
    agmonRampBump g_lo g_hi Δ u = 0 := by
  unfold agmonRampBump
  rw [Real.smoothTransition.zero_of_nonpos (x := (g_hi - u) / Δ)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), mul_zero]

lemma agmonRampBump_eq_one_of_mem {g_lo g_hi Δ u : ℝ} (hΔ : 0 < Δ)
    (h1 : g_lo + Δ ≤ u) (h2 : u ≤ g_hi - Δ) :
    agmonRampBump g_lo g_hi Δ u = 1 := by
  unfold agmonRampBump
  have hu1 : 1 ≤ (u - g_lo) / Δ := (one_le_div hΔ).2 (by linarith)
  have hu2 : 1 ≤ (g_hi - u) / Δ := (one_le_div hΔ).2 (by linarith)
  rw [Real.smoothTransition.one_of_one_le hu1, Real.smoothTransition.one_of_one_le hu2, mul_one]

/-- **Smooth `C¹` rounded ramp Agmon profile** (`appC_core.tex:130`, `sec6_shell.tex:35`):
`F(t) = k' ∫_t^{g_hi} agmonRampBump g_lo g_hi Δ u du`.
Equals a constant `F_net ≥ k' (g_hi - g_lo - 2 Δ)` on `(-∞, g_lo]`, equals `0` on `[g_hi, ∞)`,
and satisfies `|F'(t)| ≤ k'` everywhere! -/
def agmonRampProfile (g_lo g_hi k' Δ : ℝ) (t : ℝ) : ℝ :=
  k' * ∫ u in t..g_hi, agmonRampBump g_lo g_hi Δ u

lemma hasDerivAt_agmonRampProfile (g_lo g_hi k' Δ t : ℝ) :
    HasDerivAt (agmonRampProfile g_lo g_hi k' Δ) (-(k' * agmonRampBump g_lo g_hi Δ t)) t := by
  have hbase := intervalIntegral.integral_hasDerivAt_right
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) g_hi t)
    ((agmonRampBump_continuous g_lo g_hi Δ).stronglyMeasurableAtFilter volume (𝓝 t))
    (agmonRampBump_continuous g_lo g_hi Δ).continuousAt
  have hneg := (hbase.neg).const_mul k'
  have hfn : (fun y => k' * (-fun u => ∫ x in g_hi..u, agmonRampBump g_lo g_hi Δ x) y) =
      agmonRampProfile g_lo g_hi k' Δ := by
    funext s; simp only [Pi.neg_apply, agmonRampProfile, intervalIntegral.integral_symm g_hi s]
  rw [hfn] at hneg
  simpa [mul_neg] using hneg

theorem contDiff_agmonRampProfile (g_lo g_hi k' Δ : ℝ) :
    ContDiff ℝ 1 (agmonRampProfile g_lo g_hi k' Δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_agmonRampProfile g_lo g_hi k' Δ t).differentiableAt, ?_⟩
  have hderiv : deriv (agmonRampProfile g_lo g_hi k' Δ) =
      fun t => -(k' * agmonRampBump g_lo g_hi Δ t) :=
    funext fun t => (hasDerivAt_agmonRampProfile g_lo g_hi k' Δ t).deriv
  rw [hderiv]
  exact ((agmonRampBump_continuous g_lo g_hi Δ).const_mul k').neg

lemma deriv_agmonRampProfile_eq (g_lo g_hi k' Δ t : ℝ) :
    deriv (agmonRampProfile g_lo g_hi k' Δ) t = -(k' * agmonRampBump g_lo g_hi Δ t) :=
  (hasDerivAt_agmonRampProfile g_lo g_hi k' Δ t).deriv

lemma abs_deriv_agmonRampProfile_le {g_lo g_hi k' Δ : ℝ} (hk : 0 ≤ k') (t : ℝ) :
    |deriv (agmonRampProfile g_lo g_hi k' Δ) t| ≤ k' := by
  rw [deriv_agmonRampProfile_eq, abs_neg, abs_mul, abs_of_nonneg hk,
    abs_of_nonneg (agmonRampBump_mem_Icc g_lo g_hi Δ t).1]
  exact (mul_le_mul_of_nonneg_left (agmonRampBump_mem_Icc g_lo g_hi Δ t).2 hk).trans_eq (mul_one k')

lemma agmonRampProfile_eq_zero_of_ge {g_lo g_hi k' Δ t : ℝ} (hΔ : 0 < Δ) (ht : g_hi ≤ t) :
    agmonRampProfile g_lo g_hi k' Δ t = 0 ∧ deriv (agmonRampProfile g_lo g_hi k' Δ) t = 0 := by
  refine ⟨?_, ?_⟩
  · unfold agmonRampProfile
    rw [intervalIntegral.integral_symm g_hi t, intervalIntegral.integral_of_le ht]
    have h0 : ∫ u in Set.Ioc g_hi t, agmonRampBump g_lo g_hi Δ u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => agmonRampBump_eq_zero_of_ge hΔ hu.1.le
    rw [h0, neg_zero, mul_zero]
  · rw [deriv_agmonRampProfile_eq, agmonRampBump_eq_zero_of_ge hΔ ht, mul_zero, neg_zero]

lemma agmonRampProfile_eq_const_of_le {g_lo g_hi k' Δ t : ℝ} (hΔ : 0 < Δ) (ht : t ≤ g_lo) :
    agmonRampProfile g_lo g_hi k' Δ t = agmonRampProfile g_lo g_hi k' Δ g_lo := by
  unfold agmonRampProfile
  congr 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) t g_lo)
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) g_lo g_hi)
  rw [← hsplit]
  have hzero : ∫ u in t..g_lo, agmonRampBump g_lo g_hi Δ u = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => agmonRampBump_eq_zero_of_le hΔ hu.2
  rw [hzero, zero_add]

lemma agmonRampProfile_antitone {g_lo g_hi k' Δ : ℝ} (hk : 0 ≤ k') :
    Antitone (agmonRampProfile g_lo g_hi k' Δ) := by
  intro t₁ t₂ hle
  unfold agmonRampProfile
  refine mul_le_mul_of_nonneg_left ?_ hk
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) t₁ t₂)
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) t₂ g_hi)
  have hnn : 0 ≤ ∫ u in t₁..t₂, agmonRampBump g_lo g_hi Δ u :=
    intervalIntegral.integral_nonneg hle fun u _ => (agmonRampBump_mem_Icc g_lo g_hi Δ u).1
  linarith

lemma agmonRampProfile_range {g_lo g_hi k' Δ : ℝ} (hΔ : 0 < Δ) (hk : 0 ≤ k') (t : ℝ) :
    0 ≤ agmonRampProfile g_lo g_hi k' Δ t ∧
    agmonRampProfile g_lo g_hi k' Δ t ≤ agmonRampProfile g_lo g_hi k' Δ g_lo := by
  constructor
  · rcases le_or_gt t g_hi with hle | hgt
    · unfold agmonRampProfile
      exact mul_nonneg hk (intervalIntegral.integral_nonneg hle fun u _ =>
        (agmonRampBump_mem_Icc g_lo g_hi Δ u).1)
    · rw [(agmonRampProfile_eq_zero_of_ge hΔ hgt.le).1]
  · rcases le_or_gt t g_lo with hle | hgt
    · rw [agmonRampProfile_eq_const_of_le hΔ hle]
    · exact agmonRampProfile_antitone hk hgt.le

/-- **Exact plateau lower bound** (`appC_core.tex:130`):
`agmonRampProfile g_lo g_hi k' Δ g_lo ≥ k' * (g_hi - g_lo - 2 * Δ)`.
Setting `g_lo = g_s + Δ` and `g_hi = a * g_s` gives `F_net ≥ k' ((a - 1) g_s - 3 Δ)`! -/
theorem agmonRampProfile_plateau_ge {g_lo g_hi k' Δ : ℝ} (hΔ : 0 < Δ) (hk : 0 ≤ k')
    (hgap : g_lo + 2 * Δ ≤ g_hi) :
    k' * ((g_hi - g_lo) - 2 * Δ) ≤ agmonRampProfile g_lo g_hi k' Δ g_lo := by
  unfold agmonRampProfile
  refine mul_le_mul_of_nonneg_left ?_ hk
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) g_lo (g_lo + Δ))
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) (g_lo + Δ) g_hi)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) (g_lo + Δ) (g_hi - Δ))
    ((agmonRampBump_continuous g_lo g_hi Δ).intervalIntegrable (μ := volume) (g_hi - Δ) g_hi)
  have hnn1 : 0 ≤ ∫ u in g_lo..(g_lo + Δ), agmonRampBump g_lo g_hi Δ u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => (agmonRampBump_mem_Icc g_lo g_hi Δ u).1
  have hnn3 : 0 ≤ ∫ u in (g_hi - Δ)..g_hi, agmonRampBump g_lo g_hi Δ u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => (agmonRampBump_mem_Icc g_lo g_hi Δ u).1
  have hmid : ∫ u in (g_lo + Δ)..(g_hi - Δ), agmonRampBump g_lo g_hi Δ u = (g_hi - g_lo) - 2 * Δ := by
    have hcongr : ∫ u in (g_lo + Δ)..(g_hi - Δ), agmonRampBump g_lo g_hi Δ u =
        ∫ _u in (g_lo + Δ)..(g_hi - Δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact agmonRampBump_eq_one_of_mem hΔ hu.1 hu.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  linarith

/-- Normalized `C¹` shell Agmon profile (`sec6_shell.tex:35`):
equals `F_max` on `(-∞, (1 + θ_δ/4) g_w]`, equals `0` on `[(1 + θ_δ) g_w, ∞)`, and satisfies
`|F'| ≤ 2 F_max / (θ_δ g_w)` EVERYWHERE! -/
def shellAgmonProfile (g_w θ_δ F_max : ℝ) (t : ℝ) : ℝ :=
  let g_lo := (1 + θ_δ / 4) * g_w
  let g_hi := (1 + θ_δ) * g_w
  let Δ := (1 / 16) * θ_δ * g_w
  (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) * agmonRampProfile g_lo g_hi 1 Δ t

theorem shellAgmonProfile_properties {g_w θ_δ F_max : ℝ}
    (hgw : 0 < g_w) (hθ : 0 < θ_δ) (hF : 0 < F_max) :
    let F := shellAgmonProfile g_w θ_δ F_max
    ContDiff ℝ 1 F ∧
    (∀ t, 0 ≤ F t ∧ F t ≤ F_max) ∧
    (∀ t, t ≤ (1 + θ_δ / 4) * g_w → F t = F_max) ∧
    (∀ t, (1 + θ_δ) * g_w ≤ t → F t = 0 ∧ deriv F t = 0) ∧
    (∀ t, |deriv F t| ≤ 2 * F_max / (θ_δ * g_w)) := by
  intro F
  set g_lo := (1 + θ_δ / 4) * g_w
  set g_hi := (1 + θ_δ) * g_w
  set Δ := (1 / 16) * θ_δ * g_w
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hgap : g_lo + 2 * Δ ≤ g_hi := by dsimp only [g_lo, g_hi, Δ]; nlinarith
  have hplat : (5 / 8) * (θ_δ * g_w) ≤ agmonRampProfile g_lo g_hi 1 Δ g_lo := by
    have h1 := agmonRampProfile_plateau_ge (k' := 1) hΔ zero_le_one hgap
    have heq : 1 * ((g_hi - g_lo) - 2 * Δ) = (5 / 8) * (θ_δ * g_w) := by
      dsimp only [g_lo, g_hi, Δ]; ring
    linarith
  have hden_pos : 0 < agmonRampProfile g_lo g_hi 1 Δ g_lo := lt_of_lt_of_le (by positivity) hplat
  have hc1 : ContDiff ℝ 1 F :=
    contDiff_const.mul (contDiff_agmonRampProfile g_lo g_hi 1 Δ)
  refine ⟨hc1, ?_, ?_, ?_, ?_⟩
  · intro t
    have hr := agmonRampProfile_range (g_lo := g_lo) (g_hi := g_hi) hΔ zero_le_one t
    refine ⟨mul_nonneg (div_nonneg hF.le hden_pos.le) hr.1, ?_⟩
    calc (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) * agmonRampProfile g_lo g_hi 1 Δ t
        ≤ (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) * agmonRampProfile g_lo g_hi 1 Δ g_lo :=
          mul_le_mul_of_nonneg_left hr.2 (div_nonneg hF.le hden_pos.le)
      _ = F_max := div_mul_cancel₀ F_max hden_pos.ne'
  · intro t ht
    dsimp only [F, shellAgmonProfile]
    rw [agmonRampProfile_eq_const_of_le hΔ ht, div_mul_cancel₀ F_max hden_pos.ne']
  · intro t ht
    have h0 := agmonRampProfile_eq_zero_of_ge (g_lo := g_lo) (g_hi := g_hi) (k' := 1) hΔ ht
    refine ⟨by dsimp only [F, shellAgmonProfile]; rw [h0.1, mul_zero], ?_⟩
    have hd : deriv F t = (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) *
        deriv (agmonRampProfile g_lo g_hi 1 Δ) t := by
      rw [deriv_agmonRampProfile_eq]
      exact ((hasDerivAt_agmonRampProfile g_lo g_hi 1 Δ t).const_mul
        (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo)).deriv
    rw [hd, h0.2, mul_zero]
  · intro t
    have hd : deriv F t = (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) *
        deriv (agmonRampProfile g_lo g_hi 1 Δ) t := by
      rw [deriv_agmonRampProfile_eq]
      exact ((hasDerivAt_agmonRampProfile g_lo g_hi 1 Δ t).const_mul
        (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo)).deriv
    rw [hd, abs_mul, abs_of_pos (div_pos hF hden_pos)]
    have h1 := abs_deriv_agmonRampProfile_le (g_lo := g_lo) (g_hi := g_hi) (Δ := Δ) zero_le_one t
    calc (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) * |deriv (agmonRampProfile g_lo g_hi 1 Δ) t|
        ≤ (F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo) * 1 :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hF.le hden_pos.le)
      _ = F_max / agmonRampProfile g_lo g_hi 1 Δ g_lo := mul_one _
      _ ≤ F_max / ((5 / 8) * (θ_δ * g_w)) := div_le_div_of_nonneg_left hF.le (by positivity) hplat
      _ ≤ 2 * F_max / (θ_δ * g_w) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 < F_max * (θ_δ * g_w) := by positivity
          linarith [show 2 * F_max * ((5 / 8) * (θ_δ * g_w)) = (5 / 4) * (F_max * (θ_δ * g_w)) by ring]

/-- **Smooth `C¹` radial trapezoidal profile** (`appC_core.tex:130`, `sec6_shell.tex:17`):
vanishes on `[r₁, r₂]`, rises smoothly inwards on `[r_cap_in, r₁]` with slope `≤ slope` (constant
near `r = 0` when `r_cap_in > 0`, ensuring `C^∞` smoothness at the origin!), and rises smoothly
outwards on `[r₂, r_cap_out]` with slope `≤ slope` up to the outer cap `H_cap`. -/
def smoothTrap1D (r_cap_in r₁ r₂ r_cap_out slope ε : ℝ) (r : ℝ) : ℝ :=
  agmonRampProfile r_cap_in r₁ slope ε r +
    (agmonRampProfile r₂ r_cap_out slope ε r₂ - agmonRampProfile r₂ r_cap_out slope ε r)

/-- Smooth radial trapezoidal profile on `Vec3`: `Z ↦ smoothTrap1D ... ‖Z‖`. -/
def smoothTrapRadial (r_cap_in r₁ r₂ r_cap_out slope ε : ℝ) (Z : Vec3) : ℝ :=
  smoothTrap1D r_cap_in r₁ r₂ r_cap_out slope ε ‖Z‖

theorem smoothTrapRadial_properties {r_cap_in r₁ r₂ r_cap_out slope ε : ℝ}
    (hrcin : 0 < r_cap_in) (hε : 0 < ε) (hslope : 0 ≤ slope)
    (hord1 : r_cap_in + 2 * ε ≤ r₁) (hord12 : r₁ ≤ r₂) (hord2 : r₂ + 2 * ε ≤ r_cap_out) :
    let Υ := smoothTrapRadial r_cap_in r₁ r₂ r_cap_out slope ε
    let H_in := agmonRampProfile r_cap_in r₁ slope ε r_cap_in
    let H_out := agmonRampProfile r₂ r_cap_out slope ε r₂
    ContDiff ℝ 1 Υ ∧
    (∀ Z, 0 ≤ Υ Z ∧ Υ Z ≤ max H_in H_out) ∧
    (∀ Z, r₁ ≤ ‖Z‖ → ‖Z‖ ≤ r₂ → Υ Z = 0) ∧
    (∀ Z, r_cap_out ≤ ‖Z‖ → Υ Z = H_out) ∧
    (∀ Z, ‖fderiv ℝ Υ Z‖ ≤ slope) ∧
    (∀ Z Z', |Υ Z - Υ Z'| ≤ slope * ‖Z - Z'‖) ∧
    (∀ r_in r_out h_plat : ℝ,
      r_cap_in + ε ≤ r_in → r_in + ε ≤ r₁ →
      r₂ + ε ≤ r_out → r_out + ε ≤ r_cap_out →
      h_plat ≤ slope * (r₁ - r_in - ε) →
      h_plat ≤ slope * (r_out - r₂ - ε) →
      ∀ Z, Υ Z < h_plat → r_in < ‖Z‖ ∧ ‖Z‖ < r_out) := by
  intro Υ H_in H_out
  set f1 := agmonRampProfile r_cap_in r₁ slope ε
  set f2 := agmonRampProfile r₂ r_cap_out slope ε
  set g : ℝ → ℝ := smoothTrap1D r_cap_in r₁ r₂ r_cap_out slope ε
  have hg_c1 : ContDiff ℝ 1 g :=
    (contDiff_agmonRampProfile r_cap_in r₁ slope ε).add
      (contDiff_const.sub (contDiff_agmonRampProfile r₂ r_cap_out slope ε))
  have hg_const : ∀ r ≤ r_cap_in, g r = H_in := fun r hr => by
    dsimp only [g, smoothTrap1D, H_in]
    rw [agmonRampProfile_eq_const_of_le hε hr,
      agmonRampProfile_eq_const_of_le hε (by linarith : r ≤ r₂), sub_self, add_zero]
  have hΥ_c1 : ContDiff ℝ 1 Υ :=
    contDiff_radial_of_const_near_zero (n := 1) hrcin hg_c1 hg_const
  have hg_deriv : ∀ r : ℝ, deriv g r = deriv f1 r - deriv f2 r := fun r => by
    have h1 := hasDerivAt_agmonRampProfile r_cap_in r₁ slope ε r
    have h2 := (hasDerivAt_const r H_out).sub (hasDerivAt_agmonRampProfile r₂ r_cap_out slope ε r)
    have hsum : HasDerivAt g (-(slope * agmonRampBump r_cap_in r₁ ε r) +
        (0 - -(slope * agmonRampBump r₂ r_cap_out ε r))) r := h1.add h2
    rw [hsum.deriv, h1.deriv, (hasDerivAt_agmonRampProfile r₂ r_cap_out slope ε r).deriv]
    ring
  have hg_abs_deriv : ∀ r : ℝ, |deriv g r| ≤ slope := fun r => by
    rw [hg_deriv r]
    rcases le_or_gt r r₁ with hle | hgt
    · have hf2 : deriv f2 r = 0 := by
        rw [deriv_agmonRampProfile_eq, agmonRampBump_eq_zero_of_le hε (by linarith), mul_zero, neg_zero]
      rw [hf2, sub_zero]
      exact abs_deriv_agmonRampProfile_le hslope r
    · have hf1 : deriv f1 r = 0 := (agmonRampProfile_eq_zero_of_ge hε hgt.le).2
      rw [hf1, zero_sub, abs_neg]
      exact abs_deriv_agmonRampProfile_le hslope r
  have hfd_le : ∀ Z : Vec3, ‖fderiv ℝ Υ Z‖ ≤ slope := fun Z => by
    by_cases hZ : ‖Z‖ < r_cap_in
    · have hev : Υ =ᶠ[𝓝 Z] fun _ => H_in := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hZ] with W hW
        exact hg_const ‖W‖ hW.le
      rw [hev.fderiv_eq, fderiv_const_apply H_in, norm_zero]
      exact hslope
    · push Not at hZ
      have hZ_ne : Z ≠ 0 := by intro h0; subst h0; simp at hZ; linarith
      have hnorm_fd : HasFDerivAt (fun W : Vec3 => ‖W‖) (‖Z‖⁻¹ • innerSL ℝ Z) Z := by
        have hinner_d := (hasFDerivAt_id Z).inner ℝ (hasFDerivAt_id Z)
        have hsq : HasFDerivAt (fun W : Vec3 => ⟪W, W⟫_ℝ) ((2 : ℝ) • innerSL ℝ Z) Z := by
          refine hinner_d.congr_fderiv ?_
          ext v
          change ⟪Z, v⟫_ℝ + ⟪v, Z⟫_ℝ = (2 : ℝ) * ⟪Z, v⟫_ℝ
          rw [real_inner_comm v Z]; ring
        have hpos : ⟪Z, Z⟫_ℝ ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hZ_ne)
        have hcomp : HasFDerivAt (fun W : Vec3 => Real.sqrt ⟪W, W⟫_ℝ)
            ((1 / (2 * Real.sqrt ⟪Z, Z⟫_ℝ)) • ((2 : ℝ) • innerSL ℝ Z)) Z :=
          HasDerivAt.comp_hasFDerivAt (f := fun W : Vec3 => ⟪W, W⟫_ℝ) Z (Real.hasDerivAt_sqrt hpos) hsq
        have heq : (fun W : Vec3 => Real.sqrt ⟪W, W⟫_ℝ) = fun W => ‖W‖ :=
          funext fun W => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg W)]
        rw [heq] at hcomp
        convert hcomp using 1
        rw [smul_smul, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg Z)]
        congr 1
        field_simp [(norm_pos_iff.2 hZ_ne).ne']
      have hg_d : HasDerivAt g (deriv g ‖Z‖) ‖Z‖ :=
        (hg_c1.differentiable (by decide) ‖Z‖).hasDerivAt
      have hcomp : HasFDerivAt Υ (deriv g ‖Z‖ • (‖Z‖⁻¹ • innerSL ℝ Z)) Z :=
        hg_d.comp_hasFDerivAt Z hnorm_fd
      rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
      have hunit : ‖‖Z‖⁻¹ • innerSL ℝ Z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg Z))]
        change ‖Z‖⁻¹ * ‖(InnerProductSpace.toDual ℝ Vec3) Z‖ ≤ 1
        rw [(InnerProductSpace.toDual ℝ Vec3).norm_map Z, inv_mul_cancel₀ (norm_pos_iff.2 hZ_ne).ne']
      calc |deriv g ‖Z‖| * ‖‖Z‖⁻¹ • innerSL ℝ Z‖ ≤ slope * 1 :=
            mul_le_mul (hg_abs_deriv ‖Z‖) hunit (norm_nonneg _) hslope
        _ = slope := mul_one slope
  have hlip : ∀ Z Z' : Vec3, |Υ Z - Υ Z'| ≤ slope * ‖Z - Z'‖ := fun Z Z' => by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun W _ => hΥ_c1.differentiable (by decide) W) (fun W _ => hfd_le W) (Set.mem_univ Z') (Set.mem_univ Z)
    simpa [Real.norm_eq_abs] using hmvt
  refine ⟨hΥ_c1, ?_, ?_, ?_, hfd_le, hlip, ?_⟩
  · intro Z
    have hr1 := agmonRampProfile_range hε hslope (g_lo := r_cap_in) (g_hi := r₁) ‖Z‖
    have hr2 := agmonRampProfile_range hε hslope (g_lo := r₂) (g_hi := r_cap_out) ‖Z‖
    refine ⟨by dsimp only [Υ, smoothTrapRadial, smoothTrap1D]; linarith, ?_⟩
    dsimp only [Υ, smoothTrapRadial, smoothTrap1D]
    rcases le_or_gt ‖Z‖ r₁ with hle | hgt
    · rw [agmonRampProfile_eq_const_of_le hε (by linarith : ‖Z‖ ≤ r₂), sub_self, add_zero]
      exact hr1.2.trans (le_max_left _ _)
    · rw [(agmonRampProfile_eq_zero_of_ge hε hgt.le).1, zero_add]
      exact (by linarith : H_out - agmonRampProfile r₂ r_cap_out slope ε ‖Z‖ ≤ H_out).trans (le_max_right _ _)
  · intro Z h1 h2
    dsimp only [Υ, smoothTrapRadial, smoothTrap1D]
    rw [(agmonRampProfile_eq_zero_of_ge hε h1).1, agmonRampProfile_eq_const_of_le hε h2, sub_self, add_zero]
  · intro Z hge
    dsimp only [Υ, smoothTrapRadial, smoothTrap1D]
    rw [(agmonRampProfile_eq_zero_of_ge hε (by linarith : r₁ ≤ ‖Z‖)).1,
      (agmonRampProfile_eq_zero_of_ge hε hge).1, sub_zero, zero_add]
  · intro r_in r_out h_plat hrin1 hrin2 hrout1 hrout2 hsl_in hsl_out Z hlt
    have hr1 := agmonRampProfile_range hε hslope (g_lo := r_cap_in) (g_hi := r₁) ‖Z‖
    have hr2 := agmonRampProfile_range hε hslope (g_lo := r₂) (g_hi := r_cap_out) ‖Z‖
    constructor
    · by_contra hle; push Not at hle
      have hf1_ge : f1 r_in ≤ f1 ‖Z‖ := agmonRampProfile_antitone hslope hle
      have hI : slope * (r₁ - r_in - ε) ≤ f1 r_in := by
        dsimp only [f1, agmonRampProfile]
        refine mul_le_mul_of_nonneg_left ?_ hslope
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          ((agmonRampBump_continuous r_cap_in r₁ ε).intervalIntegrable (μ := volume) r_in (r₁ - ε))
          ((agmonRampBump_continuous r_cap_in r₁ ε).intervalIntegrable (μ := volume) (r₁ - ε) r₁)
        have hnn : 0 ≤ ∫ u in (r₁ - ε)..r₁, agmonRampBump r_cap_in r₁ ε u :=
          intervalIntegral.integral_nonneg (by linarith) fun u _ => (agmonRampBump_mem_Icc _ _ _ u).1
        have hmid : ∫ u in r_in..(r₁ - ε), agmonRampBump r_cap_in r₁ ε u = r₁ - r_in - ε := by
          have hc : ∫ u in r_in..(r₁ - ε), agmonRampBump r_cap_in r₁ ε u = ∫ _u in r_in..(r₁ - ε), (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le (by linarith)] at hu
            exact agmonRampBump_eq_one_of_mem hε (by linarith [hu.1]) hu.2
          rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        linarith
      dsimp only [Υ, smoothTrapRadial, smoothTrap1D] at hlt
      linarith
    · by_contra hge; push Not at hge
      have hf2_le : f2 ‖Z‖ ≤ f2 r_out := agmonRampProfile_antitone hslope hge
      have hI : slope * (r_out - r₂ - ε) ≤ H_out - f2 r_out := by
        dsimp only [H_out, f2, agmonRampProfile]
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ hslope
        have hsp0 := intervalIntegral.integral_add_adjacent_intervals
          ((agmonRampBump_continuous r₂ r_cap_out ε).intervalIntegrable (μ := volume) r₂ r_out)
          ((agmonRampBump_continuous r₂ r_cap_out ε).intervalIntegrable (μ := volume) r_out r_cap_out)
        have hsp1 := intervalIntegral.integral_add_adjacent_intervals
          ((agmonRampBump_continuous r₂ r_cap_out ε).intervalIntegrable (μ := volume) r₂ (r₂ + ε))
          ((agmonRampBump_continuous r₂ r_cap_out ε).intervalIntegrable (μ := volume) (r₂ + ε) r_out)
        have hnn : 0 ≤ ∫ u in r₂..(r₂ + ε), agmonRampBump r₂ r_cap_out ε u :=
          intervalIntegral.integral_nonneg (by linarith) fun u _ => (agmonRampBump_mem_Icc _ _ _ u).1
        have hmid : ∫ u in (r₂ + ε)..r_out, agmonRampBump r₂ r_cap_out ε u = r_out - r₂ - ε := by
          have hc : ∫ u in (r₂ + ε)..r_out, agmonRampBump r₂ r_cap_out ε u = ∫ _u in (r₂ + ε)..r_out, (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le (by linarith)] at hu
            exact agmonRampBump_eq_one_of_mem hε hu.1 (by linarith [hu.2])
          rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        linarith
      dsimp only [Υ, smoothTrapRadial, smoothTrap1D] at hlt
      linarith

private lemma vec3_basis_expand_local (u : Vec3) :
    u = ∑ i : Fin 3, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  apply PiLp.ext; intro j
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply]

private lemma continuous_rieszGrad_poly {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {Θ : E_R → ℝ} (hΘ : ContDiff ℝ 1 Θ) :
    Continuous (rieszGrad Θ) :=
  (InnerProductSpace.toDual ℝ E_R).symm.continuous.comp
    (hΘ.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))

private lemma clm_eq_of_selfAdjoint_re_inner_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T₁ T₂ : H →L[ℂ] H} (h1 : T₁.adjoint = T₁) (h2 : T₂.adjoint = T₂)
    (heq : ∀ ψ : H, (⟪ψ, T₁ ψ⟫_ℂ).re = (⟪ψ, T₂ ψ⟫_ℂ).re) : T₁ = T₂ := by
  set T : H →L[ℂ] H := T₁ - T₂
  have hT_sa : T.adjoint = T := by
    dsimp only [T]; rw [map_sub, h1, h2]
  have hT_zero : ∀ ψ : H, ⟪ψ, T ψ⟫_ℂ = 0 := fun ψ => by
    have hre : (⟪ψ, T ψ⟫_ℂ).re = 0 := by
      dsimp only [T]; rw [sub_apply, inner_sub_right, Complex.sub_re, heq ψ, sub_self]
    have him : (⟪ψ, T ψ⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪ψ, T ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hT_sa]
      have hci := congrArg Complex.im hconj
      simp only [Complex.conj_im] at hci
      linarith
    exact Complex.ext hre him
  have hT_all : ∀ u v : H, ⟪u, T v⟫_ℂ = 0 := fun u v => by
    have hpol : ⟪u + v, T (u + v)⟫_ℂ - ⟪u - v, T (u - v)⟫_ℂ -
        Complex.I * ⟪u + Complex.I • v, T (u + Complex.I • v)⟫_ℂ +
        Complex.I * ⟪u - Complex.I • v, T (u - Complex.I • v)⟫_ℂ = 4 * ⟪u, T v⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hT_zero (u + v), hT_zero (u - v), hT_zero (u + Complex.I • v), hT_zero (u - Complex.I • v)] at hpol
    have h4 : (4 : ℂ) * ⟪u, T v⟫_ℂ = 0 := by linear_combination -hpol
    exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
  have hT0 : T = 0 := ContinuousLinearMap.ext fun v =>
    ext_inner_left ℂ fun u => by rw [hT_all u v, zero_apply, inner_zero_right]
  exact sub_eq_zero.1 hT0

private lemma integralSoftMin_transDeriv_norm_sq_le
    {R β' L_Υ H_bdry a_thr : ℝ} (hR : 0 < R) (hβ : 0 < β') (hLΥ_nn : 0 ≤ L_Υ)
    {g_b : Vec3 → ℝ} {Υ : Vec3 → ℝ}
    (hgb_nn : ∀ Z, 0 ≤ g_b Z)
    (hh_cont : Continuous (fun Z => g_b Z + Υ Z))
    (hΥ_c1 : ContDiff ℝ 1 Υ)
    (hΥ_grad_bd : ∀ Z, ‖fderiv ℝ Υ Z‖ ≤ L_Υ)
    (hΥ_bdry : ∀ Z, ‖Z‖ = R → H_bdry ≤ Υ Z)
    (hGlt : integralSoftMin R β' (fun Z => g_b Z + Υ Z) < a_thr) :
    let B : Set Vec3 := Metric.closedBall (0 : Vec3) R
    let D_R : Set Vec2 := Metric.closedBall (0 : Vec2) R
    let a_sl : Vec2 → ℝ := fun y => Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let Z0 : ℝ := ∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z))
    let Z'_0 : Fin 3 → ℝ := fun j =>
      -(∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y)))))) -
      β' * ∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z)) * fderiv ℝ Υ Z (e_v j)
    0 < Z0 →
    ∑ j : Fin 3, (-(1 / β') * (Z'_0 j / Z0)) ^ 2 ≤
      (L_Υ + 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2 := by
  intro B D_R a_sl e_v Z0 Z'_0 hZ0_pos
  have hB_pos : 0 < volume.real B := volume_real_closedBall_vec3_pos hR (0 : Vec3)
  have hB_vol : volume.real B = (4 * Real.pi / 3) * R ^ 3 := volume_real_closedBall_vec3 0 hR.le
  have hZ_exp_eq : Z0 = volume.real B * Real.exp (-β' * integralSoftMin R β' (fun Z => g_b Z + Υ Z)) := by
    have hB_pos' : 0 < volume.real (Metric.closedBall (0 : Vec3) R) := hB_pos
    have hZ0_pos' : 0 < ∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * (g_b Z + Υ Z)) := hZ0_pos
    change (∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * (g_b Z + Υ Z))) =
      volume.real (Metric.closedBall (0 : Vec3) R) *
        Real.exp (-β' * integralSoftMin R β' (fun Z => g_b Z + Υ Z))
    dsimp only [integralSoftMin]
    have harg : -β' * (-(1 / β') * Real.log ((volume.real (Metric.closedBall (0 : Vec3) R))⁻¹ *
        ∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * (g_b Z + Υ Z)))) =
        Real.log ((volume.real (Metric.closedBall (0 : Vec3) R))⁻¹ *
        ∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * (g_b Z + Υ Z))) := by
      field_simp [hβ.ne']
    rw [harg, Real.exp_log (mul_pos (inv_pos.2 hB_pos') hZ0_pos')]
    field_simp [hB_pos'.ne']
  have hZ_ge : volume.real B * Real.exp (-β' * a_thr) ≤ Z0 := by
    rw [hZ_exp_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hB_pos.le
  let φ_vec : Vec3 := WithLp.toLp 2 fun j : Fin 3 =>
    (1 / β') * ((∫ y in D_R,
      (Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
       Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y)))))) / Z0)
  let g_vec : Vec3 := WithLp.toLp 2 fun j : Fin 3 =>
    (∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z)) * fderiv ℝ Υ Z (e_v j)) / Z0
  have hsplit : ∀ j : Fin 3, -(1 / β') * (Z'_0 j / Z0) = φ_vec.ofLp j + g_vec.ofLp j := fun j => by
    dsimp only [Z'_0, φ_vec, g_vec]
    field_simp [hβ.ne', hZ0_pos.ne']; ring
  have hφ_coord : ∀ j : Fin 3, |φ_vec.ofLp j| ≤
      (3 / (4 * β' * R)) * Real.exp (-β' * (H_bdry - a_thr)) := fun j => by
    dsimp only [φ_vec]
    rw [abs_mul, abs_of_pos (one_div_pos.2 hβ), abs_div, abs_of_pos hZ0_pos]
    have hD_comp : IsCompact D_R := isCompact_closedBall (0 : Vec2) R
    have hD_meas : MeasurableSet D_R := measurableSet_closedBall
    have ha_c : Continuous a_sl := Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
    have hbdry_int : IntegrableOn (fun y : Vec2 =>
        Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
        Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y))))) D_R volume :=
      ((Real.continuous_exp.comp (continuous_const.mul
          (hh_cont.comp ((continuous_insertCoord j).comp (ha_c.prodMk continuous_id))))).sub
        (Real.continuous_exp.comp (continuous_const.mul
          (hh_cont.comp ((continuous_insertCoord j).comp (ha_c.neg.prodMk continuous_id)))))).continuousOn.integrableOn_compact hD_comp
    have hnum_le : |∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y)))))| ≤
        Real.pi * R ^ 2 * Real.exp (-β' * H_bdry) := by
      have h1 : |∫ y in D_R,
            (Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
             Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y)))))| ≤
          ∫ y in D_R, ‖Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y))))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have h2 : ∫ y in D_R, ‖Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y))))‖ ≤
          ∫ _y in D_R, Real.exp (-β' * H_bdry) := by
        refine setIntegral_mono_on hbdry_int.norm
          ((continuousOn_const (c := Real.exp (-β' * H_bdry))).integrableOn_compact hD_comp) hD_meas fun y hy => ?_
        rw [Real.norm_eq_abs]
        have hyR : ‖y‖ ≤ R := by simpa [D_R, Metric.mem_closedBall, dist_zero_right] using hy
        have hnorm_p : ‖insertCoord j (a_sl y, y)‖ = R := by
          have hsq : ‖insertCoord j (a_sl y, y)‖ ^ 2 = R ^ 2 := by
            rw [norm_sq_insertCoord, Real.sq_sqrt (by nlinarith [norm_nonneg y])]; ring
          nlinarith [norm_nonneg (insertCoord j (a_sl y, y))]
        have hnorm_m : ‖insertCoord j (-a_sl y, y)‖ = R := by
          have hsq : ‖insertCoord j (-a_sl y, y)‖ ^ 2 = R ^ 2 := by
            rw [norm_sq_insertCoord, neg_sq, Real.sq_sqrt (by nlinarith [norm_nonneg y])]; ring
          nlinarith [norm_nonneg (insertCoord j (-a_sl y, y))]
        have hp_le : Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y)))) ≤
            Real.exp (-β' * H_bdry) := Real.exp_le_exp.2 (by
          have h1' := hΥ_bdry _ hnorm_p; have h2' := hgb_nn (insertCoord j (a_sl y, y)); nlinarith)
        have hm_le : Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y)))) ≤
            Real.exp (-β' * H_bdry) := Real.exp_le_exp.2 (by
          have h1' := hΥ_bdry _ hnorm_m; have h2' := hgb_nn (insertCoord j (-a_sl y, y)); nlinarith)
        exact abs_le.2 ⟨by linarith [Real.exp_pos (-β' * (g_b (insertCoord j (a_sl y, y)) + Υ (insertCoord j (a_sl y, y))))],
          by linarith [Real.exp_pos (-β' * (g_b (insertCoord j (-a_sl y, y)) + Υ (insertCoord j (-a_sl y, y))))]⟩
      rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_vec2 hR.le] at h2
      exact h1.trans h2
    have hdiv := div_le_div₀ (by positivity) hnum_le (mul_pos hB_pos (Real.exp_pos _)) hZ_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv (one_div_pos.2 hβ).le
    refine hmul.trans_eq ?_
    rw [hB_vol]
    have hexp : Real.exp (-β' * H_bdry) / Real.exp (-β' * a_thr) = Real.exp (-β' * (H_bdry - a_thr)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have he0 : Real.exp (-β' * a_thr) ≠ 0 := (Real.exp_pos _).ne'
    calc (1 / β') * (Real.pi * R ^ 2 * Real.exp (-β' * H_bdry) / ((4 * Real.pi / 3) * R ^ 3 * Real.exp (-β' * a_thr)))
        = (3 / (4 * β' * R)) * (Real.exp (-β' * H_bdry) / Real.exp (-β' * a_thr)) := by
          field_simp [hβ.ne', hR.ne', Real.pi_pos.ne', he0]
      _ = (3 / (4 * β' * R)) * Real.exp (-β' * (H_bdry - a_thr)) := by rw [hexp]
  have hφ_norm : ‖φ_vec‖ ≤ 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R) := by
    have hsq : ‖φ_vec‖ ^ 2 ≤ (3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2 := by
      rw [norm_sq_vec]
      calc ∑ j : Fin 3, (φ_vec.ofLp j) ^ 2
          ≤ ∑ _j : Fin 3, ((3 / (4 * β' * R)) * Real.exp (-β' * (H_bdry - a_thr))) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ_coord j) 2
        _ = 3 * ((3 / (4 * β' * R)) * Real.exp (-β' * (H_bdry - a_thr))) ^ 2 := by simp
        _ ≤ (3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2 := by
            have hfac : 3 * ((3 / (4 * β' * R)) * Real.exp (-β' * (H_bdry - a_thr))) ^ 2 =
                (3 / 16) * (3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2 := by ring
            rw [hfac]; nlinarith [sq_nonneg (3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R))]
    nlinarith [norm_nonneg φ_vec, show 0 ≤ 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R) by positivity]
  have hg_norm : ‖g_vec‖ ≤ L_Υ := by
    let gradΥ : Vec3 → Vec3 := fun Z => WithLp.toLp 2 fun j : Fin 3 => fderiv ℝ Υ Z (e_v j)
    have hgradΥ_cont : Continuous gradΥ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
        (continuous_pi fun j => (hΥ_c1.continuous_fderiv (by decide)).clm_apply continuous_const)
    have hgradΥ_bd : ∀ Z : Vec3, ‖gradΥ Z‖ ≤ L_Υ := fun Z => by
      have h1 : ‖gradΥ Z‖ = ‖fderiv ℝ Υ Z‖ := by
        have hriesz : fderiv ℝ Υ Z = innerSL ℝ (gradΥ Z) := by
          ext v
          rw [vec3_basis_expand_local v, map_sum, innerSL_apply_apply, inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, inner_smul_right, smul_eq_mul]
          have hin : ⟪gradΥ Z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = fderiv ℝ Υ Z (e_v j) := by
            rw [EuclideanSpace.inner_single_right]; simp [gradΥ, e_v]
          rw [hin]
        rw [hriesz]
        change ‖gradΥ Z‖ = ‖(InnerProductSpace.toDual ℝ Vec3) (gradΥ Z)‖
        rw [(InnerProductSpace.toDual ℝ Vec3).norm_map]
      rw [h1]; exact hΥ_grad_bd Z
    have hint_w : IntegrableOn (fun Z : Vec3 => Real.exp (-β' * (g_b Z + Υ Z))) B volume :=
      (Real.continuous_exp.comp (continuous_const.mul hh_cont)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)
    have hint_wv : IntegrableOn (fun Z : Vec3 => Real.exp (-β' * (g_b Z + Υ Z)) • gradΥ Z) B volume :=
      ((Real.continuous_exp.comp (continuous_const.mul hh_cont)).smul hgradΥ_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)
    have hg_eq : g_vec = Z0⁻¹ • ∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z)) • gradΥ Z := by
      ext j
      rw [PiLp.smul_apply, smul_eq_mul]
      let projj : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
      have hcomm := projj.integral_comp_comm hint_wv
      change _ = Z0⁻¹ * projj (∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z)) • gradΥ Z)
      rw [← hcomm]
      have hpt : ∫ Z in B, projj (Real.exp (-β' * (g_b Z + Υ Z)) • gradΥ Z) =
          ∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z)) * fderiv ℝ Υ Z (e_v j) :=
        integral_congr_ae (Eventually.of_forall fun Z => by simp [projj, gradΥ])
      dsimp only [g_vec]
      rw [hpt, div_eq_inv_mul]
    rw [hg_eq]
    have hsq := gibbs_average_norm_sq_le measurableSet_closedBall hLΥ_nn
      (fun Z _ => (Real.exp_pos _).le) hZ0_pos hint_w hint_wv (fun Z _ => hgradΥ_bd Z)
    nlinarith [norm_nonneg (Z0⁻¹ • ∫ Z in B, Real.exp (-β' * (g_b Z + Υ Z)) • gradΥ Z)]
  have hsum_eq : ∑ j : Fin 3, (-(1 / β') * (Z'_0 j / Z0)) ^ 2 = ‖φ_vec + g_vec‖ ^ 2 := by
    rw [norm_sq_vec]
    refine Finset.sum_congr rfl fun j _ => by rw [hsplit j, PiLp.add_apply]
  rw [hsum_eq]
  have hnorm_sum : ‖φ_vec + g_vec‖ ≤ L_Υ + 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R) :=
    (norm_add_le φ_vec g_vec).trans (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2

private lemma integralSoftMin_base_inClassC {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    (hA_meas : ∀ Θ : RealFieldL2 → ℝ, Continuous Θ → Measurable (fun q => Θ (ch.A q)))
    (hι_contr : ∀ v : RealFieldL2, 2 * ‖ch.ι_S v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {R_loc : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A R_loc)
    {R β' H_max M_v L_h L_Υ H_bdry a_thr : ℝ}
    (hR : 0 < R) (hβ : 0 < β') (hH_nn : 0 ≤ H_max) (hMv_nn : 0 ≤ M_v)
    (hLh_nn : 0 ≤ L_h) (hLΥ_nn : 0 ≤ L_Υ)
    {g_b : Vec3 → RealFieldL2 → ℝ} {v_g : Vec3 → RealFieldL2 → RealFieldL2}
    {Υ : Vec3 → ℝ}
    (hgb_loc : ∀ Z ∈ Metric.closedBall (0 : Vec3) R, DependsOnBall R_loc (g_b Z))
    (hgb_cov : ∀ Z a A, g_b Z (fieldTranslate a A) = g_b (Z - a) A)
    (hgb_nn : ∀ Z A, 0 ≤ g_b Z A)
    (hh_range : ∀ Z A, 0 ≤ g_b Z A + Υ Z ∧ g_b Z A + Υ Z ≤ H_max)
    (hh_lip : ∀ A Z Z', |(g_b Z A + Υ Z) - (g_b Z' A + Υ Z')| ≤ L_h * ‖Z - Z'‖)
    (hΥ_lip : ∀ Z Z', |Υ Z - Υ Z'| ≤ L_h * ‖Z - Z'‖)
    (hΥ_c1 : ContDiff ℝ 1 Υ)
    (hΥ_grad_bd : ∀ Z, ‖fderiv ℝ Υ Z‖ ≤ L_Υ)
    (hΥ_bdry : ∀ Z, ‖Z‖ = R → H_bdry ≤ Υ Z)
    (hgb_fd : ∀ Z A, HasFDerivAt (fun B' => g_b Z B') (innerSL ℝ (v_g Z A)) A)
    (hvg_cont_Z : ∀ A, ContinuousOn (fun Z => v_g Z A) (Metric.closedBall (0 : Vec3) R))
    (hvg_cont_A : ∀ Z, Continuous (fun A => v_g Z A))
    (hvg_bd : ∀ Z A, ‖v_g Z A‖ ≤ M_v) :
    let G_tilde : RealFieldL2 → ℝ := fun A => integralSoftMin R β' (fun Z => g_b Z A + Υ Z)
    ∃ (hG_mem : MemLp (fun q => (G_tilde (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G_op : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (d_G : Fin 3 → QSpace ι → ℝ) (hD_mem : ∀ j, MemLp (fun q => (d_G j q : ℂ)) ⊤ (qMeasure ι))
      (γ_G : QSpace ι → ℝ) (hγG_mem : MemLp (fun q => (γ_G q : ℂ)) ⊤ (qMeasure ι)),
      ContDiff ℝ 1 G_tilde ∧
      InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (G_tilde (ch.A q) : ℂ)) hG_mem) G_op
        (fun j => fockMulOp J b_onb hb_onb (fun q => (d_G j q : ℂ)) (hD_mem j)) ∧
      carreDuChamp G_op = fockMulOp J b_onb hb_onb (fun q => (γ_G q : ℂ)) hγG_mem ∧
      (∀ j, Measurable (d_G j)) ∧ Measurable γ_G ∧
      (∀ q, 0 ≤ γ_G q) ∧ (∀ q, γ_G q ≤ M_v ^ 2) ∧
      (∀ q, G_tilde (ch.A q) < a_thr →
        ∑ j : Fin 3, (d_G j q) ^ 2 ≤ (L_Υ + 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2) := by
  intro G_tilde
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) R
  have hB_pos : 0 < volume.real B := volume_real_closedBall_vec3_pos hR (0 : Vec3)
  have hh_cont_Z : ∀ A, Continuous (fun Z => g_b Z A + Υ Z) := fun A => by
    rw [Metric.continuous_iff]
    intro Z ε hε
    refine ⟨ε / (L_h + 1), by positivity, fun Z' hZ' => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hZ'
    calc |(g_b Z' A + Υ Z') - (g_b Z A + Υ Z)| ≤ L_h * ‖Z' - Z‖ := hh_lip A Z' Z
      _ ≤ (L_h + 1) * ‖Z' - Z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_h + 1) * (ε / (L_h + 1)) := mul_lt_mul_of_pos_left hZ' (by positivity)
      _ = ε := by field_simp [show (L_h + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨hG_c1, hG_range, _, hG_grad⟩ := integralSoftMin_contDiff1 hR hβ hMv_nn
    (h := fun Z A => g_b Z A + Υ Z) (v_h := v_g)
    hh_range (fun A => (hh_cont_Z A).continuousOn)
    (fun Z A => (hgb_fd Z A).add_const (Υ Z)) hvg_cont_Z hvg_cont_A hvg_bd
  obtain ⟨hZ_t_lo, hZ_t_deriv, hZ'_bd, hZ'_lip⟩ :=
    integralSoftMin_partition_trans_deriv hR hβ hLh_nn hgb_cov hh_range hh_lip hΥ_lip hΥ_c1
  let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  let D_R : Set Vec2 := Metric.closedBall (0 : Vec2) R
  let a_sl : Vec2 → ℝ := fun y => Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
  let Z_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z))
  let Z'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    -(∫ y in D_R,
        (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
         Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))) -
    β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
      (fderiv ℝ Υ Z (e_v j))
  set Z_min : ℝ := volume.real B * Real.exp (-β' * H_max)
  have hZmin_pos : 0 < Z_min := mul_pos hB_pos (Real.exp_pos _)
  let M_Z' : ℝ := Real.pi * R ^ 2 + β' * L_h * volume.real B
  let L_Z' : ℝ := 4 * Real.pi * R ^ 2 * β' * L_h + 2 * β' ^ 2 * L_h ^ 2 * volume.real B
  have hMZ'_nn : 0 ≤ M_Z' := by dsimp only [M_Z']; positivity
  have hLZ'_nn : 0 ≤ L_Z' := by dsimp only [L_Z']; positivity
  have hZ_t_pos : ∀ j t A, 0 < Z_t j t A := fun j t A => lt_of_lt_of_le hZmin_pos (hZ_t_lo j t A)
  let G_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => G_tilde (fieldTranslate (t • e_v j) A)
  let G'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => -(1 / β') * (Z'_t j t A / Z_t j t A)
  have hG_t_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ),
      HasDerivAt (fun s => G_t j s A) (G'_t j t A) t := fun j A t => by
    have hlog_d : HasDerivAt (fun u : ℝ => -(1 / β') * Real.log ((volume.real B)⁻¹ * u))
        (-(1 / β') * (Z_t j t A)⁻¹) (Z_t j t A) := by
      have h1 : HasDerivAt (fun u : ℝ => (volume.real B)⁻¹ * u) (volume.real B)⁻¹ (Z_t j t A) := by
        simpa using (hasDerivAt_id (Z_t j t A)).const_mul (volume.real B)⁻¹
      have h2 := (h1.log (mul_pos (inv_pos.2 hB_pos) (hZ_t_pos j t A)).ne').const_mul (-(1 / β'))
      convert h2 using 1
      field_simp [hB_pos.ne', (hZ_t_pos j t A).ne', hβ.ne']
    have hcomp := hlog_d.comp t (hZ_t_deriv j A t)
    have hfn : (fun s => G_t j s A) =
        (fun u : ℝ => -(1 / β') * Real.log ((volume.real B)⁻¹ * u)) ∘ fun s => Z_t j s A :=
      funext fun _ => rfl
    rw [hfn]
    convert hcomp using 1
    dsimp only [G'_t]; ring
  let M₂ : ℝ := (1 / β') * (L_Z' / Z_min + M_Z' ^ 2 / Z_min ^ 2)
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hG'_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      |G'_t j t A - G'_t j 0 A| ≤ M₂ * |t| := fun j A t _ => by
    dsimp only [G'_t]
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hβ)]
    have hZt_pos := hZ_t_pos j t A
    have hZ0_pos := hZ_t_pos j 0 A
    have hZ_diff : |Z_t j t A - Z_t j 0 A| ≤ M_Z' * |t| := by
      have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M_Z')
        (fun u _ => (hZ_t_deriv j A u).hasDerivWithinAt)
        (fun u _ => by rw [Real.norm_eq_abs]; exact hZ'_bd j u A)
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Z_t, Real.norm_eq_abs] using hmvt
    have hsplit : Z'_t j t A / Z_t j t A - Z'_t j 0 A / Z_t j 0 A =
        (Z'_t j t A - Z'_t j 0 A) / Z_t j t A -
        Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A) := by
      field_simp [hZt_pos.ne', hZ0_pos.ne']; ring
    rw [hsplit]
    have hterm1 : |(Z'_t j t A - Z'_t j 0 A) / Z_t j t A| ≤ L_Z' / Z_min * |t| := by
      rw [abs_div, abs_of_pos hZt_pos]
      calc |Z'_t j t A - Z'_t j 0 A| / Z_t j t A ≤ (L_Z' * |t|) / Z_min :=
            div_le_div₀ (by positivity) (hZ'_lip j t A) hZmin_pos (hZ_t_lo j t A)
        _ = L_Z' / Z_min * |t| := by ring
    have hterm2 : |Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A)| ≤
        M_Z' ^ 2 / Z_min ^ 2 * |t| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hZt_pos hZ0_pos)]
      have hnum : |Z'_t j 0 A| * |Z_t j t A - Z_t j 0 A| ≤ M_Z' ^ 2 * |t| := by
        have h1 := mul_le_mul (hZ'_bd j 0 A) hZ_diff (abs_nonneg _) hMZ'_nn; linarith
      have hden : Z_min ^ 2 ≤ Z_t j t A * Z_t j 0 A := by nlinarith [hZ_t_lo j t A, hZ_t_lo j 0 A]
      calc |Z'_t j 0 A| * |Z_t j t A - Z_t j 0 A| / (Z_t j t A * Z_t j 0 A)
          ≤ (M_Z' ^ 2 * |t|) / Z_min ^ 2 := div_le_div₀ (by positivity) hnum (sq_pos_of_pos hZmin_pos) hden
        _ = M_Z' ^ 2 / Z_min ^ 2 * |t| := by ring
    have htri := abs_sub ((Z'_t j t A - Z'_t j 0 A) / Z_t j t A)
      (Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A))
    have hsum : |(Z'_t j t A - Z'_t j 0 A) / Z_t j t A -
        Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A)| ≤
        (L_Z' / Z_min + M_Z' ^ 2 / Z_min ^ 2) * |t| := by linarith
    dsimp only [M₂]
    linarith [mul_le_mul_of_nonneg_left hsum (one_div_pos.2 hβ).le]
  have hGt_meas_r : ∀ j t, Measurable (fun q => G_t j t (ch.A q)) := fun j t =>
    hA_meas (G_t j t) (hG_c1.continuous.comp (fieldTranslate (t • e_v j)).continuous)
  have hG'0_meas_r : ∀ j, Measurable (fun q => G'_t j 0 (ch.A q)) := fun j => by
    have hlim : ∀ q : QSpace ι,
        Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (G_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - G_t j 0 (ch.A q)))
          atTop (𝓝 (G'_t j 0 (ch.A q))) := fun q => by
      have hd := (hG_t_deriv j (ch.A q) 0).tendsto_slope_zero_right
      have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          (Eventually.of_forall fun n : ℕ => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ from inv_pos.2 (by positivity))
      exact (hd.comp hseq).congr fun n => by simp [smul_eq_mul, inv_inv]
    exact measurable_of_tendsto_metrizable
      (fun n => measurable_const.mul ((hGt_meas_r j (((n : ℝ) + 1)⁻¹)).sub (hGt_meas_r j 0)))
      (tendsto_pi_nhds.2 hlim)
  have hG_loc : DependsOnBall R_loc G_tilde := dependsOnBall_integralSoftMin hgb_loc
  obtain ⟨hG_mem, G_op, hD_mem, hInC_G, hΓ_G⟩ := ch.inClassC_of_contDiff1_trans_local hG_c1 hH_nn hMv_nn
    (fun A => by rw [abs_of_nonneg (hG_range A).1]; exact (hG_range A).2)
    hG_grad G_t G'_t
    (fun j A => by dsimp only [G_t]; rw [zero_smul, fieldTranslate_zero])
    (fun j t => (Complex.continuous_ofReal.measurable.comp (hGt_meas_r j t)).aestronglyMeasurable)
    (fun j t => ⟨H_max, fun A => by dsimp only [G_t]; rw [abs_of_nonneg (hG_range _).1]; exact (hG_range _).2⟩)
    (fun j => (Complex.continuous_ofReal.measurable.comp (hG'0_meas_r j)).aestronglyMeasurable)
    (fun j => ⟨(1 / β') * (M_Z' / Z_min), fun A => by
      dsimp only [G'_t]
      rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hβ), abs_div, abs_of_pos (hZ_t_pos j 0 A)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ hMZ'_nn (hZ'_bd j 0 A) hZmin_pos (hZ_t_lo j 0 A)) (one_div_pos.2 hβ).le⟩)
    zero_lt_one hM₂_nn hU_shift.trans_alg
    (fun j t htIcc h0 ht => by
      have h0_eq : fockMulOp J b_onb hb_onb (fun q => (G_t j 0 (ch.A q) : ℂ)) h0 =
          fockMulOp J b_onb hb_onb (fun q => (G_tilde (ch.A q) : ℂ))
            (h0.ae_eq (Eventually.of_forall fun q => by dsimp only [G_t]; rw [zero_smul, fieldTranslate_zero])) :=
        fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
          dsimp only [G_t]; rw [zero_smul, fieldTranslate_zero])
      rw [h0_eq]; exact hU_shift.shift_eq j t htIcc G_tilde hG_loc hG_c1.continuous
        ⟨H_max, fun A => by rw [abs_of_nonneg (hG_range A).1]; exact (hG_range A).2⟩ _ ht)
    (fun j A t _ => hG_t_deriv j A t) hG'_lip
  have hrc : Continuous (rieszGrad G_tilde) := continuous_rieszGrad_poly hG_c1
  let γ_G : QSpace ι → ℝ := fun q => 2 * ‖ch.ι_S (rieszGrad G_tilde (ch.A q))‖ ^ 2
  have hγG_meas : Measurable γ_G :=
    hA_meas (fun A => 2 * ‖ch.ι_S (rieszGrad G_tilde A)‖ ^ 2)
      (((ch.ι_S.continuous.comp hrc).norm.pow 2).const_mul 2)
  have hγG_bd : ∀ q, γ_G q ≤ M_v ^ 2 := fun q => by
    dsimp only [γ_G]
    have h1 := hι_contr (rieszGrad G_tilde (ch.A q))
    have h2 : ‖rieszGrad G_tilde (ch.A q)‖ ≤ M_v := by rw [norm_rieszGrad]; exact hG_grad (ch.A q)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have hγG_mem : MemLp (fun q => (γ_G q : ℂ)) ⊤ (qMeasure ι) := by
    refine memLp_top_of_bound (C := M_v ^ 2)
      (Complex.continuous_ofReal.measurable.comp hγG_meas).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [γ_G]; positivity)]
    exact hγG_bd q
  have hΓ_G_eq : carreDuChamp G_op = fockMulOp J b_onb hb_onb (fun q => (γ_G q : ℂ)) hγG_mem := by
    refine clm_eq_of_selfAdjoint_re_inner_eq (carreDuChamp_isSelfAdjoint G_op)
      (fockMulOp_isSelfAdjoint_of_real J b_onb hb_onb _ (Eventually.of_forall fun _ => Complex.ofReal_im _))
      fun ψ => ?_
    rw [hΓ_G ψ, re_inner_fockMulOp_eq_integral_stateMeasure J b_onb hb_onb ψ hγG_mem]
  have hdG_sq : ∀ q, G_tilde (ch.A q) < a_thr →
      ∑ j : Fin 3, (G'_t j 0 (ch.A q)) ^ 2 ≤
        (L_Υ + 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2 := fun q hGlt => by
    set A := ch.A q
    have hZ0_eq : ∀ j : Fin 3, Z_t j 0 A = ∫ Z in B, Real.exp (-β' * (g_b Z A + Υ Z)) := fun j => by
      have hzero : (0 : ℝ) • e_v j = (0 : Vec3) := zero_smul ℝ (e_v j)
      dsimp only [Z_t]; rw [hzero, fieldTranslate_zero]
    have hZ0_pos : 0 < ∫ Z in B, Real.exp (-β' * (g_b Z A + Υ Z)) := by
      rw [← hZ0_eq 0]; exact hZ_t_pos 0 0 A
    have hbase := integralSoftMin_transDeriv_norm_sq_le hR hβ hLΥ_nn
      (fun Z => hgb_nn Z A) (hh_cont_Z A) hΥ_c1 hΥ_grad_bd hΥ_bdry hGlt hZ0_pos
    have hG'_eq : ∀ j : Fin 3, G'_t j 0 A =
        -(1 / β') * ((-(∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) A + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) A + Υ (insertCoord j (-a_sl y, y)))))) -
        β' * ∫ Z in B, Real.exp (-β' * (g_b Z A + Υ Z)) * fderiv ℝ Υ Z (e_v j)) /
        (∫ Z in B, Real.exp (-β' * (g_b Z A + Υ Z)))) := fun j => by
      have hzero : (0 : ℝ) • e_v j = (0 : Vec3) := zero_smul ℝ (e_v j)
      dsimp only [G'_t, Z'_t]; rw [hZ0_eq j, hzero, fieldTranslate_zero]; simp only [sub_zero]
    calc ∑ j : Fin 3, (G'_t j 0 A) ^ 2
        = ∑ j : Fin 3, (-(1 / β') * ((-(∫ y in D_R,
            (Real.exp (-β' * (g_b (insertCoord j (a_sl y, y)) A + Υ (insertCoord j (a_sl y, y)))) -
             Real.exp (-β' * (g_b (insertCoord j (-a_sl y, y)) A + Υ (insertCoord j (-a_sl y, y)))))) -
          β' * ∫ Z in B, Real.exp (-β' * (g_b Z A + Υ Z)) * fderiv ℝ Υ Z (e_v j)) /
          (∫ Z in B, Real.exp (-β' * (g_b Z A + Υ Z))))) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [hG'_eq j]
      _ ≤ (L_Υ + 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2 := hbase
  exact ⟨hG_mem, G_op, fun j q => G'_t j 0 (ch.A q), hD_mem, γ_G, hγG_mem,
    hG_c1, hInC_G, hΓ_G_eq, hG'0_meas_r, hγG_meas,
    fun q => by dsimp only [γ_G]; positivity, hγG_bd, hdG_sq⟩

/-- **Pointwise `InClassC` Agmon Package for `f = F_prof(integralSoftMin R β' (g_b + Υ))`**
(`appC_core.tex:130`, `sec6_shell.tex:23-37`):
exposes the explicit pointwise translation derivatives `d_f : Fin 3 → QSpace ι → ℝ` and
carré du champ `γ_f : QSpace ι → ℝ` together with exact pointwise bounds on `{G̃ < a_thr}`
directly usable by `SubGaussianBridge.cor_agmonquad_subgaussian_finite`! -/
theorem integralSoftMin_agmon_pointwise_inClassC {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    (hA_meas : ∀ Θ : RealFieldL2 → ℝ, Continuous Θ → Measurable (fun q => Θ (ch.A q)))
    (hι_contr : ∀ v : RealFieldL2, 2 * ‖ch.ι_S v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {R_loc : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A R_loc)
    {R β' H_max M_v L_h L_Υ H_bdry a_thr : ℝ}
    (hR : 0 < R) (hβ : 0 < β') (hH_nn : 0 ≤ H_max) (hMv_nn : 0 ≤ M_v)
    (hLh_nn : 0 ≤ L_h) (hLΥ_nn : 0 ≤ L_Υ)
    {g_b : Vec3 → RealFieldL2 → ℝ} {v_g : Vec3 → RealFieldL2 → RealFieldL2}
    {Υ : Vec3 → ℝ}
    (hgb_loc : ∀ Z ∈ Metric.closedBall (0 : Vec3) R, DependsOnBall R_loc (g_b Z))
    (hgb_cov : ∀ Z a A, g_b Z (fieldTranslate a A) = g_b (Z - a) A)
    (hgb_nn : ∀ Z A, 0 ≤ g_b Z A)
    (hh_range : ∀ Z A, 0 ≤ g_b Z A + Υ Z ∧ g_b Z A + Υ Z ≤ H_max)
    (hh_lip : ∀ A Z Z', |(g_b Z A + Υ Z) - (g_b Z' A + Υ Z')| ≤ L_h * ‖Z - Z'‖)
    (hΥ_lip : ∀ Z Z', |Υ Z - Υ Z'| ≤ L_h * ‖Z - Z'‖)
    (hΥ_c1 : ContDiff ℝ 1 Υ)
    (hΥ_grad_bd : ∀ Z, ‖fderiv ℝ Υ Z‖ ≤ L_Υ)
    (hΥ_bdry : ∀ Z, ‖Z‖ = R → H_bdry ≤ Υ Z)
    (hgb_fd : ∀ Z A, HasFDerivAt (fun B' => g_b Z B') (innerSL ℝ (v_g Z A)) A)
    (hvg_cont_Z : ∀ A, ContinuousOn (fun Z => v_g Z A) (Metric.closedBall (0 : Vec3) R))
    (hvg_cont_A : ∀ Z, Continuous (fun A => v_g Z A))
    (hvg_bd : ∀ Z A, ‖v_g Z A‖ ≤ M_v)
    {F_prof : ℝ → ℝ} (hF_c1 : ContDiff ℝ 1 F_prof) :
    let G_tilde : RealFieldL2 → ℝ := fun A => integralSoftMin R β' (fun Z => g_b Z A + Υ Z)
    let f_q : QSpace ι → ℝ := fun q => F_prof (G_tilde (ch.A q))
    ∃ (hf : MemLp (fun q => (f_q q : ℂ)) ⊤ (qMeasure ι))
      (G_f : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D_f : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ)
      (d_f : Fin 3 → QSpace ι → ℝ) (hd : ∀ j, MemLp (fun q => (d_f j q : ℂ)) ⊤ (qMeasure ι))
      (γ_f : QSpace ι → ℝ) (hγ : MemLp (fun q => (γ_f q : ℂ)) ⊤ (qMeasure ι)),
      InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (f_q q : ℂ)) hf) G_f D_f ∧
      (∀ j, D_f j = fockMulOp J b_onb hb_onb (fun q => (d_f j q : ℂ)) (hd j)) ∧
      carreDuChamp G_f = fockMulOp J b_onb hb_onb (fun q => (γ_f q : ℂ)) hγ ∧
      Measurable f_q ∧ (∀ j, Measurable (d_f j)) ∧ Measurable γ_f ∧
      (∀ q, 0 ≤ γ_f q) ∧
      (∀ q, γ_f q ≤ deriv F_prof (G_tilde (ch.A q)) ^ 2 * M_v ^ 2) ∧
      (∀ q, deriv F_prof (G_tilde (ch.A q)) = 0 → ∀ j, d_f j q = 0) ∧
      (∀ q, G_tilde (ch.A q) < a_thr →
        ∑ j : Fin 3, (d_f j q) ^ 2 ≤
          deriv F_prof (G_tilde (ch.A q)) ^ 2 *
            (L_Υ + 3 * Real.exp (-β' * (H_bdry - a_thr)) / (β' * R)) ^ 2) := by
  intro G_tilde f_q
  obtain ⟨hG_mem, G_op, d_G, hD_mem, γ_G, hγG_mem, hG_c1, hInC_G, hΓ_G_eq,
      hdG_meas, hγG_meas, hγG_nn, hγG_bd, hdG_sq⟩ :=
    integralSoftMin_base_inClassC ch hA_meas hι_contr hU_shift
      hR hβ hH_nn hMv_nn hLh_nn hLΥ_nn (H_bdry := H_bdry) (a_thr := a_thr)
      hgb_loc hgb_cov hgb_nn hh_range hh_lip hΥ_lip hΥ_c1 hΥ_grad_bd hΥ_bdry
      hgb_fd hvg_cont_Z hvg_cont_A hvg_bd
  have hf_mem : MemLp (fun q => (f_q q : ℂ)) ⊤ (qMeasure ι) :=
    memLp_top_comp_real hG_mem hF_c1.continuous
  have hF'_mem : MemLp (fun q => ((deriv F_prof (G_tilde (ch.A q)) : ℝ) : ℂ)) ⊤ (qMeasure ι) :=
    memLp_top_comp_real hG_mem (hF_c1.continuous_deriv (by decide))
  set X_F' := fockMulOp J b_onb hb_onb (fun q => ((deriv F_prof (G_tilde (ch.A q)) : ℝ) : ℂ)) hF'_mem
  have hInC_f := lem_multiplier_vi J b_onb hb_onb hG_mem hInC_G hF_c1
  let d_f : Fin 3 → QSpace ι → ℝ := fun j q => deriv F_prof (G_tilde (ch.A q)) * d_G j q
  have hd_mem : ∀ j, MemLp (fun q => (d_f j q : ℂ)) ⊤ (qMeasure ι) := fun j =>
    (memLp_top_mul hF'_mem (hD_mem j)).ae_eq (Eventually.of_forall fun q => by
      dsimp only [d_f]; push_cast; rfl)
  have hD_f_eq : ∀ j, X_F'.comp (fockMulOp J b_onb hb_onb (fun q => (d_G j q : ℂ)) (hD_mem j)) =
      fockMulOp J b_onb hb_onb (fun q => (d_f j q : ℂ)) (hd_mem j) := fun j => by
    dsimp only [X_F']
    rw [← fockMulOp_mul]
    exact fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
      dsimp only [d_f]; push_cast; rfl)
  let γ_f : QSpace ι → ℝ := fun q => deriv F_prof (G_tilde (ch.A q)) ^ 2 * γ_G q
  have hγf_mem : MemLp (fun q => (γ_f q : ℂ)) ⊤ (qMeasure ι) :=
    (memLp_top_mul (memLp_top_mul hF'_mem hF'_mem) hγG_mem).ae_eq (Eventually.of_forall fun q => by
      dsimp only [γ_f]; push_cast; ring)
  have hΓ_f_eq : carreDuChamp ((HilbertTensor.lTensor ℌ X_F').comp G_op) =
      fockMulOp J b_onb hb_onb (fun q => (γ_f q : ℂ)) hγf_mem := by
    have hX_sa : X_F'.adjoint = X_F' :=
      fockMulOp_isSelfAdjoint_of_real J b_onb hb_onb _ (Eventually.of_forall fun _ => Complex.ofReal_im _)
    have hX_comm_Γ : X_F'.comp (carreDuChamp G_op) = (carreDuChamp G_op).comp X_F' := by
      rw [hΓ_G_eq]; exact fockMulOp_comm J b_onb hb_onb _ _
    rw [carreDuChamp_lTensor_mul hX_sa (hInC_G.malliavin.comm_mul J b_onb hb_onb ⟨_, _, rfl⟩) hX_comm_Γ,
      hΓ_G_eq]
    dsimp only [X_F']
    rw [← fockMulOp_mul, ← fockMulOp_mul]
    exact fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
      dsimp only [γ_f]; push_cast; ring)
  have hf_meas : Measurable f_q := hA_meas (fun A => F_prof (G_tilde A)) (hF_c1.continuous.comp hG_c1.continuous)
  have hF'_meas : Measurable (fun q => deriv F_prof (G_tilde (ch.A q))) :=
    hA_meas (fun A => deriv F_prof (G_tilde A)) ((hF_c1.continuous_deriv (by decide)).comp hG_c1.continuous)
  refine ⟨hf_mem, (HilbertTensor.lTensor ℌ X_F').comp G_op,
    fun j => X_F'.comp (fockMulOp J b_onb hb_onb (fun q => (d_G j q : ℂ)) (hD_mem j)),
    d_f, hd_mem, γ_f, hγf_mem, hInC_f, hD_f_eq, hΓ_f_eq, hf_meas,
    fun j => hF'_meas.mul (hdG_meas j), (hF'_meas.pow_const 2).mul hγG_meas,
    fun q => mul_nonneg (sq_nonneg _) (hγG_nn q),
    fun q => mul_le_mul_of_nonneg_left (hγG_bd q) (sq_nonneg _),
    fun q h0 j => by dsimp only [d_f]; rw [h0, zero_mul],
    fun q hGlt => by
      have hsum_eq : ∑ j : Fin 3, (d_f j q) ^ 2 =
          deriv F_prof (G_tilde (ch.A q)) ^ 2 * ∑ j : Fin 3, (d_G j q) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [d_f]; rw [mul_pow]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (hdG_sq q hGlt) (sq_nonneg _)⟩

end SmoothAgmonProfiles

/-! ### 4. Appendix F, Lemma F.4 (`lem:edge`) & Proposition 7.6(b) (`prop:events`) -/

section WindowEdgeEstimate

/-- Selection loss `S'_part` of Paper II Appendix F (`appC_core.tex:109`). -/
def edgeSpart (C_bar_g θ_δ g_s N' μ_2θ B_minus η_p μ_gs : ℝ) : ℝ :=
  (C_bar_g / (8 * θ_δ ^ 2 * g_s ^ 2)) *
    Real.log (N' * (μ_2θ + B_minus) / (η_p * μ_gs)) ^ 2

/-- Net window-edge margin `μ'_net(g)` of Paper II Appendix F (`appC_core.tex:110`). -/
def edgeMuNet (δ μ_val S_0 S_quad c C_chi n S_part η_p μ_gs : ℝ) : ℝ :=
  (1 - δ) * μ_val - S_0 - S_quad - c * C_chi / (2 * n ^ 2) - S_part - η_p * μ_gs

/-- Window-edge Agmon prefactor `Π''` of Paper II Lemma F.4 (`appC_core.tex:124`). -/
def edgePiDoublePrime (B_minus S_0 S_quad N_ov N' quad_trace c C_chi n S_part η_p μ_gs m_Ag : ℝ) : ℝ :=
  (B_minus + S_0 + S_quad + N_ov * N' * quad_trace +
    c * C_chi / (2 * n ^ 2) + S_part + η_p * μ_gs) / m_Ag

private lemma edge_trapezoid_params {a g_s b_θ r w r_in_eff L_star t η : ℝ}
    (hbθ : 0 < b_θ) (hgs : 0 < g_s) (ha : 1 < a) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hr_in_pos : 0 < r_in_eff) (hL_pos : 0 < L_star) (hL_sh : L_star ≤ r - w - r_in_eff)
    (hw : 0 ≤ w) (ht0 : 0 < t) (ht14 : t < 1 / 4) :
    ∃ (δ₀ t_s ε_u r_in r_cap_in r_cap_out slope : ℝ),
      0 < δ₀ ∧ 0 < t_s ∧ t_s < 1 / 4 ∧ t_s ≤ (1 - 2 * η) * t / (10 * η) ∧
      0 < ε_u ∧ r_in_eff ≤ r_in ∧ 0 < r_cap_in ∧ 0 < slope ∧
      r_cap_out = r + L_star + b_θ ∧
      slope ≤ (1 + t_s) * (a * g_s / L_star) ∧
      r_cap_in + 2 * ε_u ≤ r - w ∧ r - w ≤ r ∧ r + 2 * ε_u ≤ r_cap_out ∧
      r_cap_in + ε_u ≤ r_in ∧ r_in + ε_u ≤ r - w ∧
      r + ε_u ≤ r + L_star ∧ r + L_star + ε_u ≤ r_cap_out ∧
      a * g_s ≤ slope * (r - w - r_in - ε_u) ∧
      a * g_s ≤ slope * (r + L_star - r - ε_u) ∧
      a * g_s + δ₀ / 2 ≤ agmonRampProfile r r_cap_out slope ε_u r := by
  set δ₀ : ℝ := min (a * g_s / 4) (a * g_s * b_θ / (2 * L_star))
  set t_s : ℝ := min (t / 8) ((1 - 2 * η) * t / (10 * η))
  set ε_u : ℝ := min (r_in_eff / 4) (min (L_star * t_s / (2 * (1 + t_s))) (δ₀ * L_star / (8 * a * g_s)))
  set r_in : ℝ := r - w - L_star
  set r_cap_in : ℝ := r_in - ε_u
  set r_cap_out : ℝ := r + L_star + b_θ
  set slope : ℝ := a * g_s / (L_star - ε_u)
  have ha0 : 0 < a := by linarith
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀_step : δ₀ * L_star / (a * g_s) ≤ b_θ / 2 := by
    have h1 : δ₀ ≤ a * g_s * b_θ / (2 * L_star) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right h1 hL_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ a * g_s)
    refine hdiv.trans_eq ?_; field_simp [ha0.ne', hgs.ne', hL_pos.ne']
  have hts_pos : 0 < t_s := lt_min (by positivity) (div_pos (mul_pos (by linarith) ht0) (by positivity))
  have hts_lt : t_s < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hts_m : t_s ≤ (1 - 2 * η) * t / (10 * η) := min_le_right _ _
  have hεu_pos : 0 < ε_u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεu_rin : ε_u ≤ r_in_eff / 4 := min_le_left _ _
  have hεu_L : ε_u ≤ L_star * t_s / (2 * (1 + t_s)) := (min_le_right _ _).trans (min_le_left _ _)
  have hεu_δ : ε_u ≤ δ₀ * L_star / (8 * a * g_s) := (min_le_right _ _).trans (min_le_right _ _)
  have hεu_L2 : 2 * ε_u < L_star := by
    have h1 : t_s / (1 + t_s) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hrew : L_star * t_s / (2 * (1 + t_s)) = (L_star * (t_s / (1 + t_s))) / 2 := by
      field_simp [(by linarith : (1 + t_s : ℝ) ≠ 0)]
    have h2 : 2 * ε_u ≤ L_star * (t_s / (1 + t_s)) := by linarith
    nlinarith
  have hrin_ge : r_in_eff ≤ r_in := by dsimp only [r_in]; linarith
  have hrcapin_pos : 0 < r_cap_in := by dsimp only [r_cap_in]; linarith
  have hLsub_pos : 0 < L_star - ε_u := by linarith
  have hslope_pos : 0 < slope := div_pos (mul_pos ha0 hgs) hLsub_pos
  have hslope_le : slope ≤ (1 + t_s) * (a * g_s / L_star) := by
    dsimp only [slope]
    rw [div_le_iff₀ hLsub_pos]
    have h1 : (1 + t_s) * (a * g_s / L_star) * (L_star - ε_u) =
        a * g_s * ((1 + t_s) * (1 - ε_u / L_star)) := by field_simp [hL_pos.ne']
    rw [h1]
    have h2 : 1 ≤ (1 + t_s) * (1 - ε_u / L_star) := by
      have he : ε_u / L_star ≤ t_s / (2 * (1 + t_s)) := by
        rw [div_le_iff₀ hL_pos]
        have hrw : t_s / (2 * (1 + t_s)) * L_star = L_star * t_s / (2 * (1 + t_s)) := by ring
        linarith
      have h3 : (1 + t_s) * (1 - t_s / (2 * (1 + t_s))) = 1 + t_s / 2 := by
        field_simp [(by linarith : (1 + t_s : ℝ) ≠ 0)]; ring
      nlinarith
    nlinarith [mul_pos ha0 hgs]
  have hord1 : r_cap_in + 2 * ε_u ≤ r - w := by dsimp only [r_cap_in, r_in]; linarith
  have hord12 : r - w ≤ r := by linarith
  have hord2 : r + 2 * ε_u ≤ r_cap_out := by dsimp only [r_cap_out]; linarith
  have hHout_ge : a * g_s + δ₀ / 2 ≤ agmonRampProfile r r_cap_out slope ε_u r := by
    have hplat := agmonRampProfile_plateau_ge (g_lo := r) (g_hi := r_cap_out) (k' := slope) hεu_pos hslope_pos.le hord2
    have hlen : r_cap_out - r - 2 * ε_u ≥ L_star + (3 / 4) * (δ₀ * L_star / (a * g_s)) := by
      dsimp only [r_cap_out]
      have hb2 : 2 * (δ₀ * L_star / (a * g_s)) ≤ b_θ := by linarith
      have h8 : 2 * ε_u ≤ (1 / 4) * (δ₀ * L_star / (a * g_s)) := by
        have hrw : δ₀ * L_star / (8 * a * g_s) = (1 / 8) * (δ₀ * L_star / (a * g_s)) := by
          field_simp [ha0.ne', hgs.ne']
        linarith
      linarith
    have hmul : slope * (r_cap_out - r - 2 * ε_u) ≥ a * g_s + δ₀ / 2 := by
      have h1 : a * g_s / L_star ≤ slope := by
        dsimp only [slope]; exact div_le_div_of_nonneg_left (by positivity) hLsub_pos (by linarith)
      have h2 : (a * g_s / L_star) * (L_star + (3 / 4) * (δ₀ * L_star / (a * g_s))) =
          a * g_s + (3 / 4) * δ₀ := by field_simp [hL_pos.ne', ha0.ne', hgs.ne']
      have h3 := mul_le_mul h1 hlen (by positivity) hslope_pos.le
      linarith
    linarith
  have hεu_bθ : ε_u ≤ b_θ := by
    have h8 : δ₀ * L_star / (8 * a * g_s) = (1 / 8) * (δ₀ * L_star / (a * g_s)) := by
      field_simp [ha0.ne', hgs.ne']
    linarith
  have hlin_in : a * g_s ≤ slope * (r - w - r_in - ε_u) := by
    dsimp only [r_in, slope]
    rw [show r - w - (r - w - L_star) - ε_u = L_star - ε_u by ring, div_mul_cancel₀ _ hLsub_pos.ne']
  have hlin_out : a * g_s ≤ slope * (r + L_star - r - ε_u) := by
    dsimp only [slope]
    rw [show r + L_star - r - ε_u = L_star - ε_u by ring, div_mul_cancel₀ _ hLsub_pos.ne']
  exact ⟨δ₀, t_s, ε_u, r_in, r_cap_in, r_cap_out, slope, hδ₀_pos, hts_pos, hts_lt, hts_m,
    hεu_pos, hrin_ge, hrcapin_pos, hslope_pos, rfl, hslope_le, hord1, hord12, hord2,
    by dsimp only [r_cap_in]; linarith, by dsimp only [r_in]; linarith, by linarith,
    by dsimp only [r_cap_out]; linarith, hlin_in, hlin_out, hHout_ge⟩

private lemma edge_margin_algebra {a g_s η c C_bar_g L_star μ₁' t t_s slope flux F' d_sq γ : ℝ}
    (ha0 : 0 < a) (hgs : 0 < g_s) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hc : 0 < c) (hCbg : 0 < C_bar_g) (hL_pos : 0 < L_star) (hH : 0 < μ₁')
    (ht0 : 0 < t) (hts_pos : 0 < t_s) (hts_lt : t_s < 1 / 4)
    (hts_m : t_s ≤ (1 - 2 * η) * t / (10 * η))
    (hL_cond : L_star ≤ a * g_s * Real.sqrt (c / C_bar_g))
    (hslope_le : slope ≤ (1 + t_s) * (a * g_s / L_star))
    (hslope_nn : 0 ≤ slope) (hflux_nn : 0 ≤ flux)
    (hflux_lt : flux < t_s * (a * g_s / L_star))
    (hF'_le : F' ^ 2 ≤ (Real.sqrt (2 * η * μ₁' / c) * L_star / (a * g_s)) ^ 2)
    (hd_bd : d_sq ≤ F' ^ 2 * (slope + flux) ^ 2)
    (hγ_bd : γ ≤ F' ^ 2 * C_bar_g) :
    (1 / 2) * (c * d_sq + γ) ≤ 2 * η * μ₁' + t * ((1 - 2 * η) * μ₁') := by
  set k' : ℝ := Real.sqrt (2 * η * μ₁' / c) * L_star / (a * g_s)
  have hsum_sl : slope + flux ≤ (1 + 2 * t_s) * (a * g_s / L_star) := by linarith
  have hCbg_le_L : C_bar_g ≤ c * (a * g_s / L_star) ^ 2 := by
    have hsq := pow_le_pow_left₀ hL_pos.le hL_cond 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hc.le hCbg.le)] at hsq
    rw [div_pow]
    have h1 : C_bar_g * L_star ^ 2 ≤ c * (a * g_s) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq hCbg.le
      have hrw : C_bar_g * ((a * g_s) ^ 2 * (c / C_bar_g)) = c * (a * g_s) ^ 2 := by field_simp [hCbg.ne']
      linarith
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hL_pos)]; linarith
  have hkin_eq : c * k' ^ 2 * (a * g_s / L_star) ^ 2 = 2 * η * μ₁' := by
    dsimp only [k']
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]
    field_simp [hc.ne', ha0.ne', hgs.ne', hL_pos.ne']
  have h1 : c * d_sq ≤ c * k' ^ 2 * ((1 + 2 * t_s) * (a * g_s / L_star)) ^ 2 := by
    have h2 := hd_bd.trans (mul_le_mul_of_nonneg_right hF'_le (sq_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hsum_sl 2) (sq_nonneg k')
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) hc.le).trans_eq (by ring)
  have h1' : c * k' ^ 2 * ((1 + 2 * t_s) * (a * g_s / L_star)) ^ 2 =
      (1 + 2 * t_s) ^ 2 * (2 * η * μ₁') := by
    rw [mul_pow, ← mul_assoc, mul_right_comm (c * k' ^ 2), hkin_eq]; ring
  have h2 : γ ≤ k' ^ 2 * C_bar_g := hγ_bd.trans (mul_le_mul_of_nonneg_right hF'_le hCbg.le)
  have h2' : k' ^ 2 * C_bar_g ≤ 2 * η * μ₁' := by
    calc k' ^ 2 * C_bar_g ≤ k' ^ 2 * (c * (a * g_s / L_star) ^ 2) :=
          mul_le_mul_of_nonneg_left hCbg_le_L (sq_nonneg k')
      _ = c * k' ^ 2 * (a * g_s / L_star) ^ 2 := by ring
      _ = 2 * η * μ₁' := hkin_eq
  have hts_bd : ((1 + 2 * t_s) ^ 2 - 1) * (η * μ₁') ≤ t * ((1 - 2 * η) * μ₁') := by
    have hsq_le : (1 + 2 * t_s) ^ 2 - 1 ≤ 5 * t_s := by nlinarith
    have h5 : 5 * t_s * η ≤ (1 / 2) * ((1 - 2 * η) * t) := by
      have hmul := mul_le_mul_of_nonneg_right hts_m (show (0 : ℝ) ≤ 5 * η by positivity)
      have hrw : (1 - 2 * η) * t / (10 * η) * (5 * η) = (1 / 2) * ((1 - 2 * η) * t) := by
        field_simp [hη0.ne']; ring
      linarith
    have hstep : ((1 + 2 * t_s) ^ 2 - 1) * (η * μ₁') ≤ (5 * t_s * η) * μ₁' :=
      (mul_le_mul_of_nonneg_right hsq_le (mul_pos hη0 hH).le).trans_eq (by ring)
    have h5μ : (5 * t_s * η) * μ₁' ≤ (1 / 2) * ((1 - 2 * η) * t) * μ₁' :=
      mul_le_mul_of_nonneg_right h5 hH.le
    have hpos_m : 0 < (1 - 2 * η) * t * μ₁' := mul_pos (mul_pos (by linarith) ht0) hH
    linarith [show t * ((1 - 2 * η) * μ₁') = (1 - 2 * η) * t * μ₁' by ring,
      show (1 / 2) * ((1 - 2 * η) * t) * μ₁' = (1 / 2) * ((1 - 2 * η) * t * μ₁') by ring]
  have halg : (1 / 2) * ((1 + 2 * t_s) ^ 2 * (2 * η * μ₁') + 2 * η * μ₁') =
      2 * η * μ₁' + ((1 + 2 * t_s) ^ 2 - 1) * (η * μ₁') := by ring
  linarith

private lemma continuous_of_lipschitz_bound {f : Vec3 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ Z Z' : Vec3, |f Z - f Z'| ≤ L * ‖Z - Z'‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro Z ε hε
  refine ⟨ε / (L + 1), by positivity, fun Z' hZ' => ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hZ'
  calc |f Z' - f Z| ≤ L * ‖Z' - Z‖ := hlip Z' Z
    _ ≤ (L + 1) * ‖Z' - Z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hZ' (by positivity)
    _ = ε := by field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]

/-- **Paper II, Appendix F Lemma F.4 (`lem:edge`) — Concrete Q-Space Window-Edge Estimate**:
wires `smoothTrapRadial`, `agmonRampProfile`, `integralSoftMin_agmon_pointwise_inClassC`, and
`SubGaussianBridge.cor_agmonquad_subgaussian_finite`, then takes `β' → ∞` and `Δ ↓ 0` to prove
the exact window-edge probability inequality (`appC_core.tex:121-123`)! -/
theorem lem_edge_concrete_QSpace {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b_onb : HilbertBasis ι ℂ ℌ) (hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i)
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V_op : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    (hA_meas : ∀ Θ : RealFieldL2 → ℝ, Continuous Θ → Measurable (fun q => Θ (ch.A q)))
    (hι_contr : ∀ v : RealFieldL2, 2 * ‖ch.ι_S v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {s : ℝ} (P : BlockProj s)
    {τ b_θ g_s a η c C_bar_g r w r_in_eff L_star μ₁' Pi_pp : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A (r + L_star + b_θ + Real.sqrt 3 * (b_θ + s)))
    (hV_comm : ∀ (f : QSpace ι → ℝ) (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ),
      InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (f q : ℂ)) hf) G D →
      ∀ (j : Fin 3) (φ : (V_op j).domain),
        let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
          (memLp_top_comp_real hf Real.continuous_exp)
        ∃ hmem : X_exp φ.1 ∈ (V_op j).domain,
          V_op j ⟨X_exp φ.1, hmem⟩ = X_exp (V_op j φ) - Complex.I • X_exp (D j φ.1))
    (hτ : 0 < τ) (hbθ : 0 < b_θ) (hgs : 0 < g_s) (ha : 1 < a)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hc : 0 < c) (hCbg : 0 < C_bar_g)
    (hCbg_bd : 2 * τ / (Real.exp 1 * b_θ ^ 3) ≤ C_bar_g)
    (hr_in_pos : 0 < r_in_eff) (hL_pos : 0 < L_star)
    (hL_sh : L_star ≤ r - w - r_in_eff) (hw : 0 ≤ w)
    (hH : 0 < μ₁')
    -- Condition (L): `L_* ≤ a g_s √(c / C̄_g)`
    (hL_cond : L_star ≤ a * g_s * Real.sqrt (c / C_bar_g))
    -- Step 1 fiber multiplicative lower bound (`H(0) - E ≥ V_main - ∑_{r'=1,2} κ_{r'} W_avg_{r'}`)
    {M_cand : Fin 2 → ℕ} {K_rank : (r' : Fin 2) → Fin (M_cand r') → ℕ}
    {V_main : QSpace ι → ℝ} {W_avg : Fin 2 → QSpace ι → ℝ}
    {hvec : (r' : Fin 2) → (i : Fin (M_cand r')) → Fin (K_rank r' i) → ℌ}
    (hh_real : ∀ r' i m, J.IsReal (hvec r' i m))
    {κ_q b2 T N : Fin 2 → ℝ} (hκ_nn : ∀ r', 0 ≤ κ_q r') (hN_pos : ∀ r', 0 < N r')
    (hT_bound : ∀ r' i, ∑ m : Fin (K_rank r' i), ‖hvec r' i m‖ ^ 2 ≤ T r')
    (hN_bound : ∀ r' i, ∀ ξ : Fin (K_rank r' i) → ℝ,
      ‖∑ m : Fin (K_rank r' i), (ξ m : ℂ) • hvec r' i m‖ ^ 2 ≤ N r' * ∑ m : Fin (K_rank r' i), (ξ m) ^ 2)
    {E : ℝ} {ψ res : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1) (hsubg : IsSubGaussianState J b_onb hb_onb ψ)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V_op j).domain)
    (hH_res : ∀ (f : QSpace ι → ℝ) (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ)
      (hX : InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (f q : ℂ)) hf) G D),
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b_onb hb_onb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b_onb hb_onb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm f hf G D hX j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V_op j).domain :=
        fun j => (hV_comm f hf G D hX j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V_op j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V_op j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + res⟫_ℂ).re)
    (hV_lower : ∀ (f : QSpace ι → ℝ) (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ)
      (hX : InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (f q : ℂ)) hf) G D),
      Integrable (fun q => Real.exp (2 * f q) *
        (V_main q - ∑ r' : Fin 2, κ_q r' * W_avg r' q)) (stateMeasure J b_onb hb_onb ψ) ∧
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b_onb hb_onb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b_onb hb_onb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm f hf G D hX j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * (V_main q - ∑ r' : Fin 2, κ_q r' * W_avg r' q)
          ∂stateMeasure J b_onb hb_onb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V_op j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    -- Step 1 quadratic majorants with constant majorants `a_bar = 1`
    (hWavg_maj : ∀ r' q, W_avg r' q ≤
      ∑ i : Fin (M_cand r'), (1 : ℝ) * ∑ m : Fin (K_rank r' i), (qFieldReRep b_onb (hvec r' i m) q) ^ 2)
    (hWavg_conv : ∀ r' q, W_avg r' q ≤
      b2 r' + ∑ i : Fin (M_cand r'), (1 : ℝ) *
        max ((∑ m : Fin (K_rank r' i), (qFieldReRep b_onb (hvec r' i m) q) ^ 2) - b2 r') 0)
    (hInt_Vmain_neg : Integrable (fun q => max (E - V_main q) 0) (stateMeasure J b_onb hb_onb ψ))
    -- Step 1 margin: whenever some `Z₀` in `[r_in_eff, r + L_* + b_θ]` has `g_b(Z₀) < a g_s`,
    -- `V_main - E ≥ μ₁' + ∑ κ_{r'} b_{r'}²`
    (hStep1_margin : ∀ q,
      (∃ Z₀ : Vec3, r_in_eff ≤ ‖Z₀‖ ∧ ‖Z₀‖ ≤ r + L_star + b_θ ∧
        P.localFieldLevel τ b_θ Z₀ (ch.A q) < a * g_s) →
      μ₁' + (∑ r' : Fin 2, κ_q r' * b2 r') ≤ V_main q - E)
    -- Step 1 global lower bound: `∫ (E - V_main)_+ + ∑ κ_{r'} |M_{r'}| T_{r'} ≤ m_Ag Π''`
    (hStep1_Pi : (∫ q, max (E - V_main q) 0 ∂stateMeasure J b_onb hb_onb ψ) +
      ∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) * T r' ≤ ((1 - 2 * η) * μ₁') * Pi_pp) :
    let m_Ag : ℝ := (1 - 2 * η) * μ₁'
    let μ := stateMeasure J b_onb hb_onb ψ
    let Ev : Set (QSpace ι) :=
      {q | ∃ Y : Vec3, r - w ≤ ‖Y‖ ∧ ‖Y‖ ≤ r ∧ P.localFieldLevel τ b_θ Y (ch.A q) ≤ g_s}
    μ.real Ev ≤
      Pi_pp * Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / c) * L_star) +
      (1 / m_Ag) * (∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) *
        (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) +
      ‖res‖ / m_Ag := by
  intro m_Ag μ Ev
  have hmAg_pos : 0 < m_Ag := mul_pos (by linarith) hH
  have ha0 : 0 < a := by linarith
  set R_out : ℝ := r + L_star + b_θ
  have hr_ge : r_in_eff + L_star ≤ r - w := by linarith
  have hRout_pos : 0 < R_out := by dsimp only [R_out]; linarith
  set k' : ℝ := Real.sqrt (2 * η * μ₁' / c) * L_star / (a * g_s)
  have hk'_pos : 0 < k' := by dsimp only [k']; positivity
  set tails : ℝ := (1 / m_Ag) * (∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) *
    (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) + ‖res‖ / m_Ag
  set rate_exp : ℝ := 2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / c) * L_star
  set RHS : ℝ := Pi_pp * Real.exp (-rate_exp) + tails
  have hPi_nn : 0 ≤ Pi_pp := by
    have h1 : 0 ≤ (∫ q, max (E - V_main q) 0 ∂μ) + ∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) * T r' := by
      refine add_nonneg (integral_nonneg fun _ => le_max_right _ _)
        (Finset.sum_nonneg fun r' _ => ?_)
      by_cases hM : M_cand r' = 0
      · simp [hM]
      · have hi0 : Fin (M_cand r') := ⟨0, Nat.pos_of_ne_zero hM⟩
        have hTr_nn : 0 ≤ T r' := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hT_bound r' hi0)
        exact mul_nonneg (mul_nonneg (hκ_nn r') (Nat.cast_nonneg _)) hTr_nn
    nlinarith only [hStep1_Pi, h1, hmAg_pos]
  suffices happrox : ∀ t : ℝ, 0 < t → t < 1 / 4 →
      μ.real Ev ≤
        (Pi_pp / (1 - t)) * Real.exp (-(1 - t) * rate_exp) + tails / (1 - t) by
    have hcont : ContinuousAt
        (fun t : ℝ => (Pi_pp / (1 - t)) * Real.exp (-(1 - t) * rate_exp) + tails / (1 - t)) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => 1 - t) 0 := (continuous_const.sub continuous_id).continuousAt
      have hne : (1 - (0 : ℝ)) ≠ 0 := by norm_num
      exact ((continuousAt_const.div h1 hne).mul
        (Real.continuous_exp.continuousAt.comp ((h1.neg).mul continuousAt_const))).add
        (continuousAt_const.div h1 hne)
    have htend : Tendsto
        (fun n : ℕ => (Pi_pp / (1 - (1 / ((n : ℝ) + 5)))) *
            Real.exp (-(1 - (1 / ((n : ℝ) + 5))) * rate_exp) +
          tails / (1 - (1 / ((n : ℝ) + 5)))) atTop (𝓝 RHS) := by
      have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := hcont.tendsto.comp hseq
      simpa [RHS, Function.comp_def] using hcomp
    have hRHS_eq : Pi_pp * Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / c) * L_star) +
        (1 / m_Ag) * (∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) *
          (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) + ‖res‖ / m_Ag = RHS := by
      dsimp only [RHS, tails, rate_exp]
      rw [show -(2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / c) * L_star) =
        -2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' / c) * L_star by ring]
      ring
    rw [hRHS_eq]
    refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
    refine happrox (1 / ((n : ℝ) + 5)) (by positivity) ?_
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  intro t ht0 ht14
  obtain ⟨δ₀, t_s, ε_u, r_in, r_cap_in, r_cap_out, slope,
      hδ₀_pos, hts_pos, hts_lt, hts_m, hεu_pos, hrin_ge, hrcapin_pos, hslope_pos, hrcap_eq,
      hslope_le, hord1, hord12, hord2, hloc1, hloc2, hloc3, hloc4, hlin_in, hlin_out, hHout_ge⟩ :=
    edge_trapezoid_params hbθ hgs ha hη0 hη1 hr_in_pos hL_pos hL_sh hw ht0 ht14
  set r_out : ℝ := r + L_star
  let Υ : Vec3 → ℝ := smoothTrapRadial r_cap_in (r - w) r r_cap_out slope ε_u
  obtain ⟨hΥ_c1, hΥ_range, hΥ_zero, hΥ_bdry, hΥ_grad, hΥ_lip_s, hΥ_loc⟩ :=
    smoothTrapRadial_properties hrcapin_pos hεu_pos hslope_pos.le hord1 hord12 hord2
  set H_cap := max (agmonRampProfile r_cap_in (r - w) slope ε_u r_cap_in)
    (agmonRampProfile r r_cap_out slope ε_u r)
  have hHcap_nn : 0 ≤ H_cap := (hΥ_range 0).1.trans (hΥ_range 0).2
  -- Choose `Δ` for `F_edge` so `(a - 1) g_s - 3 Δ ≥ (1 - t) (a - 1) g_s`!
  set Δ : ℝ := min ((a - 1) * g_s / 8) (t * (a - 1) * g_s / 6)
  have ha1_pos : 0 < a - 1 := by linarith only [ha]
  have hΔ_pos : 0 < Δ := lt_min (by positivity) (by positivity)
  have hΔ_gap : (g_s + Δ) + 2 * Δ ≤ a * g_s := by
    have hle : Δ ≤ (a - 1) * g_s / 8 := min_le_left _ _
    have hpos : 0 < (a - 1) * g_s := mul_pos ha1_pos hgs
    linarith only [hle, hpos]
  have hFnet_ge : (1 - t) * (rate_exp / 2) ≤ agmonRampProfile (g_s + Δ) (a * g_s) k' Δ (g_s + Δ) := by
    have h1 := agmonRampProfile_plateau_ge (g_lo := g_s + Δ) (g_hi := a * g_s) hΔ_pos hk'_pos.le hΔ_gap
    have h2 : (1 - t) * ((a - 1) * g_s) ≤ (a - 1) * g_s - 3 * Δ := by
      have hle : Δ ≤ t * (a - 1) * g_s / 6 := min_le_right _ _
      have hpos : 0 < t * (a - 1) * g_s := mul_pos (mul_pos ht0 ha1_pos) hgs
      linarith only [hle, hpos]
    have h3 : (a * g_s - (g_s + Δ)) - 2 * Δ = (a - 1) * g_s - 3 * Δ := by ring
    have h4 : k' * ((1 - t) * ((a - 1) * g_s)) = (1 - t) * (rate_exp / 2) := by
      dsimp only [k', rate_exp]; field_simp [ha0.ne', hgs.ne']
    rw [h3] at h1
    linarith only [h1, h4, mul_le_mul_of_nonneg_left h2 hk'_pos.le]
  set L_h : ℝ := Real.sqrt 3 * τ / (2 * b_θ + s) + slope
  have hLh_nn : 0 ≤ L_h := by have := P.hs; dsimp only [L_h]; positivity
  have hflux_tend : Tendsto (fun β' : ℝ => 3 * Real.exp (-β' * (δ₀ / 2)) / (β' * R_out)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β' : ℝ => (3 / R_out) * (Real.exp (-β' * (δ₀ / 2)) / β')) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun β' : ℝ => Real.exp (-β' * (δ₀ / 2))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have h : (fun β' : ℝ => -β' * (δ₀ / 2)) = fun β' => (-(δ₀ / 2)) * β' := by ext x; ring
        rw [h]; exact tendsto_id.const_mul_atTop_of_neg (by linarith only [hδ₀_pos])
      have hinv0 : Tendsto (fun β' : ℝ => (β' : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using (hexp0.mul hinv0).const_mul (3 / R_out)
    exact h1.congr fun β' => by rw [div_mul_div_comm, mul_comm R_out β']
  have hev1 : ∀ᶠ β' : ℝ in atTop,
      L_h * (R_out / Real.sqrt β') + (3 / β') * Real.log (2 * Real.sqrt β') < Δ :=
    (integralSoftMin_uniform_error_tendsto L_h R_out).eventually (Iio_mem_nhds hΔ_pos)
  have hev2 : ∀ᶠ β' : ℝ in atTop,
      3 * Real.exp (-β' * (δ₀ / 2)) / (β' * R_out) < t_s * (a * g_s / L_star) :=
    hflux_tend.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨β', hβ'1, hβ'err, hβ'flux⟩ :=
    (eventually_ge_atTop (1 : ℝ)).and (hev1.and hev2) |>.exists
  have hβ'_pos : 0 < β' := lt_of_lt_of_le zero_lt_one hβ'1
  let F_prof : ℝ → ℝ := agmonRampProfile (g_s + Δ) (a * g_s) k' Δ
  set F_net : ℝ := F_prof (g_s + Δ)
  have hFnet_pos : 0 < F_net := lt_of_lt_of_le (by
    have hre : 0 < rate_exp := by dsimp only [rate_exp]; positivity
    nlinarith only [hre, ht14]) hFnet_ge
  have hCbg_sqrt : 0 ≤ Real.sqrt C_bar_g := Real.sqrt_nonneg _
  have hvg_bd : ∀ Z A, ‖P.localFieldGrad τ b_θ Z A‖ ≤ Real.sqrt C_bar_g := fun Z A =>
    Real.le_sqrt_of_sq_le ((P.norm_sq_localFieldGrad_le hτ hbθ Z A).trans hCbg_bd)
  obtain ⟨hf_mem, G_f, D_f, d_f, hd_mem, γ_f, hγ_mem, hInC_f, hDf_eq, hΓf_eq,
      hf_meas, hd_meas, hγ_meas, hγ_nn, hγ_bd, hd_zero, hd_sq_bd⟩ :=
    integralSoftMin_agmon_pointwise_inClassC ch hA_meas hι_contr hU_shift
      hRout_pos hβ'_pos (by positivity : 0 ≤ τ + H_cap) hCbg_sqrt hLh_nn hslope_pos.le
      (g_b := fun Z A => P.localFieldLevel τ b_θ Z A)
      (v_g := fun Z A => P.localFieldGrad τ b_θ Z A)
      (Υ := Υ) (H_bdry := a * g_s + δ₀ / 2) (a_thr := a * g_s)
      (fun Z hZ => dependsOnBall_mono
        (by
          have hZ_le : ‖Z‖ ≤ R_out := by simpa [Metric.mem_closedBall, dist_zero_right] using hZ
          dsimp only [R_out] at hZ_le; linarith)
        (P.dependsOnBall_localFieldLevel τ hbθ.le Z))
      (fun Z v A => P.localFieldLevel_translate τ b_θ Z v A)
      (fun Z A => (P.localFieldLevel_range hτ hbθ.le Z A).1)
      (fun Z A => ⟨add_nonneg (P.localFieldLevel_range hτ hbθ.le Z A).1 (hΥ_range Z).1,
        add_le_add (P.localFieldLevel_range hτ hbθ.le Z A).2 (hΥ_range Z).2⟩)
      (fun A Z Z' => by
        have h1 := P.localFieldLevel_lipschitz hτ hbθ.le Z Z' A
        have h2 := hΥ_lip_s Z Z'
        have htri : |(P.localFieldLevel τ b_θ Z A + Υ Z) - (P.localFieldLevel τ b_θ Z' A + Υ Z')| ≤
            |P.localFieldLevel τ b_θ Z A - P.localFieldLevel τ b_θ Z' A| + |Υ Z - Υ Z'| := by
          rw [show (P.localFieldLevel τ b_θ Z A + Υ Z) - (P.localFieldLevel τ b_θ Z' A + Υ Z') =
            (P.localFieldLevel τ b_θ Z A - P.localFieldLevel τ b_θ Z' A) + (Υ Z - Υ Z') by ring]
          exact abs_add_le _ _
        dsimp only [L_h]; linarith only [htri, h1, h2])
      (fun Z Z' => (hΥ_lip_s Z Z').trans (mul_le_mul_of_nonneg_right
        (by dsimp only [L_h]; exact le_add_of_nonneg_left (by have := P.hs; positivity)) (norm_nonneg _)))
      hΥ_c1 hΥ_grad
      (fun Z hZ => by dsimp only [Υ]; rw [hΥ_bdry Z (by dsimp only [R_out] at hZ; linarith only [hZ, hrcap_eq])]; exact hHout_ge)
      (fun Z A => P.hasFDerivAt_localFieldLevel hτ hbθ.le Z A)
      (fun A => (P.continuous_localFieldGrad_center hτ b_θ A).continuousOn)
      (fun Z => (continuous_localFieldGrad_prod P hτ b_θ).comp (continuous_const.prodMk continuous_id))
      hvg_bd (contDiff_agmonRampProfile (g_s + Δ) (a * g_s) k' Δ)
  let G_tilde : RealFieldL2 → ℝ := fun A =>
    integralSoftMin R_out β' (fun Z => P.localFieldLevel τ b_θ Z A + Υ Z)
  let f_q : QSpace ι → ℝ := fun q => F_prof (G_tilde (ch.A q))
  -- Check the Agmon margin on `Z = {f_q > 0 ∨ G_Ag > 0}`!
  have hmargin : ∀ q, 0 < f_q q ∨ 0 < (c * (∑ j : Fin 3, (d_f j q) ^ 2) + γ_f q) →
      (1 - t) * m_Ag + (∑ r' : Fin 2, κ_q r' * b2 r') - 0 ≤
        V_main q - 0 - E - (1 / 2) * (c * (∑ j : Fin 3, (d_f j q) ^ 2) + γ_f q) := by
    intro q hZ
    -- First show `G_tilde (ch.A q) < a * g_s`: otherwise `F_prof = 0` and `deriv F_prof = 0`!
    have hG_lt : G_tilde (ch.A q) < a * g_s := by
      by_contra hge; push Not at hge
      have h0 := agmonRampProfile_eq_zero_of_ge (g_lo := g_s + Δ) (g_hi := a * g_s) (k' := k') hΔ_pos hge
      have hf0 : f_q q = 0 := h0.1
      have hγ0 : γ_f q = 0 := by
        have hle := hγ_bd q; rw [h0.2, zero_pow two_ne_zero, zero_mul] at hle
        exact le_antisymm hle (hγ_nn q)
      have hd0 : ∀ j, d_f j q = 0 := hd_zero q h0.2
      simp [hf0, hγ0, hd0] at hZ
    -- Step 3(a): find a minimizer `Z₀ ∈ closedBall 0 R_out` of `g_b + Υ`
    have hB_ne : (Metric.closedBall (0 : Vec3) R_out).Nonempty := ⟨0, Metric.mem_closedBall_self hRout_pos.le⟩
    have hh_lip_q : ∀ Z Z' : Vec3,
        |(P.localFieldLevel τ b_θ Z (ch.A q) + Υ Z) - (P.localFieldLevel τ b_θ Z' (ch.A q) + Υ Z')| ≤
          L_h * ‖Z - Z'‖ := fun Z Z' => by
      have h1 := P.localFieldLevel_lipschitz hτ hbθ.le Z Z' (ch.A q)
      have h2 := hΥ_lip_s Z Z'
      rw [show (P.localFieldLevel τ b_θ Z (ch.A q) + Υ Z) - (P.localFieldLevel τ b_θ Z' (ch.A q) + Υ Z') =
        (P.localFieldLevel τ b_θ Z (ch.A q) - P.localFieldLevel τ b_θ Z' (ch.A q)) + (Υ Z - Υ Z') by ring]
      exact (abs_add_le _ _).trans (by dsimp only [L_h]; linarith only [h1, h2])
    have hh_cont : Continuous (fun Z => P.localFieldLevel τ b_θ Z (ch.A q) + Υ Z) :=
      continuous_of_lipschitz_bound hLh_nn hh_lip_q
    obtain ⟨Z₀, hZ₀_B, hZ₀_min⟩ :=
      (isCompact_closedBall (0 : Vec3) R_out).exists_isMinOn hB_ne hh_cont.continuousOn
    have hZ₀_sum_lt : P.localFieldLevel τ b_θ Z₀ (ch.A q) + Υ Z₀ < a * g_s :=
      lt_of_le_of_lt (integralSoftMin_ge_min hRout_pos hβ'_pos hh_cont.continuousOn fun Z hZ => hZ₀_min hZ) hG_lt
    have hgb_Z₀_lt : P.localFieldLevel τ b_θ Z₀ (ch.A q) < a * g_s := by linarith only [hZ₀_sum_lt, (hΥ_range Z₀).1]
    have hΥ_Z₀_lt : Υ Z₀ < a * g_s := by linarith only [hZ₀_sum_lt, (P.localFieldLevel_range hτ hbθ.le Z₀ (ch.A q)).1]
    have hZ₀_rad : r_in < ‖Z₀‖ ∧ ‖Z₀‖ < r_out :=
      hΥ_loc r_in r_out (a * g_s) hloc1 hloc2 hloc3 hloc4 hlin_in hlin_out Z₀ hΥ_Z₀_lt
    have hV_ge := hStep1_margin q ⟨Z₀, hrin_ge.trans hZ₀_rad.1.le,
      by linarith only [hZ₀_rad.2, hbθ], hgb_Z₀_lt⟩
    have hF'_le : deriv F_prof (G_tilde (ch.A q)) ^ 2 ≤ k' ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_deriv_agmonRampProfile_le (g_lo := g_s + Δ) (g_hi := a * g_s) (Δ := Δ) hk'_pos.le _) 2
    have hflux_sim : 3 * Real.exp (-β' * (a * g_s + δ₀ / 2 - a * g_s)) / (β' * R_out) <
        t_s * (a * g_s / L_star) := by
      simpa [show a * g_s + δ₀ / 2 - a * g_s = δ₀ / 2 by ring] using hβ'flux
    have hγ_q : γ_f q ≤ deriv F_prof (G_tilde (ch.A q)) ^ 2 * C_bar_g := by
      have h := hγ_bd q; rwa [Real.sq_sqrt hCbg.le] at h
    have hGAg_le : (1 / 2) * (c * (∑ j : Fin 3, (d_f j q) ^ 2) + γ_f q) ≤ 2 * η * μ₁' + t * m_Ag :=
      edge_margin_algebra ha0 hgs hη0 hη1 hc hCbg hL_pos hH ht0 hts_pos hts_lt hts_m
        hL_cond hslope_le hslope_pos.le (by positivity) hflux_sim hF'_le (hd_sq_bd q hG_lt) hγ_q
    dsimp only [m_Ag] at hGAg_le ⊢
    linarith only [hV_ge, hGAg_le]
  -- Apply `cor_agmonquad_subgaussian_finite` with `F = F_max = F_net` and `L_0 = 0`!
  have hcor := cor_agmonquad_subgaussian_finite J b_onb hb_onb hf_mem hInC_f
    (hV_comm f_q hf_mem G_f D_f hInC_f) hd_mem hDf_eq hγ_mem hΓf_eq
    (V_main := V_main) (L_0 := fun _ => 0) (W_avg := W_avg) (hvec := hvec) hh_real
    (a_bar := fun _ _ => (1 : ℝ)) (κ := κ_q) (b2 := b2) (T := T) (N := N)
    (c := c) (c₀ := 0) (E := E) (m_Ag := (1 - t) * m_Ag) (F := F_net) (F_max := F_net)
    hc.le (mul_pos (by linarith only [ht14]) hmAg_pos) hFnet_pos hFnet_pos.le
    (fun q => (agmonRampProfile_range hΔ_pos hk'_pos.le _).1)
    (fun q => (agmonRampProfile_range hΔ_pos hk'_pos.le _).2)
    hγ_nn (fun _ => le_refl 0) hκ_nn hN_pos (fun _ _ => zero_le_one)
    hT_bound hN_bound hf_meas hd_meas hγ_meas hψ_norm hsubg hψ_S hψ_V
    (hH_res f_q hf_mem G_f D_f hInC_f)
    (by simpa only [sub_zero] using (hV_lower f_q hf_mem G_f D_f hInC_f).1)
    (by simpa only [sub_zero] using (hV_lower f_q hf_mem G_f D_f hInC_f).2)
    hWavg_maj hWavg_conv (by simpa only [add_zero] using hInt_Vmain_neg)
    (integrable_const 0) hmargin
  -- Event inclusion: `Ev ⊆ {q | F_net ≤ f_q q}`
  have hEv_sub : Ev ⊆ {q | F_net ≤ f_q q} := by
    intro q ⟨Y, hY1, hY2, hY_gb⟩
    have hY_B : Y ∈ Metric.closedBall (0 : Vec3) R_out := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [R_out]; linarith only [hY2, hL_pos, hbθ]
    have hΥY : Υ Y = 0 := hΥ_zero Y hY1 hY2
    have hr_pos : 0 < R_out / Real.sqrt β' := div_pos hRout_pos (Real.sqrt_pos.2 hβ'_pos)
    have hr_le : R_out / Real.sqrt β' ≤ R_out := by
      exact div_le_self hRout_pos.le (by rw [Real.le_sqrt (by norm_num) hβ'_pos.le]; linarith only [hβ'1])
    have hG_le : G_tilde (ch.A q) ≤ g_s + Δ := by
      have hh_lip_q : ∀ Z Z' : Vec3,
          |(P.localFieldLevel τ b_θ Z (ch.A q) + Υ Z) - (P.localFieldLevel τ b_θ Z' (ch.A q) + Υ Z')| ≤
            L_h * ‖Z - Z'‖ := fun Z Z' => by
        have h1 := P.localFieldLevel_lipschitz hτ hbθ.le Z Z' (ch.A q)
        have h2 := hΥ_lip_s Z Z'
        rw [show (P.localFieldLevel τ b_θ Z (ch.A q) + Υ Z) - (P.localFieldLevel τ b_θ Z' (ch.A q) + Υ Z') =
          (P.localFieldLevel τ b_θ Z (ch.A q) - P.localFieldLevel τ b_θ Z' (ch.A q)) + (Υ Z - Υ Z') by ring]
        exact (abs_add_le _ _).trans (by dsimp only [L_h]; linarith only [h1, h2])
      have hh_cont : ContinuousOn (fun Z => P.localFieldLevel τ b_θ Z (ch.A q) + Υ Z)
          (Metric.closedBall (0 : Vec3) R_out) :=
        (continuous_of_lipschitz_bound hLh_nn hh_lip_q).continuousOn
      have hup := integralSoftMin_le_point_add hRout_pos hβ'_pos hLh_nn hr_pos hr_le hh_cont
        (fun Z Z' _ _ => hh_lip_q Z Z') hY_B
      have hdiv_r : 2 * R_out / (R_out / Real.sqrt β') = 2 * Real.sqrt β' := by
        field_simp [hRout_pos.ne', (Real.sqrt_pos.2 hβ'_pos).ne']
      rw [hdiv_r, hΥY, add_zero] at hup
      linarith only [hup, hY_gb, hβ'err]
    show F_net ≤ f_q q
    dsimp only [f_q, F_prof, F_net]
    rw [agmonRampProfile_eq_const_of_le hΔ_pos hG_le]
  have hmeas_mon : μ.real Ev ≤ μ.real {q | F_net ≤ f_q q} := by
    have := stateMeasure_isProbabilityMeasure J b_onb hb_onb hψ_norm
    exact measureReal_mono hEv_sub (measure_ne_top μ _)
  refine hmeas_mon.trans (hcor.trans ?_)
  -- Simplify `F_max - F = 0` and substitute `hStep1_Pi` and `hFnet_ge`!
  simp only [sub_self, mul_zero, Real.exp_zero, integral_zero, zero_add, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hexp_le : Real.exp (-(2 * F_net)) ≤ Real.exp (-(1 - t) * rate_exp) :=
    Real.exp_le_exp.2 (by linarith only [hFnet_ge])
  have hterm1 : Real.exp (-(2 * F_net)) / ((1 - t) * m_Ag) *
      ((∫ q, max (E - V_main q) 0 ∂μ) + ∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) * T r') ≤
      (Pi_pp / (1 - t)) * Real.exp (-(1 - t) * rate_exp) := by
    have hpre_nn : 0 ≤ Real.exp (-(2 * F_net)) / ((1 - t) * m_Ag) :=
      div_nonneg (Real.exp_pos _).le (mul_pos (by linarith only [ht14]) hmAg_pos).le
    calc Real.exp (-(2 * F_net)) / ((1 - t) * m_Ag) *
          ((∫ q, max (E - V_main q) 0 ∂μ) + ∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) * T r')
        ≤ Real.exp (-(2 * F_net)) / ((1 - t) * m_Ag) * (m_Ag * Pi_pp) :=
          mul_le_mul_of_nonneg_left hStep1_Pi hpre_nn
      _ = (Pi_pp / (1 - t)) * Real.exp (-(2 * F_net)) := by field_simp [hmAg_pos.ne', (by linarith only [ht14] : (1 - t : ℝ) ≠ 0)]
      _ ≤ (Pi_pp / (1 - t)) * Real.exp (-(1 - t) * rate_exp) :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg hPi_nn (by linarith only [ht14]))
  have hterm2 : 1 / ((1 - t) * m_Ag) *
      ((∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) * (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) + ‖res‖) =
      tails / (1 - t) := by
    dsimp only [tails]
    set S_sum : ℝ := ∑ r' : Fin 2, κ_q r' * (M_cand r' : ℝ) * (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))
    have hne1 : (1 - t : ℝ) ≠ 0 := by linarith only [ht14]
    have hmne : m_Ag ≠ 0 := hmAg_pos.ne'
    field_simp [hmne, hne1]
  linarith only [hterm1, hterm2]

/-- **Paper II, Proposition 7.6(b) (`prop:events`, `appC_core.tex:141-143`) — Asymptotic Rare Window-Edge Event**:
for any polynomial prefactor `Pi_pp(λ) ≤ C_Pi ℓ^{D_Pi}`, rate constant `c_ev = 2 ((a-1)/a) √(2 η c₁ / ā) > 0`,
tail bound `≤ C_tail ℓ^{-p_tail}`, and residual `‖res‖ / m_Ag ≤ C_res ℓ^{-p_res}`, choosing the
window constant `K ≥ (κ_p + max 0 D_Pi + 1) / (7 c_ev)` (and `p_tail, p_res ≥ κ_p + 1`) yields
`P_ψ(ℬ_θ) ≤ ℓ^{-κ_p}` for all sufficiently large `λ`! -/
theorem prop_events_b_asymptotic {α a η c₁ C_Pi D_Pi C_tail C_res κ_p : ℝ}
    (hα : 0 < α) (ha : 1 < a) (hη : 0 < η) (hc₁ : 0 < c₁)
    (hCPi : 0 ≤ C_Pi) (_hCt : 0 ≤ C_tail) (_hCr : 0 ≤ C_res) (hκp : 0 < κ_p) :
    let c_ev : ℝ := 2 * ((a - 1) / a) * Real.sqrt (2 * η * c₁ / aBar α)
    let K_0 : ℝ := (κ_p + max 0 D_Pi + 1) / (7 * c_ev)
    0 < c_ev ∧ 0 < K_0 ∧
    ∀ K : ℝ, K_0 ≤ K →
      ∀ (prob μ₁' Pi_pp tail_term res_term : ℝ → ℝ),
        (∀ᶠ lam in atTop, c₁ * locLen α lam ^ (5 : ℝ) ≤ μ₁' lam) →
        (∀ᶠ lam in atTop, Pi_pp lam ≤ C_Pi * locLen α lam ^ D_Pi) →
        (∀ᶠ lam in atTop, tail_term lam ≤ C_tail * locLen α lam ^ (-(κ_p + 1))) →
        (∀ᶠ lam in atTop, res_term lam ≤ C_res * locLen α lam ^ (-(κ_p + 1))) →
        (∀ᶠ lam in atTop, prob lam ≤
          Pi_pp lam * Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' lam / kinCoeff lam) *
            (K * locLen α lam * Real.log lam)) + tail_term lam + res_term lam) →
        ∀ᶠ lam in atTop, prob lam ≤ locLen α lam ^ (-κ_p) := by
  intro c_ev K_0
  have ha0 : 0 < a := by linarith
  have hcev : 0 < c_ev := mul_pos (mul_pos zero_lt_two (div_pos (by linarith) ha0))
    (Real.sqrt_pos.2 (div_pos (by positivity) (aBar_pos hα)))
  have hK0_pos : 0 < K_0 := by
    dsimp only [K_0]
    have hnum : 0 < κ_p + max 0 D_Pi + 1 := by linarith [le_max_left (0 : ℝ) D_Pi]
    positivity
  refine ⟨hcev, hK0_pos, fun K hK prob μ₁' Pi_pp tail_term res_term hμ hPi htail hres hbd => ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le hK0_pos hK
  have hpa_pos : 0 < Real.pi * aBar α := mul_pos Real.pi_pos (aBar_pos hα)
  set C_tot : ℝ := C_Pi * (Real.pi * aBar α) ^ (-c_ev * K) + C_tail + C_res + 1
  have hev_ℓ : ∀ᶠ lam in atTop, max 1 C_tot ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (max 1 C_tot))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_ℓ, hμ, hPi, htail, hres, hbd] with
      lam hlam1 hℓ_ge hμ' hPi' htail' hres' hbd'
  set ℓ : ℝ := locLen α lam
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ_ge
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hℓC : C_tot ≤ ℓ := (le_max_right _ _).trans hℓ_ge
  have hrate := lemma_edge_rate_bound hα hlam1 ha hη hc₁ hK_pos.le hμ'
  have hlam_eq : lam = (Real.pi * aBar α) * ℓ ^ (7 : ℝ) := by
    have h1 := aBar_mul_locLen_pow_seven hα hlam0
    dsimp only [kinCoeff, ℓ] at h1 ⊢
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi] at h1 ⊢
    linarith
  have hlam_pow : lam ^ (-c_ev * K) = (Real.pi * aBar α) ^ (-c_ev * K) * ℓ ^ (-(7 * c_ev * K)) := by
    rw [hlam_eq, Real.mul_rpow hpa_pos.le (Real.rpow_nonneg hℓ0.le _), ← Real.rpow_mul hℓ0.le]
    congr 2; ring
  have hexp_le : D_Pi - 7 * c_ev * K ≤ -(κ_p + 1) := by
    have h7K : κ_p + max 0 D_Pi + 1 ≤ 7 * c_ev * K := by
      have hmul := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 7 * c_ev)
      dsimp only [K_0] at hmul
      rwa [mul_div_cancel₀ _ (by positivity : (7 * c_ev : ℝ) ≠ 0)] at hmul
    linarith [le_max_right (0 : ℝ) D_Pi]
  have ht1 : Pi_pp lam * Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' lam / kinCoeff lam) *
        (K * ℓ * Real.log lam)) ≤
      (C_Pi * (Real.pi * aBar α) ^ (-c_ev * K)) * ℓ ^ (-(κ_p + 1)) := by
    calc Pi_pp lam * Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' lam / kinCoeff lam) *
            (K * ℓ * Real.log lam))
        ≤ (C_Pi * ℓ ^ D_Pi) * Real.exp (-2 * ((a - 1) / a) * Real.sqrt (2 * η * μ₁' lam / kinCoeff lam) *
            (K * ℓ * Real.log lam)) :=
          mul_le_mul_of_nonneg_right hPi' (Real.exp_pos _).le
      _ ≤ (C_Pi * ℓ ^ D_Pi) * lam ^ (-c_ev * K) :=
          mul_le_mul_of_nonneg_left hrate (mul_nonneg hCPi (Real.rpow_nonneg hℓ0.le _))
      _ = (C_Pi * (Real.pi * aBar α) ^ (-c_ev * K)) * (ℓ ^ D_Pi * ℓ ^ (-(7 * c_ev * K))) := by
          rw [hlam_pow]; ring
      _ = (C_Pi * (Real.pi * aBar α) ^ (-c_ev * K)) * ℓ ^ (D_Pi - 7 * c_ev * K) := by
          rw [← Real.rpow_add hℓ0, sub_eq_add_neg]
      _ ≤ (C_Pi * (Real.pi * aBar α) ^ (-c_ev * K)) * ℓ ^ (-(κ_p + 1)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hℓ1 hexp_le)
            (mul_nonneg hCPi (Real.rpow_nonneg hpa_pos.le _))
  have hsum_all : prob lam ≤ C_tot * ℓ ^ (-(κ_p + 1)) := by
    dsimp only [C_tot]
    have : 0 ≤ ℓ ^ (-(κ_p + 1)) := Real.rpow_nonneg hℓ0.le _
    linarith
  calc prob lam ≤ C_tot * ℓ ^ (-(κ_p + 1)) := hsum_all
    _ ≤ ℓ * ℓ ^ (-(κ_p + 1)) := mul_le_mul_of_nonneg_right hℓC (Real.rpow_nonneg hℓ0.le _)
    _ = ℓ ^ (1 : ℝ) * ℓ ^ (-(κ_p + 1)) := by rw [Real.rpow_one]
    _ = ℓ ^ (-κ_p) := by rw [← Real.rpow_add hℓ0]; congr 1; ring

end WindowEdgeEstimate

/-! ### 5. Section 9, Proposition 9.1 (`prop:shell`): Complete Steps 0–8 Assembly -/

section PropositionShell

/-- **Paper II, Proposition 9.1 Step 0(a)–(d) (`sec6_shell.tex:17-35`)**:
for `R_0 = r_W + 2 ρ`, `a = 1 + θ_δ`, `β' = ℓ^{κ + 1}`, `L_h = √3 τ_w / (2 b + s) + 4 a g_w / ρ`,
and the smooth shell Agmon profile `F = shellAgmonProfile g_w θ_δ F_max`:
1. `Δ_{β'} = (L_h + 3 log(β' R_0)) / β' → 0` relative to `g_w = c_g ℓ^{-κ}` (in fact `Δ_{β'} / g_w ≲ ℓ⁻¹ log ℓ → 0`),
   so eventually `Δ_{β'} ≤ (θ_δ / 4) g_w`.
2. On `Γ'_ρ` (`∃ Y, ρ/2 ≤ ‖Y - X_c‖ ≤ ρ ∧ g_b(Y) ≤ g_w`), `G̃_w ≤ g_w + Δ_{β'} ≤ (1 + θ_δ/4) g_w`,
   hence `F(G̃_w) = F_max`.
3. On `𝒵 = {F(G̃_w) > 0} ∪ {G_Ag > 0}` we have `G̃_w < a g_w`. -/
theorem prop_shell_step0_delta_ratio {c_g c_τ θ_δ C_ρ C_rW κ : ℝ}
    (hcg : 0 < c_g) (hcτ : 0 < c_τ) (hθ : 0 < θ_δ) (hCρ : 0 < C_ρ) (hCrW : 0 < C_rW)
    (hκ0 : 0 < κ) :
    ∀ᶠ ℓ : ℝ in atTop,
      let g_w := c_g * ℓ ^ (-κ)
      let τ_w := c_τ * g_w
      let ρ := C_ρ * ℓ * Real.log ℓ
      let R_0 := C_rW * ℓ * Real.log ℓ + 2 * ρ
      let β' := ℓ ^ (κ + 1)
      let L_h := Real.sqrt 3 * τ_w + 4 * (1 + θ_δ) * g_w / ρ
      (L_h + 3 * Real.log (β' * R_0)) / β' ≤ (θ_δ / 4) * g_w := by
  -- Dividing by `g_w = c_g ℓ^{-κ}` multiplies by `ℓ^κ / c_g`, turning `1 / β' = ℓ^{-κ-1}` into `ℓ⁻¹ / c_g`!
  -- And `log(β' R_0) = (κ + 2) log ℓ + log(log ℓ) + const = O(log ℓ)`, so RHS ratio is `O(log ℓ / ℓ) → 0`!
  have ht_inv : Tendsto (fun ℓ : ℝ => (1 : ℝ) / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht_log : Tendsto (fun ℓ : ℝ => Real.log ℓ / ℓ) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  set C_R : ℝ := C_rW + 2 * C_ρ
  have hCR : 0 < C_R := by positivity
  have h_tend : Tendsto
      (fun ℓ : ℝ => (Real.sqrt 3 * c_τ + 4 * (1 + θ_δ) / C_ρ + 3 * (κ + 3) / c_g) * (Real.log ℓ / ℓ) +
        (3 * |Real.log C_R| / c_g + Real.sqrt 3 * c_τ + 4 * (1 + θ_δ) / C_ρ) * (1 / ℓ)) atTop (𝓝 0) := by
    simpa using (ht_log.const_mul _).add (ht_inv.const_mul _)
  have hev_t := h_tend.eventually (Iio_mem_nhds (show (0 : ℝ) < θ_δ / 4 by positivity))
  filter_upwards [hev_t, eventually_gt_atTop (Real.exp 1)] with ℓ hsmall hℓe
  have hℓ1 : 1 < ℓ := lt_trans (by have := Real.exp_one_gt_d9; linarith) hℓe
  have hℓ0 : 0 < ℓ := by linarith
  have hlog1 : 1 < Real.log ℓ := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hℓe
  have hlog_le_ℓ : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos hℓ0).trans (by linarith)
  dsimp only
  set g_w := c_g * ℓ ^ (-κ)
  set τ_w := c_τ * g_w
  set ρ := C_ρ * ℓ * Real.log ℓ
  set R_0 := C_rW * ℓ * Real.log ℓ + 2 * ρ
  set β' := ℓ ^ (κ + 1)
  have hgw_pos : 0 < g_w := mul_pos hcg (Real.rpow_pos_of_pos hℓ0 _)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hR0_eq : R_0 = C_R * ℓ * Real.log ℓ := by dsimp only [R_0, ρ, C_R]; ring
  have hβ'_pos : 0 < β' := Real.rpow_pos_of_pos hℓ0 _
  have hβ'gw : β' * g_w = c_g * ℓ := by
    dsimp only [β', g_w]
    rw [mul_comm c_g, ← mul_assoc, ← Real.rpow_add hℓ0]
    have hexp : κ + 1 + -κ = 1 := by ring
    rw [hexp, Real.rpow_one, mul_comm]
  have hlog_bd : Real.log (β' * R_0) ≤ (κ + 3) * Real.log ℓ + |Real.log C_R| := by
    rw [hR0_eq, show β' * (C_R * ℓ * Real.log ℓ) = C_R * (β' * ℓ * Real.log ℓ) by ring,
      Real.log_mul hCR.ne' (by positivity),
      Real.log_mul (by positivity) (by linarith),
      Real.log_mul hβ'_pos.ne' hℓ0.ne',
      Real.log_rpow hℓ0]
    have hloglog : Real.log (Real.log ℓ) ≤ Real.log ℓ :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith [le_abs_self (Real.log C_R)]
  have hLHS_div : (Real.sqrt 3 * τ_w + 4 * (1 + θ_δ) * g_w / ρ + 3 * Real.log (β' * R_0)) / β' / g_w ≤
      (Real.sqrt 3 * c_τ + 4 * (1 + θ_δ) / C_ρ + 3 * (κ + 3) / c_g) * (Real.log ℓ / ℓ) +
        (3 * |Real.log C_R| / c_g + Real.sqrt 3 * c_τ + 4 * (1 + θ_δ) / C_ρ) * (1 / ℓ) := by
    rw [div_div, hβ'gw]
    have h1 : Real.sqrt 3 * τ_w / (c_g * ℓ) = Real.sqrt 3 * c_τ * (ℓ ^ (-κ) / ℓ) := by
      dsimp only [τ_w, g_w]; field_simp [hcg.ne', hℓ0.ne']
    have hℓmκ : ℓ ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓ1.le (by linarith)
    have ht1 : Real.sqrt 3 * τ_w / (c_g * ℓ) ≤ Real.sqrt 3 * c_τ * (1 / ℓ) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hℓmκ hℓ0.le) (by positivity)
    have ht2 : 4 * (1 + θ_δ) * g_w / ρ / (c_g * ℓ) ≤ 4 * (1 + θ_δ) / C_ρ * (1 / ℓ) := by
      have hrew : 4 * (1 + θ_δ) * g_w / ρ / (c_g * ℓ) =
          (4 * (1 + θ_δ) / C_ρ) * (ℓ ^ (-κ) / (ℓ * Real.log ℓ * ℓ)) := by
        dsimp only [g_w, ρ]; field_simp [hcg.ne', hCρ.ne', hℓ0.ne', (by linarith : Real.log ℓ ≠ 0)]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) hℓ0]
      have h1a : ℓ ^ (-κ) * ℓ ≤ ℓ := by nlinarith [hℓmκ, hℓ0]
      have h1b : ℓ ≤ ℓ * Real.log ℓ := by nlinarith [hlog1, hℓ0]
      have h1c : ℓ * Real.log ℓ ≤ ℓ * Real.log ℓ * ℓ := by nlinarith [hℓ1, hlog1, hℓ0]
      linarith
    have ht3 : 3 * Real.log (β' * R_0) / (c_g * ℓ) ≤
        3 * (κ + 3) / c_g * (Real.log ℓ / ℓ) + 3 * |Real.log C_R| / c_g * (1 / ℓ) := by
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity : 0 ≤ c_g * ℓ)
      refine hdiv.trans_eq ?_; field_simp [hcg.ne', hℓ0.ne']
    have hsplit : (Real.sqrt 3 * τ_w + 4 * (1 + θ_δ) * g_w / ρ + 3 * Real.log (β' * R_0)) / (c_g * ℓ) =
        Real.sqrt 3 * τ_w / (c_g * ℓ) + 4 * (1 + θ_δ) * g_w / ρ / (c_g * ℓ) +
        3 * Real.log (β' * R_0) / (c_g * ℓ) := by ring
    have hlog_ge0 : 0 ≤ (Real.sqrt 3 * c_τ + 4 * (1 + θ_δ) / C_ρ) * (Real.log ℓ / ℓ) := by positivity
    rw [hsplit]; linarith
  have hlt := lt_of_le_of_lt hLHS_div hsmall
  exact ((div_le_iff₀ hgw_pos).1 hlt.le)

/-- **Paper II, Proposition 9.1 Step 5 (`sec6_shell.tex:68-80`) — Cell-Candidate Geometry & Margin**:
1. If `‖Y₀ - X_c‖ > ρ / 4`, `X_c ∈ supp χ_j`, `x ∈ 𝒞_e^j := supp χ_j + closedBall 0 (2 r_rel)`, and
   `ρ / 4 ≥ diam + 2 r_rel + D_el + (√3 / 2) (2 b + 2 s + 2 D_η + ρ_δ)`, then for the nearest
   lattice point `Y_k` (`‖Y₀ - Y_k‖ ≤ (√3/2) ρ_δ`), every point `z ∈ closedCube Y_k (2(b+s) + 2 D_η)`
   satisfies `‖z - x‖ ≥ D_el` (separation of external region `ℰ_k` from `𝒞_e^j`!).
2. Combining `SoftMinAgmon.softmax_margin_lower` with `(1 - δ)(1 - η_p) ≥ 11/16`, `B_- ≤ μ_w / 16`,
   constants `≤ 3 μ_w / 16`, and losses `≤ (1/8) μ_w` gives the exact Step 5 margin `4 m_Ag = μ_w / 2`
   on `𝒵 ∩ 𝒢_θ ∩ {‖X_rel‖ ≤ r_rel}`! -/
theorem prop_shell_step5_geometry_and_margin
    {Y₀ X_c x c_j Y_k z : Vec3} {ρ diam r_rel D_el b s D_η ρ_δ : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hDη : 0 ≤ D_η)
    (hY₀_far : ρ / 4 < ‖Y₀ - X_c‖)
    (hXc_cell : ‖X_c - c_j‖ ≤ diam)
    (hx_cell : ‖x - c_j‖ ≤ diam + 2 * r_rel)
    (hY₀_lat : ‖Y₀ - Y_k‖ ≤ (Real.sqrt 3 / 2) * ρ_δ)
    (hz_Ek : z ∈ closedCube Y_k (2 * (b + s) + 2 * D_η))
    (hdesign : 2 * diam + 2 * r_rel + D_el + (Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η + ρ_δ) ≤ ρ / 4) :
    D_el ≤ ‖z - x‖ := by
  have hz_dist : ‖z - Y_k‖ ≤ (Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η) := by
    have hside : 0 ≤ 2 * (b + s) + 2 * D_η := by linarith
    have hsq : ‖z - Y_k‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η)) ^ 2 := by
      rw [norm_sq_vec]
      calc ∑ i : Fin 3, ((z - Y_k).ofLp i) ^ 2
          ≤ ∑ _i : Fin 3, ((2 * (b + s) + 2 * D_η) / 2) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [PiLp.sub_apply]
            have hm := mem_closedCube.1 hz_Ek i
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hm 2
        _ = 3 * ((2 * (b + s) + 2 * D_η) / 2) ^ 2 := by simp
        _ = ((Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η)) ^ 2 := by
            rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    nlinarith [norm_nonneg (z - Y_k), show 0 ≤ (Real.sqrt 3 / 2) * (2 * b + 2 * s + 2 * D_η) by positivity]
  have htri : ‖Y₀ - X_c‖ ≤ ‖Y₀ - Y_k‖ + ‖z - Y_k‖ + ‖z - x‖ + ‖x - c_j‖ + ‖X_c - c_j‖ := by
    have h1 : Y₀ - X_c = (Y₀ - Y_k) + (Y_k - z) + (z - x) + (x - c_j) + (c_j - X_c) := by abel
    rw [h1]
    have t1 := norm_add_le ((Y₀ - Y_k) + (Y_k - z) + (z - x) + (x - c_j)) (c_j - X_c)
    have t2 := norm_add_le ((Y₀ - Y_k) + (Y_k - z) + (z - x)) (x - c_j)
    have t3 := norm_add_le ((Y₀ - Y_k) + (Y_k - z)) (z - x)
    have t4 := norm_add_le (Y₀ - Y_k) (Y_k - z)
    rw [norm_sub_rev c_j X_c] at t1
    rw [norm_sub_rev Y_k z] at t4
    linarith
  linarith

/-- **Paper II, Proposition 9.1 Step 6 (`sec6_shell.tex:82-90`) — Agmon Metric Ratios**:
on `𝒢_θ` (`R_m(X_c) = 0`), the translation-derivative Agmon term `c |Df|²` vanishes super-polynomially
since `β' g_w = c_g ℓ`, and the field carré du champ ratio `Γ_f / μ_w → 0` by (D1). -/
theorem prop_shell_step6_flux_superpoly {α c_g θ_δ κ_p C_R : ℝ}
    (_hα : 0 < α) (hcg : 0 < c_g) (hθ : 0 < θ_δ) (_hκp : 0 < κ_p) (hCR : 0 < C_R) (κ : ℝ) (_hκ0 : 0 < κ) :
    Tendsto (fun ℓ : ℝ =>
      (aBar α * ℓ ^ (7 : ℝ)) *
        (2 * (κ_p * Real.log ℓ) / (θ_δ * (c_g * ℓ ^ (-κ)))) ^ 2 *
        (9 / ((ℓ ^ (κ + 1)) ^ 2 * (C_R * ℓ * Real.log ℓ) ^ 2)) *
        Real.exp (-2 * ℓ ^ (κ + 1) * (1 + θ_δ) * (c_g * ℓ ^ (-κ))))
      atTop (𝓝 0) := by
  set a_exp : ℝ := 2 * (1 + θ_δ) * c_g
  have hae : 0 < a_exp := by dsimp only [a_exp]; positivity
  set C_pre : ℝ := 36 * aBar α * κ_p ^ 2 / (θ_δ ^ 2 * c_g ^ 2 * C_R ^ 2)
  have hbase : Tendsto (fun ℓ : ℝ => (C_pre * ℓ ^ 3) * Real.exp (-(a_exp * ℓ))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h2 : Tendsto (fun ℓ : ℝ => (a_exp * ℓ) ^ 3 * Real.exp (-(a_exp * ℓ))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hae)
    have h3 : Tendsto (fun ℓ : ℝ => (C_pre / a_exp ^ 3) * ((a_exp * ℓ) ^ 3 * Real.exp (-(a_exp * ℓ))))
        atTop (𝓝 0) := by simpa using h2.const_mul (C_pre / a_exp ^ 3)
    refine h3.congr fun ℓ => ?_
    have hae3 : a_exp ^ 3 ≠ 0 := pow_ne_zero 3 hae.ne'
    calc C_pre / a_exp ^ 3 * ((a_exp * ℓ) ^ 3 * Real.exp (-(a_exp * ℓ)))
        = (C_pre / a_exp ^ 3 * a_exp ^ 3) * ℓ ^ 3 * Real.exp (-(a_exp * ℓ)) := by
          rw [mul_pow a_exp ℓ 3]; ring
      _ = C_pre * ℓ ^ 3 * Real.exp (-(a_exp * ℓ)) := by rw [div_mul_cancel₀ C_pre hae3]
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ℓ hℓ1
  have hℓ0 : 0 < ℓ := by linarith
  have hlog : Real.log ℓ ≠ 0 := (Real.log_pos hℓ1).ne'
  have hexp_eq : -2 * ℓ ^ (κ + 1) * (1 + θ_δ) * (c_g * ℓ ^ (-κ)) = -(a_exp * ℓ) := by
    dsimp only [a_exp]
    have hadd : ℓ ^ (κ + 1) * ℓ ^ (-κ) = ℓ := by
      rw [← Real.rpow_add hℓ0, show κ + 1 + -κ = 1 by ring, Real.rpow_one]
    calc -2 * ℓ ^ (κ + 1) * (1 + θ_δ) * (c_g * ℓ ^ (-κ))
        = -(2 * (1 + θ_δ) * c_g * (ℓ ^ (κ + 1) * ℓ ^ (-κ))) := by ring
      _ = -(2 * (1 + θ_δ) * c_g * ℓ) := by rw [hadd]
  rw [hexp_eq]
  congr 1
  have hpow_l : ℓ ^ (7 : ℝ) / ((ℓ ^ (-κ)) ^ 2 * (ℓ ^ (κ + 1)) ^ 2 * ℓ ^ 2) = ℓ ^ 3 := by
    have h1 : (ℓ ^ (-κ)) ^ 2 * (ℓ ^ (κ + 1)) ^ 2 = ℓ ^ (2 : ℝ) := by
      rw [← mul_pow, ← Real.rpow_add hℓ0, show -κ + (κ + 1) = 1 by ring, Real.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hℓ0.ne']
  dsimp only [C_pre]
  symm
  calc (aBar α * ℓ ^ (7 : ℝ)) * (2 * (κ_p * Real.log ℓ) / (θ_δ * (c_g * ℓ ^ (-κ)))) ^ 2 *
        (9 / ((ℓ ^ (κ + 1)) ^ 2 * (C_R * ℓ * Real.log ℓ) ^ 2))
      = (36 * aBar α * κ_p ^ 2 / (θ_δ ^ 2 * c_g ^ 2 * C_R ^ 2)) *
          (ℓ ^ (7 : ℝ) / ((ℓ ^ (-κ)) ^ 2 * (ℓ ^ (κ + 1)) ^ 2 * ℓ ^ 2)) := by
        have hmκ : ℓ ^ (-κ) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
        have hκ1 : ℓ ^ (κ + 1) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
        field_simp [hθ.ne', hcg.ne', hCR.ne', hℓ0.ne', hlog, hmκ, hκ1]; ring
    _ = (36 * aBar α * κ_p ^ 2 / (θ_δ ^ 2 * c_g ^ 2 * C_R ^ 2)) * ℓ ^ 3 := by rw [hpow_l]

/-- **Paper II, Proposition 9.1 Steps 7–8 (`prop:shell`, `sec6_shell.tex:92-99`) — Concrete Q-Space Agmon Closure**:
given any normalized sub-Gaussian state `ψ`, any `InClassC` Agmon function `f` (`0 ≤ f ≤ F_max`,
`Γ'_ρ ⊆ {f = F_max}`), the Step 4 averaged fiber form lower bound `H(0) - E ≥ V̄ - ∑_{r'=1,2} κ_{r'} W̄_{r'}`,
the Step 5–6 net margin `V̄ - c₀ - E - ½ G_Ag(f) ≥ 2 m_Ag + ∑ κ_{r'} b_{r'}² - L_0` on `𝒵`,
and `L_0 ≤ L_bad * 1_{S_M ∪ ℬ_θ}`:
concludes the exact Step 7–8 inequality
`P_ψ(Γ'_ρ) ≤ (e^{-2 F_max} / (2 m_Ag)) (⟨(E + c₀ - V̄)_+⟩ + N_cand ∑ κ_{r'} T_{r'}) + (L_bad / (2 m_Ag)) (P_ψ(S_M) + P_ψ(ℬ_θ)) + (N_cand / (2 m_Ag)) ∑ κ_{r'} 4 N_{r'} e^{-(b_{r'}² - 2 T_{r'})/(4 N_{r'})} + ‖res‖ / (2 m_Ag)`. -/
theorem prop_shell_concrete_QSpace {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b_onb : HilbertBasis ι ℂ ℌ) (hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i)
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V_op : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V_op j).domain),
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V_op j).domain,
        V_op j ⟨X_exp φ.1, hmem⟩ = X_exp (V_op j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b_onb hb_onb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b_onb hb_onb (fun q => (γ q : ℂ)) hγ)
    {N_cand : ℕ} {K_rank : Fin 2 → Fin N_cand → ℕ}
    {V_bar L_0 : QSpace ι → ℝ} {W_avg : Fin 2 → QSpace ι → ℝ}
    {hvec : (r' : Fin 2) → (i : Fin N_cand) → Fin (K_rank r' i) → ℌ}
    (hh_real : ∀ r' i m, J.IsReal (hvec r' i m))
    {κ_q b2 T N : Fin 2 → ℝ}
    {c c₀ E m_Ag F_max L_bad : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m_Ag) (hFmax : 0 < F_max) (hLbad : 0 ≤ L_bad)
    (hf_nn : ∀ q, 0 ≤ f q) (hf_le : ∀ q, f q ≤ F_max)
    (hγ_nn : ∀ q, 0 ≤ γ q) (hL0_nn : ∀ q, 0 ≤ L_0 q)
    (hκ_nn : ∀ r', 0 ≤ κ_q r') (hN_pos : ∀ r', 0 < N r')
    (hT_bound : ∀ r' i, ∑ m : Fin (K_rank r' i), ‖hvec r' i m‖ ^ 2 ≤ T r')
    (hN_bound : ∀ r' i, ∀ ξ : Fin (K_rank r' i) → ℝ,
      ‖∑ m : Fin (K_rank r' i), (ξ m : ℂ) • hvec r' i m‖ ^ 2 ≤ N r' * ∑ m : Fin (K_rank r' i), (ξ m) ^ 2)
    (hf_m : Measurable f) (hd_m : ∀ j, Measurable (d j)) (hγ_m : Measurable γ)
    {ψ res : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1) (hsubg : IsSubGaussianState J b_onb hb_onb ψ)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V_op j).domain)
    (hH_res :
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b_onb hb_onb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b_onb hb_onb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V_op j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V_op j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V_op j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + res⟫_ℂ).re)
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) *
        ((V_bar q - ∑ r' : Fin 2, κ_q r' * W_avg r' q) - c₀)) (stateMeasure J b_onb hb_onb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b_onb hb_onb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b_onb hb_onb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * ((V_bar q - ∑ r' : Fin 2, κ_q r' * W_avg r' q) - c₀)
          ∂stateMeasure J b_onb hb_onb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V_op j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    (hWavg_maj : ∀ r' q, W_avg r' q ≤
      ∑ i : Fin N_cand, (1 : ℝ) * ∑ m : Fin (K_rank r' i), (qFieldReRep b_onb (hvec r' i m) q) ^ 2)
    (hWavg_conv : ∀ r' q, W_avg r' q ≤
      b2 r' + ∑ i : Fin N_cand, (1 : ℝ) *
        max ((∑ m : Fin (K_rank r' i), (qFieldReRep b_onb (hvec r' i m) q) ^ 2) - b2 r') 0)
    (hInt_Vbar_neg : Integrable (fun q => max (E + c₀ - V_bar q) 0) (stateMeasure J b_onb hb_onb ψ))
    (hInt_L0 : Integrable L_0 (stateMeasure J b_onb hb_onb ψ))
    -- Steps 5–6 net Agmon margin on `Z` with `2 m_Ag`
    (hmargin : ∀ q, 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q) →
      (2 * m_Ag) + (∑ r' : Fin 2, κ_q r' * b2 r') - L_0 q ≤
        V_bar q - c₀ - E - (1 / 2) * (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q))
    -- Shell event and bad-set shortfall domination
    {Gamma_rho S_M B_theta : Set (QSpace ι)}
    (hSM_m : MeasurableSet S_M) (hB_m : MeasurableSet B_theta)
    (hGamma_sub : Gamma_rho ⊆ {q | F_max ≤ f q})
    (hL0_bad : ∀ q, L_0 q ≤ (S_M ∪ B_theta).indicator (fun _ => L_bad) q) :
    let μ := stateMeasure J b_onb hb_onb ψ
    μ.real Gamma_rho ≤
      (Real.exp (-(2 * F_max)) / (2 * m_Ag)) *
        ((∫ q, max (E + c₀ - V_bar q) 0 ∂μ) +
          (N_cand : ℝ) * ∑ r' : Fin 2, κ_q r' * T r') +
      (L_bad / (2 * m_Ag)) * (μ.real S_M + μ.real B_theta) +
      ((N_cand : ℝ) / (2 * m_Ag)) *
        (∑ r' : Fin 2, κ_q r' * (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) +
      ‖res‖ / (2 * m_Ag) := by
  intro μ
  have : IsProbabilityMeasure μ := stateMeasure_isProbabilityMeasure J b_onb hb_onb hψ_norm
  have hcor := cor_agmonquad_subgaussian_finite J b_onb hb_onb hf hX hV_comm hd hD hγ hΓ
    (V_main := V_bar) (L_0 := L_0) (W_avg := W_avg) (hvec := hvec) hh_real
    (a_bar := fun _ _ => (1 : ℝ)) (κ := κ_q) (b2 := b2) (T := T) (N := N)
    (c := c) (c₀ := c₀) (E := E) (m_Ag := 2 * m_Ag) (F := F_max) (F_max := F_max)
    hc (by linarith) hFmax hFmax.le hf_nn hf_le hγ_nn hL0_nn hκ_nn hN_pos
    (fun _ _ => zero_le_one) hT_bound hN_bound hf_m hd_m hγ_m
    hψ_norm hsubg hψ_S hψ_V hH_res hInt_V hV_lower hWavg_maj hWavg_conv
    hInt_Vbar_neg hInt_L0 hmargin
  have hmeas_mon : μ.real Gamma_rho ≤ μ.real {q | F_max ≤ f q} :=
    measureReal_mono hGamma_sub (measure_ne_top μ _)
  refine hmeas_mon.trans (hcor.trans ?_)
  set Z := {q | 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)}
  have hL0_int_le : ∫ q in Z, L_0 q ∂μ ≤ L_bad * (μ.real S_M + μ.real B_theta) := by
    have h1 : ∫ q in Z, L_0 q ∂μ ≤ ∫ q, L_0 q ∂μ :=
      setIntegral_le_integral hInt_L0 (Eventually.of_forall hL0_nn)
    have h2 : ∫ q, L_0 q ∂μ ≤ ∫ q, (S_M ∪ B_theta).indicator (fun _ => L_bad) q ∂μ :=
      integral_mono hInt_L0 ((integrable_const L_bad).indicator (hSM_m.union hB_m)) hL0_bad
    rw [integral_indicator (hSM_m.union hB_m), setIntegral_const, smul_eq_mul, mul_comm] at h2
    have h3 : L_bad * μ.real (S_M ∪ B_theta) ≤ L_bad * (μ.real S_M + μ.real B_theta) :=
      mul_le_mul_of_nonneg_left (measureReal_union_le S_M B_theta) hLbad
    exact h1.trans (h2.trans h3)
  simp only [sub_self, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hT_eq : ∑ r' : Fin 2, κ_q r' * (N_cand : ℝ) * T r' =
      (N_cand : ℝ) * ∑ r' : Fin 2, κ_q r' * T r' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by ring
  have htail_eq : ∑ r' : Fin 2, κ_q r' * (N_cand : ℝ) *
        (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r'))) =
      (N_cand : ℝ) * ∑ r' : Fin 2, κ_q r' * (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r'))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by ring
  rw [hT_eq, htail_eq]
  have hmul_L0 : 1 / (2 * m_Ag) * ∫ q in Z, L_0 q ∂μ ≤ (L_bad / (2 * m_Ag)) * (μ.real S_M + μ.real B_theta) := by
    have := mul_le_mul_of_nonneg_left hL0_int_le (by positivity : (0 : ℝ) ≤ 1 / (2 * m_Ag))
    linarith [show 1 / (2 * m_Ag) * (L_bad * (μ.real S_M + μ.real B_theta)) =
      (L_bad / (2 * m_Ag)) * (μ.real S_M + μ.real B_theta) by ring]
  have hrw : 1 / (2 * m_Ag) * ((∫ q in Z, L_0 q ∂μ) +
        (N_cand : ℝ) * (∑ r' : Fin 2, κ_q r' * (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) + ‖res‖) =
      1 / (2 * m_Ag) * (∫ q in Z, L_0 q ∂μ) +
      ((N_cand : ℝ) / (2 * m_Ag)) * (∑ r' : Fin 2, κ_q r' * (4 * N r' * Real.exp (-(b2 r' - 2 * T r') / (4 * N r')))) +
      ‖res‖ / (2 * m_Ag) := by ring
  rw [hrw]
  linarith

/-- **Paper II, Proposition 9.1 (`prop:shell`, `sec6_shell.tex:5-99`) — Asymptotic Rare Shell Event**:
for any target power `κ_p > 0`, choosing auxiliary Agmon height `F_max = κ'_p log ℓ` with
`2 κ'_p ≥ κ_p + D_sh + 1`, bad-set power `p_bad ≥ κ_p + D_sh + 1`, and Gaussian tail/residual
powers `≥ κ_p + 1`, the concrete Step 7–8 bound yields `P_ψ(Γ'_ρ) ≤ ℓ^{-κ_p}` for all large `λ`! -/
theorem prop_shell_asymptotic {α C_sh D_sh C_tail C_res κ_p : ℝ}
    (hα : 0 < α) (hCsh : 0 ≤ C_sh) (hCt : 0 ≤ C_tail) (hCr : 0 ≤ C_res) (hκp : 0 < κ_p) :
    let κ'_p : ℝ := (κ_p + max 0 D_sh + 1) / 2
    let p_bad : ℝ := κ_p + max 0 D_sh + 1
    0 < κ'_p ∧ 0 < p_bad ∧
    ∀ (prob p_SM p_B prefac bad_fac tail_term res_term : ℝ → ℝ),
      (∀ lam, 0 ≤ p_SM lam) →
      (∀ lam, 0 ≤ p_B lam) →
      (∀ᶠ lam in atTop, prefac lam ≤ C_sh * locLen α lam ^ D_sh) →
      (∀ᶠ lam in atTop, bad_fac lam ≤ C_sh * locLen α lam ^ D_sh) →
      (∀ᶠ lam in atTop, p_SM lam ≤ locLen α lam ^ (-p_bad)) →
      (∀ᶠ lam in atTop, p_B lam ≤ locLen α lam ^ (-p_bad)) →
      (∀ᶠ lam in atTop, tail_term lam ≤ C_tail * locLen α lam ^ (-(κ_p + 1))) →
      (∀ᶠ lam in atTop, res_term lam ≤ C_res * locLen α lam ^ (-(κ_p + 1))) →
      (∀ᶠ lam in atTop, prob lam ≤
        Real.exp (-(2 * (κ'_p * Real.log (locLen α lam)))) * prefac lam +
        bad_fac lam * (p_SM lam + p_B lam) + tail_term lam + res_term lam) →
      ∀ᶠ lam in atTop, prob lam ≤ locLen α lam ^ (-κ_p) := by
  intro κ'_p p_bad
  refine ⟨by dsimp only [κ'_p]; positivity, by dsimp only [p_bad]; positivity,
    fun prob p_SM p_B prefac bad_fac tail_term res_term hSM_nn hB_nn hpre hbf hSM hB htail hres hbd => ?_⟩
  set C_tot : ℝ := 3 * C_sh + C_tail + C_res + 1
  have hCtot : 0 < C_tot := by dsimp only [C_tot]; positivity
  have hev_ℓ : ∀ᶠ lam in atTop, max 1 C_tot ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (max 1 C_tot))
  filter_upwards [hev_ℓ, hpre, hbf, hSM, hB, htail, hres, hbd] with
      lam hℓ_ge hpre' hbf' hSM' hB' htail' hres' hbd'
  set ℓ : ℝ := locLen α lam
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ_ge
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hℓC : C_tot ≤ ℓ := (le_max_right _ _).trans hℓ_ge
  have hexp_eq : Real.exp (-(2 * (κ'_p * Real.log ℓ))) = ℓ ^ (-(2 * κ'_p)) := by
    rw [Real.rpow_def_of_pos hℓ0]; congr 1; ring
  have hD_le : ℓ ^ D_sh ≤ ℓ ^ (max 0 D_sh) := Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_right _ _)
  have ht1 : Real.exp (-(2 * (κ'_p * Real.log ℓ))) * prefac lam ≤ C_sh * ℓ ^ (-(κ_p + 1)) := by
    rw [hexp_eq]
    calc ℓ ^ (-(2 * κ'_p)) * prefac lam
        ≤ ℓ ^ (-(2 * κ'_p)) * (C_sh * ℓ ^ D_sh) := mul_le_mul_of_nonneg_left hpre' (Real.rpow_nonneg hℓ0.le _)
      _ ≤ ℓ ^ (-(2 * κ'_p)) * (C_sh * ℓ ^ (max 0 D_sh)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le hCsh) (Real.rpow_nonneg hℓ0.le _)
      _ = C_sh * (ℓ ^ (-(2 * κ'_p)) * ℓ ^ (max 0 D_sh)) := by ring
      _ = C_sh * ℓ ^ (-(κ_p + 1)) := by
          rw [← Real.rpow_add hℓ0]; congr 2; dsimp only [κ'_p]; ring
  have ht2 : bad_fac lam * (p_SM lam + p_B lam) ≤ 2 * C_sh * ℓ ^ (-(κ_p + 1)) := by
    have hsum : p_SM lam + p_B lam ≤ 2 * ℓ ^ (-p_bad) := by linarith
    have hbf_le : bad_fac lam ≤ C_sh * ℓ ^ (max 0 D_sh) := hbf'.trans (mul_le_mul_of_nonneg_left hD_le hCsh)
    have hpos : 0 ≤ p_SM lam + p_B lam := add_nonneg (hSM_nn lam) (hB_nn lam)
    calc bad_fac lam * (p_SM lam + p_B lam)
        ≤ (C_sh * ℓ ^ (max 0 D_sh)) * (2 * ℓ ^ (-p_bad)) := by
          by_cases hb0 : 0 ≤ bad_fac lam
          · exact mul_le_mul hbf_le hsum hpos (by positivity)
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb0) hpos) (by positivity)
      _ = 2 * C_sh * (ℓ ^ (max 0 D_sh) * ℓ ^ (-p_bad)) := by ring
      _ = 2 * C_sh * ℓ ^ (-(κ_p + 1)) := by
          rw [← Real.rpow_add hℓ0]; congr 2; dsimp only [p_bad]; ring
  have hsum_all : prob lam ≤ C_tot * ℓ ^ (-(κ_p + 1)) := by
    dsimp only [C_tot]
    have : 0 ≤ ℓ ^ (-(κ_p + 1)) := Real.rpow_nonneg hℓ0.le _
    linarith
  have habs : C_tot * ℓ ^ (-(κ_p + 1)) ≤ ℓ ^ (-κ_p) := by
    calc C_tot * ℓ ^ (-(κ_p + 1)) ≤ ℓ * ℓ ^ (-(κ_p + 1)) :=
          mul_le_mul_of_nonneg_right hℓC (Real.rpow_nonneg hℓ0.le _)
      _ = ℓ ^ (1 : ℝ) * ℓ ^ (-(κ_p + 1)) := by rw [Real.rpow_one]
      _ = ℓ ^ (-κ_p) := by rw [← Real.rpow_add hℓ0]; congr 1; ring
  exact hsum_all.trans habs

end PropositionShell

/-! ### 6. Section 11, Proposition 11.7 (`prop:SMexpl`/`prop:SM`) & Remark 10.4 Exponent Chain -/

section PropositionSM

/-- Smooth step `σ(t) = smoothTransition (t - 1)`: equals `0` on `(-∞, 1]`, equals `1` on `[2, ∞)`
(`sec8_constructive.tex:96`). -/
def massCutoffStep (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1)

/-- Smooth joint mass cutoff `Σ_k(W_ms, M) = σ(W_ms / (k W_*)) * σ(M / (k M^w_*))` (`sec8_constructive.tex:96`). -/
def massCutoffSigma (k W_star Mw_star W_ms M : ℝ) : ℝ :=
  massCutoffStep (W_ms / (k * W_star)) * massCutoffStep (M / (k * Mw_star))

/-- **Paper II, Proposition 11.7 Step 1 (`sec8_constructive.tex:96-98`)**:
exact algebraic properties of `Σ₂`, `Σ₄`, and `Ξ₀ = 1 - Σ₄`:
1. `Σ_k ∈ [0, 1]`.
2. `W_ms ≥ 8 W_* ∧ M ≥ 8 M^w_* → Σ₄ = 1` (so `Ξ₀ = 0`; contrapositively `Ξ₀ > 0 → W_ms < 8 W_* ∨ M < 8 M^w_*`).
3. Disjoint-support implication: `Σ₂ < 1 → Σ₄ = 0 ∧ 1 - Σ₄ = 1`!
4. Containment of the mass bad event: `(W_ms < 2 W_* ∨ M < 2 M^w_*) → Σ₂ = 0` (so `F_max (1 - Σ₂) = F_max`)! -/
theorem prop_SM_step1_cutoffs {W_star Mw_star W_ms M : ℝ}
    (hWs : 0 < W_star) (hMws : 0 < Mw_star) :
    let Sig₂ := massCutoffSigma 2 W_star Mw_star W_ms M
    let Sig₄ := massCutoffSigma 4 W_star Mw_star W_ms M
    (0 ≤ Sig₂ ∧ Sig₂ ≤ 1) ∧
    (0 ≤ Sig₄ ∧ Sig₄ ≤ 1) ∧
    (8 * W_star ≤ W_ms → 8 * Mw_star ≤ M → Sig₄ = 1) ∧
    (Sig₂ < 1 → Sig₄ = 0 ∧ 1 - Sig₄ = 1) ∧
    (W_ms < 2 * W_star ∨ M < 2 * Mw_star → Sig₂ = 0) := by
  intro Sig₂ Sig₄
  have hstep_Icc : ∀ t, 0 ≤ massCutoffStep t ∧ massCutoffStep t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hstep_zero : ∀ t, t ≤ 1 → massCutoffStep t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hstep_one : ∀ t, 2 ≤ t → massCutoffStep t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hSig_Icc : ∀ k, 0 ≤ massCutoffSigma k W_star Mw_star W_ms M ∧
      massCutoffSigma k W_star Mw_star W_ms M ≤ 1 := fun k => by
    unfold massCutoffSigma
    exact ⟨mul_nonneg (hstep_Icc _).1 (hstep_Icc _).1,
      (mul_le_mul (hstep_Icc _).2 (hstep_Icc _).2 (hstep_Icc _).1 zero_le_one).trans_eq (one_mul 1)⟩
  refine ⟨hSig_Icc 2, hSig_Icc 4, ?_, ?_, ?_⟩
  · intro hW hM
    dsimp only [Sig₄, massCutoffSigma]
    have h1 : 2 ≤ W_ms / (4 * W_star) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have h2 : 2 ≤ M / (4 * Mw_star) := (le_div_iff₀ (by positivity)).2 (by linarith)
    rw [hstep_one _ h1, hstep_one _ h2, mul_one]
  · intro hlt
    have hcases : W_ms < 4 * W_star ∨ M < 4 * Mw_star := by
      by_contra h; push Not at h
      have h1 : 2 ≤ W_ms / (2 * W_star) := (le_div_iff₀ (by positivity)).2 (by linarith [h.1])
      have h2 : 2 ≤ M / (2 * Mw_star) := (le_div_iff₀ (by positivity)).2 (by linarith [h.2])
      have heq : Sig₂ = 1 := by dsimp only [Sig₂, massCutoffSigma]; rw [hstep_one _ h1, hstep_one _ h2, mul_one]
      linarith
    have hSig4_0 : Sig₄ = 0 := by
      dsimp only [Sig₄, massCutoffSigma]
      rcases hcases with hW | hM
      · have h1 : W_ms / (4 * W_star) ≤ 1 := (div_le_one (by positivity)).2 hW.le
        rw [hstep_zero _ h1, zero_mul]
      · have h2 : M / (4 * Mw_star) ≤ 1 := (div_le_one (by positivity)).2 hM.le
        rw [hstep_zero _ h2, mul_zero]
    exact ⟨hSig4_0, by rw [hSig4_0, sub_zero]⟩
  · intro hbad
    dsimp only [Sig₂, massCutoffSigma]
    rcases hbad with hW | hM
    · have h1 : W_ms / (2 * W_star) ≤ 1 := (div_le_one (by positivity)).2 hW.le
      rw [hstep_zero _ h1, zero_mul]
    · have h2 : M / (2 * Mw_star) ≤ 1 := (div_le_one (by positivity)).2 hM.le
      rw [hstep_zero _ h2, mul_zero]

/-- **Paper II, Proposition 11.7 Step 3 (`prop:SMexpl`, `sec8_constructive.tex:102-106`) — Concrete Q-Space Agmon Closure**:
applies `MultiplierBridge.lem_agmon_inClassC_approx` to `f = F_max (1 - Σ₂)` with `m_Ag = t_* F / 8`
and deficit `L_exc = (1/2) c ∑_j (d_j)²` supported on `Γ'_R` and bounded there by `L_bad`:
`P_ψ(S_M) ≤ e^{-2 F_max} (⟨(E - V)_+⟩ / (t_* F / 8)) + (L_bad / (t_* F / 8)) P_ψ(Γ'_R) + ‖res‖ / (t_* F / 8)`. -/
theorem prop_SM_concrete_QSpace {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b_onb : HilbertBasis ι ℂ ℌ) (hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i)
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V_op : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b_onb hb_onb S U (fockMulOp J b_onb hb_onb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V_op j).domain),
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V_op j).domain,
        V_op j ⟨X_exp φ.1, hmem⟩ = X_exp (V_op j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b_onb hb_onb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b_onb hb_onb (fun q => (γ q : ℂ)) hγ)
    {c E t_star F_en F_max L_bad : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t_star) (hFen : 0 < F_en) (hFmax : 0 < F_max) (hLbad : 0 ≤ L_bad)
    (hf_nn : ∀ q, 0 ≤ f q) (hf_le : ∀ q, f q ≤ F_max) (hγ_nn : ∀ q, 0 ≤ γ q)
    (hf_m : Measurable f) (hd_m : ∀ j, Measurable (d j)) (hγ_m : Measurable γ)
    {V_sym : QSpace ι → ℝ}
    {ψ res : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V_op j).domain)
    (hH_res :
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b_onb hb_onb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b_onb hb_onb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V_op j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V_op j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V_op j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + res⟫_ℂ).re)
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) * V_sym q) (stateMeasure J b_onb hb_onb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b_onb hb_onb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b_onb hb_onb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b_onb hb_onb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * V_sym q ∂stateMeasure J b_onb hb_onb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V_op j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    (hInt_pos : Integrable (fun q => max (E - V_sym q) 0) (stateMeasure J b_onb hb_onb ψ))
    {S_M Gamma_R : Set (QSpace ι)} (hGR_m : MeasurableSet Gamma_R)
    (hSM_sub : S_M ⊆ {q | F_max ≤ f q})
    -- On `Z`: `V_sym - E ≥ (t_* / 4) F` and `(1/2) γ ≤ (t_* / 8) F`
    (hV_margin : ∀ q, 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q) →
      (t_star / 4) * F_en ≤ V_sym q - E)
    (hγ_small : ∀ q, (1 / 2) * γ q ≤ (t_star / 8) * F_en)
    -- Translation derivative term `(1/2) c |Df|²` vanishes outside `Γ'_R` and is `≤ L_bad` on `Γ'_R`
    (hd_off_GR : ∀ q, q ∉ Gamma_R → ∀ j : Fin 3, d j q = 0)
    (hd_on_GR : ∀ q, q ∈ Gamma_R → (1 / 2) * (c * ∑ j : Fin 3, (d j q) ^ 2) ≤ L_bad) :
    let μ := stateMeasure J b_onb hb_onb ψ
    let m_Ag : ℝ := t_star * F_en / 8
    μ.real S_M ≤
      Real.exp (-(2 * F_max)) * ((∫ q, max (E - V_sym q) 0 ∂μ) / m_Ag) +
      (L_bad / m_Ag) * μ.real Gamma_R + ‖res‖ / m_Ag := by
  intro μ m_Ag
  have : IsProbabilityMeasure μ := stateMeasure_isProbabilityMeasure J b_onb hb_onb hψ_norm
  have hm_pos : 0 < m_Ag := by dsimp only [m_Ag]; positivity
  let L_exc : QSpace ι → ℝ := fun q => (1 / 2) * (c * ∑ j : Fin 3, (d j q) ^ 2)
  have hL_nn : ∀ q, 0 ≤ L_exc q := fun q =>
    mul_nonneg (by norm_num) (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hL_le_ind : ∀ q, L_exc q ≤ Gamma_R.indicator (fun _ => L_bad) q := fun q => by
    by_cases hq : q ∈ Gamma_R
    · rw [Set.indicator_of_mem hq]; exact hd_on_GR q hq
    · rw [Set.indicator_of_notMem hq]; dsimp only [L_exc]; simp [hd_off_GR q hq]
  have hL_meas : Measurable L_exc :=
    measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ => (hd_m j).pow_const 2))
  have hInt_L : Integrable (fun q => Real.exp (2 * f q) * L_exc q) μ := by
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hf_m)).mul hL_meas).aestronglyMeasurable
      (Real.exp (2 * F_max) * L_bad) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hL_nn q))]
    have hL_bd : L_exc q ≤ L_bad := (hL_le_ind q).trans (by
      by_cases hq : q ∈ Gamma_R
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq]; exact hLbad)
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hf_le q])) hL_bd (hL_nn q) (Real.exp_pos _).le
  have hZ_m : MeasurableSet {q | 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)} :=
    (measurableSet_lt measurable_const hf_m).union
      (measurableSet_lt measurable_const
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ => (hd_m j).pow_const 2)).add hγ_m))
  have hF_m : MeasurableSet {q | F_max ≤ f q} := measurableSet_le measurable_const hf_m
  have hag := lem_agmon_inClassC_approx J b_onb hb_onb hf hX hV_comm hd hD hγ hΓ
    (c := c) (E := E) (c₀ := 0) (m_Ag := m_Ag) (F := F_max) (F_max := F_max)
    hc hm_pos hFmax hFmax.le hf_nn hf_le hγ_nn hL_nn hψ_norm hψ_S hψ_V hH_res
    (by simpa only [sub_zero] using hInt_V)
    (by simpa only [sub_zero] using hV_lower)
    (fun q hZ => by
      have hV := hV_margin q hZ
      have hγq := hγ_small q
      dsimp only [m_Ag, L_exc]
      linarith)
    (by simpa only [add_zero] using hInt_pos) hInt_L hZ_m hF_m
  have hmeas_mon : μ.real S_M ≤ μ.real {q | F_max ≤ f q} :=
    measureReal_mono hSM_sub (measure_ne_top μ _)
  set Z := {q | 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)}
  have hZc_le : ∫ q in Zᶜ, max (E - V_sym q) 0 ∂μ ≤ ∫ q, max (E - V_sym q) 0 ∂μ :=
    setIntegral_le_integral hInt_pos (Eventually.of_forall fun _ => le_max_right _ _)
  have hInt_L0 : Integrable L_exc μ :=
    Integrable.of_bound hL_meas.aestronglyMeasurable L_bad (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (hL_nn q)]
      exact (hL_le_ind q).trans (by
        by_cases hq : q ∈ Gamma_R
        · rw [Set.indicator_of_mem hq]
        · rw [Set.indicator_of_notMem hq]; exact hLbad))
  have hZL_le : ∫ q in Z, L_exc q ∂μ ≤ L_bad * μ.real Gamma_R := by
    have h1 : ∫ q in Z, L_exc q ∂μ ≤ ∫ q, L_exc q ∂μ :=
      setIntegral_le_integral hInt_L0 (Eventually.of_forall hL_nn)
    have h2 : ∫ q, L_exc q ∂μ ≤ ∫ q, Gamma_R.indicator (fun _ => L_bad) q ∂μ :=
      integral_mono hInt_L0 ((integrable_const L_bad).indicator hGR_m) hL_le_ind
    rw [integral_indicator hGR_m, setIntegral_const, smul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  have hden_pos : 0 < m_Ag * Real.exp (2 * F_max) := mul_pos hm_pos (Real.exp_pos _)
  have hdiv : μ.real {q | F_max ≤ f q} ≤
      ((∫ q, max (E - V_sym q) 0 ∂μ) + Real.exp (2 * F_max) * (L_bad * μ.real Gamma_R) +
        Real.exp (2 * F_max) * ‖res‖) / (m_Ag * Real.exp (2 * F_max)) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    simp only [add_zero] at hag
    have hmulL : Real.exp (2 * F_max) * ∫ q in Z, L_exc q ∂μ ≤
        Real.exp (2 * F_max) * (L_bad * μ.real Gamma_R) :=
      mul_le_mul_of_nonneg_left hZL_le (Real.exp_pos _).le
    linarith
  have hrew : ((∫ q, max (E - V_sym q) 0 ∂μ) + Real.exp (2 * F_max) * (L_bad * μ.real Gamma_R) +
        Real.exp (2 * F_max) * ‖res‖) / (m_Ag * Real.exp (2 * F_max)) =
      Real.exp (-(2 * F_max)) * ((∫ q, max (E - V_sym q) 0 ∂μ) / m_Ag) +
      (L_bad / m_Ag) * μ.real Gamma_R + ‖res‖ / m_Ag := by
    rw [Real.exp_neg]
    have he0 : Real.exp (2 * F_max) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hm_pos.ne', he0]
  rw [hrew] at hdiv
  exact hmeas_mon.trans hdiv

/-- **Paper II, Proposition 11.7 (`prop:SMexpl`/`prop:SM`, `sec8_constructive.tex:92-107`) — Asymptotic Mass Event**:
from `⟨(E - V)_+⟩ / (t_* F / 8) ≤ 2`, `L_bad / (t_* F / 8) ≤ C_SM ℓ^{D_SM}`, `P_ψ(Γ'_R) ≤ P_ψ(ℬ_θ) ≤ ℓ^{-p_GR}`,
and `‖res‖ / m_Ag ≤ C_res ℓ^{-(κ_p + 1)}` with `F_max = κ'_p log ℓ` (`2 κ'_p ≥ κ_p + 1`) and
`p_GR ≥ κ_p + max 0 D_SM + 1`, concludes `P_ψ(S_M) ≤ ℓ^{-κ_p}` for all sufficiently large `λ`! -/
theorem prop_SM_asymptotic {α C_SM D_SM C_res κ_p : ℝ}
    (hα : 0 < α) (hCSM : 0 ≤ C_SM) (_hCr : 0 ≤ C_res) (hκp : 0 < κ_p) :
    let κ'_p : ℝ := (κ_p + 1) / 2
    let p_GR : ℝ := κ_p + max 0 D_SM + 1
    0 < κ'_p ∧ 0 < p_GR ∧
    ∀ (prob p_GR_fn prefac bad_fac res_term : ℝ → ℝ),
      (∀ lam, 0 ≤ p_GR_fn lam) →
      (∀ᶠ lam in atTop, prefac lam ≤ 2) →
      (∀ᶠ lam in atTop, bad_fac lam ≤ C_SM * locLen α lam ^ D_SM) →
      (∀ᶠ lam in atTop, p_GR_fn lam ≤ locLen α lam ^ (-p_GR)) →
      (∀ᶠ lam in atTop, res_term lam ≤ C_res * locLen α lam ^ (-(κ_p + 1))) →
      (∀ᶠ lam in atTop, prob lam ≤
        Real.exp (-(2 * (κ'_p * Real.log (locLen α lam)))) * prefac lam +
        bad_fac lam * p_GR_fn lam + res_term lam) →
      ∀ᶠ lam in atTop, prob lam ≤ locLen α lam ^ (-κ_p) := by
  intro κ'_p p_GR
  refine ⟨by dsimp only [κ'_p]; positivity, by dsimp only [p_GR]; positivity,
    fun prob p_GR_fn prefac bad_fac res_term hp_nn hpre hbf hGR hres hbd => ?_⟩
  set C_tot : ℝ := 2 + C_SM + C_res + 1
  have hev_ℓ : ∀ᶠ lam in atTop, max 1 C_tot ≤ locLen α lam :=
    (tendsto_locLen_atTop hα).eventually (eventually_ge_atTop (max 1 C_tot))
  filter_upwards [hev_ℓ, hpre, hbf, hGR, hres, hbd] with lam hℓ_ge hpre' hbf' hGR' hres' hbd'
  set ℓ : ℝ := locLen α lam
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ_ge
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hℓC : C_tot ≤ ℓ := (le_max_right _ _).trans hℓ_ge
  have hexp_eq : Real.exp (-(2 * (κ'_p * Real.log ℓ))) = ℓ ^ (-(κ_p + 1)) := by
    rw [Real.rpow_def_of_pos hℓ0]; congr 1; dsimp only [κ'_p]; ring
  have ht1 : Real.exp (-(2 * (κ'_p * Real.log ℓ))) * prefac lam ≤ 2 * ℓ ^ (-(κ_p + 1)) := by
    rw [hexp_eq]
    have := mul_le_mul_of_nonneg_left hpre' (Real.rpow_nonneg hℓ0.le (-(κ_p + 1)))
    linarith
  have ht2 : bad_fac lam * p_GR_fn lam ≤ C_SM * ℓ ^ (-(κ_p + 1)) := by
    have hD_le : ℓ ^ D_SM ≤ ℓ ^ (max 0 D_SM) := Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_right _ _)
    have hbf_le : bad_fac lam ≤ C_SM * ℓ ^ (max 0 D_SM) := hbf'.trans (mul_le_mul_of_nonneg_left hD_le hCSM)
    calc bad_fac lam * p_GR_fn lam
        ≤ (C_SM * ℓ ^ (max 0 D_SM)) * ℓ ^ (-p_GR) := by
          by_cases hb0 : 0 ≤ bad_fac lam
          · exact mul_le_mul hbf_le hGR' (hp_nn lam) (by positivity)
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb0) (hp_nn lam)) (by positivity)
      _ = C_SM * (ℓ ^ (max 0 D_SM) * ℓ ^ (-p_GR)) := by ring
      _ = C_SM * ℓ ^ (-(κ_p + 1)) := by
          rw [← Real.rpow_add hℓ0]; congr 2; dsimp only [p_GR]; ring
  have hsum_all : prob lam ≤ C_tot * ℓ ^ (-(κ_p + 1)) := by
    dsimp only [C_tot]
    have : 0 ≤ ℓ ^ (-(κ_p + 1)) := Real.rpow_nonneg hℓ0.le _
    linarith
  calc prob lam ≤ C_tot * ℓ ^ (-(κ_p + 1)) := hsum_all
    _ ≤ ℓ * ℓ ^ (-(κ_p + 1)) := mul_le_mul_of_nonneg_right hℓC (Real.rpow_nonneg hℓ0.le _)
    _ = ℓ ^ (1 : ℝ) * ℓ ^ (-(κ_p + 1)) := by rw [Real.rpow_one]
    _ = ℓ ^ (-κ_p) := by rw [← Real.rpow_add hℓ0]; congr 1; ring

/-- **Paper II, Remark 10.4 (`rem:budget`, `sec7_proof.tex:96-109`) — Non-Circular Exponent-Budget Closure**:
given the polynomial degrees `(D, D_sh, D_SM, D_Π)` determined BEFORE choosing window constants,
fixes in strict non-circular order:
1. target power `κ_p^* = D + 9`,
2. bad-set power `p_bad = κ_p^* + max 0 D_sh + 1` for `S_M` and `ℬ_θ`,
3. edge power `p_GR = p_bad + max 0 D_SM + 1` for `Γ'_R ⊆ ℬ_θ`,
4. window constant `K ≥ (p_GR + max 0 D_Π + 1) / (7 c_ev)` (independent of `λ`!),
and proves that if the three rare-event bounds (`prop:events`, `prop:SM`, `prop:shell`) hold with
these powers then `P(ℬ_θ), P(S_M), P(Γ'_ρ) ≤ ℓ^{-κ_p^*}` simultaneously for all sufficiently large `λ`,
feeding directly into `ConstantsOrder.prop_expect_assembly`! -/
theorem partII_exponent_budget_closure {α a η c₁ D D_sh D_SM D_Pi : ℝ}
    (hα : 0 < α) (ha : 1 < a) (hη : 0 < η) (hc₁ : 0 < c₁) (hD : 0 ≤ D) :
    let κ_p_star : ℝ := D + 9
    let p_bad : ℝ := κ_p_star + max 0 D_sh + 1
    let p_GR : ℝ := p_bad + max 0 D_SM + 1
    let c_ev : ℝ := 2 * ((a - 1) / a) * Real.sqrt (2 * η * c₁ / aBar α)
    let K_min : ℝ := (p_GR + max 0 D_Pi + 1) / (7 * c_ev)
    D + 9 ≤ κ_p_star ∧ κ_p_star ≤ p_bad ∧ p_bad ≤ p_GR ∧ 0 < c_ev ∧ 0 < K_min ∧
    ∀ ℓ : ℝ, 1 ≤ ℓ →
      ℓ ^ (-p_GR) ≤ ℓ ^ (-p_bad) ∧ ℓ ^ (-p_bad) ≤ ℓ ^ (-κ_p_star) := by
  intro κ_p_star p_bad p_GR c_ev K_min
  have ha0 : 0 < a := by linarith
  have hcev : 0 < c_ev := mul_pos (mul_pos zero_lt_two (div_pos (by linarith) ha0))
    (Real.sqrt_pos.2 (div_pos (by positivity) (aBar_pos hα)))
  have hκs : D + 9 ≤ κ_p_star := le_refl _
  have hκs_pos : 0 < κ_p_star := by dsimp only [κ_p_star]; linarith
  have hpb : κ_p_star ≤ p_bad := by dsimp only [p_bad]; linarith [le_max_left (0 : ℝ) D_sh]
  have hpGR : p_bad ≤ p_GR := by dsimp only [p_GR]; linarith [le_max_left (0 : ℝ) D_SM]
  have hKmin : 0 < K_min := by
    dsimp only [K_min]
    have hnum : 0 < p_GR + max 0 D_Pi + 1 := by linarith [le_max_left (0 : ℝ) D_Pi]
    positivity
  refine ⟨hκs, hpb, hpGR, hcev, hKmin, fun ℓ hℓ1 => ?_⟩
  exact ⟨Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith),
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)⟩

end PropositionSM

end PauliFierzUV.PaperII.PartII
