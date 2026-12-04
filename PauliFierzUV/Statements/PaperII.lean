import PauliFierzUV.Statements.Model
import PauliFierzUV.PaperII.PartIAsymptotics
import PauliFierzUV.PaperII.PartII.ConcreteSurgery

/-!
# Paper II (`arXiv:2610.34125`): Main Theorem Statements

This module states all main theorems of Paper II verbatim in physical units using the concrete,
self-contained Pauli–Fierz model of `PauliFierzUV.Statements.Model`:

- **Lemma 1.1 (`lem:LL-equivalence`)**: `paperII_lemma_1_1_i`, `paperII_lemma_1_1_ii`,
  `paperII_lemma_1_1_equiv`, for general extended-valued `h : (0, ∞) → [1, ∞]` in `ENNReal`
  (with its usual order topology).
- **Theorem 3.1 (`thm:partI`)**: `paperII_theorem_3_1` and `paperII_theorem_3_1_strict`,
  together with `paperII_one_le_h_ls` (`1 ≤ h_ls`, Definition 2.2).
- **Theorem A (`cor:partI-explicit` & `cor:partI-first-order`)**: `paperII_corollary_3_2`,
  `paperII_corollary_3_3`, and bundled `paperII_theorem_A`.
- **Remark 3.4(ii) (`rem:partI-values`)**: `paperII_remark_3_4_ii` and its rigorous rational
  enclosure `paperII_remark_3_4_ii_enclosure` (`0.5865 < (4 / (3π)) √(6 / π) < 0.5866`).
- **Theorem B (= Theorem 2.5, `thm:main`)**: `paperII_theorem_B`, together with the
  computational-to-physical unit conversion `paperII_comp_to_physical` (Section 2.2 & Remark 2.8).
- **Corollary C (= Corollary 2.6, `cor:LL`)**: `paperII_corollary_C`, including `Λ_c = 0` when
  `ι_PF(α) = ∞` via `ENNReal` division.
-/

noncomputable section

open Filter Topology Set Real
open scoped ENNReal

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.PaperII

namespace PauliFierzUV.Statements

/-! ### 1. Lemma 1.1 (`lem:LL-equivalence`) for `[1, ∞]`-Valued `h` -/

/-- **Paper II, Lemma 1.1 (i)** (`lem:LL-equivalence`): for `[1, ∞]`-valued `h : ℝ → ENNReal`,
if `liminf_{λ→∞} h(λ)/λ > 0`, then `g_* = inf_{λ>0} h(λ)/λ > 0` and `m h(Λ/m) = m_phys` has
no solution `m > 0` whenever `m_phys / Λ < g_*`. -/
theorem paperII_lemma_1_1_i {h : ℝ → ENNReal}
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l)
    (hlim : 0 < liminfRatioENN h) :
    0 < iota_gen h ∧
      ∀ Λ m_phys : ℝ, 0 < Λ → ENNReal.ofReal (m_phys / Λ) < iota_gen h →
        ∀ m : ℝ, 0 < m → massMapENN h Λ m ≠ ENNReal.ofReal m_phys :=
  lemma_1_1_i_enn hh hlim

/-- **Paper II, Lemma 1.1 (ii)** (`lem:LL-equivalence`): for continuous `[1, ∞]`-valued
`h : ℝ → ENNReal` (with respect to the usual order topology of `[1, ∞]`), if
`liminf_{λ→∞} h(λ)/λ = 0`, then `m h(Λ/m) = m_phys` has a solution `m > 0` for all
`Λ > 0` and `m_phys > 0`. -/
theorem paperII_lemma_1_1_ii {h : ℝ → ENNReal}
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l)
    (hc : ContinuousOn h (Set.Ioi 0))
    (hlim : liminfRatioENN h = 0) :
    ∀ Λ m_phys : ℝ, 0 < Λ → 0 < m_phys →
      ∃ m : ℝ, 0 < m ∧ massMapENN h Λ m = ENNReal.ofReal m_phys :=
  lemma_1_1_ii_enn hh hc hlim

/-- **Paper II, Lemma 1.1 (equivalence)** (`lem:LL-equivalence`): for continuous `[1, ∞]`-valued
`h : ℝ → ENNReal`, the absence of solutions for large `Λ / m_phys` is equivalent to
`liminf_{λ→∞} h(λ)/λ > 0`. -/
theorem paperII_lemma_1_1_equiv {h : ℝ → ENNReal}
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l)
    (hc : ContinuousOn h (Set.Ioi 0)) :
    (∃ g : ℝ, 0 < g ∧
      ∀ Λ m_phys : ℝ, 0 < Λ → 0 < m_phys → m_phys / Λ < g →
        ∀ m : ℝ, 0 < m → massMapENN h Λ m ≠ ENNReal.ofReal m_phys)
    ↔ 0 < liminfRatioENN h :=
  lemma_1_1_equiv_enn hh hc

/-! ### 2. Theorem 3.1 (`thm:partI`), Theorem A (Corollaries 3.2 & 3.3), and Remark 3.4(ii) -/

/-- **Paper II, Theorem 3.1 (`thm:partI`)**: for all `m > 0`, `Λ > 0`, `e ∈ ℝ`, and `0 < K ≤ Λ`,
with `α = e² / (4 π)` and `σ = K / (2 m)`,
`E(P) - E(0) ≤ (‖P‖² / (2 m)) (1 + 2 x_K / (1 + ρ_K))⁻¹` for all `P ∈ ℝ³`, and hence
`h_ls(m, Λ, e) ≥ 1 + 2 x_K / (1 + ρ_K)` in `ENNReal`. -/
theorem paperII_theorem_3_1 {m Λ e K : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (hK0 : 0 < K) (hKΛ : K ≤ Λ) :
    let α := e ^ 2 / (4 * Real.pi)
    let σ := K / (2 * m)
    (∀ P : Vec3,
      fiberGroundEnergy m Λ e P - fiberGroundEnergy m Λ e 0
        ≤ ‖P‖ ^ 2 / (2 * m) * (partIBound α σ)⁻¹) ∧
    ENNReal.ofReal (partIBound α σ) ≤ h_ls m Λ e := by
  have hE : fiberGroundEnergy m Λ e = PauliFierzUV.PaperII.PartI.pfFiberEnergy m Λ e :=
    funext fun P => fiberGroundEnergy_eq_partI m Λ e P
  simpa only [h_ls, hE] using
    PauliFierzUV.PaperII.PartI.paperII_theorem_3_1 hm hΛ hK0 hKΛ e

/-- **Paper II, Theorem 3.1 (strictness clause)**: with `K = min Λ m`, for every `λ = Λ / m > 0`
and every `e ≠ 0`, the lower bound is strictly greater than `1`. -/
theorem paperII_theorem_3_1_strict {m Λ e : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (he : e ≠ 0) :
    let α := e ^ 2 / (4 * Real.pi)
    let σ := min Λ m / (2 * m)
    (1 : ENNReal) < ENNReal.ofReal (partIBound α σ) ∧
    ENNReal.ofReal (partIBound α σ) ≤ h_ls m Λ e := by
  have hK0 : 0 < min Λ m := lt_min hΛ hm
  have hKΛ : min Λ m ≤ Λ := min_le_left Λ m
  have hα : 0 < e ^ 2 / (4 * Real.pi) := div_pos (sq_pos_of_ne_zero he) (by positivity)
  have hσ : 0 < min Λ m / (2 * m) := div_pos hK0 (by positivity)
  exact ⟨one_lt_partIBound_enn hα hσ, (paperII_theorem_3_1 hm hΛ hK0 hKΛ).2⟩

/-- **Paper II, Definition 2.2 (`h_ls ≥ 1`)**: `1 ≤ h_ls m Λ e` for all `m > 0, Λ > 0, e ∈ ℝ`. -/
theorem paperII_one_le_h_ls {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    (1 : ENNReal) ≤ h_ls m Λ e := by
  have h := (paperII_theorem_3_1 (e := e) hm hΛ hΛ le_rfl).2
  have hα : 0 ≤ e ^ 2 / (4 * Real.pi) := by positivity
  have hσ : 0 < Λ / (2 * m) := by positivity
  have h1 : (1 : ℝ) ≤ partIBound (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) := by
    unfold partIBound
    have hx : 0 ≤ xK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) := by
      unfold xK
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hρ : 0 ≤ ρK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) := ρK_nonneg hα hσ
    have hfrac : 0 ≤ 2 * xK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) /
        (1 + ρK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m))) := div_nonneg (by linarith) (by linarith)
    linarith
  exact (show (1 : ENNReal) = ENNReal.ofReal 1 by simp).trans_le
    ((ENNReal.ofReal_le_ofReal h1).trans h)

/-- Dimensionless `1 ≤ h(α, λ)` for all `α ≥ 0, λ > 0`. -/
theorem paperII_one_le_h_ratio {α lam : ℝ} (hlam : 0 < lam) :
    (1 : ENNReal) ≤ h_ratio α lam :=
  paperII_one_le_h_ls one_pos hlam

/-- **Paper II, Corollary 3.2 (`cor:partI-explicit`, Theorem A part 1)**:
for all `m > 0`, `Λ > 0`, and all real `e` with `λ = Λ / m ≥ 1`,
`h_ls(m, Λ, e) ≥ 1 + 0.3441 α / (1 + 0.2985 √α + 0.1252 α)`. -/
theorem paperII_corollary_3_2 {m Λ e : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (hlam : 1 ≤ Λ / m) :
    let α := e ^ 2 / (4 * Real.pi)
    ENNReal.ofReal (1 + 0.3441 * α / (1 + 0.2985 * Real.sqrt α + 0.1252 * α))
      ≤ h_ls m Λ e := by
  have hmΛ : m ≤ Λ := (one_le_div hm).mp hlam
  have h31 := (paperII_theorem_3_1 (e := e) hm hΛ hm hmΛ).2
  have hσ : m / (2 * m) = 1 / 2 := by field_simp [hm.ne']
  rw [hσ] at h31
  exact theoremA_explicit_of_partI_enn (by positivity) h31

/-- **Paper II, Corollary 3.3 (`cor:partI-first-order`, Theorem A part 2)**:
for every `λ > 0`,
`liminf_{α → 0⁺} (h(α, λ) - 1) / α ≥ (8 / (3 π)) log (1 + λ / 2)`. -/
theorem paperII_corollary_3_3 {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (8 / (3 * Real.pi) * Real.log (1 + lam / 2))
      ≤ Filter.liminf (fun α => (h_ratio α lam - 1) / ENNReal.ofReal α) (𝓝[>] (0 : ℝ)) := by
  refine partI_first_order_liminf_enn (σ := lam / 2) (by positivity) fun α hα => ?_
  have h31 := (paperII_theorem_3_1 (m := 1) (Λ := lam) (e := Real.sqrt (4 * Real.pi * α))
    (K := lam) one_pos hlam hlam le_rfl).2
  have hα_eq : (Real.sqrt (4 * Real.pi * α)) ^ 2 / (4 * Real.pi) = α := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hσ_eq : lam / (2 * 1) = lam / 2 := by ring
  simpa only [hα_eq, hσ_eq, h_ratio] using h31

/-- **Paper II, Theorem A** (bundled Corollaries 3.2 & 3.3). -/
theorem paperII_theorem_A :
    (∀ m Λ e : ℝ, 0 < m → 0 < Λ → 1 ≤ Λ / m →
      let α := e ^ 2 / (4 * Real.pi)
      ENNReal.ofReal (1 + 0.3441 * α / (1 + 0.2985 * Real.sqrt α + 0.1252 * α))
        ≤ h_ls m Λ e) ∧
    (∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal (8 / (3 * Real.pi) * Real.log (1 + lam / 2))
        ≤ Filter.liminf (fun α => (h_ratio α lam - 1) / ENNReal.ofReal α) (𝓝[>] (0 : ℝ))) :=
  ⟨fun _ _ _ hm hΛ hlam => paperII_corollary_3_2 hm hΛ hlam,
   fun _ hlam => paperII_corollary_3_3 hlam⟩

/-- **Paper II, Remark 3.4(ii) (`rem:partI-values`)**:
for every `λ > 0`, `liminf_{α → ∞} h(α, λ) / √α ≥ (4 / (3 π)) √(6 / π)`. -/
theorem paperII_remark_3_4_ii {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (4 / (3 * Real.pi) * Real.sqrt (6 / Real.pi))
      ≤ Filter.liminf (fun α => h_ratio α lam / ENNReal.ofReal (Real.sqrt α)) Filter.atTop := by
  refine partI_large_coupling_liminf_enn hlam fun α hα σ hσ hslam => ?_
  have hK0 : 0 < 2 * σ := by positivity
  have hKΛ : 2 * σ ≤ lam := by linarith
  have h31 := (paperII_theorem_3_1 (m := 1) (Λ := lam) (e := Real.sqrt (4 * Real.pi * α))
    (K := 2 * σ) one_pos hlam hK0 hKΛ).2
  have hα_eq : (Real.sqrt (4 * Real.pi * α)) ^ 2 / (4 * Real.pi) = α := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hσ_eq : 2 * σ / (2 * 1) = σ := by ring
  simpa only [hα_eq, hσ_eq, h_ratio] using h31

/-- Rigorous numerical enclosure for **Paper II, Remark 3.4(ii)**:
`0.5865 < (4 / (3 π)) √(6 / π) < 0.5866`. -/
theorem paperII_remark_3_4_ii_enclosure :
    (0.5865 : ℝ) < 4 / (3 * Real.pi) * Real.sqrt (6 / Real.pi) ∧
    4 / (3 * Real.pi) * Real.sqrt (6 / Real.pi) < 0.5866 :=
  remark_3_4_ii_const_bounds

/-! ### 3. Theorem B (= Theorem 2.5, `thm:main`), Unit Conversion, and Corollary C -/

/-- **Paper II, Theorem B (= Theorem 2.5, `thm:main`)**:
fix `α > 0`. Then `h(α, λ) / λ → ∞` as `λ → ∞`; more precisely, for every `ε > 0` there is
`λ_ε ≥ 1` such that `h(α, λ) ≥ λ^{8/7 - ε}` for all `λ ≥ λ_ε`. Consequently `ι_PF(α) > 0`:
there exists `λ_* ≥ 1` with `h(α, λ) ≥ λ` for `λ ≥ λ_*` and `h(α, λ) ≥ λ_*⁻¹ λ` for all `λ > 0`. -/
theorem paperII_theorem_B {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun lam => h_ratio α lam / ENNReal.ofReal lam) Filter.atTop (nhds ⊤) ∧
    (∀ ε : ℝ, 0 < ε → ∃ lam_ε : ℝ, 1 ≤ lam_ε ∧
      ∀ lam : ℝ, lam_ε ≤ lam → ENNReal.ofReal (lam ^ ((8 : ℝ) / 7 - ε)) ≤ h_ratio α lam) ∧
    0 < iotaPF α ∧
    (∃ lam_star : ℝ, 1 ≤ lam_star ∧
      (∀ lam : ℝ, lam_star ≤ lam → ENNReal.ofReal lam ≤ h_ratio α lam) ∧
      (∀ lam : ℝ, 0 < lam → ENNReal.ofReal (lam_star⁻¹ * lam) ≤ h_ratio α lam)) :=
  (PauliFierzUV.PaperII.PartII.paperII_theorem_B_and_C_unconditional hα).2.1

/-- **Paper II, Section 2.2 & Remark 2.8**: computational-unit to physical-unit bridge
`h(α, λ) = h_ls(π / λ, π, -√(4π α))`. -/
theorem paperII_comp_to_physical {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    h_ratio α lam = h_ls (Real.pi / lam) Real.pi (-Real.sqrt (4 * Real.pi * α)) :=
  h_ratio_eq_comp hα hlam

/-- **Paper II, Corollary C (= Corollary 2.6, `cor:LL`)**:
fix `α > 0`. For every `(Λ, m_phys)` with `m_phys / Λ < ι_PF(α)`, the mass-renormalization
equation `m h(α, Λ / m) = m_phys` has no solution `m > 0`. Thus any solution `m > 0` forces
`Λ ≤ Λ_c := m_phys / ι_PF(α)` (with `Λ_c = 0` when `ι_PF(α) = ∞` in `ENNReal`). -/
theorem paperII_corollary_C {α : ℝ} (hα : 0 < α) :
    (∀ Λ m_phys : ℝ, 0 < Λ → 0 < m_phys →
      ENNReal.ofReal (m_phys / Λ) < iotaPF α →
        ∀ m : ℝ, 0 < m → massMapENN (h_ratio α) Λ m ≠ ENNReal.ofReal m_phys) ∧
    (∀ Λ m_phys m : ℝ, 0 < Λ → 0 < m_phys → 0 < m →
      massMapENN (h_ratio α) Λ m = ENNReal.ofReal m_phys →
        ENNReal.ofReal Λ ≤ ENNReal.ofReal m_phys / iotaPF α) := by
  have hC := corollary_C_enn (hE := h_ratio α) (paperII_theorem_B hα).2.2.1
  exact ⟨fun Λ m_phys hΛ _ hlt m hm => hC.1 Λ m_phys hΛ hlt m hm, hC.2⟩

end PauliFierzUV.Statements
