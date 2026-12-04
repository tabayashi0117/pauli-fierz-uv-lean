import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PauliFierzUV.PaperII.MassRenormalization

/-!
# Paper II, Section 10: the final step of the proof of Theorem B (Theorem 2.5, `thm:main`)

Paper II is arXiv:2610.34125. In the proof of Theorem 2.5 (Section 10.3),
Lemma 6.4 (`lem:consumer`) and Proposition 10.2 (`prop:expect`) give, for every `0 < κ < 1`,
constants `C_κ > 0` and `λ₁(κ)` with

  `c / h(λ) ≤ C_κ ℓ^(κ-1) (log λ)²`  for `λ ≥ λ₁(κ)`,

where `c = λ/π` and `ℓ = (λ/(π ā))^(1/7)`. Putting `κ := min(7ε/2, 1/2)` gives
`h(λ) ≥ λ^(8/7-ε)` for `λ ≥ λ_ε` (`λ_ε ≥ 1`), hence `h(λ)/λ → ∞`, `ι_PF > 0`, and
`∃ λ_* ≥ 1` with `h(λ) ≥ λ` for `λ ≥ λ_*` and `h(λ) ≥ λ_*⁻¹ λ` for all `λ > 0`.

This file provides both the real-valued (`CurvatureBound`) and the extended-valued `[1, ∞]`
(`CurvatureBoundENN` in `ENNReal`) assembly theorems.
-/

open Real Filter Topology

namespace PauliFierzUV.PaperII

/-- The input of the last step: for every `0 < κ < 1` there are `C_κ > 0` and `λ₁(κ)` with
`(λ/π)/h(λ) ≤ C_κ ℓ^(κ-1) (log λ)²` for `λ ≥ λ₁`, `ℓ = (λ/(π ā))^(1/7)`. -/
def CurvatureBound (h : ℝ → ℝ) (abar : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C l1 : ℝ, 0 < C ∧ ∀ l : ℝ, l1 ≤ l →
    (l / π) / h l ≤ C * ((l / (π * abar)) ^ (1 / 7 : ℝ)) ^ (κ - 1) * Real.log l ^ 2

/-- `(log λ)² ≤ A λ^(ε/2)` for large `λ`. -/
lemma eventually_log_sq_le {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, Real.log l ^ 2 ≤ A * l ^ (ε / 2) := by
  have h1 := (isLittleO_log_rpow_atTop (show 0 < ε / 4 by positivity)).pow (n := 2) (by norm_num)
  filter_upwards [h1.def hA, eventually_ge_atTop (1 : ℝ)] with l hl hl1
  have hl0 : 0 ≤ l := by linarith
  have e : (l ^ (ε / 4)) ^ 2 = l ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0]; norm_num; ring_nf
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), e] at hl
  exact hl

/-- **Theorem B, final step** (Paper II, proof of `thm:main`): from `CurvatureBound`,
`h(λ) ≥ λ^(8/7-ε)` for all large `λ`. -/
theorem growth_of_curvatureBound {h : ℝ → ℝ} {abar : ℝ} (habar : 0 < abar)
    (hpos : ∀ l, 0 < l → 0 < h l) (hb : CurvatureBound h abar) {ε : ℝ} (hε : 0 < ε) :
    ∃ lε : ℝ, ∀ l : ℝ, lε ≤ l → l ^ (8 / 7 - ε) ≤ h l := by
  set κ : ℝ := min (7 * ε / 2) (1 / 2) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hκε : κ / 7 ≤ ε / 2 := by
    have : κ ≤ 7 * ε / 2 := min_le_left _ _
    linarith
  obtain ⟨C, l1, hC, hbound⟩ := hb κ hκ0 hκ1
  have hpa : 0 < π * abar := by positivity
  set A : ℝ := (π * abar) ^ ((κ - 1) / 7) / (π * C) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨l2, hl2⟩ := eventually_atTop.1 (eventually_log_sq_le hA0 hε)
  refine ⟨max (max l1 l2) 2, fun l hl => ?_⟩
  have hl1 : l1 ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl2' : l2 ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hlge : 2 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith
  have hlog : 0 < Real.log l := Real.log_pos (by linarith)
  have hL : 0 < Real.log l ^ 2 := by positivity
  have hh := hpos l hl0
  -- Step 1: `h ≥ A λ^(8/7-κ/7) / (log λ)²`
  set B : ℝ := C * ((l / (π * abar)) ^ (1 / 7 : ℝ)) ^ (κ - 1) * Real.log l ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have step1 : (l / π) / B ≤ h l := by
    have := hbound l hl1
    rw [div_le_iff₀ hh] at this
    rw [div_le_iff₀ hB0]
    linarith
  have epow : ((l / (π * abar)) ^ (1 / 7 : ℝ)) ^ (κ - 1)
      = l ^ ((κ - 1) / 7) / (π * abar) ^ ((κ - 1) / 7) := by
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hl0.le hpa.le]
    congr 2 <;> ring
  have esplit : l ^ (8 / 7 - κ / 7) * l ^ ((κ - 1) / 7) = l := by
    rw [← Real.rpow_add hl0]
    have : 8 / 7 - κ / 7 + (κ - 1) / 7 = 1 := by ring
    rw [this, Real.rpow_one]
  have hlk : 0 < l ^ ((κ - 1) / 7) := by positivity
  have hpak : 0 < (π * abar) ^ ((κ - 1) / 7) := by positivity
  have e1 : (l / π) / B = A * l ^ (8 / 7 - κ / 7) / Real.log l ^ 2 := by
    rw [hB, epow, hA]
    nth_rewrite 1 [← esplit]
    field_simp
  rw [e1] at step1
  -- Step 2: `λ^(8/7-ε) λ^(ε/2) ≤ λ^(8/7-κ/7)`
  have step2 : l ^ (8 / 7 - ε) * l ^ (ε / 2) ≤ l ^ (8 / 7 - κ / 7) := by
    rw [← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- Step 3: `(log λ)² ≤ A λ^(ε/2)`
  have step3 := hl2 l hl2'
  have hp : 0 < l ^ (8 / 7 - ε) := by positivity
  calc l ^ (8 / 7 - ε) = l ^ (8 / 7 - ε) * Real.log l ^ 2 / Real.log l ^ 2 := by
        field_simp
    _ ≤ l ^ (8 / 7 - ε) * (A * l ^ (ε / 2)) / Real.log l ^ 2 := by
        gcongr
    _ = A * (l ^ (8 / 7 - ε) * l ^ (ε / 2)) / Real.log l ^ 2 := by ring
    _ ≤ A * l ^ (8 / 7 - κ / 7) / Real.log l ^ 2 := by gcongr
    _ ≤ h l := step1

/-- From `CurvatureBound`: `h(λ)/λ → ∞` (Theorem B, first assertion). -/
theorem tendsto_ratio_of_curvatureBound {h : ℝ → ℝ} {abar : ℝ} (habar : 0 < abar)
    (hpos : ∀ l, 0 < l → 0 < h l) (hb : CurvatureBound h abar) :
    Tendsto (fun l => h l / l) atTop atTop := by
  obtain ⟨l0, hl0⟩ := growth_of_curvatureBound habar hpos hb (ε := 1 / 14) (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 14 by norm_num))
  filter_upwards [eventually_ge_atTop l0, eventually_gt_atTop (0 : ℝ)] with l hl hlpos
  have h1 := hl0 l hl
  rw [le_div_iff₀ hlpos]
  have : l ^ (1 / 14 : ℝ) * l = l ^ (8 / 7 - 1 / 14 : ℝ) := by
    rw [← Real.rpow_add_one hlpos.ne']
    norm_num
  linarith

/-- From `CurvatureBound` and `h ≥ 1`: `ι_PF = inf_{λ>0} h(λ)/λ > 0` (Theorem B, "in
particular"). -/
theorem iota_pos_of_curvatureBound {h : ℝ → ℝ} {abar : ℝ} (habar : 0 < abar)
    (hh : ∀ l, 0 < l → 1 ≤ h l) (hb : CurvatureBound h abar) : 0 < iota h :=
  iota_pos_of_tendsto hh (tendsto_ratio_of_curvatureBound habar
    (fun l hl => lt_of_lt_of_le one_pos (hh l hl)) hb)

/-! ### Extended-valued (`[1, ∞]`) formulation in `ENNReal` -/

/-- Extended-valued (`[1, ∞]`) curvature input: for every `0 < κ < 1` there are `C > 0` and `l1`
with `(λ/π) / h(λ) ≤ C ℓ^(κ-1) (log λ)²` in `ENNReal` for `λ ≥ l1`, where `ℓ = (λ/(π ā))^(1/7)`.
When `h(λ) = ⊤`, the left-hand side is `0` and the inequality holds automatically. -/
def CurvatureBoundENN (h : ℝ → ENNReal) (abar : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C l1 : ℝ, 0 < C ∧ ∀ l : ℝ, l1 ≤ l →
    ENNReal.ofReal (l / π) / h l ≤
      ENNReal.ofReal (C * ((l / (π * abar)) ^ (1 / 7 : ℝ)) ^ (κ - 1) * Real.log l ^ 2)

/-- **Theorem B, growth bound** in `ENNReal`: from `CurvatureBoundENN`, for every `ε > 0` there
is `lam_ε ≥ 1` such that `ENNReal.ofReal (lam ^ (8/7 - ε)) ≤ h lam` for all `lam ≥ lam_ε`. -/
theorem growth_of_curvatureBound_enn {h : ℝ → ENNReal} {abar : ℝ} (habar : 0 < abar)
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l) (hb : CurvatureBoundENN h abar) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam_ε : ℝ, 1 ≤ lam_ε ∧ ∀ lam : ℝ, lam_ε ≤ lam →
      ENNReal.ofReal (lam ^ ((8 : ℝ) / 7 - ε)) ≤ h lam := by
  set κ : ℝ := min (7 * ε / 2) (1 / 2) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hκε : κ / 7 ≤ ε / 2 := by
    have : κ ≤ 7 * ε / 2 := min_le_left _ _
    linarith
  obtain ⟨C, l1, hC, hbound⟩ := hb κ hκ0 hκ1
  have hpa : 0 < π * abar := by positivity
  set A : ℝ := (π * abar) ^ ((κ - 1) / 7) / (π * C) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨l2, hl2⟩ := eventually_atTop.1 (eventually_log_sq_le hA0 hε)
  refine ⟨max (max l1 l2) 2, (show (1 : ℝ) ≤ 2 by norm_num).trans (le_max_right _ _),
    fun l hl => ?_⟩
  by_cases htop : h l = ⊤
  · rw [htop]; exact le_top
  have hl1 : l1 ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl2' : l2 ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hlge : 2 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith
  have hlog : 0 < Real.log l := Real.log_pos (by linarith)
  have hL : 0 < Real.log l ^ 2 := by positivity
  set B : ℝ := C * ((l / (π * abar)) ^ (1 / 7 : ℝ)) ^ (κ - 1) * Real.log l ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hhl_pos : 0 < h l := lt_of_lt_of_le zero_lt_one (hh l hl0)
  have hhl_real_pos : 0 < (h l).toReal := ENNReal.toReal_pos hhl_pos.ne' htop
  have step1_real : (l / π) / B ≤ (h l).toReal := by
    have h1 := hbound l hl1
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_div_of_pos hhl_real_pos] at h1
    have h2 : (l / π) / (h l).toReal ≤ B :=
      (ENNReal.ofReal_le_ofReal_iff hB0.le).1 h1
    rw [div_le_iff₀ hhl_real_pos] at h2
    rw [div_le_iff₀ hB0]
    linarith
  have epow : ((l / (π * abar)) ^ (1 / 7 : ℝ)) ^ (κ - 1)
      = l ^ ((κ - 1) / 7) / (π * abar) ^ ((κ - 1) / 7) := by
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hl0.le hpa.le]
    congr 2 <;> ring
  have esplit : l ^ (8 / 7 - κ / 7) * l ^ ((κ - 1) / 7) = l := by
    rw [← Real.rpow_add hl0]
    have : 8 / 7 - κ / 7 + (κ - 1) / 7 = 1 := by ring
    rw [this, Real.rpow_one]
  have hlk : 0 < l ^ ((κ - 1) / 7) := by positivity
  have hpak : 0 < (π * abar) ^ ((κ - 1) / 7) := by positivity
  have e1 : (l / π) / B = A * l ^ (8 / 7 - κ / 7) / Real.log l ^ 2 := by
    rw [hB, epow, hA]
    nth_rewrite 1 [← esplit]
    field_simp
  rw [e1] at step1_real
  have step2 : l ^ (8 / 7 - ε) * l ^ (ε / 2) ≤ l ^ (8 / 7 - κ / 7) := by
    rw [← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have step3 := hl2 l hl2'
  have hp : 0 < l ^ (8 / 7 - ε) := by positivity
  have hreal : l ^ ((8 : ℝ) / 7 - ε) ≤ (h l).toReal := by
    calc l ^ (8 / 7 - ε) = l ^ (8 / 7 - ε) * Real.log l ^ 2 / Real.log l ^ 2 := by field_simp
      _ ≤ l ^ (8 / 7 - ε) * (A * l ^ (ε / 2)) / Real.log l ^ 2 := by gcongr
      _ = A * (l ^ (8 / 7 - ε) * l ^ (ε / 2)) / Real.log l ^ 2 := by ring
      _ ≤ A * l ^ (8 / 7 - κ / 7) / Real.log l ^ 2 := by gcongr
      _ ≤ (h l).toReal := step1_real
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hreal

/-- From `CurvatureBoundENN`: `h(λ) / λ → ⊤` in `ENNReal` (Theorem B, first assertion). -/
theorem tendsto_ratio_of_curvatureBound_enn {h : ℝ → ENNReal} {abar : ℝ} (habar : 0 < abar)
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l) (hb : CurvatureBoundENN h abar) :
    Tendsto (fun l : ℝ => h l / ENNReal.ofReal l) atTop (𝓝 ⊤) := by
  obtain ⟨l0, hl01, hl0⟩ := growth_of_curvatureBound_enn habar hh hb (ε := 1 / 14) (by norm_num)
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro b
  have htend : Tendsto (fun l : ℝ => l ^ (1 / 14 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop l0, htend.eventually_gt_atTop (b : ℝ)] with l hl hlb
  have hlpos : 0 < l := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hl01) hl
  have h1 := hl0 l hl
  have hpow : l ^ (1 / 14 : ℝ) * l = l ^ ((8 : ℝ) / 7 - 1 / 14) := by
    rw [← Real.rpow_add_one hlpos.ne']
    norm_num
  have hdiv : ENNReal.ofReal (l ^ (1 / 14 : ℝ)) ≤ h l / ENNReal.ofReal l := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hlpos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity), hpow]
    exact h1
  have hblt : (b : ENNReal) < ENNReal.ofReal (l ^ (1 / 14 : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlb
  exact lt_of_lt_of_le hblt hdiv

/-- From `h ≥ 1` and `h(λ) / λ → ⊤`: there exists `lam_star ≥ 1` with `h(λ) ≥ λ` for
`λ ≥ lam_star` and `h(λ) ≥ lam_star⁻¹ λ` for all `λ > 0` (Theorem B, final clause). -/
theorem lam_star_of_tendsto_enn {h : ℝ → ENNReal}
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l)
    (htend : Tendsto (fun l : ℝ => h l / ENNReal.ofReal l) atTop (𝓝 ⊤)) :
    ∃ lam_star : ℝ, 1 ≤ lam_star ∧
      (∀ lam : ℝ, lam_star ≤ lam → ENNReal.ofReal lam ≤ h lam) ∧
      (∀ lam : ℝ, 0 < lam → ENNReal.ofReal (lam_star⁻¹ * lam) ≤ h lam) := by
  have hev : ∀ᶠ lam in atTop, (1 : ENNReal) < h lam / ENNReal.ofReal lam :=
    htend.eventually (Ioi_mem_nhds ENNReal.one_lt_top)
  obtain ⟨L, hL⟩ := eventually_atTop.1 hev
  set lam_star : ℝ := max L 1
  have hls1 : 1 ≤ lam_star := le_max_right _ _
  have hls0 : 0 < lam_star := lt_of_lt_of_le zero_lt_one hls1
  have hge : ∀ lam : ℝ, lam_star ≤ lam → ENNReal.ofReal lam ≤ h lam := by
    intro lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le hls0 hlam
    have h1 : (1 : ENNReal) ≤ h lam / ENNReal.ofReal lam :=
      (hL lam ((le_max_left _ _).trans hlam)).le
    have h2 := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hlam0).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 h1
    simpa only [one_mul] using h2
  refine ⟨lam_star, hls1, hge, fun lam hlam => ?_⟩
  by_cases hcmp : lam_star ≤ lam
  · have hle : lam_star⁻¹ * lam ≤ lam := by
      have : lam_star⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hls1
      nlinarith
    exact (ENNReal.ofReal_le_ofReal hle).trans (hge lam hcmp)
  · have hlt : lam < lam_star := not_le.1 hcmp
    have hle1 : lam_star⁻¹ * lam ≤ 1 := by
      rw [inv_mul_le_iff₀ hls0]
      linarith
    calc ENNReal.ofReal (lam_star⁻¹ * lam)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle1
      _ = 1 := ENNReal.ofReal_one
      _ ≤ h lam := hh lam hlam

/-- Bundled **Theorem B assembly** in `ENNReal`: from `h ≥ 1` and `CurvatureBoundENN`,
deduce all four conclusions of Paper II, Theorem 2.5 (`thm:main`). -/
theorem theorem_B_of_curvatureBound_enn {h : ℝ → ENNReal} {abar : ℝ} (habar : 0 < abar)
    (hh : ∀ l : ℝ, 0 < l → 1 ≤ h l) (hb : CurvatureBoundENN h abar) :
    Tendsto (fun lam : ℝ => h lam / ENNReal.ofReal lam) atTop (𝓝 ⊤) ∧
    (∀ ε : ℝ, 0 < ε → ∃ lam_ε : ℝ, 1 ≤ lam_ε ∧
      ∀ lam : ℝ, lam_ε ≤ lam → ENNReal.ofReal (lam ^ ((8 : ℝ) / 7 - ε)) ≤ h lam) ∧
    0 < iota_gen h ∧
    (∃ lam_star : ℝ, 1 ≤ lam_star ∧
      (∀ lam : ℝ, lam_star ≤ lam → ENNReal.ofReal lam ≤ h lam) ∧
      (∀ lam : ℝ, 0 < lam → ENNReal.ofReal (lam_star⁻¹ * lam) ≤ h lam)) := by
  have htend := tendsto_ratio_of_curvatureBound_enn habar hh hb
  exact ⟨htend, fun _ hε => growth_of_curvatureBound_enn habar hh hb hε,
    iota_gen_pos_of_tendsto hh htend, lam_star_of_tendsto_enn hh htend⟩

end PauliFierzUV.PaperII
