import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Paper II, Lemma 1.1 (`lem:LL-equivalence`) and Corollary C (= Corollary 2.6, `cor:LL`)

Paper II is arXiv:2610.34125. Fix `α`, let `h : (0, ∞) → [1, ∞]` (the effective mass ratio as a
function of `λ = Λ/m`) and put `F_Λ(m) := m h(Λ/m)`.

* (i) If `liminf_{λ→∞} h(λ)/λ > 0`, then `g_* := inf_{λ>0} h(λ)/λ > 0`, and for every pair
  `(Λ, m_phys)` with `m_phys/Λ < g_*` the equation `F_Λ(m) = m_phys` has no solution `m > 0`.
* (ii) If `h` is continuous (for the usual order topology of `[1, ∞]`) and
  `liminf_{λ→∞} h(λ)/λ = 0`, the equation has a solution for all `(Λ, m_phys)`.
* In particular, for continuous `h`, the absence of solutions for large `Λ/m_phys` is equivalent
  to `liminf_{λ→∞} h(λ)/λ > 0`.

This file provides both:
1. The real-valued formulation (`h : ℝ → ℝ`, `liminf` in `EReal`).
2. The full extended-valued `[1, ∞]` formulation (`h : ℝ → ENNReal`, `liminf` in `ENNReal`),
   together with Corollary C (including `Λ_c = 0` when `ι_PF = ∞`), Remark 2.7(vi) (attainment
   of the infimum), and a continuous witness that takes the value `⊤`.
-/

open Filter Topology Set

namespace PauliFierzUV.PaperII

/-- The map `F_Λ(m) = m h(Λ/m)` of Lemma 1.1. -/
noncomputable def massMap (h : ℝ → ℝ) (Λ m : ℝ) : ℝ := m * h (Λ / m)

/-- `g_* = inf_{λ>0} h(λ)/λ`; for the effective mass ratio this is `ι_PF(α)`. -/
noncomputable def iota (h : ℝ → ℝ) : ℝ := sInf ((fun l => h l / l) '' Ioi 0)

/-- `liminf_{λ→∞} h(λ)/λ`, valued in the extended reals. -/
noncomputable def liminfRatio (h : ℝ → ℝ) : EReal :=
  liminf (fun l => ((h l / l : ℝ) : EReal)) atTop

variable {h : ℝ → ℝ}

/-- With `λ = Λ/m`, `F_Λ(m) = Λ h(λ)/λ`. -/
lemma massMap_eq {Λ m : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) :
    massMap h Λ m = Λ * (h (Λ / m) / (Λ / m)) := by
  unfold massMap
  field_simp

lemma ratio_pos (hh : ∀ l, 0 < l → 1 ≤ h l) {l : ℝ} (hl : 0 < l) : 0 < h l / l :=
  div_pos (lt_of_lt_of_le one_pos (hh l hl)) hl

lemma bddBelow_ratio (hh : ∀ l, 0 < l → 1 ≤ h l) : BddBelow ((fun l => h l / l) '' Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  exact (ratio_pos hh hl).le

lemma iota_le (hh : ∀ l, 0 < l → 1 ≤ h l) {l : ℝ} (hl : 0 < l) : iota h ≤ h l / l :=
  csInf_le (bddBelow_ratio hh) ⟨l, hl, rfl⟩

lemma le_iota {c : ℝ} (hc : ∀ l, 0 < l → c ≤ h l / l) : c ≤ iota h := by
  refine le_csInf ⟨h 1 / 1, 1, Set.mem_Ioi.2 one_pos, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  exact hc l hl

/-- `liminf h(λ)/λ > 0` iff `h(λ)/λ` is eventually bounded below by a positive constant. -/
lemma liminfRatio_pos_iff :
    0 < liminfRatio h ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ l in atTop, c ≤ h l / l := by
  constructor
  · intro hpos
    obtain ⟨c, hc0, hc1⟩ := EReal.exists_between_coe_real hpos
    refine ⟨c, by exact_mod_cast hc0, ?_⟩
    have := eventually_lt_of_lt_liminf hc1 (by isBoundedDefault)
    exact this.mono fun l hl => by exact_mod_cast hl.le
  · rintro ⟨c, hc0, hev⟩
    have h1 : (c : EReal) ≤ liminfRatio h :=
      le_liminf_of_le (by isBoundedDefault) (hev.mono fun l hl => by exact_mod_cast hl)
    exact lt_of_lt_of_le (by exact_mod_cast hc0) h1

/-- Since `h ≥ 1`, `g_* > 0` iff `liminf h(λ)/λ > 0`. -/
theorem iota_pos_iff (hh : ∀ l, 0 < l → 1 ≤ h l) : 0 < iota h ↔ 0 < liminfRatio h := by
  rw [liminfRatio_pos_iff]
  constructor
  · intro hι
    refine ⟨iota h, hι, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with l hl
    exact iota_le hh hl
  · rintro ⟨c, hc0, hev⟩
    obtain ⟨R, hR⟩ := eventually_atTop.1 hev
    set R' := max R 1 with hR'
    have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have key : ∀ l, 0 < l → min c (1 / R') ≤ h l / l := by
      intro l hl
      by_cases hlR : R' ≤ l
      · exact (min_le_left _ _).trans (hR l ((le_max_left _ _).trans hlR))
      · replace hlR := not_le.1 hlR
        refine (min_le_right _ _).trans ?_
        have h1 : 1 / R' ≤ 1 / l := one_div_le_one_div_of_le hl hlR.le
        have h2 : 1 / l ≤ h l / l := div_le_div_of_nonneg_right (hh l hl) hl.le
        exact h1.trans h2
    exact lt_of_lt_of_le (lt_min hc0 (by positivity)) (le_iota key)

/-- **Lemma 1.1 (i)** of Paper II. -/
theorem lemma_1_1_i (hh : ∀ l, 0 < l → 1 ≤ h l) (hlim : 0 < liminfRatio h) :
    0 < iota h ∧
      ∀ Λ mphys : ℝ, 0 < Λ → mphys / Λ < iota h → ∀ m : ℝ, 0 < m → massMap h Λ m ≠ mphys := by
  refine ⟨(iota_pos_iff hh).2 hlim, ?_⟩
  intro Λ mphys hΛ hlt m hm heq
  have h1 : iota h ≤ h (Λ / m) / (Λ / m) := iota_le hh (div_pos hΛ hm)
  rw [massMap_eq hΛ hm] at heq
  rw [div_lt_iff₀ hΛ] at hlt
  nlinarith

/-- `liminf h(λ)/λ = 0` gives arbitrarily large `λ` with `h(λ)/λ < ε`. -/
lemma frequently_lt_of_liminfRatio_eq_zero (hlim : liminfRatio h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ l in atTop, h l / l < ε := by
  have hle : liminfRatio h ≤ 0 := hlim.le
  unfold liminfRatio at hle
  rw [liminf_le_iff (by isBoundedDefault) (by isBoundedDefault)] at hle
  have := hle ε (by exact_mod_cast hε)
  exact this.mono fun l hl => by exact_mod_cast hl

/-- **Lemma 1.1 (ii)** of Paper II. -/
theorem lemma_1_1_ii (hh : ∀ l, 0 < l → 1 ≤ h l) (hc : ContinuousOn h (Ioi 0))
    (hlim : liminfRatio h = 0) :
    ∀ Λ mphys : ℝ, 0 < Λ → 0 < mphys → ∃ m : ℝ, 0 < m ∧ massMap h Λ m = mphys := by
  intro Λ mphys hΛ hmp
  set y := mphys / Λ with hy
  have hy0 : 0 < y := div_pos hmp hΛ
  -- a small `λ₁` with `h(λ₁)/λ₁ ≥ y`
  set l1 := 1 / (y + 1) with hl1
  have hl10 : 0 < l1 := by positivity
  have hg1 : y ≤ h l1 / l1 := by
    have : 1 / l1 = y + 1 := by rw [hl1]; field_simp
    have h2 : 1 / l1 ≤ h l1 / l1 := div_le_div_of_nonneg_right (hh l1 hl10) hl10.le
    linarith
  -- a large `λ₂ ≥ λ₁` with `h(λ₂)/λ₂ < y`
  obtain ⟨l2, hg2, hl2⟩ :=
    ((frequently_lt_of_liminfRatio_eq_zero hlim hy0).and_eventually
      (eventually_ge_atTop l1)).exists
  have hcont : ContinuousOn (fun l => h l / l) (Icc l1 l2) := by
    have hsub : Icc l1 l2 ⊆ Ioi 0 := fun l hl => lt_of_lt_of_le hl10 hl.1
    exact (hc.mono hsub).div continuousOn_id fun l hl => (hsub hl).ne'
  obtain ⟨c, hcI, hcy⟩ := intermediate_value_Icc' hl2 hcont ⟨hg2.le, hg1⟩
  have hc0 : 0 < c := lt_of_lt_of_le hl10 hcI.1
  refine ⟨Λ / c, div_pos hΛ hc0, ?_⟩
  rw [massMap_eq hΛ (div_pos hΛ hc0)]
  have : Λ / (Λ / c) = c := by field_simp
  have hcy' : h c / c = y := hcy
  rw [this, hcy', hy]
  field_simp

/-- **Lemma 1.1, final sentence**: for continuous `h ≥ 1`, the absence of solutions for all
large `Λ/m_phys` is equivalent to `liminf h(λ)/λ > 0`. -/
theorem lemma_1_1_equiv (hh : ∀ l, 0 < l → 1 ≤ h l) (hc : ContinuousOn h (Ioi 0)) :
    (∃ g : ℝ, 0 < g ∧ ∀ Λ mphys : ℝ, 0 < Λ → 0 < mphys → mphys / Λ < g →
        ∀ m : ℝ, 0 < m → massMap h Λ m ≠ mphys) ↔ 0 < liminfRatio h := by
  constructor
  · rintro ⟨g, hg, hno⟩
    by_contra hnot'
    have hnot : liminfRatio h ≤ 0 := not_lt.1 hnot'
    have hge : 0 ≤ liminfRatio h :=
      le_liminf_of_le (by isBoundedDefault)
        ((eventually_gt_atTop 0).mono fun l hl => by exact_mod_cast (ratio_pos hh hl).le)
    have heq : liminfRatio h = 0 := le_antisymm hnot hge
    obtain ⟨m, hm, hsol⟩ := lemma_1_1_ii hh hc heq (2 / g) 1 (by positivity) one_pos
    have : (1 : ℝ) / (2 / g) < g := by
      rw [one_div_div]; linarith
    exact hno (2 / g) 1 (by positivity) one_pos this m hm hsol
  · intro hlim
    obtain ⟨hι, hno⟩ := lemma_1_1_i hh hlim
    exact ⟨iota h, hι, fun Λ mphys hΛ _ hlt m hm => hno Λ mphys hΛ hlt m hm⟩

/-- `h(λ)/λ → ∞` implies `ι = inf h(λ)/λ > 0` (the last step of the proof of Theorem B). -/
theorem iota_pos_of_tendsto (hh : ∀ l, 0 < l → 1 ≤ h l)
    (htend : Tendsto (fun l => h l / l) atTop atTop) : 0 < iota h :=
  (iota_pos_iff hh).2 (liminfRatio_pos_iff.2 ⟨1, one_pos, htend.eventually_ge_atTop 1⟩)

/-- **Corollary C** of Paper II (arithmetic part): if `ι > 0` and `m h(Λ/m) = m_phys` for some
`m > 0`, then `Λ ≤ m_phys / ι`. -/
theorem corollary_C (hh : ∀ l, 0 < l → 1 ≤ h l) (hι : 0 < iota h) {Λ mphys m : ℝ}
    (hΛ : 0 < Λ) (hm : 0 < m) (hsol : massMap h Λ m = mphys) : Λ ≤ mphys / iota h := by
  have h1 : iota h ≤ h (Λ / m) / (Λ / m) := iota_le hh (div_pos hΛ hm)
  rw [massMap_eq hΛ hm] at hsol
  rw [le_div_iff₀ hι]
  nlinarith

/-! ### Extended-valued (`[1, ∞]`) formulation in `ENNReal`

Paper II (`sec1_intro`, Lemma 1.1 and `sec2_model`, Definition 2.2, Definition 2.4, Corollary 2.6)
allows `h : (0, ∞) → [1, ∞]` to take the value `+∞`. Using `ENNReal` captures `[0, ∞]` with its
usual order topology and exact extended-real arithmetic (`0⁻¹ = ⊤`, `⊤⁻¹ = 0`, `m / ⊤ = 0`,
`m * ⊤ = ⊤` for `m > 0`). -/

/-- The map `F_Λ(m) = m h(Λ/m)` for `[1, ∞]`-valued `h : ℝ → ENNReal`. -/
noncomputable def massMapENN (h : ℝ → ENNReal) (Λ m : ℝ) : ENNReal :=
  ENNReal.ofReal m * h (Λ / m)

/-- `g_* = inf_{λ>0} h(λ)/λ` in `ENNReal`; for the effective mass ratio this is `ι_PF(α)`. -/
noncomputable def iota_gen (h : ℝ → ENNReal) : ENNReal :=
  ⨅ l : Set.Ioi (0 : ℝ), h l.1 / ENNReal.ofReal l.1

/-- `liminf_{λ→∞} h(λ)/λ` in `ENNReal`. -/
noncomputable def liminfRatioENN (h : ℝ → ENNReal) : ENNReal :=
  liminf (fun l => h l / ENNReal.ofReal l) atTop

section ENNRealVersion

variable {hE : ℝ → ENNReal}

/-- With `λ = Λ/m`, `F_Λ(m) = Λ · (h(λ)/λ)` in `ENNReal` (including when `h(λ) = ⊤`). -/
lemma massMapENN_eq {Λ m : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) :
    massMapENN hE Λ m = ENNReal.ofReal Λ * (hE (Λ / m) / ENNReal.ofReal (Λ / m)) := by
  unfold massMapENN
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.2 hΛ).ne'
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have hΛtop : ENNReal.ofReal Λ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmtop : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv_eq : (ENNReal.ofReal (Λ / m))⁻¹ = ENNReal.ofReal m * (ENNReal.ofReal Λ)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hΛ hm), inv_div,
      ENNReal.ofReal_div_of_pos hΛ, div_eq_mul_inv]
  rw [div_eq_mul_inv (hE (Λ / m)), hinv_eq]
  calc ENNReal.ofReal m * hE (Λ / m)
      = ENNReal.ofReal Λ * (ENNReal.ofReal Λ)⁻¹ * ENNReal.ofReal m * hE (Λ / m) := by
          rw [ENNReal.mul_inv_cancel hΛ0 hΛtop, one_mul]
    _ = ENNReal.ofReal Λ * (hE (Λ / m) * (ENNReal.ofReal m * (ENNReal.ofReal Λ)⁻¹)) := by
          ring

lemma iota_gen_le {l : ℝ} (hl : 0 < l) :
    iota_gen hE ≤ hE l / ENNReal.ofReal l :=
  iInf_le (fun x : Set.Ioi (0 : ℝ) => hE x.1 / ENNReal.ofReal x.1) ⟨l, hl⟩

lemma le_iota_gen {c : ENNReal} (hc : ∀ l : ℝ, 0 < l → c ≤ hE l / ENNReal.ofReal l) :
    c ≤ iota_gen hE :=
  le_iInf fun x => hc x.1 x.2

/-- Every positive element of `ENNReal` exceeds `ENNReal.ofReal c` for some real `c > 0`. -/
lemma exists_ofReal_pos_lt {x : ENNReal} (hx : 0 < x) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < x := by
  by_cases htop : x = ⊤
  · refine ⟨1, one_pos, ?_⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top
  · refine ⟨x.toReal / 2, by positivity [ENNReal.toReal_pos hx.ne' htop], ?_⟩
    have hpos : 0 < x.toReal := ENNReal.toReal_pos hx.ne' htop
    calc ENNReal.ofReal (x.toReal / 2)
        < ENNReal.ofReal x.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
      _ = x := ENNReal.ofReal_toReal htop

/-- `liminf_{λ→∞} h(λ)/λ > 0` in `ENNReal` iff `h(λ)/λ` is eventually bounded below by a
positive real constant. -/
lemma liminfRatioENN_pos_iff :
    0 < liminfRatioENN hE ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ l in atTop, ENNReal.ofReal c ≤ hE l / ENNReal.ofReal l := by
  constructor
  · intro hpos
    obtain ⟨c, hc0, hclt⟩ := exists_ofReal_pos_lt hpos
    refine ⟨c, hc0, ?_⟩
    have hev := eventually_lt_of_lt_liminf hclt (by isBoundedDefault)
    exact hev.mono fun _ hl => hl.le
  · rintro ⟨c, hc0, hev⟩
    have h1 : ENNReal.ofReal c ≤ liminfRatioENN hE :=
      le_liminf_of_le (by isBoundedDefault) hev
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc0) h1

/-- Since `h ≥ 1`, `g_* > 0` iff `liminf h(λ)/λ > 0` in `ENNReal`. -/
theorem iota_gen_pos_iff (hh : ∀ l : ℝ, 0 < l → 1 ≤ hE l) :
    0 < iota_gen hE ↔ 0 < liminfRatioENN hE := by
  rw [liminfRatioENN_pos_iff]
  constructor
  · intro hι
    obtain ⟨c, hc0, hclt⟩ := exists_ofReal_pos_lt hι
    refine ⟨c, hc0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    exact hclt.le.trans (iota_gen_le hl)
  · rintro ⟨c, hc0, hev⟩
    obtain ⟨R, hR⟩ := eventually_atTop.1 hev
    set R' := max R 1
    have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set c₀ := min c (1 / R')
    have hc₀0 : 0 < c₀ := lt_min hc0 (by positivity)
    have key : ∀ l : ℝ, 0 < l → ENNReal.ofReal c₀ ≤ hE l / ENNReal.ofReal l := by
      intro l hl
      by_cases hlR : R' ≤ l
      · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
          (hR l ((le_max_left _ _).trans hlR))
      · replace hlR := not_le.1 hlR
        have h1 : c₀ ≤ 1 / l :=
          (min_le_right _ _).trans (one_div_le_one_div_of_le hl hlR.le)
        calc ENNReal.ofReal c₀
            ≤ ENNReal.ofReal (1 / l) := ENNReal.ofReal_le_ofReal h1
          _ = 1 / ENNReal.ofReal l := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hl, one_div]
          _ ≤ hE l / ENNReal.ofReal l :=
              ENNReal.div_le_div_right (hh l hl) _
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc₀0) (le_iota_gen key)

/-- **Paper II, Lemma 1.1 (i)** for `[1, ∞]`-valued `h : ℝ → ENNReal`. -/
theorem lemma_1_1_i_enn (hh : ∀ l : ℝ, 0 < l → 1 ≤ hE l) (hlim : 0 < liminfRatioENN hE) :
    0 < iota_gen hE ∧
      ∀ Λ m_phys : ℝ, 0 < Λ → ENNReal.ofReal (m_phys / Λ) < iota_gen hE →
        ∀ m : ℝ, 0 < m → massMapENN hE Λ m ≠ ENNReal.ofReal m_phys := by
  refine ⟨(iota_gen_pos_iff hh).2 hlim, ?_⟩
  intro Λ m_phys hΛ hlt m hm heq
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.2 hΛ).ne'
  have hΛtop : ENNReal.ofReal Λ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal Λ * ENNReal.ofReal (m_phys / Λ) = ENNReal.ofReal m_phys := by
    rw [← ENNReal.ofReal_mul hΛ.le, mul_div_cancel₀ _ hΛ.ne']
  have hlt' : ENNReal.ofReal m_phys < massMapENN hE Λ m := by
    calc ENNReal.ofReal m_phys
        = ENNReal.ofReal Λ * ENNReal.ofReal (m_phys / Λ) := hmul.symm
      _ < ENNReal.ofReal Λ * iota_gen hE := by
          rw [mul_comm (ENNReal.ofReal Λ), mul_comm (ENNReal.ofReal Λ)]
          exact ENNReal.mul_lt_mul_left hΛ0 hΛtop hlt
      _ ≤ ENNReal.ofReal Λ * (hE (Λ / m) / ENNReal.ofReal (Λ / m)) := by
          have := iota_gen_le (hE := hE) (div_pos hΛ hm)
          gcongr
      _ = massMapENN hE Λ m := (massMapENN_eq hΛ hm).symm
  exact hlt'.ne' heq

/-- `liminf_{λ→∞} h(λ)/λ = 0` in `ENNReal` gives arbitrarily large `λ` with `h(λ)/λ < y`. -/
lemma frequently_lt_of_liminfRatioENN_eq_zero (hlim : liminfRatioENN hE = 0)
    {y : ENNReal} (hy : 0 < y) :
    ∃ᶠ l in atTop, hE l / ENNReal.ofReal l < y := by
  have hle : liminfRatioENN hE ≤ 0 := hlim.le
  unfold liminfRatioENN at hle
  rw [liminf_le_iff (by isBoundedDefault) (by isBoundedDefault)] at hle
  exact hle y hy

/-- If `h : ℝ → ENNReal` is continuous on `(0, ∞)`, then `l ↦ h l / ENNReal.ofReal l` is
continuous on `(0, ∞)` (even at points where `h l = ⊤`). -/
lemma continuousOn_ratioENN (hc : ContinuousOn hE (Ioi 0)) :
    ContinuousOn (fun l : ℝ => hE l / ENNReal.ofReal l) (Ioi 0) := by
  intro l hl
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have hltop : ENNReal.ofReal l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : ContinuousWithinAt (fun x : ℝ => (ENNReal.ofReal x)⁻¹) (Ioi 0) l := by
    have hcont : ContinuousAt (fun x : ℝ => ENNReal.ofReal x⁻¹) l :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.inv₀ hl.ne')
    have heq : (fun x : ℝ => (ENNReal.ofReal x)⁻¹) =ᶠ[𝓝[Ioi 0] l] (fun x : ℝ => ENNReal.ofReal x⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (ENNReal.ofReal_inv_of_pos hx).symm
    have hval : (ENNReal.ofReal l)⁻¹ = ENNReal.ofReal l⁻¹ := (ENNReal.ofReal_inv_of_pos hl).symm
    rw [ContinuousWithinAt, hval]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hmul : ContinuousWithinAt (fun x : ℝ => hE x * (ENNReal.ofReal x)⁻¹) (Ioi 0) l :=
    ENNReal.Tendsto.mul (hc l hl) (Or.inr (ENNReal.inv_ne_top.2 hl0)) hinv
      (Or.inl (ENNReal.inv_ne_zero.2 hltop))
  simpa only [div_eq_mul_inv] using hmul

/-- **Paper II, Lemma 1.1 (ii)** for continuous `[1, ∞]`-valued `h : ℝ → ENNReal`
(for the usual order topology of `[1, ∞]`). -/
theorem lemma_1_1_ii_enn (hh : ∀ l : ℝ, 0 < l → 1 ≤ hE l) (hc : ContinuousOn hE (Ioi 0))
    (hlim : liminfRatioENN hE = 0) :
    ∀ Λ m_phys : ℝ, 0 < Λ → 0 < m_phys →
      ∃ m : ℝ, 0 < m ∧ massMapENN hE Λ m = ENNReal.ofReal m_phys := by
  intro Λ m_phys hΛ hmp
  set y : ℝ := m_phys / Λ
  have hy0 : 0 < y := div_pos hmp hΛ
  set yE : ENNReal := ENNReal.ofReal y
  have hyE0 : 0 < yE := ENNReal.ofReal_pos.2 hy0
  set l1 : ℝ := 1 / (y + 1)
  have hl10 : 0 < l1 := by positivity
  have hg1 : yE ≤ hE l1 / ENNReal.ofReal l1 := by
    have h1 : 1 / l1 = y + 1 := by simp only [l1]; field_simp
    calc yE ≤ ENNReal.ofReal (y + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (1 / l1) := by rw [h1]
      _ = 1 / ENNReal.ofReal l1 := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hl10, one_div]
      _ ≤ hE l1 / ENNReal.ofReal l1 := ENNReal.div_le_div_right (hh l1 hl10) _
  obtain ⟨l2, hg2, hl2⟩ :=
    ((frequently_lt_of_liminfRatioENN_eq_zero hlim hyE0).and_eventually
      (eventually_ge_atTop l1)).exists
  have hsub : Icc l1 l2 ⊆ Ioi 0 := fun l hl => lt_of_lt_of_le hl10 hl.1
  have hcont : ContinuousOn (fun l : ℝ => hE l / ENNReal.ofReal l) (Icc l1 l2) :=
    (continuousOn_ratioENN hc).mono hsub
  obtain ⟨c, hcI, hcy⟩ := intermediate_value_Icc' hl2 hcont ⟨hg2.le, hg1⟩
  have hc0 : 0 < c := lt_of_lt_of_le hl10 hcI.1
  refine ⟨Λ / c, div_pos hΛ hc0, ?_⟩
  rw [massMapENN_eq hΛ (div_pos hΛ hc0)]
  have hdiv : Λ / (Λ / c) = c := by field_simp
  dsimp only at hcy
  rw [hdiv, hcy, ← ENNReal.ofReal_mul hΛ.le, mul_div_cancel₀ _ hΛ.ne']

/-- **Paper II, Lemma 1.1 (final equivalence)** for continuous `[1, ∞]`-valued `h : ℝ → ENNReal`. -/
theorem lemma_1_1_equiv_enn (hh : ∀ l : ℝ, 0 < l → 1 ≤ hE l) (hc : ContinuousOn hE (Ioi 0)) :
    (∃ g : ℝ, 0 < g ∧
      ∀ Λ m_phys : ℝ, 0 < Λ → 0 < m_phys → m_phys / Λ < g →
        ∀ m : ℝ, 0 < m → massMapENN hE Λ m ≠ ENNReal.ofReal m_phys)
    ↔ 0 < liminfRatioENN hE := by
  constructor
  · rintro ⟨g, hg, hno⟩
    by_contra hnot
    have hzero : liminfRatioENN hE = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hnot)
    obtain ⟨m, hm, hsol⟩ := lemma_1_1_ii_enn hh hc hzero (2 / g) 1 (by positivity) one_pos
    have hlt : (1 : ℝ) / (2 / g) < g := by rw [one_div_div]; linarith
    exact hno (2 / g) 1 (by positivity) one_pos hlt m hm hsol
  · intro hlim
    obtain ⟨hι, hno⟩ := lemma_1_1_i_enn hh hlim
    obtain ⟨g, hg, hglt⟩ := exists_ofReal_pos_lt hι
    refine ⟨g, hg, fun Λ m_phys hΛ _ hlt m hm => ?_⟩
    exact hno Λ m_phys hΛ ((ENNReal.ofReal_le_ofReal hlt.le).trans_lt hglt) m hm

/-- `h(λ)/λ → ∞` in `ENNReal` implies `ι = inf_{λ>0} h(λ)/λ > 0`. -/
theorem iota_gen_pos_of_tendsto (hh : ∀ l : ℝ, 0 < l → 1 ≤ hE l)
    (htend : Tendsto (fun l : ℝ => hE l / ENNReal.ofReal l) atTop (𝓝 ⊤)) :
    0 < iota_gen hE := by
  refine (iota_gen_pos_iff hh).2 (liminfRatioENN_pos_iff.2 ⟨1, one_pos, ?_⟩)
  have hev : ∀ᶠ l in atTop, (1 : ENNReal) < hE l / ENNReal.ofReal l :=
    htend.eventually (Ioi_mem_nhds ENNReal.one_lt_top)
  exact hev.mono fun _ hl => by simpa using hl.le

/-- **Paper II, Corollary C (= Corollary 2.6)** in `ENNReal`:
if `ι > 0` then (1) no bare mass `m > 0` solves `m h(Λ/m) = m_phys` when `m_phys / Λ < ι`, and
(2) any solution `m > 0` forces `Λ ≤ m_phys / ι` (including `Λ_c = 0` when `ι = ⊤`). -/
theorem corollary_C_enn (hι : 0 < iota_gen hE) :
    (∀ Λ m_phys : ℝ, 0 < Λ → ENNReal.ofReal (m_phys / Λ) < iota_gen hE →
        ∀ m : ℝ, 0 < m → massMapENN hE Λ m ≠ ENNReal.ofReal m_phys) ∧
    (∀ Λ m_phys m : ℝ, 0 < Λ → 0 < m_phys → 0 < m →
        massMapENN hE Λ m = ENNReal.ofReal m_phys →
          ENNReal.ofReal Λ ≤ ENNReal.ofReal m_phys / iota_gen hE) := by
  constructor
  · intro Λ m_phys hΛ hlt m hm heq
    have hΛ0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.2 hΛ).ne'
    have hΛtop : ENNReal.ofReal Λ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul : ENNReal.ofReal Λ * ENNReal.ofReal (m_phys / Λ) = ENNReal.ofReal m_phys := by
      rw [← ENNReal.ofReal_mul hΛ.le, mul_div_cancel₀ _ hΛ.ne']
    have hlt' : ENNReal.ofReal m_phys < massMapENN hE Λ m := by
      calc ENNReal.ofReal m_phys
          = ENNReal.ofReal Λ * ENNReal.ofReal (m_phys / Λ) := hmul.symm
        _ < ENNReal.ofReal Λ * iota_gen hE := by
            rw [mul_comm (ENNReal.ofReal Λ), mul_comm (ENNReal.ofReal Λ)]
            exact ENNReal.mul_lt_mul_left hΛ0 hΛtop hlt
        _ ≤ ENNReal.ofReal Λ * (hE (Λ / m) / ENNReal.ofReal (Λ / m)) := by
            have := iota_gen_le (hE := hE) (div_pos hΛ hm)
            gcongr
        _ = massMapENN hE Λ m := (massMapENN_eq hΛ hm).symm
    exact hlt'.ne' heq
  · intro Λ m_phys m hΛ _ hm hsol
    rw [massMapENN_eq hΛ hm] at hsol
    have hle : ENNReal.ofReal Λ * iota_gen hE ≤ ENNReal.ofReal m_phys := by
      rw [← hsol]
      have := iota_gen_le (hE := hE) (div_pos hΛ hm)
      gcongr
    by_cases htop : iota_gen hE = ⊤
    · exfalso
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hΛ).ne'] at hle
      exact ENNReal.ofReal_ne_top (top_unique hle)
    · exact (ENNReal.le_div_iff_mul_le (Or.inl hι.ne') (Or.inl htop)).2 hle

/-- **Paper II, Remark 2.7 (vi)**: if `h : (0, ∞) → [1, ∞]` is continuous and `h(λ)/λ → ∞` as
`λ → ∞`, then `h(λ)/λ` attains its infimum `iota_gen h` on `(0, ∞)`. -/
theorem remark_2_7_vi_attained (hh : ∀ l : ℝ, 0 < l → 1 ≤ hE l)
    (hc : ContinuousOn hE (Ioi 0))
    (htend : Tendsto (fun l : ℝ => hE l / ENNReal.ofReal l) atTop (𝓝 ⊤)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ hE l₀ / ENNReal.ofReal l₀ = iota_gen hE := by
  by_cases htop : iota_gen hE = ⊤
  · refine ⟨1, one_pos, ?_⟩
    rw [htop]
    exact top_unique (htop ▸ iota_gen_le one_pos)
  · -- Pick `a < b` so that outside `[a, b]` the ratio strictly exceeds `iota_gen hE + 1`.
    set M : ENNReal := iota_gen hE + 1
    have hMtop : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨htop, ENNReal.one_ne_top⟩
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one le_add_self
    have hMreal : 0 < M.toReal := ENNReal.toReal_pos hMpos.ne' hMtop
    -- Large `b ≥ 1`: for `l ≥ b`, `hE l / ofReal l ≥ M`
    have hev : ∀ᶠ l in atTop, M < hE l / ENNReal.ofReal l :=
      htend.eventually (Ioi_mem_nhds (lt_top_iff_ne_top.2 hMtop))
    obtain ⟨B, hB⟩ := eventually_atTop.1 hev
    set b : ℝ := max B 1
    have hb1 : 1 ≤ b := le_max_right _ _
    -- Small `a ≤ 1`: for `0 < l ≤ a`, `hE l / ofReal l ≥ 1 / ofReal l ≥ M`
    set a : ℝ := min (1 / (M.toReal + 1)) 1
    have ha0 : 0 < a := lt_min (by positivity) one_pos
    have hab : a ≤ b := (min_le_right _ _).trans hb1
    have hsub : Icc a b ⊆ Ioi 0 := fun l hl => lt_of_lt_of_le ha0 hl.1
    have hcont : ContinuousOn (fun l : ℝ => hE l / ENNReal.ofReal l) (Icc a b) :=
      (continuousOn_ratioENN hc).mono hsub
    obtain ⟨l₀, hl₀I, hl₀min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hcont
    have hl₀0 : 0 < l₀ := hsub hl₀I
    refine ⟨l₀, hl₀0, le_antisymm ?_ (iota_gen_le hl₀0)⟩
    refine le_iota_gen fun l hl => ?_
    by_cases hmem : l ∈ Icc a b
    · exact hl₀min hmem
    · -- Show `hE l₀ / ofReal l₀ ≤ M ≤ hE l / ofReal l`.
      have hl₀leM : hE l₀ / ENNReal.ofReal l₀ ≤ M := by
        by_contra hgt
        replace hgt := not_le.1 hgt
        -- Then `M ≤ hE x / ofReal x` for ALL `x > 0`, contradicting `M = iota_gen hE + 1 > iota_gen hE`.
        have hall : ∀ x : ℝ, 0 < x → M ≤ hE x / ENNReal.ofReal x := by
          intro x hx
          by_cases hxm : x ∈ Icc a b
          · exact hgt.le.trans (hl₀min hxm)
          · by_cases hxa : x < a
            · have h1 : M.toReal + 1 ≤ 1 / x := by
                have hxle : x ≤ 1 / (M.toReal + 1) := hxa.le.trans (min_le_left _ _)
                rw [le_div_iff₀ hx]
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < M.toReal + 1)).1 hxle
                linarith
              calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hMtop).symm
                _ ≤ ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
                _ ≤ ENNReal.ofReal (1 / x) := ENNReal.ofReal_le_ofReal h1
                _ = 1 / ENNReal.ofReal x := by
                    rw [one_div, ENNReal.ofReal_inv_of_pos hx, one_div]
                _ ≤ hE x / ENNReal.ofReal x := ENNReal.div_le_div_right (hh x hx) _
            · have hxb : B ≤ x := by
                have : b < x := by
                  rcases not_and_or.1 hxm with h | h
                  · exact absurd (not_lt.1 hxa) h
                  · exact not_le.1 h
                exact (le_max_left _ _).trans this.le
              exact (hB x hxb).le
        have hMle : M ≤ iota_gen hE := le_iota_gen hall
        have hltM : iota_gen hE < M := by
          simpa [M] using ENNReal.lt_add_right htop one_ne_zero
        exact not_le_of_gt hltM hMle
      refine hl₀leM.trans ?_
      by_cases hla : l < a
      · have h1 : M.toReal + 1 ≤ 1 / l := by
          have hlle : l ≤ 1 / (M.toReal + 1) := hla.le.trans (min_le_left _ _)
          rw [le_div_iff₀ hl]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < M.toReal + 1)).1 hlle
          linarith
        calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hMtop).symm
          _ ≤ ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
          _ ≤ ENNReal.ofReal (1 / l) := ENNReal.ofReal_le_ofReal h1
          _ = 1 / ENNReal.ofReal l := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hl, one_div]
          _ ≤ hE l / ENNReal.ofReal l := ENNReal.div_le_div_right (hh l hl) _
      · have hlb : B ≤ l := by
          have : b < l := by
            rcases not_and_or.1 hmem with h | h
            · exact absurd (not_lt.1 hla) h
            · exact not_le.1 h
          exact (le_max_left _ _).trans this.le
        exact (hB l hlb).le

/-- Non-vacuousness witness for extended-valued Lemma 1.1 (ii): a continuous map
`(0, ∞) → [1, ∞]` that genuinely hits `⊤` on `(0, 1]` and satisfies `liminf h(λ)/λ = 0`. -/
noncomputable def witnessHTop (l : ℝ) : ENNReal :=
  if l ≤ 1 then ⊤ else ENNReal.ofReal (1 + (l - 1)⁻¹)

lemma witnessHTop_ge_one (l : ℝ) : 1 ≤ witnessHTop l := by
  unfold witnessHTop
  split_ifs with hl
  · exact le_top
  · have : 0 < l - 1 := by linarith
    have h1 : (1 : ℝ) ≤ 1 + (l - 1)⁻¹ := by linarith [inv_pos.2 this]
    simpa using ENNReal.ofReal_le_ofReal h1

lemma witnessHTop_hit_top : witnessHTop 1 = ⊤ := by
  simp [witnessHTop]

lemma continuousOn_witnessHTop : ContinuousOn witnessHTop (Ioi 0) := by
  intro l _
  rcases lt_trichotomy l 1 with hl | rfl | hl
  · have hev : ∀ᶠ x in 𝓝 l, witnessHTop x = ⊤ := by
      filter_upwards [Iio_mem_nhds hl] with x hx
      have hx' : x < 1 := mem_Iio.1 hx
      simp [witnessHTop, hx'.le]
    have hEq : witnessHTop l = ⊤ := by simp [witnessHTop, hl.le]
    rw [ContinuousWithinAt, hEq]
    exact (tendsto_const_nhds.congr' (hev.mono fun x hx => hx.symm)).mono_left nhdsWithin_le_nhds
  · rw [ContinuousWithinAt, witnessHTop_hit_top, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro b
    set δ : ℝ := 1 / ((b : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ))]
      with x hx
    unfold witnessHTop
    split_ifs with hx1
    · exact ENNReal.coe_lt_top
    · have hpos : 0 < x - 1 := by linarith
      have hlt : x - 1 < δ := by linarith [hx.2]
      have hinv : (b : ℝ) + 1 < (x - 1)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hpos]
        simpa [δ, one_div] using hlt
      calc (b : ENNReal) = ENNReal.ofReal (b : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ < ENNReal.ofReal (1 + (x - 1)⁻¹) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  · have hev : ∀ᶠ x in 𝓝 l, witnessHTop x = ENNReal.ofReal (1 + (x - 1)⁻¹) := by
      filter_upwards [Ioi_mem_nhds hl] with x hx
      have hx' : 1 < x := mem_Ioi.1 hx
      simp [witnessHTop, not_le.2 hx']
    have hcont : ContinuousAt (fun x : ℝ => ENNReal.ofReal (1 + (x - 1)⁻¹)) l := by
      have hne : l - 1 ≠ 0 := by linarith
      exact ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).inv₀ hne))
    have hEq : witnessHTop l = ENNReal.ofReal (1 + (l - 1)⁻¹) := by
      simp [witnessHTop, not_le.2 hl]
    rw [ContinuousWithinAt, hEq]
    exact (hcont.tendsto.congr' (hev.mono fun x hx => hx.symm)).mono_left nhdsWithin_le_nhds

lemma liminfRatioENN_witnessHTop : liminfRatioENN witnessHTop = 0 := by
  have htend : Tendsto (fun l : ℝ => witnessHTop l / ENNReal.ofReal l) atTop (𝓝 0) := by
    have hreal : Tendsto (fun l : ℝ => (1 + (l - 1)⁻¹) / l) atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℝ => (l - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun l : ℝ => 1 + (l - 1)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h1
      simpa using h2.div_atTop tendsto_id
    have henn : Tendsto (fun l : ℝ => ENNReal.ofReal ((1 + (l - 1)⁻¹) / l)) atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
    refine henn.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with l hl
    have hl0 : 0 < l := by linarith
    rw [ENNReal.ofReal_div_of_pos hl0]
    simp [witnessHTop, not_le.2 hl]
  exact htend.liminf_eq

end ENNRealVersion

end PauliFierzUV.PaperII
