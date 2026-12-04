import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic

/-!
# Paper II, Section 4: Fiber families with a diamagnetic inequality (`sec:framework`)

Paper II is arXiv:2610.34125. This module formalizes the abstract Hilbert-space framework of
Section 4 (`ass:AF`, Lemmas 4.2–4.5, Corollary 4.6) for arbitrary dimension `d : ℕ`, together
with the quantitative approximate-ground-state sum rule and resolvent comparison that allow
Part I to run without assuming existence of an exact ground state of `H(0)`:

* `FiberFamily`: Assumption 4.1(A)–(B) (common form domain `Qf`, Hermitian form `q₀`,
  symmetric velocity operators `V_μ : Qf →ₗ[ℂ] ℋ`, fiber quadratic form `q P ψ`, and
  diamagnetic lower bound `q P ψ ≥ E₀ ‖ψ‖²`).
* **Lemma 4.2** (`lem:qV`): `fiber_velocity_form_lower` and `fiber_velocity_sq_le`.
* **Lemma 4.3** (`lem:velocity-zero`): `groundState_velocity_zero`.
* **Quantitative approximate sum rule**: `approx_groundState_sum_rule` (valid for any normalized
  `ψ ∈ Qf` and any `s > 0`, without Assumption 4.1(C)).
* **Lemma 4.4** (`lem:sum-rule`): `groundState_sum_rule` (immediate `s → 0⁺` corollary).
* **Lemma 4.5** (`lem:shift`): `shifted_fiber_form_ge` with `shiftCoeff m τ qSq = 2mτ/(2mτ+qSq)`.
* **Corollary 4.6** (`cor:resolvent`): `resolvent_comparison_groundState` and its quantitative
  approximate-ground-state counterpart `resolvent_comparison_approx`.
-/

open scoped BigOperators ComplexOrder InnerProductSpace

namespace PauliFierzUV.PaperII.PartI

/-- Abstract fiber family satisfying Assumption 4.1(A)–(B) of Paper II (`ass:AF`). -/
structure FiberFamily (d : ℕ) (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] where
  /-- Bare mass `m > 0`. -/
  m : ℝ
  hm : 0 < m
  /-- Ground-state energy `E₀ = E(0)`. -/
  E₀ : ℝ
  /-- Common quadratic form domain `Qf = Q(H(P))`. -/
  Qf : Submodule ℂ ℋ
  /-- Sesquilinear Hermitian form of `H(0)` on `Qf` (linear in the second argument). -/
  q₀ : Qf → Qf → ℂ
  q₀_add_right : ∀ ψ χ₁ χ₂ : Qf, q₀ ψ (χ₁ + χ₂) = q₀ ψ χ₁ + q₀ ψ χ₂
  q₀_smul_right : ∀ (c : ℂ) (ψ χ : Qf), q₀ ψ (c • χ) = c * q₀ ψ χ
  q₀_conj_symm : ∀ ψ χ : Qf, starRingEnd ℂ (q₀ ψ χ) = q₀ χ ψ
  /-- Symmetric velocity operators `V_1, …, V_d` with `Qf ⊆ D(V_μ)`. -/
  V : Fin d → Qf →ₗ[ℂ] ℋ
  V_symm : ∀ (μ : Fin d) (ψ χ : Qf), ⟪(ψ : ℋ), V μ χ⟫_ℂ = ⟪V μ ψ, (χ : ℋ)⟫_ℂ
  /-- Diamagnetic lower bound: `E(P) ≥ E₀` in the sense of quadratic forms on `Qf`. -/
  diamagnetic : ∀ (P : Fin d → ℝ) (ψ : Qf),
    E₀ * ‖(ψ : ℋ)‖ ^ 2 ≤
      (q₀ ψ ψ).re - (1 / m) * (∑ μ : Fin d, P μ * (⟪(ψ : ℋ), V μ ψ⟫_ℂ).re) +
        (∑ μ : Fin d, (P μ) ^ 2) / (2 * m) * ‖(ψ : ℋ)‖ ^ 2

namespace FiberFamily

variable {d : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
variable (F : FiberFamily d ℋ)

/-- Directional velocity operator `q · V = ∑_μ q_μ V_μ`. -/
noncomputable def V_dir (q : Fin d → ℝ) (ψ : Qf F) : ℋ :=
  ∑ μ : Fin d, (q μ : ℂ) • F.V μ ψ

lemma V_dir_add (q : Fin d → ℝ) (ψ χ : F.Qf) :
    F.V_dir q (ψ + χ) = F.V_dir q ψ + F.V_dir q χ := by
  unfold V_dir
  simp [map_add, smul_add, Finset.sum_add_distrib]

lemma V_dir_smul (q : Fin d → ℝ) (c : ℂ) (ψ : F.Qf) :
    F.V_dir q (c • ψ) = c • F.V_dir q ψ := by
  unfold V_dir
  simp only [map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_comm]

lemma V_dir_symm (q : Fin d → ℝ) (ψ χ : F.Qf) :
    ⟪(ψ : ℋ), F.V_dir q χ⟫_ℂ = ⟪F.V_dir q ψ, (χ : ℋ)⟫_ℂ := by
  unfold V_dir
  simp only [inner_sum, sum_inner, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [F.V_symm μ ψ χ]

lemma inner_V_dir_self_im (q : Fin d → ℝ) (ψ : F.Qf) :
    (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).im = 0 := by
  have h : starRingEnd ℂ ⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ = ⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ := by
    rw [inner_conj_symm, F.V_dir_symm q ψ ψ]
  exact Complex.conj_eq_iff_im.1 h

lemma inner_V_dir_eq_sum (q : Fin d → ℝ) (ψ : F.Qf) :
    (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re = ∑ μ : Fin d, q μ * (⟪(ψ : ℋ), F.V μ ψ⟫_ℂ).re := by
  unfold V_dir
  simp only [inner_sum, inner_smul_right, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The shifted quadratic form `D₀(ψ) = ⟨ψ, (H(0) - E₀) ψ⟩`. -/
def D₀ (ψ : F.Qf) : ℝ :=
  (F.q₀ ψ ψ).re - F.E₀ * ‖(ψ : ℋ)‖ ^ 2

/-- The fiber quadratic form `q(P)(ψ) = ⟨ψ, H(P) ψ⟩` (Assumption 4.1(A)). -/
noncomputable def qForm (P : Fin d → ℝ) (ψ : F.Qf) : ℝ :=
  (F.q₀ ψ ψ).re - (1 / F.m) * (∑ μ : Fin d, P μ * (⟪(ψ : ℋ), F.V μ ψ⟫_ℂ).re) +
    (∑ μ : Fin d, (P μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2

lemma qForm_eq (P : Fin d → ℝ) (ψ : F.Qf) :
    F.qForm P ψ - F.E₀ * ‖(ψ : ℋ)‖ ^ 2 =
      F.D₀ ψ - (1 / F.m) * (⟪(ψ : ℋ), F.V_dir P ψ⟫_ℂ).re +
        (∑ μ : Fin d, (P μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 := by
  unfold qForm D₀
  rw [F.inner_V_dir_eq_sum P ψ]
  ring

lemma qForm_neg_eq (q : Fin d → ℝ) (ψ : F.Qf) :
    F.qForm (-q) ψ - F.E₀ * ‖(ψ : ℋ)‖ ^ 2 =
      F.D₀ ψ + (1 / F.m) * (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re +
        (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 := by
  unfold qForm D₀
  rw [F.inner_V_dir_eq_sum q ψ]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_sq]
  ring

lemma D₀_nonneg (ψ : F.Qf) : 0 ≤ F.D₀ ψ := by
  have h := F.diamagnetic 0 ψ
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at h
  unfold D₀
  linarith

lemma q₀_add_left (ψ₁ ψ₂ χ : F.Qf) : F.q₀ (ψ₁ + ψ₂) χ = F.q₀ ψ₁ χ + F.q₀ ψ₂ χ := by
  have h := F.q₀_add_right χ ψ₁ ψ₂
  have h' := congrArg (starRingEnd ℂ) h
  simpa only [map_add, F.q₀_conj_symm] using h'

lemma q₀_smul_left (c : ℂ) (ψ χ : F.Qf) : F.q₀ (c • ψ) χ = starRingEnd ℂ c * F.q₀ ψ χ := by
  have h := F.q₀_smul_right c χ ψ
  have h' := congrArg (starRingEnd ℂ) h
  simpa only [map_mul, F.q₀_conj_symm] using h'

lemma D₀_smul (c : ℂ) (ψ : F.Qf) : F.D₀ (c • ψ) = ‖c‖ ^ 2 * F.D₀ ψ := by
  unfold D₀
  rw [F.q₀_smul_left, F.q₀_smul_right]
  have hcc : starRingEnd ℂ c * (c * F.q₀ ψ ψ) = ((‖c‖ ^ 2 : ℝ) : ℂ) * F.q₀ ψ ψ := by
    rw [← mul_assoc, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq]
  rw [hcc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change ‖c‖ ^ 2 * (F.q₀ ψ ψ).re - F.E₀ * ‖c • (ψ : ℋ)‖ ^ 2 = _
  rw [norm_smul, mul_pow]
  ring

lemma D₀_add_real_smul (ψ χ : F.Qf) (s : ℝ) :
    F.D₀ (ψ + (s : ℂ) • χ) =
      F.D₀ ψ + 2 * s * ((F.q₀ ψ χ).re - F.E₀ * (⟪(ψ : ℋ), (χ : ℋ)⟫_ℂ).re) + s ^ 2 * F.D₀ χ := by
  unfold D₀
  have hq : F.q₀ (ψ + (s : ℂ) • χ) (ψ + (s : ℂ) • χ) =
      F.q₀ ψ ψ + (s : ℂ) * F.q₀ ψ χ + (s : ℂ) * F.q₀ χ ψ + ((s ^ 2 : ℝ) : ℂ) * F.q₀ χ χ := by
    rw [F.q₀_add_left, F.q₀_add_right, F.q₀_add_right, F.q₀_smul_right, F.q₀_smul_left,
      F.q₀_smul_left, F.q₀_smul_right]
    simp only [Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  have hq_re : (F.q₀ (ψ + (s : ℂ) • χ) (ψ + (s : ℂ) • χ)).re =
      (F.q₀ ψ ψ).re + 2 * s * (F.q₀ ψ χ).re + s ^ 2 * (F.q₀ χ χ).re := by
    rw [hq]
    have hsym : (F.q₀ χ ψ).re = (F.q₀ ψ χ).re := by
      rw [← F.q₀_conj_symm ψ χ, Complex.conj_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hsym]
    ring
  have hnorm : ‖((ψ + (s : ℂ) • χ : F.Qf) : ℋ)‖ ^ 2 =
      ‖(ψ : ℋ)‖ ^ 2 + 2 * s * (⟪(ψ : ℋ), (χ : ℋ)⟫_ℂ).re + s ^ 2 * ‖(χ : ℋ)‖ ^ 2 := by
    change ‖(ψ : ℋ) + (s : ℂ) • (χ : ℋ)‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ),
      inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hq_re, hnorm]
  ring

/-- Cauchy–Schwarz / triangle inequality for the positive semidefinite quadratic form `D₀`:
`D₀(ψ + s χ) ≤ (√(D₀ ψ) + s √(D₀ χ))²` for `s ≥ 0`. -/
lemma D₀_add_real_smul_le (ψ χ : F.Qf) {s : ℝ} (hs : 0 ≤ s) :
    F.D₀ (ψ + (s : ℂ) • χ) ≤ (Real.sqrt (F.D₀ ψ) + s * Real.sqrt (F.D₀ χ)) ^ 2 := by
  set b : ℝ := (F.q₀ ψ χ).re - F.E₀ * (⟪(ψ : ℋ), (χ : ℋ)⟫_ℂ).re
  have hcs : b ^ 2 ≤ F.D₀ ψ * F.D₀ χ := by
    have hquad : ∀ t : ℝ, 0 ≤ F.D₀ ψ + 2 * t * b + t ^ 2 * F.D₀ χ := fun t => by
      rw [← F.D₀_add_real_smul ψ χ t]
      exact F.D₀_nonneg _
    by_cases hχ0 : F.D₀ χ = 0
    · by_contra hgt
      have hbne : b ≠ 0 := fun hb0 => hgt (by rw [hb0, hχ0]; norm_num)
      have hbad := hquad (-(F.D₀ ψ + 1) / (2 * b))
      rw [hχ0] at hbad
      have : 2 * (-(F.D₀ ψ + 1) / (2 * b)) * b = -(F.D₀ ψ + 1) := by field_simp [hbne]
      linarith
    · have hχpos : 0 < F.D₀ χ := lt_of_le_of_ne (F.D₀_nonneg χ) (Ne.symm hχ0)
      have hmin := hquad (-b / F.D₀ χ)
      have hcalc : F.D₀ ψ + 2 * (-b / F.D₀ χ) * b + (-b / F.D₀ χ) ^ 2 * F.D₀ χ =
          (F.D₀ ψ * F.D₀ χ - b ^ 2) / F.D₀ χ := by field_simp [hχpos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hb_le : b ≤ Real.sqrt (F.D₀ ψ) * Real.sqrt (F.D₀ χ) := by
    rw [← Real.sqrt_mul (F.D₀_nonneg ψ)]
    exact Real.le_sqrt_of_sq_le hcs
  rw [F.D₀_add_real_smul ψ χ s]
  have hsq1 : Real.sqrt (F.D₀ ψ) ^ 2 = F.D₀ ψ := Real.sq_sqrt (F.D₀_nonneg ψ)
  have hsq2 : Real.sqrt (F.D₀ χ) ^ 2 = F.D₀ χ := Real.sq_sqrt (F.D₀_nonneg χ)
  nlinarith

/-! ### Lemma 4.2 (`lem:qV`): Form inequality for the velocity -/

/-- **Paper II, Lemma 4.2** (`lem:qV`, first claim):
for all `q ∈ ℝ^d`, `t > 0`, and `ψ ∈ Qf`,
`⟨ψ, (q · V / m) ψ⟩ ≥ -t⁻¹ D₀(ψ) - (t ‖q‖² / (2m)) ‖ψ‖²`. -/
theorem fiber_velocity_form_lower (q : Fin d → ℝ) {t : ℝ} (ht : 0 < t) (ψ : F.Qf) :
    -(1 / t) * F.D₀ ψ - t * (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 ≤
      (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m := by
  have hd := F.diamagnetic (fun μ => -(t * q μ)) ψ
  have h1 : ∑ μ : Fin d, -(t * q μ) * (⟪(ψ : ℋ), F.V μ ψ⟫_ℂ).re =
      -t * (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re := by
    rw [F.inner_V_dir_eq_sum q ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  have h2 : ∑ μ : Fin d, (-(t * q μ)) ^ 2 = t ^ 2 * ∑ μ : Fin d, (q μ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h1, h2] at hd
  have hge : 0 ≤ F.D₀ ψ + t * ((⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m) +
      t ^ 2 * (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 := by
    unfold D₀
    have hrew : (1 / F.m) * (-t * (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re) =
        -(t * ((⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m)) := by ring
    linarith
  have hdiv : 0 ≤ (F.D₀ ψ + t * ((⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m) +
      t ^ 2 * (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2) / t :=
    div_nonneg hge ht.le
  have hsimp : (F.D₀ ψ + t * ((⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m) +
      t ^ 2 * (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2) / t =
      (1 / t) * F.D₀ ψ + (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m +
        t * (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 := by
    field_simp [ht.ne', F.hm.ne']
  linarith

/-- **Paper II, Lemma 4.2** (`lem:qV`, second claim):
for any vector `ε ∈ ℝ^d` and `ψ ∈ Qf`,
`⟨ψ, (ε · V) ψ⟩² ≤ 2 m (∑_μ ε_μ²) ‖ψ‖² D₀(ψ)`. -/
theorem fiber_velocity_sq_le (ε : Fin d → ℝ) (ψ : F.Qf) :
    ((⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re) ^ 2 ≤
      2 * F.m * (∑ μ : Fin d, (ε μ) ^ 2) * ‖(ψ : ℋ)‖ ^ 2 * F.D₀ ψ := by
  set a : ℝ := (∑ μ : Fin d, (ε μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2
  set b : ℝ := (⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re / F.m
  set c : ℝ := F.D₀ ψ
  have hquad : ∀ τ : ℝ, 0 ≤ c + τ * b + τ ^ 2 * a := by
    intro τ
    have hd := F.diamagnetic (fun μ => -(τ * ε μ)) ψ
    have h1 : ∑ μ : Fin d, -(τ * ε μ) * (⟪(ψ : ℋ), F.V μ ψ⟫_ℂ).re =
        -τ * (⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re := by
      rw [F.inner_V_dir_eq_sum ε ψ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    have h2 : ∑ μ : Fin d, (-(τ * ε μ)) ^ 2 = τ ^ 2 * ∑ μ : Fin d, (ε μ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [h1, h2] at hd
    dsimp only [a, b, c]
    unfold D₀
    have hrew1 : (1 / F.m) * (-τ * (⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re) =
        -(τ * ((⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re / F.m)) := by ring
    have hrew2 : τ ^ 2 * (∑ μ : Fin d, (ε μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 =
        τ ^ 2 * ((∑ μ : Fin d, (ε μ) ^ 2) / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2) := by ring
    linarith
  have ha_nn : 0 ≤ a := by
    dsimp only [a]
    have hm : 0 < F.m := F.hm
    have hsum : 0 ≤ ∑ μ : Fin d, (ε μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hdisc : b ^ 2 ≤ 4 * a * c := by
    by_cases ha0 : a = 0
    · by_contra hgt
      have hbne : b ≠ 0 := fun hb0 => hgt (by rw [hb0, ha0]; norm_num)
      have hbad := hquad (-(c + 1) / b)
      rw [ha0, mul_zero, add_zero] at hbad
      have : (-(c + 1) / b) * b = -(c + 1) := div_mul_cancel₀ _ hbne
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hmin := hquad (-b / (2 * a))
      have hcalc : c + (-b / (2 * a)) * b + (-b / (2 * a)) ^ 2 * a =
          (4 * a * c - b ^ 2) / (4 * a) := by field_simp [hapos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc (sq_nonneg F.m)
  have hL : F.m ^ 2 * b ^ 2 = ((⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re) ^ 2 := by
    dsimp only [b]; field_simp [F.hm.ne']
  have hR : F.m ^ 2 * (4 * a * c) =
      2 * F.m * (∑ μ : Fin d, (ε μ) ^ 2) * ‖(ψ : ℋ)‖ ^ 2 * F.D₀ ψ := by
    dsimp only [a, c]; field_simp [F.hm.ne']; ring
  linarith

/-- Square-root form of Lemma 4.2 for a unit vector `ε` (`∑_μ ε_μ² = 1`). -/
lemma abs_fiber_velocity_le {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1) (ψ : F.Qf) :
    |(⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re| ≤ Real.sqrt (2 * F.m) * ‖(ψ : ℋ)‖ * Real.sqrt (F.D₀ ψ) := by
  have hsq := F.fiber_velocity_sq_le ε ψ
  rw [hε, mul_one] at hsq
  have hnn : 0 ≤ Real.sqrt (2 * F.m) * ‖(ψ : ℋ)‖ * Real.sqrt (F.D₀ ψ) := by
    have := F.hm; positivity
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨hnn, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [F.hm]), Real.sq_sqrt (F.D₀_nonneg ψ)]
  exact hsq

/-! ### Lemma 4.3 (`lem:velocity-zero`): The velocity has mean zero in a ground state -/

/-- **Paper II, Lemma 4.3** (`lem:velocity-zero`):
if `D₀(ψ₀) = 0`, then `⟪ψ₀, V_μ ψ₀⟫ = 0` for every `μ`. -/
theorem groundState_velocity_zero {ψ₀ : F.Qf} (hgs : F.D₀ ψ₀ = 0) (μ : Fin d) :
    ⟪(ψ₀ : ℋ), F.V μ ψ₀⟫_ℂ = 0 := by
  let eμ : Fin d → ℝ := fun ν => if ν = μ then 1 else 0
  have he_dir : F.V_dir eμ ψ₀ = F.V μ ψ₀ := by
    unfold V_dir
    simp [eμ]
  have hsq := F.fiber_velocity_sq_le eμ ψ₀
  rw [he_dir, hgs, mul_zero] at hsq
  have hre : (⟪(ψ₀ : ℋ), F.V μ ψ₀⟫_ℂ).re = 0 :=
    sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  have him : (⟪(ψ₀ : ℋ), F.V μ ψ₀⟫_ℂ).im = 0 := by
    have h := F.inner_V_dir_self_im eμ ψ₀
    rwa [he_dir] at h
  exact Complex.ext hre him

/-! ### Quantitative approximate sum rule & Lemma 4.4 (`lem:sum-rule`) -/

/-- **Quantitative approximate sum rule** (no ground-state assumption!):
for ANY normalized `ψ ∈ Qf`, any unit vector `ε`, any `χ ∈ Qf`, and any `s > 0`,
`‖⟪(ε · V) ψ, χ⟫‖ ≤ √(m/2) ((2/s + ‖χ‖) √(D₀ ψ) + (1 + 2 s ‖χ‖) √(D₀ χ))`. -/
theorem approx_groundState_sum_rule {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1)
    {ψ : F.Qf} (hψ : ‖(ψ : ℋ)‖ = 1) (χ : F.Qf) {s : ℝ} (hs : 0 < s) :
    ‖⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ‖ ≤
      Real.sqrt (F.m / 2) *
        ((2 / s + ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ ψ) +
          (1 + 2 * s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ)) := by
  -- Rotate `χ` by a unit complex phase `u` so that `⟪(ε · V) ψ, u • χ⟫ = ‖⟪(ε · V) ψ, χ⟫‖`.
  set z : ℂ := ⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ
  set u : ℂ := if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hz : z = 0
    · simp [u, hz]
    · simp only [u, hz, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (norm_pos_iff.2 hz)]
      exact div_self (norm_pos_iff.2 hz).ne'
  set χ' : F.Qf := u • χ
  have hχ'_norm : ‖(χ' : ℋ)‖ = ‖(χ : ℋ)‖ := by
    change ‖u • (χ : ℋ)‖ = ‖(χ : ℋ)‖
    rw [norm_smul, hu_norm, one_mul]
  have hχ'_D₀ : F.D₀ χ' = F.D₀ χ := by
    rw [F.D₀_smul, hu_norm, one_pow, one_mul]
  have hinner_re : (⟪F.V_dir ε ψ, (χ' : ℋ)⟫_ℂ).re = ‖z‖ := by
    change (⟪F.V_dir ε ψ, u • (χ : ℋ)⟫_ℂ).re = ‖z‖
    rw [inner_smul_right]
    by_cases hz : z = 0
    · have hz' : ⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ = 0 := hz
      simp [u, hz, hz']
    · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hz).ne'
      have hmul : u * z = (‖z‖ : ℂ) := by
        simp only [u, hz, ↓reduceIte]
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
        exact mul_div_cancel_right₀ (‖z‖ : ℂ) hnorm_ne
      rw [hmul, Complex.ofReal_re]
  -- Expand `⟪ψ + s χ', (ε · V) (ψ + s χ')⟫`
  have hexpand : (⟪((ψ + (s : ℂ) • χ' : F.Qf) : ℋ), F.V_dir ε (ψ + (s : ℂ) • χ')⟫_ℂ).re =
      (⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re + 2 * s * ‖z‖ +
        s ^ 2 * (⟪(χ' : ℋ), F.V_dir ε χ'⟫_ℂ).re := by
    change (⟪(ψ : ℋ) + (s : ℂ) • (χ' : ℋ), F.V_dir ε (ψ + (s : ℂ) • χ')⟫_ℂ).re = _
    rw [F.V_dir_add, F.V_dir_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hcross : (⟪(ψ : ℋ), F.V_dir ε χ'⟫_ℂ).re = ‖z‖ := by
      rw [F.V_dir_symm ε ψ χ', hinner_re]
    have hcross2 : (⟪(χ' : ℋ), F.V_dir ε ψ⟫_ℂ).re = ‖z‖ := by
      rw [← inner_conj_symm, Complex.conj_re, hinner_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hcross, hcross2]
    ring
  -- Bound each of the three velocity expectations via Lemma 4.2
  have hb_sum := F.abs_fiber_velocity_le hε (ψ + (s : ℂ) • χ')
  have hb_ψ := F.abs_fiber_velocity_le hε ψ
  rw [hψ, mul_one] at hb_ψ
  have hb_χ := F.abs_fiber_velocity_le hε χ'
  rw [hχ'_norm, hχ'_D₀] at hb_χ
  have hnorm_tri : ‖((ψ + (s : ℂ) • χ' : F.Qf) : ℋ)‖ ≤ 1 + s * ‖(χ : ℋ)‖ := by
    change ‖(ψ : ℋ) + (s : ℂ) • (χ' : ℋ)‖ ≤ 1 + s * ‖(χ : ℋ)‖
    calc
      ‖(ψ : ℋ) + (s : ℂ) • (χ' : ℋ)‖ ≤ ‖(ψ : ℋ)‖ + ‖(s : ℂ) • (χ' : ℋ)‖ := norm_add_le _ _
      _ = 1 + s * ‖(χ : ℋ)‖ := by
          rw [hψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hχ'_norm]
  have hD_tri : Real.sqrt (F.D₀ (ψ + (s : ℂ) • χ')) ≤
      Real.sqrt (F.D₀ ψ) + s * Real.sqrt (F.D₀ χ) := by
    have h1 := F.D₀_add_real_smul_le ψ χ' hs.le
    rw [hχ'_D₀] at h1
    exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
  have hb_sum' : |(⟪((ψ + (s : ℂ) • χ' : F.Qf) : ℋ), F.V_dir ε (ψ + (s : ℂ) • χ')⟫_ℂ).re| ≤
      Real.sqrt (2 * F.m) * (1 + s * ‖(χ : ℋ)‖) * (Real.sqrt (F.D₀ ψ) + s * Real.sqrt (F.D₀ χ)) := by
    calc
      |(⟪((ψ + (s : ℂ) • χ' : F.Qf) : ℋ), F.V_dir ε (ψ + (s : ℂ) • χ')⟫_ℂ).re|
          ≤ Real.sqrt (2 * F.m) * ‖((ψ + (s : ℂ) • χ' : F.Qf) : ℋ)‖ *
              Real.sqrt (F.D₀ (ψ + (s : ℂ) • χ')) := hb_sum
      _ ≤ Real.sqrt (2 * F.m) * (1 + s * ‖(χ : ℋ)‖) *
            (Real.sqrt (F.D₀ ψ) + s * Real.sqrt (F.D₀ χ)) := by
          have h1 : Real.sqrt (2 * F.m) * ‖((ψ + (s : ℂ) • χ' : F.Qf) : ℋ)‖ ≤
              Real.sqrt (2 * F.m) * (1 + s * ‖(χ : ℋ)‖) :=
            mul_le_mul_of_nonneg_left hnorm_tri (Real.sqrt_nonneg _)
          exact mul_le_mul h1 hD_tri (Real.sqrt_nonneg _) (by positivity)
  have h2s : 2 * s * ‖z‖ ≤
      |(⟪((ψ + (s : ℂ) • χ' : F.Qf) : ℋ), F.V_dir ε (ψ + (s : ℂ) • χ')⟫_ℂ).re| +
      |(⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re| +
      s ^ 2 * |(⟪(χ' : ℋ), F.V_dir ε χ'⟫_ℂ).re| := by
    have h1 := le_abs_self (⟪((ψ + (s : ℂ) • χ' : F.Qf) : ℋ), F.V_dir ε (ψ + (s : ℂ) • χ')⟫_ℂ).re
    have h2 := neg_le_abs (⟪(ψ : ℋ), F.V_dir ε ψ⟫_ℂ).re
    have h3 := neg_le_abs (⟪(χ' : ℋ), F.V_dir ε χ'⟫_ℂ).re
    have h4 : -(s ^ 2 * |(⟪(χ' : ℋ), F.V_dir ε χ'⟫_ℂ).re|) ≤
        s ^ 2 * (⟪(χ' : ℋ), F.V_dir ε χ'⟫_ℂ).re := by nlinarith
    linarith
  have hcomb : 2 * s * ‖z‖ ≤
      Real.sqrt (2 * F.m) *
        ((2 + s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ ψ) +
          (s + 2 * s ^ 2 * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ)) := by
    have hmul_χ : s ^ 2 * |(⟪(χ' : ℋ), F.V_dir ε χ'⟫_ℂ).re| ≤
        s ^ 2 * (Real.sqrt (2 * F.m) * ‖(χ : ℋ)‖ * Real.sqrt (F.D₀ χ)) :=
      mul_le_mul_of_nonneg_left hb_χ (sq_nonneg s)
    linarith
  have hsqrt_rel : Real.sqrt (2 * F.m) / 2 = Real.sqrt (F.m / 2) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      Real.sqrt (2 * F.m) / 2 = Real.sqrt (2 * F.m) / Real.sqrt 4 := by rw [← h2]
      _ = Real.sqrt (2 * F.m / 4) := (Real.sqrt_div (by linarith [F.hm]) 4).symm
      _ = Real.sqrt (F.m / 2) := by congr 1; ring
  have hdiv : ‖z‖ ≤ (Real.sqrt (2 * F.m) *
      ((2 + s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ ψ) +
        (s + 2 * s ^ 2 * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ))) / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrew : (Real.sqrt (2 * F.m) *
      ((2 + s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ ψ) +
        (s + 2 * s ^ 2 * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ))) / (2 * s) =
      Real.sqrt (F.m / 2) *
        ((2 / s + ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ ψ) +
          (1 + 2 * s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ)) := by
    rw [← hsqrt_rel]
    field_simp [hs.ne']
  linarith

/-- **Paper II, Lemma 4.4** (`lem:sum-rule`):
for a normalized ground state `ψ₀` (`D₀(ψ₀) = 0`), any unit vector `ε`, and any `χ ∈ Qf`,
`‖⟪(ε · V) ψ₀, χ⟫‖² ≤ (m / 2) D₀(χ)`. -/
theorem groundState_sum_rule {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1)
    {ψ₀ : F.Qf} (hψ₀ : ‖(ψ₀ : ℋ)‖ = 1) (hgs : F.D₀ ψ₀ = 0) (χ : F.Qf) :
    ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ ^ 2 ≤ (F.m / 2) * F.D₀ χ := by
  have hle_all : ∀ s : ℝ, 0 < s →
      ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ ≤
        Real.sqrt (F.m / 2) * (1 + 2 * s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ) := by
    intro s hs
    have h := F.approx_groundState_sum_rule hε hψ₀ χ hs
    rw [hgs, Real.sqrt_zero, mul_zero, zero_add] at h
    linarith
  have hle : ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ ≤ Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ) := by
    by_contra hgt
    have hdiff : 0 < ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ - Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ) := by
      linarith
    set C : ℝ := 2 * Real.sqrt (F.m / 2) * ‖(χ : ℋ)‖ * Real.sqrt (F.D₀ χ)
    have hC_nn : 0 ≤ C := by positivity
    set s : ℝ := (‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ - Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ)) /
      (2 * (C + 1))
    have hs : 0 < s := by positivity
    have hb := hle_all s hs
    have hmul : s * C < (‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ - Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ)) := by
      have h1 : s * C ≤ s * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have h2 : s * (C + 1) =
          (‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ - Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ)) / 2 := by
        dsimp only [s]
        field_simp [(show C + 1 ≠ 0 by linarith)]
      linarith
    have hexp : Real.sqrt (F.m / 2) * (1 + 2 * s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ) =
        Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ) + s * C := by
      dsimp only [C]; ring
    linarith
  calc
    ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ ^ 2 ≤ (Real.sqrt (F.m / 2) * Real.sqrt (F.D₀ χ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (F.m / 2) * F.D₀ χ := by
      rw [mul_pow, Real.sq_sqrt (by linarith [F.hm]), Real.sq_sqrt (F.D₀_nonneg χ)]

/-! ### Lemma 4.5 (`lem:shift`): Operator inequality for shifted fibers -/

/-- The shift coefficient `t_τ(q) = 2 m τ / (2 m τ + ‖q‖²)` of Paper II, Lemma 4.5. -/
noncomputable def shiftCoeff (m τ qSq : ℝ) : ℝ :=
  2 * m * τ / (2 * m * τ + qSq)

lemma shiftCoeff_pos {m τ qSq : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hq : 0 ≤ qSq) :
    0 < shiftCoeff m τ qSq := by
  unfold shiftCoeff
  positivity

lemma inv_shiftCoeff {m τ qSq : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    (shiftCoeff m τ qSq)⁻¹ = 1 + qSq / (2 * m * τ) := by
  unfold shiftCoeff
  rw [inv_div]
  field_simp [hm.ne', hτ.ne']

/-- **Paper II, Lemma 4.5** (`lem:shift`):
for all `q ∈ ℝ^d`, `τ > 0`, and `ψ ∈ Qf`,
`t_τ(q) D₀(ψ) ≤ ⟨ψ, (H(-q) - E₀ + τ) ψ⟩`. -/
theorem shifted_fiber_form_ge (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) (ψ : F.Qf) :
    shiftCoeff F.m τ (∑ μ : Fin d, (q μ) ^ 2) * F.D₀ ψ ≤
      F.qForm (-q) ψ - F.E₀ * ‖(ψ : ℋ)‖ ^ 2 + τ * ‖(ψ : ℋ)‖ ^ 2 := by
  set qSq : ℝ := ∑ μ : Fin d, (q μ) ^ 2
  have hqSq_nn : 0 ≤ qSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [F.qForm_neg_eq q ψ]
  by_cases hq0 : qSq = 0
  · have hq_zero : ∀ μ : Fin d, q μ = 0 := fun μ => by
      have hle : (q μ) ^ 2 ≤ qSq :=
        Finset.single_le_sum (fun ν _ => sq_nonneg (q ν)) (Finset.mem_univ μ)
      exact sq_eq_zero_iff.1 (le_antisymm (hq0 ▸ hle) (sq_nonneg _))
    have hv0 : F.V_dir q ψ = 0 := by
      unfold V_dir
      simp [hq_zero]
    have hcoeff : shiftCoeff F.m τ qSq = 1 := by
      unfold shiftCoeff
      rw [hq0, add_zero]
      exact div_self (by positivity [F.hm])
    change shiftCoeff F.m τ qSq * F.D₀ ψ ≤
      F.D₀ ψ + (1 / F.m) * (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re +
        qSq / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 + τ * ‖(ψ : ℋ)‖ ^ 2
    rw [hcoeff, one_mul, hv0, inner_zero_right, Complex.zero_re, mul_zero, add_zero,
      hq0, zero_div, zero_mul, add_zero]
    have : 0 ≤ τ * ‖(ψ : ℋ)‖ ^ 2 := by positivity
    linarith
  · have hqSq_pos : 0 < qSq := lt_of_le_of_ne hqSq_nn (Ne.symm hq0)
    set t : ℝ := 1 + 2 * F.m * τ / qSq
    have ht_pos : 0 < t := by
      have hm := F.hm; positivity
    have hlow := F.fiber_velocity_form_lower q ht_pos ψ
    have hconst : (1 - t) * qSq / (2 * F.m) + τ = 0 := by
      dsimp only [t]
      field_simp [F.hm.ne', hqSq_pos.ne']
      ring
    have hcoef : 1 - 1 / t = shiftCoeff F.m τ qSq := by
      have ht_eq : t = (qSq + 2 * F.m * τ) / qSq := by
        dsimp only [t]; field_simp [hqSq_pos.ne']
      have hden : qSq + 2 * F.m * τ ≠ 0 := by linarith [mul_pos F.hm hτ]
      rw [ht_eq, one_div_div]
      unfold shiftCoeff
      have hden2 : 2 * F.m * τ + qSq ≠ 0 := by linarith [mul_pos F.hm hτ]
      field_simp [hden, hden2]
      ring
    have hrew : (1 / F.m) * (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re =
        (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re / F.m := by ring
    have hstep : (1 - 1 / t) * F.D₀ ψ + ((1 - t) * qSq / (2 * F.m) + τ) * ‖(ψ : ℋ)‖ ^ 2 ≤
        F.D₀ ψ + (1 / F.m) * (⟪(ψ : ℋ), F.V_dir q ψ⟫_ℂ).re +
          qSq / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 + τ * ‖(ψ : ℋ)‖ ^ 2 := by
      have : (1 - t) * qSq / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 =
          qSq / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 - t * qSq / (2 * F.m) * ‖(ψ : ℋ)‖ ^ 2 := by ring
      linarith
    rw [hconst, zero_mul, add_zero, hcoef] at hstep
    exact hstep

/-! ### Corollary 4.6 (`cor:resolvent`): Exact and approximate resolvent comparison -/

/-- **Paper II, Corollary 4.6** (`cor:resolvent`, exact ground state):
for a normalized ground state `ψ₀` (`D₀(ψ₀) = 0`), unit vector `ε`, `q ∈ ℝ^d`, `τ > 0`, and
`χ = A⁻¹ φ_ε ∈ Qf` satisfying `⟨χ, A χ⟩ = Re ⟪φ_ε, χ⟫` and `τ ‖χ‖² ≤ Re ⟪φ_ε, χ⟫`
(where `A = H(-q) - E₀ + τ`), one has
`Re ⟪φ_ε, χ⟫ ≤ (m/2) (1 + ‖q‖² / (2mτ))` and `‖χ‖² ≤ τ⁻¹ Re ⟪φ_ε, χ⟫`. -/
theorem resolvent_comparison_groundState {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1)
    {ψ₀ : F.Qf} (hψ₀ : ‖(ψ₀ : ℋ)‖ = 1) (hgs : F.D₀ ψ₀ = 0)
    (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) (χ : F.Qf)
    (hform : F.qForm (-q) χ - F.E₀ * ‖(χ : ℋ)‖ ^ 2 + τ * ‖(χ : ℋ)‖ ^ 2 =
      (⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ).re)
    (hnorm : τ * ‖(χ : ℋ)‖ ^ 2 ≤ (⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ).re) :
    (⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ).re ≤ (F.m / 2) * (1 + (∑ μ : Fin d, (q μ) ^ 2) / (2 * F.m * τ)) ∧
    ‖(χ : ℋ)‖ ^ 2 ≤ (1 / τ) * (⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ).re := by
  set a : ℝ := (⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ).re
  set qSq : ℝ := ∑ μ : Fin d, (q μ) ^ 2
  have hqSq_nn : 0 ≤ qSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht_pos : 0 < shiftCoeff F.m τ qSq := shiftCoeff_pos F.hm hτ hqSq_nn
  have ha_nn : 0 ≤ a := le_trans (by positivity) hnorm
  have hshift := F.shifted_fiber_form_ge q hτ χ
  rw [hform] at hshift
  have hsum := F.groundState_sum_rule hε hψ₀ hgs χ
  have ha_sq : a ^ 2 ≤ (F.m / (2 * shiftCoeff F.m τ qSq)) * a := by
    have hre_le : a ^ 2 ≤ ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ ^ 2 := by
      have : |a| ≤ ‖⟪F.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ‖ := Complex.abs_re_le_norm _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hD_le : F.D₀ χ ≤ a / shiftCoeff F.m τ qSq := by
      rwa [le_div_iff₀ ht_pos, mul_comm]
    have hmul : (F.m / 2) * F.D₀ χ ≤ (F.m / (2 * shiftCoeff F.m τ qSq)) * a := by
      have := mul_le_mul_of_nonneg_left hD_le (show 0 ≤ F.m / 2 by linarith [F.hm])
      have heq : F.m / 2 * (a / shiftCoeff F.m τ qSq) =
          F.m / (2 * shiftCoeff F.m τ qSq) * a := by ring
      linarith
    exact hre_le.trans (hsum.trans hmul)
  have hfirst : a ≤ (F.m / 2) * (1 + qSq / (2 * F.m * τ)) := by
    have hrew : F.m / (2 * shiftCoeff F.m τ qSq) =
        (F.m / 2) * (1 + qSq / (2 * F.m * τ)) := by
      rw [show F.m / (2 * shiftCoeff F.m τ qSq) = (F.m / 2) * (shiftCoeff F.m τ qSq)⁻¹ by ring,
        inv_shiftCoeff F.hm hτ]
    rw [hrew] at ha_sq
    by_cases ha0 : a = 0
    · rw [ha0]; have hm := F.hm; positivity
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      nlinarith
  have hsecond : ‖(χ : ℋ)‖ ^ 2 ≤ (1 / τ) * a := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ, mul_comm]
    exact hnorm
  exact ⟨hfirst, hsecond⟩

/-- Elementary quadratic-root bound: if `x ≥ 0`, `c₁ ≥ 0`, `c₂ ≥ 0`, and `x ≤ c₁ + c₂ √x`,
then `√x ≤ c₂ + √c₁`. -/
lemma sqrt_le_of_le_add_mul_sqrt {x c₁ c₂ : ℝ} (hx : 0 ≤ x) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : x ≤ c₁ + c₂ * Real.sqrt x) : Real.sqrt x ≤ c₂ + Real.sqrt c₁ := by
  by_contra hgt
  have hlt : c₂ + Real.sqrt c₁ < Real.sqrt x := not_le.1 hgt
  have hpos : 0 < Real.sqrt x := lt_of_le_of_lt (by positivity) hlt
  have hsq : (c₂ + Real.sqrt c₁) * Real.sqrt x < x := by
    calc
      (c₂ + Real.sqrt c₁) * Real.sqrt x < Real.sqrt x * Real.sqrt x :=
        mul_lt_mul_of_pos_right hlt hpos
      _ = x := Real.mul_self_sqrt hx
  have h1 : c₁ ≤ Real.sqrt c₁ * Real.sqrt x := by
    calc
      c₁ = Real.sqrt c₁ * Real.sqrt c₁ := (Real.mul_self_sqrt hc₁).symm
      _ ≤ Real.sqrt c₁ * Real.sqrt x := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- **Quantitative approximate-ground-state resolvent comparison** (no Assumption 4.1(C)!):
for ANY normalized `ψ ∈ Qf` with `η := D₀(ψ)`, unit vector `ε`, `q ∈ ℝ^d`, `τ > 0`,
`χ ∈ Qf` satisfying `⟨χ, A χ⟩ = ‖⟪φ_ε, χ⟫‖ = Re ⟪φ_ε, χ⟫` and `τ ‖χ‖² ≤ Re ⟪φ_ε, χ⟫`,
and any `s > 0` small enough that `γ := √(2m) s / √(τ t_τ(q)) < 1`, one has
`√a ≤ (B + δ₂) / (1 - γ) + √(δ₁ / (1 - γ))`, where `B = √((m/2)(1 + ‖q‖²/(2mτ)))` and
`δ₁, δ₂ = O(√η / s, √η)`. -/
theorem resolvent_comparison_approx {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1)
    {ψ : F.Qf} (hψ : ‖(ψ : ℋ)‖ = 1)
    (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) (χ : F.Qf)
    (hform : F.qForm (-q) χ - F.E₀ * ‖(χ : ℋ)‖ ^ 2 + τ * ‖(χ : ℋ)‖ ^ 2 =
      (⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re)
    (hnorm : τ * ‖(χ : ℋ)‖ ^ 2 ≤ (⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re)
    {s : ℝ} (hs : 0 < s)
    (hγ : Real.sqrt (2 * F.m) * s / Real.sqrt (τ * shiftCoeff F.m τ (∑ μ : Fin d, (q μ) ^ 2)) < 1) :
    let qSq : ℝ := ∑ μ : Fin d, (q μ) ^ 2
    let t_q : ℝ := shiftCoeff F.m τ qSq
    let a : ℝ := (⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re
    let B : ℝ := Real.sqrt ((F.m / 2) * (1 + qSq / (2 * F.m * τ)))
    let γ : ℝ := Real.sqrt (2 * F.m) * s / Real.sqrt (τ * t_q)
    let δ₁ : ℝ := Real.sqrt (F.m / 2) * (2 / s) * Real.sqrt (F.D₀ ψ)
    let δ₂ : ℝ := Real.sqrt (F.m / 2) * (1 / Real.sqrt τ) * Real.sqrt (F.D₀ ψ)
    Real.sqrt a ≤ (B + δ₂) / (1 - γ) + Real.sqrt (δ₁ / (1 - γ)) ∧
    ‖(χ : ℋ)‖ ^ 2 ≤ (1 / τ) * a := by
  intro qSq t_q a B γ δ₁ δ₂
  have hm := F.hm
  have hqSq_nn : 0 ≤ qSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht_pos : 0 < t_q := shiftCoeff_pos hm hτ hqSq_nn
  have ha_nn : 0 ≤ a := le_trans (by positivity) hnorm
  have h1mγ : 0 < 1 - γ := sub_pos.2 hγ
  -- Bounds on `‖χ‖` and `√(D₀ χ)` in terms of `√a`
  have hshift := F.shifted_fiber_form_ge q hτ χ
  rw [hform] at hshift
  have hD_le : F.D₀ χ ≤ a / t_q := by rwa [le_div_iff₀ ht_pos, mul_comm]
  have hsqrtD : Real.sqrt (F.D₀ χ) ≤ Real.sqrt a / Real.sqrt t_q := by
    rw [← Real.sqrt_div ha_nn]; exact Real.sqrt_le_sqrt hD_le
  have hnorm_sq : ‖(χ : ℋ)‖ ^ 2 ≤ a / τ := by rwa [le_div_iff₀ hτ, mul_comm]
  have hnorm_le : ‖(χ : ℋ)‖ ≤ Real.sqrt a / Real.sqrt τ := by
    rw [← Real.sqrt_div ha_nn]; exact Real.le_sqrt_of_sq_le hnorm_sq
  -- Apply the quantitative approximate sum rule
  have hsum := F.approx_groundState_sum_rule hε hψ χ hs
  have ha_le_norm : a ≤ ‖⟪F.V_dir ε ψ, (χ : ℋ)⟫_ℂ‖ :=
    (le_abs_self a).trans (Complex.abs_re_le_norm _)
  have hB_eq : Real.sqrt (F.m / 2) / Real.sqrt t_q = B := by
    dsimp only [B]
    rw [← Real.sqrt_div (by positivity), div_eq_mul_inv, inv_shiftCoeff hm hτ]
  have hγ_eq : Real.sqrt (F.m / 2) * (2 * s / (Real.sqrt τ * Real.sqrt t_q)) = γ := by
    dsimp only [γ]
    rw [← Real.sqrt_mul hτ.le]
    have h2 : Real.sqrt (2 * F.m) = 2 * Real.sqrt (F.m / 2) := by
      have : (2 : ℝ) * Real.sqrt (F.m / 2) = Real.sqrt 4 * Real.sqrt (F.m / 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this, ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    rw [h2]; ring
  have hquad : a ≤ δ₁ + (B + δ₂) * Real.sqrt a + γ * a := by
    have ht1 : (2 / s + ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ ψ) ≤
        (2 / s + Real.sqrt a / Real.sqrt τ) * Real.sqrt (F.D₀ ψ) := by gcongr
    have ht2 : (1 + 2 * s * ‖(χ : ℋ)‖) * Real.sqrt (F.D₀ χ) ≤
        (1 + 2 * s * (Real.sqrt a / Real.sqrt τ)) * (Real.sqrt a / Real.sqrt t_q) := by gcongr
    have hbound : a ≤ Real.sqrt (F.m / 2) *
        ((2 / s + Real.sqrt a / Real.sqrt τ) * Real.sqrt (F.D₀ ψ) +
          (1 + 2 * s * (Real.sqrt a / Real.sqrt τ)) * (Real.sqrt a / Real.sqrt t_q)) :=
      ha_le_norm.trans (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2)
        (Real.sqrt_nonneg _)))
    have hexp : Real.sqrt (F.m / 2) *
        ((2 / s + Real.sqrt a / Real.sqrt τ) * Real.sqrt (F.D₀ ψ) +
          (1 + 2 * s * (Real.sqrt a / Real.sqrt τ)) * (Real.sqrt a / Real.sqrt t_q)) =
        δ₁ + (B + δ₂) * Real.sqrt a + γ * a := by
      rw [← hB_eq, ← hγ_eq]
      dsimp only [δ₁, δ₂]
      have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_nn
      calc
        Real.sqrt (F.m / 2) *
            ((2 / s + Real.sqrt a / Real.sqrt τ) * Real.sqrt (F.D₀ ψ) +
              (1 + 2 * s * (Real.sqrt a / Real.sqrt τ)) * (Real.sqrt a / Real.sqrt t_q))
            = Real.sqrt (F.m / 2) * (2 / s) * Real.sqrt (F.D₀ ψ) +
              (Real.sqrt (F.m / 2) / Real.sqrt t_q +
                Real.sqrt (F.m / 2) * (1 / Real.sqrt τ) * Real.sqrt (F.D₀ ψ)) * Real.sqrt a +
              Real.sqrt (F.m / 2) * (2 * s / (Real.sqrt τ * Real.sqrt t_q)) *
                (Real.sqrt a * Real.sqrt a) := by ring
        _ = _ := by rw [hsqa]
    linarith
  have hsub : a ≤ δ₁ / (1 - γ) + ((B + δ₂) / (1 - γ)) * Real.sqrt a := by
    have h1 : (1 - γ) * a ≤ δ₁ + (B + δ₂) * Real.sqrt a := by linarith
    have h2 : a ≤ (δ₁ + (B + δ₂) * Real.sqrt a) / (1 - γ) := by
      rwa [le_div_iff₀ h1mγ, mul_comm]
    have h3 : (δ₁ + (B + δ₂) * Real.sqrt a) / (1 - γ) =
        δ₁ / (1 - γ) + ((B + δ₂) / (1 - γ)) * Real.sqrt a := by ring
    linarith
  have hroot := sqrt_le_of_le_add_mul_sqrt ha_nn
    (div_nonneg (by dsimp only [δ₁]; positivity) h1mγ.le)
    (div_nonneg (by dsimp only [B, δ₂]; positivity) h1mγ.le) hsub
  have hsecond : ‖(χ : ℋ)‖ ^ 2 ≤ (1 / τ) * a := by
    rw [one_div, inv_mul_eq_div]; exact hnorm_sq
  exact ⟨hroot, hsecond⟩

end FiberFamily

end PauliFierzUV.PaperII.PartI
