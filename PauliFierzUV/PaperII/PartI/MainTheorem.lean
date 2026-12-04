import PauliFierzUV.Foundations.MinimalCoupling
import PauliFierzUV.Foundations.Gaussian.PositivityDiamagnetic
import PauliFierzUV.PaperII.Model.Scaling
import PauliFierzUV.PaperII.PartI.CoreCommutator

/-!
# Paper II, Part I: Concrete Diamagnetic Inequality, Scaling, and Main Theorems

This module closes Paper II (`arXiv:2610.34125`) Section 2.2 (Theorem 2.1(ii), Lemma 2.3,
Remark 2.8) and Part I (Theorem 3.1, Theorem A = Corollaries 3.2 & 3.3, Remark 3.4(ii))
unconditionally on the concrete minimal-coupling Pauli–Fierz Hamiltonian constructed in
`PauliFierzUV.Foundations.MinimalCoupling`, with zero axioms beyond `[propext, Classical.choice, Quot.sound]`:

1. **General Fiber Diamagnetic Inequality (`fiberHamiltonian_diamagnetic`)**:
   wires `Foundations.MinimalCoupling.fiberHamiltonian` into `Foundations.Gaussian.ChernoffPF` and
   `Foundations.Gaussian.PositivityDiamagnetic.fiber_diamagnetic_inequality` via the momentum-reflection
   conjugation `reflectionConj d`, proving `infSpectrum (fiberHamiltonian data c e κ hc hκ 0) ≤
   infSpectrum (fiberHamiltonian data c e κ hc hκ P)` for all `d, data, c > 0, κ > 0, e ∈ ℝ, P ∈ ℝ^d`,
   and consequently `infSpectrum (fullHamiltonian data c e κ hc hκ) =
   infSpectrum (fiberHamiltonian data c e κ hc hκ 0)`.
2. **Concrete 3D Sharp-Cutoff Pauli–Fierz Model (`pfSharpCutoffData`, `pfFiberHamiltonian`,
   `pfFullHamiltonian`, `pfFiberEnergy`)**:
   instantiates `MinimalCoupling` with the sharp cutoff `1_{|k| ≤ Λ} (2π)^{-3/2}`, proves exact
   identification with `PaperII.PartI.pfCouplingVec`, `pfVelocity`, `pfFiberFormOnHf`, and `pfFinCore`,
   constructs `pfRealFiberSystem : RealFiberSystem 3 Fock3`, and verifies `O(3)` invariance,
   charge-sign invariance `Γ(-1)`, dilation scaling (`lem:scaling`), polarization-frame equivalence
   (`polEquiv`), and physical ↔ computational unit conversions (`paperII_unit_conversions`).
3. **Unconditional Part I Main Theorems**:
   discharges `paperII_theorem_3_1`, `paperII_theorem_3_1_strict`, `paperII_corollary_3_2`,
   `paperII_corollary_3_3`, and `paperII_remark_3_4_ii` directly via
   `PaperII.PartI.CoreCommutator.partI_all_corollaries_of_pf_core` without assuming ground-state
   existence or uniqueness.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal Matrix

namespace PauliFierzUV.PaperII.PartI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperII

/-! ### 1. General Fiber Diamagnetic Inequality via Chernoff Product & Q-Space Positivity -/

section FiberDiamagnetic

lemma exists_countable_real_hilbertBasis.{u} {ℌ : Type u} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] [TopologicalSpace.SeparableSpace ℌ]
    (J : Conjugation ℌ) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ ℌ),
      ∀ i : ι, J.toEquiv (b i) = b i := by
  classical
  let _ : InnerProductSpace ℝ ℌ := InnerProductSpace.complexToReal
  let R : Submodule ℝ ℌ :=
    { carrier := {x : ℌ | J.toEquiv x = x}
      add_mem' := fun {x y} hx hy => by change J.toEquiv (x + y) = x + y; rw [map_add, hx, hy]
      zero_mem' := by change J.toEquiv 0 = 0; exact map_zero _
      smul_mem' := fun r {x} hx => by
        change J.toEquiv (r • x) = r • x
        have h1 : (r : ℝ) • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
        rw [h1, map_smulₛₗ, Complex.conj_ofReal, hx] }
  have hR_closed : IsClosed (R : Set ℌ) :=
    isClosed_eq J.toEquiv.continuous continuous_id
  have : CompleteSpace R := hR_closed.completeSpace_coe
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℝ R
  have horth : Orthonormal ℂ (fun i : ι => ((e i : R) : ℌ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hre : ⟪((e i : R) : ℌ), ((e j : R) : ℌ)⟫_ℂ = ((⟪e i, e j⟫_ℝ : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ ⟪((e i : R) : ℌ), ((e j : R) : ℌ)⟫_ℂ =
          ⟪((e i : R) : ℌ), ((e j : R) : ℌ)⟫_ℂ := by
        rw [inner_conj_symm, ← J.inner_map_map ((e j : R) : ℌ) ((e i : R) : ℌ), (e i).2, (e j).2]
      exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
    rw [hre, (orthonormal_iff_ite.1 e.orthonormal) i j]
    split_ifs <;> simp
  have hbot : (Submodule.span ℂ (Set.range fun i : ι => ((e i : R) : ℌ)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    let x : ℌ := ((1 / 2 : ℝ) : ℂ) • (w + J.toEquiv w)
    let y : ℌ := (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (w - J.toEquiv w)
    have hxR : x ∈ R := by
      change J.toEquiv x = x
      dsimp only [x]
      rw [map_smulₛₗ, Complex.conj_ofReal, map_add, J.involutive, add_comm]
    have hyR : y ∈ R := by
      change J.toEquiv y = y
      dsimp only [y]
      rw [map_smulₛₗ, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
        map_sub, J.involutive, ← neg_sub w (J.toEquiv w), smul_neg, ← neg_smul]
      congr 1; ring
    have hw_decomp : w = x + Complex.I • y := by
      dsimp only [x, y]
      rw [smul_smul, show Complex.I * (-Complex.I * ((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by
        push_cast
        have hI : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
        linear_combination -(1 / 2 : ℂ) * hI]
      rw [← smul_add, show (w + J.toEquiv w) + (w - J.toEquiv w) = (2 : ℂ) • w by
        rw [two_smul]; abel, smul_smul]
      norm_num
    have hwi : ∀ i : ι, ⟪((e i : R) : ℌ), w⟫_ℂ = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).mp hw ((e i : R) : ℌ) (Submodule.subset_span ⟨i, rfl⟩)
    have hxi : ∀ i : ι, ⟪e i, (⟨x, hxR⟩ : R)⟫_ℝ = 0 := fun i => by
      have h1 : ⟪((e i : R) : ℌ), x⟫_ℂ = 0 := by
        dsimp only [x]
        rw [inner_smul_right, inner_add_right, hwi i, zero_add]
        have hJ := J.inner_map_map ((e i : R) : ℌ) w
        rw [(e i).2] at hJ
        rw [hJ, ← inner_conj_symm, hwi i, map_zero, mul_zero]
      exact congrArg Complex.re h1
    have hyi : ∀ i : ι, ⟪e i, (⟨y, hyR⟩ : R)⟫_ℝ = 0 := fun i => by
      have h1 : ⟪((e i : R) : ℌ), y⟫_ℂ = 0 := by
        dsimp only [y]
        rw [inner_smul_right, inner_sub_right, hwi i, zero_sub]
        have hJ := J.inner_map_map ((e i : R) : ℌ) w
        rw [(e i).2] at hJ
        rw [hJ, ← inner_conj_symm, hwi i, map_zero, neg_zero, mul_zero]
      exact congrArg Complex.re h1
    have hx0 : x = 0 := congrArg Subtype.val (show (⟨x, hxR⟩ : R) = 0 from
      e.repr.injective (by ext i; rw [e.repr_apply_apply, hxi i]; simp))
    have hy0 : y = 0 := congrArg Subtype.val (show (⟨y, hyR⟩ : R) = 0 from
      e.repr.injective (by ext i; rw [e.repr_apply_apply, hyi i]; simp))
    rw [hw_decomp, hx0, hy0, smul_zero, add_zero]
  let b : HilbertBasis ι ℂ ℌ := HilbertBasis.mkOfOrthogonalEqBot horth hbot
  have hb_real : ∀ i : ι, J.toEquiv (b i) = b i := fun i => by
    have hcoe : b i = ((e i : R) : ℌ) := by
      simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot]
    rw [hcoe]
    exact (e i).2
  -- Separability of `ℌ` forces `ι` to be countable via disjoint balls of radius `1/2`.
  have hcount : Countable ι := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℌ
    have : Countable D := hD_count.to_subtype
    have hex : ∀ i : ι, ∃ d : D, dist (d : ℌ) (b i) < 1 / 2 := fun i => by
      obtain ⟨y, hyb, hyD⟩ := Metric.dense_iff.mp hD_dense (b i) (1 / 2) (by norm_num)
      exact ⟨⟨y, hyD⟩, by simpa [Metric.mem_ball] using hyb⟩
    choose f hf using hex
    refine Function.Injective.countable (f := f) fun i j hij => ?_
    by_contra hne
    have hdist_ij : dist (b i) (b j) = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j,
          (orthonormal_iff_ite.mp b.orthonormal) i j, ite_eq_right_iff.mpr (fun h => absurd h hne)]
        norm_num
      have h2 := Real.sqrt_sq (norm_nonneg (b i - b j))
      rw [hsq] at h2
      exact h2.symm
    have htri : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) (f i : ℌ) + dist (f i : ℌ) (b j) := dist_triangle _ _ _
        _ = dist (f i : ℌ) (b i) + dist (f j : ℌ) (b j) := by rw [dist_comm, hij]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    rw [hdist_ij] at htri
    have h1 : (Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num)] at h1
    norm_num at h1
  exact ⟨↥ι, hcount, b, hb_real⟩

/-- Elementary cubic remainder bound `‖exp(i θ) - 1 - i θ + θ² / 2‖ ≤ |θ|³` for all `θ : ℝ`. -/
private lemma norm_exp_I_mul_sub_one_sub_add_half_sq_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) + ((θ ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      |θ| ^ 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.cos t - 1 + t ^ 2 / 2 ∧ Real.cos t - 1 + t ^ 2 / 2 ≤ t ^ 3 / 6 ∧
      0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
    intro t ht
    have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s := fun s hs => by linarith [Real.sin_le hs]
    have h2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - 1 + s ^ 2 / 2 := fun s hs => by
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt (fun r => Real.cos r - 1 + r ^ 2 / 2) (u - Real.sin u) u := fun u _ => by
        have ha : HasDerivAt (fun r => Real.cos r - 1) (-Real.sin u) u :=
          (Real.hasDerivAt_cos u).sub_const 1
        have hb : HasDerivAt (fun r : ℝ => r ^ 2 / 2) u u := by
          simpa using (hasDerivAt_pow 2 u).div_const 2
        convert ha.add hb using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact h1 u (interior_subset hu).1)
      have h0 := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      simpa using h0
    have h3 : ∀ s : ℝ, 0 ≤ s → s - Real.sin s ≤ s ^ 3 / 6 := fun s hs => by
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt (fun r => r ^ 3 / 6 - (r - Real.sin r)) (Real.cos u - 1 + u ^ 2 / 2) u := fun u _ => by
        have ha : HasDerivAt (fun r : ℝ => r ^ 3 / 6) (u ^ 2 / 2) u := by
          have := (hasDerivAt_pow 3 u).div_const 6
          convert this using 1; ring
        have hb : HasDerivAt (fun r : ℝ => r - Real.sin r) (1 - Real.cos u) u :=
          (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)
        convert ha.sub hb using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact h2 u (interior_subset hu).1)
      have h0 := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Real.sin_zero, sub_self] at h0
      linarith
    have h4 : ∀ s : ℝ, 0 ≤ s → Real.cos s - 1 + s ^ 2 / 2 ≤ s ^ 3 / 6 := fun s hs => by
      have hsin_sq : ∀ u : ℝ, 0 ≤ u → u - Real.sin u ≤ u ^ 2 / 2 := fun u hu => by
        have hd : ∀ r ∈ Set.Icc (0 : ℝ) u,
            HasDerivAt (fun x => x ^ 2 / 2 - (x - Real.sin x)) (r - 1 + Real.cos r) r := fun r _ => by
          have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
            simpa using (hasDerivAt_pow 2 r).div_const 2
          have hb : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos r) r :=
            (hasDerivAt_id r).sub (Real.hasDerivAt_sin r)
          convert ha.sub hb using 1; ring
        have hnn : ∀ r : ℝ, 0 ≤ r → 0 ≤ r - 1 + Real.cos r := fun r hr => by
          have hcos : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
            have h := Real.cos_two_mul' (r / 2)
            rw [show 2 * (r / 2) = r by ring] at h
            linarith [Real.sin_sq_add_cos_sq (r / 2)]
          have hsq : Real.sin (r / 2) ^ 2 ≤ r / 2 := by
            rw [← sq_abs, sq]
            exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
              (by simpa [abs_of_nonneg (by linarith : 0 ≤ r / 2)] using Real.abs_sin_le_abs (x := r / 2))
          linarith
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hd r (interior_subset hr)).deriv]; exact hnn r (interior_subset hr).1)
        have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          Real.sin_zero, sub_self] at h0
        linarith
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt (fun r => r ^ 3 / 6 - (Real.cos r - 1 + r ^ 2 / 2))
            (u ^ 2 / 2 - (u - Real.sin u)) u := fun u _ => by
        have ha : HasDerivAt (fun r : ℝ => r ^ 3 / 6) (u ^ 2 / 2) u := by
          have := (hasDerivAt_pow 3 u).div_const 6
          convert this using 1; ring
        have hb : HasDerivAt (fun r => Real.cos r - 1 + r ^ 2 / 2) (u - Real.sin u) u := by
          have hb1 : HasDerivAt (fun r => Real.cos r - 1) (-Real.sin u) u :=
            (Real.hasDerivAt_cos u).sub_const 1
          have hb2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) u u := by
            simpa using (hasDerivAt_pow 2 u).div_const 2
          convert hb1.add hb2 using 1; ring
        exact ha.sub hb
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; linarith [hsin_sq u (interior_subset hu).1])
      have h0 := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Real.cos_zero, sub_self, add_zero] at h0
      linarith
    exact ⟨h2 t ht, h4 t ht, h1 t ht, h3 t ht⟩
  have hre_bd : |Real.cos θ - 1 + θ ^ 2 / 2| ≤ |θ| ^ 3 / 6 := by
    obtain ⟨hc0, hc1, _, _⟩ := hnonneg |θ| (abs_nonneg θ)
    rw [Real.cos_abs, sq_abs] at hc0 hc1
    rw [abs_of_nonneg hc0]
    exact hc1
  have him_bd : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
    rcases le_total 0 θ with hθ | hθ
    · obtain ⟨_, _, hs0, hs1⟩ := hnonneg θ hθ
      rw [abs_of_nonneg hθ, abs_sub_comm, abs_of_nonneg hs0]
      exact hs1
    · obtain ⟨_, _, hs0, hs1⟩ := hnonneg (-θ) (neg_nonneg.mpr hθ)
      rw [abs_of_nonpos hθ]
      rw [Real.sin_neg] at hs0 hs1
      have heq : Real.sin θ - θ = -θ - -Real.sin θ := by ring
      rw [heq, abs_of_nonneg hs0]
      exact hs1
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) +
      ((θ ^ 2 / 2 : ℝ) : ℂ)).re = Real.cos θ - 1 + θ ^ 2 / 2 := by
    rw [Complex.add_re, Complex.sub_re, Complex.sub_re, mul_comm Complex.I (θ : ℂ),
      Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.ofReal_re]
    simp
  have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) +
      ((θ ^ 2 / 2 : ℝ) : ℂ)).im = Real.sin θ - θ := by
    rw [Complex.add_im, Complex.sub_im, Complex.sub_im, mul_comm Complex.I (θ : ℂ),
      Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.ofReal_im]
    simp
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) +
      ((θ ^ 2 / 2 : ℝ) : ℂ)‖ ^ 2 ≤ (|θ| ^ 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 : (Real.cos θ - 1 + θ ^ 2 / 2) ^ 2 ≤ (|θ| ^ 3 / 6) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_bd 2
    have h2 : (Real.sin θ - θ) ^ 2 ≤ (|θ| ^ 3 / 6) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_bd 2
    nlinarith [sq_nonneg (|θ| ^ 3)]
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (abs_nonneg θ) 3)).mp hsq

/-- Norm comparison `‖WithLp.toLp 2 z‖ ≤ √d * ‖z‖` between `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ`. -/
private lemma norm_toLp_le_sqrt_mul_piNorm {d : ℕ} (z : Fin d → ℝ) :
    ‖(WithLp.toLp 2 z : Vec d)‖ ≤ Real.sqrt d * ‖z‖ := by
  have hsq : ‖(WithLp.toLp 2 z : Vec d)‖ ^ 2 ≤ (Real.sqrt d * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖z i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = (d : ℝ) * ‖z‖ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg z))).mp hsq

/-- `ChernoffFiberData` constructed from general `CouplingData d` (at `κ = 1`). -/
def chernoffDataOfCoupling {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c) :
    ChernoffFiberData d (TransversePhotonSpace d) where
  c := c
  hc := hc
  e := e
  ω := photonEnergyOp d
  hω_nonneg := photonEnergyOp_isSemiboundedBelow_zero d
  shiftU z := phaseShiftUnitary (WithLp.toLp 2 (-z))
  shiftU_zero := by
    have h0 : (WithLp.toLp 2 (-(0 : Fin d → ℝ)) : Vec d) = 0 := by ext i; simp
    rw [h0]
    exact phaseShiftUnitary_zero d
  shiftU_add z₁ z₂ x := by
    have h1 : (WithLp.toLp 2 (-(z₁ + z₂)) : Vec d) =
        WithLp.toLp 2 (-z₁) + WithLp.toLp 2 (-z₂) := by ext i; simp; ring
    rw [h1]
    exact phaseShiftUnitary_add _ _ x
  shiftU_continuous x := by
    have hcont_map : Continuous (fun z : Fin d → ℝ => (WithLp.toLp 2 (-z) : Vec d)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp continuous_neg
    exact (continuous_phaseShiftUnitary_apply x).comp hcont_map
  u μ := couplingVec data 0 μ

/-- `RealChernoffData` with respect to momentum-reflection conjugation `reflectionConj d`. -/
theorem realChernoffDataOfCoupling {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c) :
    RealChernoffData (chernoffDataOfCoupling data c e hc) (reflectionConj d) where
  ω_dom_conj x hx := by
    change MemLp (fun k : Vec d => (‖k‖ : ℂ) • ((reflectionConj d).toEquiv x).toLp k) 2 volume
    have hneg : MeasurePreserving (fun k : Vec d => -k) (volume : Measure (Vec d)) volume :=
      (LinearIsometryEquiv.neg ℝ : Vec d ≃ₗᵢ[ℝ] Vec d).measurePreserving
    have hmeas : AEStronglyMeasurable
        (fun k : Vec d => (‖k‖ : ℂ) • ((reflectionConj d).toEquiv x).toLp k) volume :=
      (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)
    have hcomp : MemLp (fun k : Vec d => (‖-k‖ : ℂ) • x.toLp (-k)) 2 volume :=
      hx.comp_measurePreserving hneg
    refine hcomp.norm.mono' hmeas ?_
    filter_upwards [reflectionConj_coeFn_ae x] with k hk
    rw [hk, norm_smul, norm_smul, norm_neg]
    have hcn : ‖vecCConj d (x.toLp (-k))‖ = ‖x.toLp (-k)‖ := by
      have hsq : ‖vecCConj d (x.toLp (-k))‖ ^ 2 = ‖x.toLp (-k)‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, vecCConj_apply, RCLike.norm_conj]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hcn]
  ω_comm_conj x := by
    apply TransversePhotonSpace.ext_ae
    have hneg : QuasiMeasurePreserving (fun k : Vec d => -k) (volume : Measure (Vec d)) volume :=
      (Measure.measurePreserving_neg (volume : Measure (Vec d))).quasiMeasurePreserving
    have hdom : (reflectionConj d).toEquiv x.1 ∈ (photonEnergyOp d).toPMap.domain := by
      change MemLp (fun k : Vec d => (‖k‖ : ℂ) • ((reflectionConj d).toEquiv x.1).toLp k) 2 volume
      have hmp : MeasurePreserving (fun k : Vec d => -k) (volume : Measure (Vec d)) volume :=
        Measure.measurePreserving_neg (volume : Measure (Vec d))
      have hmeas : AEStronglyMeasurable
          (fun k : Vec d => (‖k‖ : ℂ) • ((reflectionConj d).toEquiv x.1).toLp k) volume :=
        (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable _)
      have hcomp : MemLp (fun k : Vec d => (‖-k‖ : ℂ) • x.1.toLp (-k)) 2 volume :=
        x.2.comp_measurePreserving hmp
      refine hcomp.norm.mono' hmeas ?_
      filter_upwards [reflectionConj_coeFn_ae x.1] with k hk
      rw [hk, norm_smul, norm_smul, norm_neg]
      have hcn : ‖vecCConj d (x.1.toLp (-k))‖ = ‖x.1.toLp (-k)‖ := by
        have hsq : ‖vecCConj d (x.1.toLp (-k))‖ ^ 2 = ‖x.1.toLp (-k)‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, vecCConj_apply, RCLike.norm_conj]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hcn]
    filter_upwards [transverseMultOp_coeFn_ae d continuous_norm.measurable ⟨(reflectionConj d).toEquiv x.1, hdom⟩,
      reflectionConj_coeFn_ae x.1,
      reflectionConj_coeFn_ae ((photonEnergyOp d).toPMap x),
      hneg.ae_eq_comp (transverseMultOp_coeFn_ae d continuous_norm.measurable x)] with k h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    change (((transverseMultOp d continuous_norm.measurable).toPMap ⟨(reflectionConj d).toEquiv x.1, hdom⟩).toLp :
        Vec d → VecC d) k =
      (((reflectionConj d).toEquiv ((photonEnergyOp d).toPMap x)).toLp : Vec d → VecC d) k
    rw [h1, h2, h3]
    change (‖k‖ : ℂ) • vecCConj d (x.1.toLp (-k)) =
      vecCConj d ((((transverseMultOp d continuous_norm.measurable).toPMap x).toLp : Vec d → VecC d) (-k))
    rw [h4]
    ext i
    simp [vecCConj_apply, PiLp.smul_apply, norm_neg]
  shiftU_comm_conj z x := by
    apply TransversePhotonSpace.ext_ae
    have hneg : QuasiMeasurePreserving (fun k : Vec d => -k) (volume : Measure (Vec d)) volume :=
      (Measure.measurePreserving_neg (volume : Measure (Vec d))).quasiMeasurePreserving
    filter_upwards [phaseShiftUnitary_coeFn_ae (WithLp.toLp 2 (-z)) ((reflectionConj d).toEquiv x),
      reflectionConj_coeFn_ae x,
      reflectionConj_coeFn_ae (phaseShiftUnitary (WithLp.toLp 2 (-z)) x),
      hneg.ae_eq_comp (phaseShiftUnitary_coeFn_ae (WithLp.toLp 2 (-z)) x)] with k h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    change ((phaseShiftUnitary (WithLp.toLp 2 (-z)) ((reflectionConj d).toEquiv x)).toLp : Vec d → VecC d) k =
      (((reflectionConj d).toEquiv (phaseShiftUnitary (WithLp.toLp 2 (-z)) x)).toLp : Vec d → VecC d) k
    rw [h1, h2, h3, h4]
    ext i
    simp only [vecCConj_apply, PiLp.smul_apply, smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 1
    congr 1
    rw [Complex.conj_I, Complex.conj_ofReal, inner_neg_left, Complex.ofReal_neg]
    ring
  u_real μ := reflectionConj_couplingVec data 0 μ

/-- First-order differentiability `HasChernoffCouplingDeriv` for `chernoffDataOfCoupling`. -/
def hasChernoffCouplingDerivOfCoupling {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c) :
    (chernoffDataOfCoupling data c e hc).HasChernoffCouplingDeriv where
  ku ν μ := couplingVecK data 0 ν μ
  L_u := Real.sqrt d * ∑ μ : Fin d, ‖couplingVecOmega data 0 μ‖
  hL_u_nonneg := mul_nonneg (Real.sqrt_nonneg d) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  shiftU_u_lip μ z := by
    have hsq : ‖(chernoffDataOfCoupling data c e hc).shiftU z (couplingVec data 0 μ) -
          couplingVec data 0 μ‖ ^ 2 ≤
        (‖(WithLp.toLp 2 z : Vec d)‖ * ‖couplingVecOmega data 0 μ‖) ^ 2 := by
      set diff : TransversePhotonSpace d :=
        phaseShiftUnitary (WithLp.toLp 2 (-z)) (couplingVec data 0 μ) - couplingVec data 0 μ
      have hlp : ‖diff‖ ^ 2 = ∫ k : Vec d, ‖diff.toLp k‖ ^ 2 ∂volume := by
        have h1 : ‖diff.toLp‖ ^ 2 = (⟪diff.toLp, diff.toLp⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) diff.toLp).symm
        rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner diff.toLp diff.toLp)]
        exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      have hlp_om : ‖couplingVecOmega data 0 μ‖ ^ 2 =
          ∫ k : Vec d, ‖(couplingVecOmega data 0 μ).toLp k‖ ^ 2 ∂volume := by
        have h1 : ‖(couplingVecOmega data 0 μ).toLp‖ ^ 2 =
            (⟪(couplingVecOmega data 0 μ).toLp, (couplingVecOmega data 0 μ).toLp⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
        exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      change ‖diff‖ ^ 2 ≤ _
      rw [mul_pow, hlp, hlp_om, ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp diff.toLp).norm.integrable_sq)
        (((Lp.memLp (couplingVecOmega data 0 μ).toLp).norm.integrable_sq).const_mul _) ?_
      filter_upwards [Lp.coeFn_sub (phaseShiftUnitary (WithLp.toLp 2 (-z)) (couplingVec data 0 μ)).toLp
          (couplingVec data 0 μ).toLp,
        phaseShiftUnitary_coeFn_ae (WithLp.toLp 2 (-z)) (couplingVec data 0 μ),
        couplingVec_coeFn_ae data 0 μ, couplingVecOmega_coeFn_ae data 0 μ] with k hsub hsh hu hom
      change ‖((phaseShiftUnitary (WithLp.toLp 2 (-z)) (couplingVec data 0 μ)).toLp -
          (couplingVec data 0 μ).toLp) k‖ ^ 2 ≤ _
      rw [hsub, Pi.sub_apply, hsh, hu, hom]
      dsimp only [couplingVecOmegaFun]
      have hfac : Complex.exp (Complex.I * (⟪k, WithLp.toLp 2 (-z)⟫_ℝ : ℂ)) • couplingVecFun data 0 μ k -
            couplingVecFun data 0 μ k =
          (Complex.exp (Complex.I * (⟪k, WithLp.toLp 2 (-z)⟫_ℝ : ℂ)) - 1) • couplingVecFun data 0 μ k := by
        rw [sub_smul, one_smul]
      rw [hfac, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k),
        mul_pow, mul_pow]
      have hphase : ‖Complex.exp (Complex.I * (⟪k, WithLp.toLp 2 (-z)⟫_ℝ : ℂ)) - 1‖ ≤
          ‖(WithLp.toLp 2 z : Vec d)‖ * ‖k‖ := by
        have h1 := norm_exp_I_mul_sub_one_le (⟪k, WithLp.toLp 2 (-z)⟫_ℝ)
        have h2 : |⟪k, WithLp.toLp 2 (-z)⟫_ℝ| ≤ ‖k‖ * ‖(WithLp.toLp 2 (-z) : Vec d)‖ :=
          abs_real_inner_le_norm k _
        have h3 : ‖(WithLp.toLp 2 (-z) : Vec d)‖ = ‖(WithLp.toLp 2 z : Vec d)‖ := by
          have : (WithLp.toLp 2 (-z) : Vec d) = -(WithLp.toLp 2 z : Vec d) := by ext i; simp
          rw [this, norm_neg]
        rw [h3, mul_comm] at h2
        exact h1.trans h2
      have hphase2 := pow_le_pow_left₀ (norm_nonneg _) hphase 2
      rw [mul_pow] at hphase2
      calc ‖Complex.exp (Complex.I * (⟪k, WithLp.toLp 2 (-z)⟫_ℝ : ℂ)) - 1‖ ^ 2 * ‖couplingVecFun data 0 μ k‖ ^ 2
          ≤ (‖(WithLp.toLp 2 z : Vec d)‖ ^ 2 * ‖k‖ ^ 2) * ‖couplingVecFun data 0 μ k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hphase2 (sq_nonneg _)
        _ = ‖(WithLp.toLp 2 z : Vec d)‖ ^ 2 * (‖k‖ ^ 2 * ‖couplingVecFun data 0 μ k‖ ^ 2) := by ring
    have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
    have hsum_le : ‖couplingVecOmega data 0 μ‖ ≤ ∑ ν : Fin d, ‖couplingVecOmega data 0 ν‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ μ)
    calc ‖(chernoffDataOfCoupling data c e hc).shiftU z (couplingVec data 0 μ) - couplingVec data 0 μ‖
        ≤ ‖(WithLp.toLp 2 z : Vec d)‖ * ‖couplingVecOmega data 0 μ‖ := h1
      _ ≤ (Real.sqrt d * ‖z‖) * (∑ ν : Fin d, ‖couplingVecOmega data 0 ν‖) :=
          mul_le_mul (norm_toLp_le_sqrt_mul_piNorm z) hsum_le (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg z))
      _ = Real.sqrt d * (∑ ν : Fin d, ‖couplingVecOmega data 0 ν‖) * ‖z‖ := by ring
  shiftU_u_deriv μ w := by
    have hact : ∀ s : ℝ, (chernoffDataOfCoupling data c e hc).shiftU (s • w) (couplingVec data 0 μ) =
        couplingVec data (s • (WithLp.toLp 2 w : Vec d)) μ := fun s => by
      change phaseShiftUnitary (WithLp.toLp 2 (-(s • w))) (couplingVec data 0 μ) = _
      rw [phaseShiftUnitary_couplingVec]
      congr 1
      ext i; simp
    have hfd : HasFDerivAt (fun y : Vec d => couplingVec data y μ) (couplingVecDerivCLM data 0 μ)
        ((0 : ℝ) • (WithLp.toLp 2 w : Vec d)) := by
      simpa using hasFDerivAt_couplingVec data 0 μ
    have hline : HasDerivAt (fun s : ℝ => s • (WithLp.toLp 2 w : Vec d)) (WithLp.toLp 2 w : Vec d) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 w : Vec d)
    have hd : HasDerivAt (fun s : ℝ => couplingVec data (s • (WithLp.toLp 2 w : Vec d)) μ)
        (couplingVecDerivCLM data 0 μ (WithLp.toLp 2 w)) 0 := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
    have hd_lim := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hval : couplingVecDerivCLM data 0 μ (WithLp.toLp 2 w) =
        -Complex.I • ∑ ν : Fin d, (w ν : ℂ) • couplingVecK data 0 ν μ := by
      rw [couplingVecDerivCLM_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change ((w ν : ℝ) : ℂ) • (-Complex.I • couplingVecK data 0 ν μ) = _
      rw [smul_smul, smul_smul, mul_comm]
    rw [hval] at hd_lim
    refine hd_lim.congr' (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [zero_add, zero_smul, ← hact s]
    rfl

/-- Helper: pointwise a.e. equality for finite sums in `Lp`. -/
private lemma lp_coeFn_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Lp (VecC d) 2 (volume : Measure (Vec d))) :
    ((∑ i ∈ s, g i : Lp (VecC d) 2 volume) : Vec d → VecC d) =ᵐ[volume]
      fun k => ∑ i ∈ s, (g i : Vec d → VecC d) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k hk
    simp only [Finset.sum_empty]
    exact hk
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with k hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

/-- Characterization: every element of `ballSupportSubmodule d` vanishes a.e. outside some ball `‖k‖ ≤ R`. -/
private lemma exists_radius_of_mem_ballSupportSubmodule {d : ℕ} {h : TransversePhotonSpace d}
    (hh : h ∈ ballSupportSubmodule d) :
    ∃ R : ℕ, ∀ᵐ k ∂(volume : Measure (Vec d)), (R : ℝ) < ‖k‖ → h.toLp k = 0 := by
  refine Submodule.iSup_induction' (fun R : ℕ => LinearMap.range (ballCutOp d R).toLinearMap)
    (motive := fun f _ => ∃ R : ℕ, ∀ᵐ k ∂(volume : Measure (Vec d)), (R : ℝ) < ‖k‖ → f.toLp k = 0)
    ?_ ?_ ?_ hh
  · rintro R _ ⟨g, rfl⟩
    refine ⟨R, ?_⟩
    filter_upwards [ballCutOp_coeFn_ae d R g] with k hk hgt
    change ((ballCutOp d R g).toLp : Vec d → VecC d) k = 0
    rw [hk, Set.indicator_of_notMem (show k ∉ ballSet d R from not_le.mpr hgt)]
  · exact ⟨0, by filter_upwards [Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k hk _; exact hk⟩
  · rintro f₁ f₂ _ _ ⟨R₁, h1⟩ ⟨R₂, h2⟩
    refine ⟨max R₁ R₂, ?_⟩
    filter_upwards [Lp.coeFn_add f₁.toLp f₂.toLp, h1, h2] with k hadd hf1 hf2 hgt
    have hgt1 : (R₁ : ℝ) < ‖k‖ := lt_of_le_of_lt (by exact_mod_cast le_max_left R₁ R₂) hgt
    have hgt2 : (R₂ : ℝ) < ‖k‖ := lt_of_le_of_lt (by exact_mod_cast le_max_right R₁ R₂) hgt
    change (f₁.toLp + f₂.toLp) k = 0
    rw [hadd, Pi.add_apply, hf1 hgt1, hf2 hgt2, add_zero]

/-- Smoothness witness `SmoothChernoffVec` for every `h ∈ ballSupportSubmodule d`. -/
def smoothChernoffVecOfBallSupport {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c)
    (h : ballSupportSubmodule d) :
    (chernoffDataOfCoupling data c e hc).SmoothChernoffVec
      (hasChernoffCouplingDerivOfCoupling data c e hc) h.1 := by
  let D := chernoffDataOfCoupling data c e hc
  let hku := hasChernoffCouplingDerivOfCoupling data c e hc
  let R : ℕ := (exists_radius_of_mem_ballSupportSubmodule h.2).choose
  have hR : ∀ᵐ k ∂(volume : Measure (Vec d)), (R : ℝ) < ‖k‖ → h.1.toLp k = 0 :=
    (exists_radius_of_mem_ballSupportSubmodule h.2).choose_spec
  let kh : Fin d → TransversePhotonSpace d := fun μ =>
    (photonMomentumOp d μ).toPMap ⟨h.1, ballSupportSubmodule_le_photonMomentumOp d μ h.2⟩
  have hkh_mem : ∀ μ : Fin d, kh μ ∈ ballSupportSubmodule d := fun μ =>
    ballSupportSubmodule_invariant_photonMomentumOp d μ h.2
  let k2h : Fin d → Fin d → TransversePhotonSpace d := fun μ ν =>
    (photonMomentumOp d μ).toPMap ⟨kh ν, ballSupportSubmodule_le_photonMomentumOp d μ (hkh_mem ν)⟩
  have hkh_ae : ∀ μ : Fin d, ((kh μ).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => (k μ : ℂ) • h.1.toLp k := fun μ =>
    transverseMultOp_coeFn_ae d (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      ⟨h.1, ballSupportSubmodule_le_photonMomentumOp d μ h.2⟩
  have hk2h_ae : ∀ μ ν : Fin d, ((k2h μ ν).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => ((k μ * k ν : ℝ) : ℂ) • h.1.toLp k := fun μ ν => by
    filter_upwards [transverseMultOp_coeFn_ae d (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
        ⟨kh ν, ballSupportSubmodule_le_photonMomentumOp d μ (hkh_mem ν)⟩, hkh_ae ν] with k h1 h2
    change (((transverseMultOp d (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable).toPMap
      ⟨kh ν, ballSupportSubmodule_le_photonMomentumOp d μ (hkh_mem ν)⟩).toLp : Vec d → VecC d) k = _
    rw [h1, h2, smul_smul, Complex.ofReal_mul]
  have hsum_kh_ae : ∀ z : Fin d → ℝ,
      ((∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp : Vec d → VecC d) =ᵐ[volume]
        fun k => (⟪k, WithLp.toLp 2 z⟫_ℝ : ℂ) • h.1.toLp k := fun z => by
    have htoLp : (∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp =
        ∑ μ : Fin d, (z μ : ℂ) • (kh μ).toLp := by
      have hlin : ∀ s : Finset (Fin d), (∑ μ ∈ s, (z μ : ℂ) • kh μ).toLp =
          ∑ μ ∈ s, (z μ : ℂ) • (kh μ).toLp := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [TransversePhotonSpace.toLp_zero]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, TransversePhotonSpace.toLp_add,
            TransversePhotonSpace.toLp_smul, ih]
      exact hlin Finset.univ
    rw [htoLp]
    have hfin := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d)) (fun μ => (z μ : ℂ) • (kh μ).toLp)
    have hsm : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ μ : Fin d,
        (((z μ : ℂ) • (kh μ).toLp : Lp (VecC d) 2 volume) : Vec d → VecC d) k =
          ((z μ * k μ : ℝ) : ℂ) • h.1.toLp k := by
      rw [ae_all_iff]; intro μ
      filter_upwards [Lp.coeFn_smul (z μ : ℂ) (kh μ).toLp, hkh_ae μ] with k h1 h2
      rw [h1, Pi.smul_apply, h2, smul_smul, Complex.ofReal_mul]
    filter_upwards [hfin, hsm] with k hfk hsk
    rw [hfk]
    have heq : ∑ μ : Fin d, (((z μ : ℂ) • (kh μ).toLp : Lp (VecC d) 2 volume) : Vec d → VecC d) k =
        (∑ μ : Fin d, ((z μ * k μ : ℝ) : ℂ)) • h.1.toLp k := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun μ _ => hsk μ
    rw [heq]
    congr 1
    rw [PiLp.inner_apply]
    simp [Complex.ofReal_sum, Complex.ofReal_mul]
  have hsum_k2h_ae : ∀ w : Fin d → ℝ,
      ((∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp : Vec d → VecC d) =ᵐ[volume]
        fun k => ((⟪k, WithLp.toLp 2 w⟫_ℝ ^ 2 : ℝ) : ℂ) • h.1.toLp k := fun w => by
    have htoLp_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → TransversePhotonSpace d),
        (∑ i ∈ s, g i).toLp = ∑ i ∈ s, (g i).toLp := by
      intro ι s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [TransversePhotonSpace.toLp_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TransversePhotonSpace.toLp_add, ih]
    have houter : (∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp =
        ∑ μ : Fin d, (∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp :=
      htoLp_sum Finset.univ (fun μ => ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν)
    rw [houter]
    have hfin1 := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d))
      (fun μ => (∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp)
    have hinner : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ μ : Fin d,
        ((∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp : Vec d → VecC d) k =
          (∑ ν : Fin d, ((w μ * k μ * (w ν * k ν) : ℝ) : ℂ)) • h.1.toLp k := by
      rw [ae_all_iff]; intro μ
      have hinner_eq : (∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp =
          ∑ ν : Fin d, (((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp :=
        htoLp_sum Finset.univ (fun ν => ((w μ * w ν : ℝ) : ℂ) • k2h μ ν)
      rw [hinner_eq]
      have hfin2 := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d))
        (fun ν => (((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp)
      have hsm2 : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ ν : Fin d,
          ((((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp : Vec d → VecC d) k =
            ((w μ * k μ * (w ν * k ν) : ℝ) : ℂ) • h.1.toLp k := by
        rw [ae_all_iff]; intro ν
        filter_upwards [Lp.coeFn_smul ((w μ * w ν : ℝ) : ℂ) (k2h μ ν).toLp, hk2h_ae μ ν] with k h1 h2
        rw [TransversePhotonSpace.toLp_smul, h1, Pi.smul_apply, h2, smul_smul]
        congr 1; push_cast; ring
      filter_upwards [hfin2, hsm2] with k hfk hsk
      rw [hfk, Finset.sum_smul]
      exact Finset.sum_congr rfl fun ν _ => hsk ν
    filter_upwards [hfin1, hinner] with k hfk hin
    rw [hfk]
    have heq : ∑ μ : Fin d, ((∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν).toLp : Vec d → VecC d) k =
        (∑ μ : Fin d, ∑ ν : Fin d, ((w μ * k μ * (w ν * k ν) : ℝ) : ℂ)) • h.1.toLp k := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun μ _ => hin μ
    rw [heq]
    congr 1
    have hdot : ⟪k, WithLp.toLp 2 w⟫_ℝ = ∑ μ : Fin d, w μ * k μ := by
      rw [PiLp.inner_apply]; simp
    rw [hdot, sq, Finset.sum_mul_sum]
    push_cast
    rfl
  refine
    { hω := ballSupportSubmodule_le_photonEnergyOp d h.2
      kh := kh
      k2h := k2h
      C2_h := (d : ℝ) * (R : ℝ) ^ 2 * ‖h.1‖
      hC2_h_nonneg := by positivity
      shiftU_h_quad := fun z => ?_
      shiftU_h_deriv2 := fun w => ?_
      k_sym := fun μ => ?_ }
  · -- Quadratic bound on `U_z h - h + i ∑ z_μ kh_μ`
    set diff : TransversePhotonSpace d :=
      D.shiftU z h.1 - h.1 + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • kh μ
    have hsq : ‖diff‖ ^ 2 ≤ ((d : ℝ) * (R : ℝ) ^ 2 * ‖h.1‖ * ‖z‖ ^ 2) ^ 2 := by
      have hlp : ‖diff‖ ^ 2 = ∫ k : Vec d, ‖diff.toLp k‖ ^ 2 ∂volume := by
        have h1 : ‖diff.toLp‖ ^ 2 = (⟪diff.toLp, diff.toLp⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) diff.toLp).symm
        rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner diff.toLp diff.toLp)]
        exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      have hlph : ‖h.1‖ ^ 2 = ∫ k : Vec d, ‖h.1.toLp k‖ ^ 2 ∂volume := by
        have h1 : ‖h.1.toLp‖ ^ 2 = (⟪h.1.toLp, h.1.toLp⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) h.1.toLp).symm
        rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner h.1.toLp h.1.toLp)]
        exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      rw [show ((d : ℝ) * (R : ℝ) ^ 2 * ‖h.1‖ * ‖z‖ ^ 2) ^ 2 =
          ((d : ℝ) * (R : ℝ) ^ 2 * ‖z‖ ^ 2) ^ 2 * ‖h.1‖ ^ 2 by ring,
        hlp, hlph, ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp diff.toLp).norm.integrable_sq)
        (((Lp.memLp h.1.toLp).norm.integrable_sq).const_mul _) ?_
      filter_upwards [Lp.coeFn_add (D.shiftU z h.1 - h.1).toLp (Complex.I • ∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp,
        Lp.coeFn_sub (D.shiftU z h.1).toLp h.1.toLp,
        Lp.coeFn_smul Complex.I (∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp,
        phaseShiftUnitary_coeFn_ae (WithLp.toLp 2 (-z)) h.1,
        hsum_kh_ae z, hR] with k hadd hsub hsm hsh hkh hkR
      change ‖((D.shiftU z h.1 - h.1).toLp + (Complex.I • ∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp) k‖ ^ 2 ≤ _
      rw [hadd, Pi.add_apply]
      change ‖((D.shiftU z h.1).toLp - h.1.toLp) k + (Complex.I • (∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp) k‖ ^ 2 ≤ _
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply]
      change ‖((phaseShiftUnitary (WithLp.toLp 2 (-z)) h.1).toLp : Vec d → VecC d) k -
          h.1.toLp k + Complex.I • ((∑ μ : Fin d, (z μ : ℂ) • kh μ).toLp : Vec d → VecC d) k‖ ^ 2 ≤ _
      rw [hsh, hkh]
      by_cases hgt : (R : ℝ) < ‖k‖
      · rw [hkR hgt]; simp
      · push Not at hgt
        have hθ : ⟪k, WithLp.toLp 2 (-z)⟫_ℝ = -⟪k, WithLp.toLp 2 z⟫_ℝ := by
          have : (WithLp.toLp 2 (-z) : Vec d) = -(WithLp.toLp 2 z : Vec d) := by ext i; simp
          rw [this, inner_neg_right]
        have hfac : Complex.exp (Complex.I * (⟪k, WithLp.toLp 2 (-z)⟫_ℝ : ℂ)) • h.1.toLp k - h.1.toLp k +
              Complex.I • ((⟪k, WithLp.toLp 2 z⟫_ℝ : ℂ) • h.1.toLp k) =
            (Complex.exp (Complex.I * ((-⟪k, WithLp.toLp 2 z⟫_ℝ : ℝ) : ℂ)) - 1 -
              Complex.I * ((-⟪k, WithLp.toLp 2 z⟫_ℝ : ℝ) : ℂ)) • h.1.toLp k := by
          rw [hθ, smul_smul, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, add_smul, sub_smul, one_smul]
        rw [hfac, norm_smul, mul_pow]
        have hrem := norm_exp_I_mul_sub_one_sub_le_sq (-⟪k, WithLp.toLp 2 z⟫_ℝ)
        have hdot : (-⟪k, WithLp.toLp 2 z⟫_ℝ) ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 * ‖z‖ ^ 2 := by
          rw [neg_sq, ← sq_abs]
          calc |⟪k, WithLp.toLp 2 z⟫_ℝ| ^ 2
              ≤ (‖k‖ * ‖(WithLp.toLp 2 z : Vec d)‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k _) 2
            _ ≤ ((R : ℝ) * (Real.sqrt d * ‖z‖)) ^ 2 :=
                pow_le_pow_left₀ (by positivity)
                  (mul_le_mul hgt (norm_toLp_le_sqrt_mul_piNorm z) (norm_nonneg _) (Nat.cast_nonneg R)) 2
            _ = (d : ℝ) * (R : ℝ) ^ 2 * ‖z‖ ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        have hrem2 := pow_le_pow_left₀ (norm_nonneg _) (hrem.trans hdot) 2
        exact mul_le_mul_of_nonneg_right hrem2 (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · -- 2nd-order derivative limit along `s ↦ s • w`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun s : ℝ =>
        ‖(s ^ 2)⁻¹ • (D.shiftU (s • w) h.1 - h.1 +
            Complex.I • ∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ) -
          -(2⁻¹ : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν‖ ^ 2)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      have hdom : Tendsto (fun s : ℝ =>
          ((Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3 * ‖h.1‖) ^ 2) * s ^ 2)
          (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
        have hs : Tendsto (fun s : ℝ => s ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
          simpa using (tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).tendsto 0))
        simpa using tendsto_const_nhds.mul hs
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      set rem : TransversePhotonSpace d :=
        (s ^ 2)⁻¹ • (D.shiftU (s • w) h.1 - h.1 +
          Complex.I • ∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ) -
        -(2⁻¹ : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν
      have hlp : ‖rem‖ ^ 2 = ∫ k : Vec d, ‖rem.toLp k‖ ^ 2 ∂volume := by
        have h1 : ‖rem.toLp‖ ^ 2 = (⟪rem.toLp, rem.toLp⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) rem.toLp).symm
        rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner rem.toLp rem.toLp)]
        exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      have hlph : ‖h.1‖ ^ 2 = ∫ k : Vec d, ‖h.1.toLp k‖ ^ 2 ∂volume := by
        have h1 : ‖h.1.toLp‖ ^ 2 = (⟪h.1.toLp, h.1.toLp⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) h.1.toLp).symm
        rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner h.1.toLp h.1.toLp)]
        exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
      rw [show (Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3 * ‖h.1‖) ^ 2 * s ^ 2 =
          ((Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3) ^ 2 * s ^ 2) * ‖h.1‖ ^ 2 by ring,
        hlp, hlph, ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp rem.toLp).norm.integrable_sq)
        (((Lp.memLp h.1.toLp).norm.integrable_sq).const_mul _) ?_
      have hsm_sw : (∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ) =
          ∑ μ : Fin d, (((s • w) μ : ℝ) : ℂ) • kh μ := rfl
      let v1 : TransversePhotonSpace d :=
        D.shiftU (s • w) h.1 - h.1 + Complex.I • ∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ
      let v2 : TransversePhotonSpace d :=
        ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν
      have hrem_toLp : rem.toLp = (((s ^ 2)⁻¹ : ℝ) : ℂ) • v1.toLp - (-(2⁻¹ : ℂ)) • v2.toLp := by
        dsimp only [rem, v1, v2]
        have hsub : ∀ x y : TransversePhotonSpace d, (x - y).toLp = x.toLp - y.toLp := fun _ _ => rfl
        rw [hsub, ← Complex.coe_smul ((s ^ 2)⁻¹ : ℝ),
          TransversePhotonSpace.toLp_smul, TransversePhotonSpace.toLp_smul]
      have hv1_toLp : v1.toLp = ((D.shiftU (s • w) h.1).toLp - h.1.toLp) +
          Complex.I • (∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ).toLp := by
        dsimp only [v1]
        have hsub : ∀ x y : TransversePhotonSpace d, (x - y).toLp = x.toLp - y.toLp := fun _ _ => rfl
        rw [TransversePhotonSpace.toLp_add, hsub,
          TransversePhotonSpace.toLp_smul]
      filter_upwards [Lp.coeFn_sub ((((s ^ 2)⁻¹ : ℝ) : ℂ) • v1.toLp) ((-(2⁻¹ : ℂ)) • v2.toLp),
        Lp.coeFn_smul (((s ^ 2)⁻¹ : ℝ) : ℂ) v1.toLp,
        Lp.coeFn_smul (-(2⁻¹ : ℂ)) v2.toLp,
        Lp.coeFn_add ((D.shiftU (s • w) h.1).toLp - h.1.toLp)
            (Complex.I • (∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ).toLp),
        Lp.coeFn_sub (D.shiftU (s • w) h.1).toLp h.1.toLp,
        Lp.coeFn_smul Complex.I (∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ).toLp,
        phaseShiftUnitary_coeFn_ae (WithLp.toLp 2 (-(s • w))) h.1,
        hsum_kh_ae (s • w), hsum_k2h_ae w, hR] with k hr1 hr2 hr6 hr3 hr4 hr5 hsh hkh hk2 hkR
      rw [hrem_toLp, hr1, Pi.sub_apply, hr2, Pi.smul_apply, hr6, Pi.smul_apply, hv1_toLp,
        hr3, Pi.add_apply, hr4, Pi.sub_apply, hr5, Pi.smul_apply]
      change ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) •
          (((phaseShiftUnitary (WithLp.toLp 2 (-(s • w))) h.1).toLp : Vec d → VecC d) k - h.1.toLp k +
            Complex.I • ((∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ).toLp : Vec d → VecC d) k) -
          (-(2⁻¹ : ℂ)) • (v2.toLp : Vec d → VecC d) k‖ ^ 2 ≤ _
      rw [hsh, hsm_sw, hkh]
      dsimp only [v2]
      rw [hk2]
      rw [Complex.coe_smul ((s ^ 2)⁻¹ : ℝ)]
      by_cases hgt : (R : ℝ) < ‖k‖
      · rw [hkR hgt]; simp
      · push Not at hgt
        set θ : ℝ := -⟪k, WithLp.toLp 2 (s • w)⟫_ℝ
        have hθ_eq : ⟪k, WithLp.toLp 2 (-(s • w))⟫_ℝ = θ := by
          have : (WithLp.toLp 2 (-(s • w)) : Vec d) = -(WithLp.toLp 2 (s • w) : Vec d) := by ext i; simp
          rw [this, inner_neg_right]
        have hθ_s : θ = -s * ⟪k, WithLp.toLp 2 w⟫_ℝ := by
          have : (WithLp.toLp 2 (s • w) : Vec d) = s • (WithLp.toLp 2 w : Vec d) := by ext i; simp
          dsimp only [θ]; rw [this, inner_smul_right]; ring
        have hfac : (s ^ 2)⁻¹ • (Complex.exp (Complex.I * (⟪k, WithLp.toLp 2 (-(s • w))⟫_ℝ : ℂ)) • h.1.toLp k -
              h.1.toLp k + Complex.I • ((⟪k, WithLp.toLp 2 (s • w)⟫_ℝ : ℂ) • h.1.toLp k)) -
            (-(2⁻¹ : ℂ)) • (((⟪k, WithLp.toLp 2 w⟫_ℝ ^ 2 : ℝ) : ℂ) • h.1.toLp k) =
            ((((s ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1 -
              Complex.I * (θ : ℂ) + ((θ ^ 2 / 2 : ℝ) : ℂ))) • h.1.toLp k := by
          rw [hθ_eq, ← Complex.coe_smul (s ^ 2)⁻¹, smul_smul, smul_smul, smul_add, smul_sub,
            smul_smul, smul_smul, ← sub_smul, ← add_smul, ← sub_smul]
          congr 1
          have h1 : (⟪k, WithLp.toLp 2 (s • w)⟫_ℝ : ℂ) = -(θ : ℂ) := by
            dsimp only [θ]; push_cast; ring
          have h2 : (((s ^ 2)⁻¹ : ℝ) : ℂ) * ((θ ^ 2 / 2 : ℝ) : ℂ) =
              (2⁻¹ : ℂ) * ((⟪k, WithLp.toLp 2 w⟫_ℝ ^ 2 : ℝ) : ℂ) := by
            rw [hθ_s]; push_cast; field_simp [hs0]
          rw [h1]
          linear_combination -h2
        rw [hfac, norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg s)), mul_pow, mul_pow]
        have hcub := norm_exp_I_mul_sub_one_sub_add_half_sq_le θ
        have hθ_bd : |θ| ≤ |s| * (Real.sqrt d * (R : ℝ) * ‖w‖) := by
          rw [hθ_s, abs_mul, abs_neg]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
          calc |⟪k, WithLp.toLp 2 w⟫_ℝ| ≤ ‖k‖ * ‖(WithLp.toLp 2 w : Vec d)‖ := abs_real_inner_le_norm k _
            _ ≤ (R : ℝ) * (Real.sqrt d * ‖w‖) :=
                mul_le_mul hgt (norm_toLp_le_sqrt_mul_piNorm w) (norm_nonneg _) (Nat.cast_nonneg R)
            _ = Real.sqrt d * (R : ℝ) * ‖w‖ := by ring
        have hquot : (s ^ 2)⁻¹ * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 -
            Complex.I * (θ : ℂ) + ((θ ^ 2 / 2 : ℝ) : ℂ)‖ ≤
            (Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3) * |s| := by
          have h1 : |θ| ^ 3 ≤ |s| ^ 3 * (Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3) := by
            have := pow_le_pow_left₀ (abs_nonneg θ) hθ_bd 3
            rw [mul_pow, mul_pow, mul_pow] at this
            linarith
          calc (s ^ 2)⁻¹ * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 -
                Complex.I * (θ : ℂ) + ((θ ^ 2 / 2 : ℝ) : ℂ)‖
              ≤ (s ^ 2)⁻¹ * |θ| ^ 3 := mul_le_mul_of_nonneg_left hcub (by positivity)
            _ ≤ (s ^ 2)⁻¹ * (|s| ^ 3 * (Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (Real.sqrt d ^ 3 * (R : ℝ) ^ 3 * ‖w‖ ^ 3) * |s| := by
                rw [← sq_abs s]; field_simp [abs_ne_zero.mpr hs0]
        have hq2 := pow_le_pow_left₀ (by positivity) hquot 2
        rw [mul_pow, mul_pow, sq_abs] at hq2
        exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  · -- Diagonal symmetry `⟪ku μ μ, h⟫ = ⟪u μ, kh μ⟫`
    change ⟪(couplingVecK data 0 μ μ).toLp, h.1.toLp⟫_ℂ = ⟪(couplingVec data 0 μ).toLp, (kh μ).toLp⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [couplingVecK_coeFn_ae data 0 μ μ, couplingVec_coeFn_ae data 0 μ, hkh_ae μ]
      with k h1 h2 h3
    rw [h1, h2, h3]
    dsimp only [couplingVecKFun]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Elementary summability `∑_n (n + 1) * ‖expVec h n‖ < ∞` for every `h : ℌ`. -/
private lemma summable_nat_add_one_mul_norm_expVec {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (h : ℌ) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * ‖expVec h n‖ := by
  have hgeom : Summable fun n : ℕ => (((n : ℝ) + 1) / (2 : ℝ) ^ n) ^ 2 := by
    have h4 : Summable fun n : ℕ => (16 : ℝ) * ((1 / 2 : ℝ) ^ n) :=
      (summable_geometric_two).mul_left 16
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) h4
    have hlin : ((n : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        rcases k with _ | _ | k'
        · norm_num
        · norm_num
        · have hk : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
          push_cast at ih ⊢
          rw [pow_succ (2 : ℝ)]
          nlinarith
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ 16 * (2 : ℝ) ^ n := by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    rw [div_pow, one_div, inv_pow, div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by ring
    calc ((n : ℝ) + 1) ^ 2 ≤ 16 * (2 : ℝ) ^ n := hsq
      _ = 16 * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ 2 := by field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : Summable fun n : ℕ => (4 * ‖h‖ ^ 2) ^ n / (Nat.factorial n : ℝ) :=
    Real.summable_pow_div_factorial (4 * ‖h‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((hgeom.add hexp).mul_left (1 / 2))
  have hnorm_sq : ‖expVec h n‖ ^ 2 = (‖h‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by
    rw [expVec_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), SymHilbert.norm_symPow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul, div_eq_inv_mul]
  have ham : ((n : ℝ) + 1) * ‖expVec h n‖ =
      (((n : ℝ) + 1) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * ‖expVec h n‖) := by
    field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
  have h2sq : ((2 : ℝ) ^ n * ‖expVec h n‖) ^ 2 = (4 * ‖h‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by
    rw [mul_pow, hnorm_sq, ← pow_mul, mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_pow, mul_div_assoc]
  rw [ham]
  have hcs := sq_nonneg (((n : ℝ) + 1) / (2 : ℝ) ^ n - (2 : ℝ) ^ n * ‖expVec h n‖)
  linarith [hcs, h2sq]

/-- Sector action of `dGamma T` on `sectorIncl n (expVec h n)`. -/
private lemma dGamma_sectorIncl_expVec {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) (h : T.toPMap.domain) (n : ℕ) :
    ∃ hmem : sectorIncl n (expVec (h : ℌ) n) ∈ (dGamma T).toPMap.domain,
      (dGamma T).toPMap ⟨sectorIncl n (expVec (h : ℌ) n), hmem⟩ =
        sectorIncl n ((createExpVec (T.toPMap h) (h : ℌ)) n) := by
  have hdom : ∀ m : ℕ, sectorIncl n (expVec (h : ℌ) n) m ∈ (dGammaSector m T).toPMap.domain := fun m => by
    by_cases hm : m = n
    · subst hm; simp only [sectorIncl_apply_same]; exact (expVec_mem_dGamma T h).1 m
    · simp [sectorIncl_apply_ne hm]
  have hmem : sectorIncl n (expVec (h : ℌ) n) ∈ (dGamma T).toPMap.domain := by
    refine ⟨hdom, ?_⟩
    refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
    have hne : m ≠ n := Finset.notMem_singleton.mp hm
    have h0 : sectorIncl n (expVec (h : ℌ) n) m = 0 := sectorIncl_apply_ne hne _
    have hsub : (⟨sectorIncl n (expVec (h : ℌ) n) m, hdom m⟩ : (dGammaSector m T).toPMap.domain) = 0 :=
      Subtype.ext h0
    rw [congrArg (dGammaSector m T).toPMap hsub, (dGammaSector m T).toPMap.map_zero,
      norm_zero, zero_pow two_ne_zero]
  refine ⟨hmem, ?_⟩
  ext m
  rw [dGamma_apply]
  by_cases hm : m = n
  · subst hm
    simp only [sectorIncl_apply_same]
    have h1 := congrArg (fun ψ : FockSpace ℌ => ψ m) (dGamma_expVec T h)
    rw [dGamma_apply] at h1
    exact (congrArg (dGammaSector m T).toPMap (Subtype.ext rfl)).trans h1
  · have hsub : (⟨sectorIncl n (expVec (h : ℌ) n) m, hmem.1 m⟩ : (dGammaSector m T).toPMap.domain) = 0 :=
      Subtype.ext (sectorIncl_apply_ne hm _)
    rw [congrArg (dGammaSector m T).toPMap hsub, (dGammaSector m T).toPMap.map_zero,
      sectorIncl_apply_ne hm]

/-- Norm bound on `dGamma T (sectorIncl (m + 1) (expVec h (m + 1)))`. -/
private lemma norm_dGamma_sectorIncl_expVec_succ {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) (h : T.toPMap.domain) (m : ℕ) :
    ‖(dGamma T).toPMap ⟨sectorIncl (m + 1) (expVec (h : ℌ) (m + 1)),
        (dGamma_sectorIncl_expVec T h (m + 1)).1⟩‖ ≤
      Real.sqrt ((m : ℝ) + 1) * ‖T.toPMap h‖ * ‖expVec (h : ℌ) m‖ := by
  rw [(dGamma_sectorIncl_expVec T h (m + 1)).2, (sectorIncl (m + 1)).norm_map]
  change ‖createSector m (T.toPMap h) (expVec (h : ℌ) m)‖ ≤ _
  calc ‖createSector m (T.toPMap h) (expVec (h : ℌ) m)‖
      ≤ ‖createSector m (T.toPMap h)‖ * ‖expVec (h : ℌ) m‖ := (createSector m _).le_opNorm _
    _ ≤ (Real.sqrt ((m : ℝ) + 1) * ‖T.toPMap h‖) * ‖expVec (h : ℌ) m‖ :=
        mul_le_mul_of_nonneg_right (norm_createSector_le m (T.toPMap h)) (norm_nonneg _)

/-- Absolute summability of `n ↦ ‖fiberHamiltonian (sectorIncl n (expVec h n))‖` for `h ∈ ballSupportSubmodule d`. -/
lemma fiberHamiltonian_sectorIncl_expVec_summable {d : ℕ} (data : CouplingData d)
    (c e : ℝ) (hc : 0 < c) (P : Vec d) (h : ballSupportSubmodule d) :
    Summable fun n : ℕ =>
      ‖(fiberHamiltonian data c e 1 hc one_pos P).toPMap
        ⟨sectorIncl n (expVec h.1 n),
          (fiberHamiltonian_hasCore_ballCore data c e 1 hc one_pos P).1
            (sectorIncl_expVec_mem_finiteParticleCore (ballSupportSubmodule d) h.2 n)⟩‖ := by
  obtain ⟨C, hC_nn, hC⟩ := fiberHamiltonian_le_fiberFreeOp_unif data c e 1 hc one_pos
  have hω_mem := ballSupportSubmodule_le_photonEnergyOp d h.2
  have hk_mem : ∀ μ : Fin d, h.1 ∈ (photonMomentumOp d μ).toPMap.domain := fun μ =>
    ballSupportSubmodule_le_photonMomentumOp d μ h.2
  have hk_ball : ∀ μ : Fin d,
      (photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩ ∈ ballSupportSubmodule d := fun μ =>
    ballSupportSubmodule_invariant_photonMomentumOp d μ h.2
  have hk2_mem : ∀ μ : Fin d,
      (photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩ ∈ (photonMomentumOp d μ).toPMap.domain := fun μ =>
    ballSupportSubmodule_le_photonMomentumOp d μ (hk_ball μ)
  -- Norm bound on `‖(Pf d μ) ((Pf d μ) (sectorIncl n (expVec h n)))‖` via `[P_{f,μ}, a*(k_μ h)] = a*(k_μ² h)`.
  have hPf2_bd : ∀ (μ : Fin d) (m : ℕ),
      ‖(Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨sectorIncl (m + 1) (expVec h.1 (m + 1)),
            ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1))⟩,
          ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ
            (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1)))⟩‖ ≤
        Real.sqrt ((m : ℝ) + 1) * ‖(photonMomentumOp d μ).toPMap ⟨(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩, hk2_mem μ⟩‖ *
          ‖expVec h.1 m‖ +
        ((m : ℝ) + 1) * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ ^ 2 *
          (match m with | 0 => 0 | k + 1 => ‖expVec h.1 k‖) := fun μ m => by
    let v : TransversePhotonSpace d := (photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩
    have hPf1 : (Pf d μ).toPMap ⟨sectorIncl (m + 1) (expVec h.1 (m + 1)),
          ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1))⟩ =
        create v ⟨sectorIncl m (expVec h.1 m),
          finiteParticle_le_createDomain v (finiteParticleCore_le_finiteParticle _
            (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m))⟩ := by
      have h1 := (dGamma_sectorIncl_expVec (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ (m + 1)).2
      have hsub : (Pf d μ).toPMap ⟨sectorIncl (m + 1) (expVec h.1 (m + 1)),
            ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1))⟩ =
          (dGamma (photonMomentumOp d μ)).toPMap ⟨sectorIncl (m + 1) (expVec h.1 (m + 1)),
            (dGamma_sectorIncl_expVec (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ (m + 1)).1⟩ :=
        congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext rfl)
      rw [hsub, h1]
      ext k
      cases k with
      | zero => rw [sectorIncl_apply_ne (Nat.zero_ne_add_one m)]; rfl
      | succ j =>
        by_cases hj : j = m
        · subst hj
          rw [sectorIncl_apply_same]
          change createSector j v (expVec h.1 j) = createSector j v (sectorIncl j (expVec h.1 j) j)
          rw [sectorIncl_apply_same]
        · rw [sectorIncl_apply_ne (Nat.succ_ne_succ_iff.mpr hj)]
          change (0 : SymHilbert (j + 1) (TransversePhotonSpace d)) =
            createSector j v (sectorIncl m (expVec h.1 m) j)
          rw [sectorIncl_apply_ne hj, map_zero]
    have hcomm := commutator_dGamma_create_finiteParticleCore (photonMomentumOp d μ)
      ⟨v, hk2_mem μ⟩
      (finiteParticleCore_mono (ballSupportSubmodule_le_photonMomentumOp d μ)
        (sectorIncl_expVec_mem_finiteParticleCore (ballSupportSubmodule d) h.2 m))
    have hPf2_eq : (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨sectorIncl (m + 1) (expVec h.1 (m + 1)),
            ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1))⟩,
          ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ
            (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1)))⟩ =
        create ((photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩)
          ⟨sectorIncl m (expVec h.1 m),
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _
              (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m))⟩ +
        create v ⟨(Pf d μ).toPMap ⟨sectorIncl m (expVec h.1 m),
            ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m)⟩,
          finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _
            (Pf_mem_ballCore μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m)))⟩ := by
      have h_c_dom : create v ⟨sectorIncl m (expVec h.1 m),
            finiteParticle_le_createDomain v (finiteParticleCore_le_finiteParticle _
              (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m))⟩ ∈
            (dGamma (photonMomentumOp d μ)).toPMap.domain :=
        hPf1 ▸ ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ
          (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1)))
      have hsub1 : (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨sectorIncl (m + 1) (expVec h.1 (m + 1)),
              ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1))⟩,
            ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ
              (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (m + 1)))⟩ =
          (dGamma (photonMomentumOp d μ)).toPMap
            ⟨create v ⟨sectorIncl m (expVec h.1 m),
              finiteParticle_le_createDomain v (finiteParticleCore_le_finiteParticle _
                (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m))⟩, h_c_dom⟩ :=
        congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext hPf1)
      rw [hsub1]
      have hsub2 := eq_add_of_sub_eq hcomm
      have hsub3 : (dGamma (photonMomentumOp d μ)).toPMap
            ⟨create v ⟨sectorIncl m (expVec h.1 m),
              finiteParticle_le_createDomain v (finiteParticleCore_le_finiteParticle _
                (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m))⟩, h_c_dom⟩ =
          create ((photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩) ⟨sectorIncl m (expVec h.1 m), _⟩ +
          create v ⟨(dGamma (photonMomentumOp d μ)).toPMap ⟨sectorIncl m (expVec h.1 m), _⟩, _⟩ :=
        (congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext rfl)).trans hsub2
      rw [hsub3]
      congr 1
    rw [hPf2_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hsec : create ((photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩)
            ⟨sectorIncl m (expVec h.1 m),
              finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _
                (sectorIncl_expVec_mem_finiteParticleCore _ h.2 m))⟩ =
          sectorIncl (m + 1) (createSector m ((photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩) (expVec h.1 m)) := by
        ext k
        cases k with
        | zero => rw [sectorIncl_apply_ne (Nat.zero_ne_add_one m)]; rfl
        | succ j =>
          by_cases hj : j = m
          · subst hj; rw [sectorIncl_apply_same]; change createSector j _ (sectorIncl j _ j) = _; rw [sectorIncl_apply_same]
          · rw [sectorIncl_apply_ne (Nat.succ_ne_succ_iff.mpr hj)]
            change createSector j _ (sectorIncl m _ j) = 0; rw [sectorIncl_apply_ne hj, map_zero]
      rw [hsec, (sectorIncl (m + 1)).norm_map]
      calc ‖createSector m ((photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩) (expVec h.1 m)‖
          ≤ ‖createSector m ((photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩)‖ * ‖expVec h.1 m‖ :=
            (createSector m _).le_opNorm _
        _ ≤ (Real.sqrt ((m : ℝ) + 1) * ‖(photonMomentumOp d μ).toPMap ⟨v, hk2_mem μ⟩‖) * ‖expVec h.1 m‖ :=
            mul_le_mul_of_nonneg_right (norm_createSector_le m _) (norm_nonneg _)
    · cases m with
      | zero =>
        have h0 : (Pf d μ).toPMap ⟨sectorIncl 0 (expVec h.1 0),
            ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 0)⟩ = 0 := by
          have hsub : (Pf d μ).toPMap ⟨sectorIncl 0 (expVec h.1 0), _⟩ =
              (dGamma (photonMomentumOp d μ)).toPMap ⟨sectorIncl 0 (expVec h.1 0),
                (dGamma_sectorIncl_expVec (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ 0).1⟩ :=
            congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext rfl)
          rw [hsub, (dGamma_sectorIncl_expVec (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ 0).2]
          ext k
          cases k with
          | zero => rw [sectorIncl_apply_same]; rfl
          | succ j => rw [sectorIncl_apply_ne (Nat.succ_ne_zero j)]; rfl
        have hsub0 : (⟨(Pf d μ).toPMap ⟨sectorIncl 0 (expVec h.1 0),
              ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 0)⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _
              (Pf_mem_ballCore μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 0)))⟩ :
            (create v).domain) = 0 :=
          Subtype.ext h0
        rw [hsub0, (create v).map_zero, norm_zero, mul_zero]
      | succ k =>
        have h1eq := (dGamma_sectorIncl_expVec (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ (k + 1)).2
        have hsub : (Pf d μ).toPMap ⟨sectorIncl (k + 1) (expVec h.1 (k + 1)),
            ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (k + 1))⟩ =
            sectorIncl (k + 1) ((createExpVec v h.1) (k + 1)) :=
          (congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext rfl)).trans h1eq
        have hsec : create v ⟨(Pf d μ).toPMap ⟨sectorIncl (k + 1) (expVec h.1 (k + 1)),
              ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (k + 1))⟩,
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _
              (Pf_mem_ballCore μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (k + 1))))⟩ =
            sectorIncl (k + 2) (createSector (k + 1) v ((createExpVec v h.1) (k + 1))) := by
          ext j
          cases j with
          | zero => rw [sectorIncl_apply_ne (Nat.zero_ne_add_one (k + 1))]; rfl
          | succ r =>
            by_cases hr : r = k + 1
            · subst hr; rw [sectorIncl_apply_same]
              change createSector (k + 1) v (((Pf d μ).toPMap ⟨sectorIncl (k + 1) (expVec h.1 (k + 1)),
                ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (k + 1))⟩) (k + 1)) = _
              rw [hsub, sectorIncl_apply_same]
            · rw [sectorIncl_apply_ne (Nat.succ_ne_succ_iff.mpr hr)]
              change createSector r v (((Pf d μ).toPMap ⟨sectorIncl (k + 1) (expVec h.1 (k + 1)),
                ballCore_le_Pf_domain d μ (sectorIncl_expVec_mem_finiteParticleCore _ h.2 (k + 1))⟩) r) = 0
              rw [hsub, sectorIncl_apply_ne hr, map_zero]
        rw [hsec, (sectorIncl (k + 2)).norm_map]
        have hcr1 : ‖(createExpVec v h.1) (k + 1)‖ ≤ Real.sqrt ((k : ℝ) + 1) * ‖v‖ * ‖expVec h.1 k‖ := by
          change ‖createSector k v (expVec h.1 k)‖ ≤ _
          calc ‖createSector k v (expVec h.1 k)‖
              ≤ ‖createSector k v‖ * ‖expVec h.1 k‖ := (createSector k v).le_opNorm _
            _ ≤ (Real.sqrt ((k : ℝ) + 1) * ‖v‖) * ‖expVec h.1 k‖ :=
                mul_le_mul_of_nonneg_right (norm_createSector_le k v) (norm_nonneg _)
        have hcr2 : ‖createSector (k + 1) v ((createExpVec v h.1) (k + 1))‖ ≤
            Real.sqrt ((k : ℝ) + 2) * ‖v‖ * ‖(createExpVec v h.1) (k + 1)‖ := by
          calc ‖createSector (k + 1) v ((createExpVec v h.1) (k + 1))‖
              ≤ ‖createSector (k + 1) v‖ * ‖(createExpVec v h.1) (k + 1)‖ := (createSector (k + 1) v).le_opNorm _
            _ ≤ (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * ‖v‖) * ‖(createExpVec v h.1) (k + 1)‖ :=
                mul_le_mul_of_nonneg_right (norm_createSector_le (k + 1) v) (norm_nonneg _)
            _ = Real.sqrt ((k : ℝ) + 2) * ‖v‖ * ‖(createExpVec v h.1) (k + 1)‖ := by push_cast; ring_nf
        have hrt_le : Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 2 := by
          have hle1 : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) :=
            Real.sqrt_le_sqrt (by linarith)
          calc Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 1)
              ≤ Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg _)
            _ = (k : ℝ) + 2 := Real.mul_self_sqrt (by positivity)
        calc ‖createSector (k + 1) v ((createExpVec v h.1) (k + 1))‖
            ≤ Real.sqrt ((k : ℝ) + 2) * ‖v‖ * (Real.sqrt ((k : ℝ) + 1) * ‖v‖ * ‖expVec h.1 k‖) :=
              hcr2.trans (mul_le_mul_of_nonneg_left hcr1 (by positivity))
          _ = (Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 1)) * ‖v‖ ^ 2 * ‖expVec h.1 k‖ := by ring
          _ ≤ ((k : ℝ) + 2) * ‖v‖ ^ 2 * ‖expVec h.1 k‖ := by
              gcongr
          _ = ((k + 1 : ℕ) + 1 : ℝ) * ‖v‖ ^ 2 * ‖expVec h.1 k‖ := by push_cast; ring
  -- Combine into a single summable upper bound for `n ≥ 2` (shift index by 2 via `summable_nat_add_iff`).
  rw [← summable_nat_add_iff 2]
  let A : ℝ := ‖(photonEnergyOp d).toPMap ⟨h.1, hω_mem⟩‖ +
    (c / 2) * (2 * ∑ μ : Fin d, |P μ| * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ +
      ∑ μ : Fin d, ‖(photonMomentumOp d μ).toPMap ⟨(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩, hk2_mem μ⟩‖)
  let B : ℝ := (c / 2) * ∑ μ : Fin d, ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ ^ 2
  let M0 : ℝ := 1 + (c / 2) * ‖P‖ ^ 2
  have hsum_maj : Summable fun k : ℕ =>
      C * (M0 * (((k + 2 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 2)‖ +
        A * (((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖ +
        (2 * B) * ((k : ℝ) + 1) * ‖expVec h.1 k‖) := by
    have hs0 := summable_nat_add_one_mul_norm_expVec h.1
    have hs1 := (summable_nat_add_iff 1).mpr hs0
    have hs2 := (summable_nat_add_iff 2).mpr hs0
    have ha : Summable fun k : ℕ => M0 * ((((k + 2 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 2)‖) := hs2.mul_left M0
    have hb : Summable fun k : ℕ => A * ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) := hs1.mul_left A
    have hc' : Summable fun k : ℕ => (2 * B) * (((k : ℝ) + 1) * ‖expVec h.1 k‖) := hs0.mul_left (2 * B)
    refine ((ha.add hb).add hc').mul_left C |>.congr fun k => by ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_maj
  set n : ℕ := k + 2
  have hn_ball : sectorIncl n (expVec h.1 n) ∈ ballCore d :=
    sectorIncl_expVec_mem_finiteParticleCore (ballSupportSubmodule d) h.2 n
  have hleC := hC P ⟨sectorIncl n (expVec h.1 n),
    (fiberHamiltonian_hasCore_ballCore data c e 1 hc one_pos P).1 hn_ball⟩
  refine hleC.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
  have hfree_eq : (fiberFreeOp c 1 hc one_pos P).toPMap
        ⟨sectorIncl n (expVec h.1 n), mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hn_ball)
          (ballCore_le_PfSq_domain d hn_ball)⟩ =
      (Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Hf_domain d hn_ball⟩ +
      ((c / 2 : ℝ) : ℂ) • ((((‖P‖ ^ 2 : ℝ) : ℂ) • sectorIncl n (expVec h.1 n) -
        (2 : ℂ) • ∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
          (Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩) +
        (PfSq d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_PfSq_domain d hn_ball⟩) := by
    change ((1 ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), _⟩ +
      ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨sectorIncl n (expVec h.1 n), _⟩ = _
    simp only [one_pow, Complex.ofReal_one, one_smul]
    rfl
  have hfree_le : ‖(fiberFreeOp c 1 hc one_pos P).toPMap
        ⟨sectorIncl n (expVec h.1 n), mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hn_ball)
          (ballCore_le_PfSq_domain d hn_ball)⟩‖ ≤
      ‖(Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Hf_domain d hn_ball⟩‖ +
      (c / 2) * (‖P‖ ^ 2 * ‖expVec h.1 n‖ +
        2 * ∑ μ : Fin d, |P μ| * ‖(Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩‖ +
        ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩,
          ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hn_ball)⟩‖) := by
    rw [hfree_eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [PfSq_apply_ballCore hn_ball]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), (sectorIncl n).norm_map]
    · rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)) zero_le_two
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hHf_le : ‖(Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Hf_domain d hn_ball⟩‖ ≤
      Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) * ‖(photonEnergyOp d).toPMap ⟨h.1, hω_mem⟩‖ * ‖expVec h.1 (k + 1)‖ := by
    have h1 := norm_dGamma_sectorIncl_expVec_succ (photonEnergyOp d) ⟨h.1, hω_mem⟩ (k + 1)
    have hsub : (Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Hf_domain d hn_ball⟩ =
        (dGamma (photonEnergyOp d)).toPMap ⟨sectorIncl (k + 2) (expVec h.1 (k + 2)),
          (dGamma_sectorIncl_expVec (photonEnergyOp d) ⟨h.1, hω_mem⟩ (k + 2)).1⟩ :=
      congrArg (dGamma (photonEnergyOp d)).toPMap (Subtype.ext rfl)
    rw [hsub]; exact h1
  have hPf_le : ∀ μ : Fin d,
      ‖(Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩‖ ≤
        Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ * ‖expVec h.1 (k + 1)‖ :=
    fun μ => by
      have h1 := norm_dGamma_sectorIncl_expVec_succ (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ (k + 1)
      have hsub : (Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩ =
          (dGamma (photonMomentumOp d μ)).toPMap ⟨sectorIncl (k + 2) (expVec h.1 (k + 2)),
            (dGamma_sectorIncl_expVec (photonMomentumOp d μ) ⟨h.1, hk_mem μ⟩ (k + 2)).1⟩ :=
        congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext rfl)
      rw [hsub]; exact h1
  have hrt_le_lin : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) := by
    have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    calc Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
        ≤ Real.sqrt ((((k + 1 : ℕ) : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ((k + 1 : ℕ) : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hlin_k2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
  have h1_le_n : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hsum1 : ∑ μ : Fin d, |P μ| * ‖(Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩‖ ≤
      (∑ μ : Fin d, |P μ| * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖) *
        ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun μ _ => ?_
    calc |P μ| * ‖(Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩‖
        ≤ |P μ| * (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ *
            ‖expVec h.1 (k + 1)‖) := mul_le_mul_of_nonneg_left (hPf_le μ) (abs_nonneg _)
      _ ≤ |P μ| * ((((k + 1 : ℕ) : ℝ) + 1) * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ *
            ‖expVec h.1 (k + 1)‖) := by gcongr
      _ = |P μ| * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ *
            ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) := by ring
  have hsum2 : ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Pf_domain d μ hn_ball⟩,
        ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hn_ball)⟩‖ ≤
      (∑ μ : Fin d, ‖(photonMomentumOp d μ).toPMap ⟨(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩, hk2_mem μ⟩‖) *
        ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) +
      (∑ μ : Fin d, ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ ^ 2) *
        (2 * ((k : ℝ) + 1) * ‖expVec h.1 k‖) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => ?_
    have hb := hPf2_bd μ (k + 1)
    dsimp only at hb
    refine hb.trans (add_le_add ?_ ?_)
    · calc Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) *
              ‖(photonMomentumOp d μ).toPMap ⟨(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩, hk2_mem μ⟩‖ *
              ‖expVec h.1 (k + 1)‖
          ≤ (((k + 1 : ℕ) : ℝ) + 1) *
              ‖(photonMomentumOp d μ).toPMap ⟨(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩, hk2_mem μ⟩‖ *
              ‖expVec h.1 (k + 1)‖ := by gcongr
        _ = ‖(photonMomentumOp d μ).toPMap ⟨(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩, hk2_mem μ⟩‖ *
              ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) := by ring
    · calc (((k + 1 : ℕ) : ℝ) + 1) * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ ^ 2 * ‖expVec h.1 k‖
          ≤ (2 * ((k : ℝ) + 1)) * ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ ^ 2 * ‖expVec h.1 k‖ := by gcongr
        _ = ‖(photonMomentumOp d μ).toPMap ⟨h.1, hk_mem μ⟩‖ ^ 2 * (2 * ((k : ℝ) + 1) * ‖expVec h.1 k‖) := by ring
  have hHf_le' : ‖(Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Hf_domain d hn_ball⟩‖ ≤
      ‖(photonEnergyOp d).toPMap ⟨h.1, hω_mem⟩‖ * ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) := by
    calc ‖(Hf d).toPMap ⟨sectorIncl n (expVec h.1 n), ballCore_le_Hf_domain d hn_ball⟩‖
        ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * ‖(photonEnergyOp d).toPMap ⟨h.1, hω_mem⟩‖ * ‖expVec h.1 (k + 1)‖ := hHf_le
      _ ≤ (((k + 1 : ℕ) : ℝ) + 1) * ‖(photonEnergyOp d).toPMap ⟨h.1, hω_mem⟩‖ * ‖expVec h.1 (k + 1)‖ := by gcongr
      _ = ‖(photonEnergyOp d).toPMap ⟨h.1, hω_mem⟩‖ * ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) := by ring
  have hsec_norm : ‖sectorIncl n (expVec h.1 n)‖ = ‖expVec h.1 (k + 2)‖ := (sectorIncl n).norm_map _
  have hM0_le : M0 * ‖expVec h.1 (k + 2)‖ ≤ M0 * (((k + 2 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 2)‖ := by
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
    have h1 := mul_le_mul_of_nonneg_left h1_le_n hM0_nn
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (expVec h.1 (k + 2)))
    linarith
  have hcomb : ‖(fiberFreeOp c 1 hc one_pos P).toPMap
        ⟨sectorIncl n (expVec h.1 n), mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hn_ball)
          (ballCore_le_PfSq_domain d hn_ball)⟩‖ + ‖sectorIncl n (expVec h.1 n)‖ ≤
      M0 * ‖expVec h.1 (k + 2)‖ +
        A * ((((k + 1 : ℕ) : ℝ) + 1) * ‖expVec h.1 (k + 1)‖) +
        (2 * B) * (((k : ℝ) + 1) * ‖expVec h.1 k‖) := by
    have h1 := add_le_add hfree_le (le_of_eq hsec_norm)
    have h2 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl (‖P‖ ^ 2 * ‖expVec h.1 n‖))
        (mul_le_mul_of_nonneg_left hsum1 zero_le_two)) hsum2)
      (by positivity : 0 ≤ c / 2)
    dsimp only [A, B, M0]
    linarith [h1, h2, hHf_le']
  linarith [hcomb, hM0_le]

/-- Equality in `FockSpace (TransversePhotonSpace d)` from inner products against `expVec x`
for all `x ∈ ballSupportSubmodule d`. -/
private lemma eq_of_inner_expVec_ballSupport {d : ℕ}
    {u v : FockSpace (TransversePhotonSpace d)}
    (h : ∀ x : ballSupportSubmodule d, ⟪expVec x.1, u⟫_ℂ = ⟪expVec x.1, v⟫_ℂ) :
    u = v := by
  have hall : ∀ f : TransversePhotonSpace d, ⟪expVec f, u - v⟫_ℂ = 0 := fun f => by
    have hcont : Continuous (fun g : TransversePhotonSpace d => ⟪expVec g, u - v⟫_ℂ) :=
      continuous_expVec.inner continuous_const
    have hlim := (hcont.tendsto f).comp (ballCutOp_tendsto f)
    have hzero : ∀ R : ℕ, ⟪expVec (ballCutOp d R f), u - v⟫_ℂ = 0 := fun R => by
      rw [inner_sub_right, sub_eq_zero]
      exact h ⟨ballCutOp d R f, Submodule.mem_iSup_of_mem R ⟨f, rfl⟩⟩
    have hzero_lim : Tendsto ((fun g : TransversePhotonSpace d => ⟪expVec g, u - v⟫_ℂ) ∘
        fun R : ℕ => ballCutOp d R f) (atTop : Filter ℕ) (nhds (0 : ℂ)) :=
      (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ))).congr fun R => (hzero R).symm
    exact tendsto_nhds_unique hlim hzero_lim
  have horth : u - v ∈ (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace d))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun y _ => ⟪y, u - v⟫_ℂ = 0)
      (fun _ hx => by rcases hx with ⟨f, rfl⟩; exact hall f) (inner_zero_left _)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_left, hx, mul_zero]) hw
  have hcl := dense_span_expVec (TransversePhotonSpace d)
  have hbot : (Submodule.span ℂ (Set.range (expVec (ℌ := TransversePhotonSpace d))))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, hcl, Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at horth
  exact sub_eq_zero.mp horth

/-- Action of `fiberKinMap` on `expVec y` for `y ∈ ballSupportSubmodule d`. -/
private lemma fiberKinMap_expVec {d : ℕ} (data : CouplingData d) (e : ℝ) (P : Vec d) (μ : Fin d)
    (y : ballSupportSubmodule d) (hy_dom : expVec y.1 ∈ fiberFormDomain d) :
    fiberKinMap data e P μ ⟨expVec y.1, hy_dom⟩ =
      ((P μ : ℂ) - (e : ℂ) * ⟪couplingVec data 0 μ, y.1⟫_ℂ) • expVec y.1 -
      createExpVec ((photonMomentumOp d μ).toPMap ⟨y.1, ballSupportSubmodule_le_photonMomentumOp d μ y.2⟩ +
        (e : ℂ) • couplingVec data 0 μ) y.1 := by
  change ((P μ : ℝ) : ℂ) • expVec y.1 -
      (Pf d μ).toPMap ⟨expVec y.1, (Submodule.mem_iInf _).mp hy_dom.1 μ⟩ -
      (e : ℂ) • fieldOp (couplingVec data 0 μ)
        ⟨expVec y.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ hy_dom.2⟩ = _
  have hPf : (Pf d μ).toPMap ⟨expVec y.1, (Submodule.mem_iInf _).mp hy_dom.1 μ⟩ =
      createExpVec ((photonMomentumOp d μ).toPMap ⟨y.1, ballSupportSubmodule_le_photonMomentumOp d μ y.2⟩) y.1 := by
    have hsub : (Pf d μ).toPMap ⟨expVec y.1, (Submodule.mem_iInf _).mp hy_dom.1 μ⟩ =
        (dGamma (photonMomentumOp d μ)).toPMap
          ⟨expVec y.1, expVec_mem_dGamma (photonMomentumOp d μ) ⟨y.1, ballSupportSubmodule_le_photonMomentumOp d μ y.2⟩⟩ :=
      congrArg (dGamma (photonMomentumOp d μ)).toPMap (Subtype.ext rfl)
    exact hsub.trans (dGamma_expVec (photonMomentumOp d μ) ⟨y.1, ballSupportSubmodule_le_photonMomentumOp d μ y.2⟩)
  have hA : fieldOp (couplingVec data 0 μ)
        ⟨expVec y.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ hy_dom.2⟩ =
      createExpVec (couplingVec data 0 μ) y.1 + ⟪couplingVec data 0 μ, y.1⟫_ℂ • expVec y.1 := by
    change create (couplingVec data 0 μ) ⟨expVec y.1, _⟩ +
        annihilate (couplingVec data 0 μ) ⟨expVec y.1, _⟩ = _
    have hc : create (couplingVec data 0 μ) ⟨expVec y.1, _⟩ = createExpVec (couplingVec data 0 μ) y.1 :=
      congrArg (create (couplingVec data 0 μ)) (Subtype.ext rfl)
    have ha : annihilate (couplingVec data 0 μ) ⟨expVec y.1, _⟩ = ⟪couplingVec data 0 μ, y.1⟫_ℂ • expVec y.1 :=
      (congrArg (annihilate (couplingVec data 0 μ)) (Subtype.ext rfl)).trans
        (annihilate_expVec (couplingVec data 0 μ) y.1)
    rw [hc, ha]
  rw [hPf, hA, createExpVec_add_left, createExpVec_smul_left, smul_add, sub_smul, smul_smul]
  abel

/-- Exact action of `fiberHamiltonian data c e 1 hc one_pos P` on `expVec h` (`h ∈ ballSupportSubmodule d`),
matching `ChernoffFiberData.fiberGeneratorExpVec` identically. -/
lemma fiberHamiltonian_apply_expVec {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c)
    (P : Vec d) (h : ballSupportSubmodule d)
    (hmem : expVec h.1 ∈ (fiberHamiltonian data c e 1 hc one_pos P).toPMap.domain) :
    (fiberHamiltonian data c e 1 hc one_pos P).toPMap ⟨expVec h.1, hmem⟩ =
      (chernoffDataOfCoupling data c e hc).fiberGeneratorExpVec
        (hasChernoffCouplingDerivOfCoupling data c e hc) P.ofLp
        (smoothChernoffVecOfBallSupport data c e hc h) := by
  let D := chernoffDataOfCoupling data c e hc
  let hku := hasChernoffCouplingDerivOfCoupling data c e hc
  let hv := smoothChernoffVecOfBallSupport data c e hc h
  refine eq_of_inner_expVec_ballSupport fun x => ?_
  have hx_q : expVec x.1 ∈ (fiberForm data c e 1 hc one_pos P).domain := by
    refine ⟨(Submodule.mem_iInf _).mpr fun μ =>
        expVec_mem_dGamma (photonMomentumOp d μ) ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩,
      ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain
        (expVec_mem_dGamma (photonEnergyOp d) ⟨x.1, ballSupportSubmodule_le_photonEnergyOp d x.2⟩)⟩
  have hh_q : expVec h.1 ∈ (fiberForm data c e 1 hc one_pos P).domain := by
    refine ⟨(Submodule.mem_iInf _).mpr fun μ =>
        expVec_mem_dGamma (photonMomentumOp d μ) ⟨h.1, ballSupportSubmodule_le_photonMomentumOp d μ h.2⟩,
      ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain
        (expVec_mem_dGamma (photonEnergyOp d) ⟨h.1, ballSupportSubmodule_le_photonEnergyOp d h.2⟩)⟩
  have hLHS : ⟪expVec x.1, (fiberHamiltonian data c e 1 hc one_pos P).toPMap ⟨expVec h.1, hmem⟩⟫_ℂ =
      ((c / 2 : ℝ) : ℂ) * (∑ μ : Fin d,
        ⟪fiberKinMap data e P μ ⟨expVec x.1, hx_q⟩, fiberKinMap data e P μ ⟨expVec h.1, hh_q⟩⟫_ℂ) +
      ⟪expVec x.1, createExpVec ((photonEnergyOp d).toPMap ⟨h.1, hv.hω⟩) h.1⟫_ℂ := by
    have h1 : ⟪expVec x.1, (fiberHamiltonian data c e 1 hc one_pos P).toPMap ⟨expVec h.1, hmem⟩⟫_ℂ =
        (fiberForm data c e 1 hc one_pos P).toSesq ⟨expVec x.1, hx_q⟩
          ⟨expVec h.1, (fiberForm data c e 1 hc one_pos P).associatedDomain_le hmem⟩ :=
      SemiboundedForm.associatedPMap_inner (fiberForm data c e 1 hc one_pos P)
        (fiberForm_dense_domain data c e 1 hc one_pos P) ⟨expVec h.1, hmem⟩ ⟨expVec x.1, hx_q⟩
    have h2 : (fiberForm data c e 1 hc one_pos P).toSesq ⟨expVec x.1, hx_q⟩ ⟨expVec h.1, hh_q⟩ =
        ((c / 2 : ℝ) : ℂ) * (∑ μ : Fin d,
          ⟪fiberKinMap data e P μ ⟨expVec x.1, hx_q⟩, fiberKinMap data e P μ ⟨expVec h.1, hh_q⟩⟫_ℂ) +
        ((1 ^ 2 : ℝ) : ℂ) * ((Hf d).form (Hf_bddBelow d)).toSesq
          ⟨expVec x.1, hx_q.2⟩ ⟨expVec h.1, hh_q.2⟩ := rfl
    have hHf_inner : ((Hf d).form (Hf_bddBelow d)).toSesq ⟨expVec x.1, hx_q.2⟩ ⟨expVec h.1, hh_q.2⟩ =
        ⟪expVec x.1, (Hf d).toPMap ⟨expVec h.1, expVec_mem_dGamma (photonEnergyOp d) ⟨h.1, hv.hω⟩⟩⟫_ℂ :=
      selfAdjoint_form_toSesq_eq_inner (Hf_bddBelow d) ⟨expVec x.1, hx_q.2⟩
        ⟨expVec h.1, expVec_mem_dGamma (photonEnergyOp d) ⟨h.1, hv.hω⟩⟩
    have hHf_exp : (Hf d).toPMap ⟨expVec h.1, expVec_mem_dGamma (photonEnergyOp d) ⟨h.1, hv.hω⟩⟩ =
        createExpVec ((photonEnergyOp d).toPMap ⟨h.1, hv.hω⟩) h.1 :=
      dGamma_expVec (photonEnergyOp d) ⟨h.1, hv.hω⟩
    have hsub : (fiberForm data c e 1 hc one_pos P).toSesq ⟨expVec x.1, hx_q⟩
          ⟨expVec h.1, (fiberForm data c e 1 hc one_pos P).associatedDomain_le hmem⟩ =
        (fiberForm data c e 1 hc one_pos P).toSesq ⟨expVec x.1, hx_q⟩ ⟨expVec h.1, hh_q⟩ := rfl
    rw [h1, hsub, h2, hHf_inner, hHf_exp]
    simp only [one_pow, Complex.ofReal_one, one_mul]
  rw [hLHS]
  change _ = ⟪expVec x.1, createExpVec ((photonEnergyOp d).toPMap ⟨h.1, hv.hω⟩) h.1 +
    D.kineticGeneratorExpVec hku P.ofLp hv⟫_ℂ
  rw [inner_add_right, add_comm]
  congr 1
  change ((c / 2 : ℝ) : ℂ) * _ = ⟪expVec x.1, ((c / 2 : ℝ) : ℂ) • ∑ μ : Fin d, _⟫_ℂ
  rw [inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  let αx : ℂ := (P μ : ℂ) - (e : ℂ) * ⟪couplingVec data 0 μ, x.1⟫_ℂ
  let αh : ℂ := (P μ : ℂ) - (e : ℂ) * ⟪couplingVec data 0 μ, h.1⟫_ℂ
  let vx : TransversePhotonSpace d :=
    (photonMomentumOp d μ).toPMap ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩ +
      (e : ℂ) • couplingVec data 0 μ
  let vh : TransversePhotonSpace d := hv.kh μ + (e : ℂ) • couplingVec data 0 μ
  let kvh : TransversePhotonSpace d := hv.k2h μ μ + (e : ℂ) • couplingVecK data 0 μ μ
  have hkin_x : fiberKinMap data e P μ ⟨expVec x.1, hx_q⟩ = αx • expVec x.1 - createExpVec vx x.1 :=
    fiberKinMap_expVec data e P μ x hx_q
  have hkin_h : fiberKinMap data e P μ ⟨expVec h.1, hh_q⟩ = αh • expVec h.1 - createExpVec vh h.1 :=
    fiberKinMap_expVec data e P μ h hh_q
  rw [hkin_x, hkin_h]
  have hL_exp : ⟪αx • expVec x.1 - createExpVec vx x.1, αh • expVec h.1 - createExpVec vh h.1⟫_ℂ =
      (conj αx * αh - conj αx * ⟪x.1, vh⟫_ℂ - αh * ⟪vx, h.1⟫_ℂ +
        (⟪vx, vh⟫_ℂ + ⟪x.1, vh⟫_ℂ * ⟪vx, h.1⟫_ℂ)) * Complex.exp ⟪x.1, h.1⟫_ℂ := by
    have hcr_l : ⟪createExpVec vx x.1, expVec h.1⟫_ℂ = ⟪vx, h.1⟫_ℂ * Complex.exp ⟪x.1, h.1⟫_ℂ := by
      rw [← inner_conj_symm, inner_expVec_createExpVec, map_mul, inner_conj_symm,
        ← Complex.exp_conj, inner_conj_symm]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_expVec, inner_expVec_createExpVec, hcr_l,
      inner_createExpVec_createExpVec]
    ring
  have hR_cr2 : ⟪expVec x.1, create2ExpVec vh vh h.1⟫_ℂ =
      ⟪x.1, vh⟫_ℂ * ⟪x.1, vh⟫_ℂ * Complex.exp ⟪x.1, h.1⟫_ℂ := by
    rw [← inner_conj_symm]
    have hadj : ⟪create2ExpVec vh vh h.1, expVec x.1⟫_ℂ =
        ⟪createExpVec vh h.1, annihilate vh ⟨expVec x.1, expVec_mem_createDomain vh x.1⟩⟫_ℂ :=
      inner_create_eq_inner_annihilate vh
        ⟨createExpVec vh h.1, createExpVec_mem_createDomain vh vh h.1⟩
        ⟨expVec x.1, expVec_mem_createDomain vh x.1⟩
    rw [hadj, annihilate_expVec, inner_smul_right, ← inner_conj_symm (createExpVec vh h.1),
      inner_expVec_createExpVec, map_mul, map_mul, map_mul, inner_conj_symm,
      Complex.conj_conj, Complex.conj_conj]
    ring
  have hR_exp : ⟪expVec x.1, (αh ^ 2 + (e : ℂ) * ⟪couplingVec data 0 μ, vh⟫_ℂ) • expVec h.1 +
        (-2 * αh) • createExpVec vh h.1 + createExpVec kvh h.1 + create2ExpVec vh vh h.1⟫_ℂ =
      ((αh ^ 2 + (e : ℂ) * ⟪couplingVec data 0 μ, vh⟫_ℂ) +
        (-2 * αh) * ⟪x.1, vh⟫_ℂ + ⟪x.1, kvh⟫_ℂ + ⟪x.1, vh⟫_ℂ * ⟪x.1, vh⟫_ℂ) *
        Complex.exp ⟪x.1, h.1⟫_ℂ := by
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_expVec, inner_expVec_createExpVec, inner_expVec_createExpVec, hR_cr2]
    ring
  rw [hL_exp]
  change _ = ⟪expVec x.1, (αh ^ 2 + (e : ℂ) * ⟪couplingVec data 0 μ, vh⟫_ℂ) • expVec h.1 +
      (-2 * αh) • createExpVec vh h.1 + createExpVec kvh h.1 + create2ExpVec vh vh h.1⟫_ℂ
  rw [hR_exp]
  -- Algebraic identities from self-adjointness of `photonMomentumOp d μ`
  have hkx_h : ⟪(photonMomentumOp d μ).toPMap ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩, h.1⟫_ℂ =
      ⟪x.1, hv.kh μ⟫_ℂ :=
    (photonMomentumOp d μ).isSymmetric ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩
      ⟨h.1, ballSupportSubmodule_le_photonMomentumOp d μ h.2⟩
  have hkx_kh : ⟪(photonMomentumOp d μ).toPMap ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩, hv.kh μ⟫_ℂ =
      ⟪x.1, hv.k2h μ μ⟫_ℂ :=
    (photonMomentumOp d μ).isSymmetric ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩
      ⟨hv.kh μ, ballSupportSubmodule_le_photonMomentumOp d μ (ballSupportSubmodule_invariant_photonMomentumOp d μ h.2)⟩
  have hkx_u : ⟪(photonMomentumOp d μ).toPMap ⟨x.1, ballSupportSubmodule_le_photonMomentumOp d μ x.2⟩,
        couplingVec data 0 μ⟫_ℂ = ⟪x.1, couplingVecK data 0 μ μ⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm x.1]
    congr 1
    exact ((smoothChernoffVecOfBallSupport data c e hc x).k_sym μ).symm
  have hvx_h : ⟪vx, h.1⟫_ℂ = ⟪x.1, vh⟫_ℂ - (e : ℂ) * ⟪x.1, couplingVec data 0 μ⟫_ℂ +
      (e : ℂ) * ⟪couplingVec data 0 μ, h.1⟫_ℂ := by
    dsimp only [vx, vh]
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, hkx_h, inner_add_right, inner_smul_right]
    ring
  have hvx_vh : ⟪vx, vh⟫_ℂ = ⟪x.1, kvh⟫_ℂ + (e : ℂ) * ⟪couplingVec data 0 μ, vh⟫_ℂ := by
    dsimp only [vx, vh, kvh]
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_add_right, inner_smul_right,
      inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, hkx_kh, hkx_u]
  have hconj_αx : conj αx = (P μ : ℂ) - (e : ℂ) * ⟪x.1, couplingVec data 0 μ⟫_ℂ := by
    dsimp only [αx]
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm]
  rw [hvx_vh, hvx_h, hconj_αx]
  dsimp only [αh]
  ring

/-- Rescaling identity `fiberHamiltonian data c e κ = κ² • fiberHamiltonian data (c / κ²) e 1`. -/
private lemma fiberHamiltonian_eq_smul_unit_kappa {d : ℕ} (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    fiberHamiltonian data c e κ hc hκ P =
      smulRealSelfAdjoint (κ ^ 2) (sq_pos_of_pos hκ)
        (fiberHamiltonian data (c / κ ^ 2) e 1 (div_pos hc (sq_pos_of_pos hκ)) one_pos P) := by
  have hc' : 0 < c / κ ^ 2 := div_pos hc (sq_pos_of_pos hκ)
  have hU := toSelfAdjointOperator_conjUnitary_smul (LinearIsometryEquiv.refl ℂ _) (sq_pos_of_pos hκ)
    (fiberForm_isClosed data c e κ hc hκ P) (fiberForm_dense_domain data c e κ hc hκ P)
    (fiberForm_isClosed data (c / κ ^ 2) e 1 hc' one_pos P)
    (fiberForm_dense_domain data (c / κ ^ 2) e 1 hc' one_pos P)
    (fun _ => Iff.rfl) (fun ψ => by
      rw [fiberForm_eval, fiberForm_eval]
      have hsub : ∀ μ : Fin d,
          fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩ = fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩ := fun _ => rfl
      have hκ2 : κ ^ 2 ≠ 0 := (sq_pos_of_pos hκ).ne'
      have hck : κ ^ 2 * (c / κ ^ 2 / 2) = c / 2 := by field_simp [hκ2]
      have h1 : κ ^ 2 * (1 ^ 2) = κ ^ 2 := by ring
      calc (c / 2) * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
            κ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩
          = (κ ^ 2 * (c / κ ^ 2 / 2)) * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
            (κ ^ 2 * 1 ^ 2) * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ := by
              rw [hck, h1]
        _ = κ ^ 2 * ((c / κ ^ 2 / 2) * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
            1 ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩) := by ring)
  have hrefl : SelfAdjointOperator.conjUnitary (LinearIsometryEquiv.refl ℂ _)
      (fiberHamiltonian data c e κ hc hκ P) = fiberHamiltonian data c e κ hc hκ P := by
    apply SelfAdjointOperator.ext
    refine LinearPMap.ext (Submodule.ext fun x => ?_) (fun x hx1 hx2 => ?_)
    · change x ∈ (LinearPMap.conjUnitary (LinearIsometryEquiv.refl ℂ _)
        (fiberHamiltonian data c e κ hc hκ P).toPMap).domain ↔ _
      rw [conjUnitary_domain]
      exact ⟨fun ⟨y, hy, h⟩ => by simpa using h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    · have h1 := conjUnitary_apply (LinearIsometryEquiv.refl ℂ _)
        (fiberHamiltonian data c e κ hc hκ P).toPMap ⟨x, hx2⟩
      exact h1
  exact hrefl.symm.trans hU

/-- **General Fiber Diamagnetic Inequality for `MinimalCoupling.fiberHamiltonian`**:
for all `d : ℕ`, `data : CouplingData d`, `c > 0`, `κ > 0`, `e : ℝ`, and `P : Vec d`,
`inf σ(H(0)) ≤ inf σ(H(P))`. -/
theorem fiberHamiltonian_diamagnetic {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    infSpectrum (fiberHamiltonian data c e κ hc hκ 0).toPMap ≤
      infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap := by
  have hunit : ∀ (c' : ℝ) (hc' : 0 < c'),
      infSpectrum (fiberHamiltonian data c' e 1 hc' one_pos 0).toPMap ≤
        infSpectrum (fiberHamiltonian data c' e 1 hc' one_pos P).toPMap := fun c' hc' => by
    obtain ⟨ι, hι_count, b, hb⟩ := exists_countable_real_hilbertBasis (reflectionConj d)
    let D := chernoffDataOfCoupling data c' e hc'
    let hR := realChernoffDataOfCoupling data c' e hc'
    let hku := hasChernoffCouplingDerivOfCoupling data c' e hc'
    have hcoreP := (hasCore_expVec_of_hasCore_finiteParticleCore
      (fiberHamiltonian data c' e 1 hc' one_pos P) (ballSupportSubmodule d)
      (fiberHamiltonian_hasCore_ballCore data c' e 1 hc' one_pos P)
      (fiberHamiltonian_sectorIncl_expVec_summable data c' e hc' P)).2
    have hcore0 := (hasCore_expVec_of_hasCore_finiteParticleCore
      (fiberHamiltonian data c' e 1 hc' one_pos 0) (ballSupportSubmodule d)
      (fiberHamiltonian_hasCore_ballCore data c' e 1 hc' one_pos 0)
      (fiberHamiltonian_sectorIncl_expVec_summable data c' e hc' 0)).2
    exact fiber_diamagnetic_inequality hR hku b hb P.ofLp
      (fiberHamiltonian data c' e 1 hc' one_pos P)
      (fiberHamiltonian data c' e 1 hc' one_pos 0)
      (fiberHamiltonian_isSemiboundedBelow_zero data c' e 1 hc' one_pos P)
      (fiberHamiltonian_isSemiboundedBelow_zero data c' e 1 hc' one_pos 0)
      (ballSupportSubmodule d) hcoreP hcore0
      (smoothChernoffVecOfBallSupport data c' e hc')
      (fun h => fiberHamiltonian_apply_expVec data c' e hc' P h _)
      (fun h => fiberHamiltonian_apply_expVec data c' e hc' 0 h _)
  have hc' : 0 < c / κ ^ 2 := div_pos hc (sq_pos_of_pos hκ)
  have h0 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
    (fiberHamiltonian_eq_smul_unit_kappa data c e κ hc hκ 0)
  have hP := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
    (fiberHamiltonian_eq_smul_unit_kappa data c e κ hc hκ P)
  rw [h0, hP]
  have hi0 : infSpectrum (smulRealSelfAdjoint (κ ^ 2) (sq_pos_of_pos hκ)
        (fiberHamiltonian data (c / κ ^ 2) e 1 hc' one_pos 0)).toPMap =
      κ ^ 2 * infSpectrum (fiberHamiltonian data (c / κ ^ 2) e 1 hc' one_pos 0).toPMap :=
    infSpectrum_smul_pos (fiberHamiltonian data (c / κ ^ 2) e 1 hc' one_pos 0).isSelfAdjoint
      (fiberHamiltonian_bddBelow data (c / κ ^ 2) e 1 hc' one_pos 0) (sq_pos_of_pos hκ)
  have hiP : infSpectrum (smulRealSelfAdjoint (κ ^ 2) (sq_pos_of_pos hκ)
        (fiberHamiltonian data (c / κ ^ 2) e 1 hc' one_pos P)).toPMap =
      κ ^ 2 * infSpectrum (fiberHamiltonian data (c / κ ^ 2) e 1 hc' one_pos P).toPMap :=
    infSpectrum_smul_pos (fiberHamiltonian data (c / κ ^ 2) e 1 hc' one_pos P).isSelfAdjoint
      (fiberHamiltonian_bddBelow data (c / κ ^ 2) e 1 hc' one_pos P) (sq_pos_of_pos hκ)
  rw [hi0, hiP]
  exact mul_le_mul_of_nonneg_left (hunit (c / κ ^ 2) hc') (sq_nonneg κ)

/-- **Full-Space Ground Energy Equals Zero-Momentum Fiber Energy**:
`inf σ(H_full) = inf σ(H(0))` for all `d, data, c > 0, κ > 0, e ∈ ℝ`. -/
theorem infSpectrum_fullHamiltonian_eq_fiber_zero {d : ℕ} (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    infSpectrum (fullHamiltonian data c e κ hc hκ).toPMap =
      infSpectrum (fiberHamiltonian data c e κ hc hκ 0).toPMap := by
  rw [infSpectrum_fullHamiltonian_eq_essInf_fiber data c e κ hc hκ]
  have hcont := continuous_infSpectrum_fiberHamiltonian data c e κ hc hκ
  have hdiam : ∀ P : Vec d,
      infSpectrum (fiberHamiltonian data c e κ hc hκ 0).toPMap ≤
        infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap :=
    fiberHamiltonian_diamagnetic data c e κ hc hκ
  have hbdd : IsBoundedUnder (· ≥ ·) (ae (volume : Measure (Vec d)))
      (fun P => infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap) :=
    ⟨infSpectrum (fiberHamiltonian data c e κ hc hκ 0).toPMap,
      Filter.eventually_map.mpr (Eventually.of_forall hdiam)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae (volume : Measure (Vec d)))
      (fun P => infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap) := by
    refine ⟨infSpectrum (fiberHamiltonian data c e κ hc hκ 0).toPMap + 1, fun a ha => ?_⟩
    have hae : ∀ᵐ P ∂(volume : Measure (Vec d)),
        a ≤ infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap :=
      Filter.eventually_map.mp ha
    have hmem : {P : Vec d | infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap <
        infSpectrum (fiberHamiltonian data c e κ hc hκ 0).toPMap + 1} ∈ nhds (0 : Vec d) :=
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
    obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_nhds_iff.mp hmem
    have hUpos : 0 < (volume : Measure (Vec d)) U := hUopen.measure_pos volume ⟨0, h0U⟩
    by_contra hlt
    push Not at hlt
    have hsub : U ⊆ {P : Vec d | ¬ a ≤ infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap} :=
      fun P hPU => not_le.mpr ((hUsub hPU).trans hlt)
    have hzero : (volume : Measure (Vec d)) U = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    exact hUpos.ne' hzero
  refine le_antisymm (essInf_le_of_continuousAt hcont.continuousAt hbdd) ?_
  exact le_essInf_of_ae_le _ (Eventually.of_forall hdiam) hcobdd

end FiberDiamagnetic

/-! ### 2. Concrete 3D Sharp-Cutoff Pauli–Fierz Model, Symmetries, & Unit Conversions -/

section SharpCutoffModel

/-- 3D sharp-cutoff coupling data `φ̂_Λ(k) = 1_{|k| ≤ Λ} (2π)^{-3/2}` for Paper II (`Λ > 0`). -/
def pfSharpCutoffData (Λ : ℝ) (hΛ : 0 < Λ) : CouplingData 3 where
  formFactor k := if ‖k‖ ≤ Λ then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0
  meas :=
    (Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      measurable_const measurable_const).aestronglyMeasurable
  sqrtOmega_memLp := by
    have hmeas : Measurable (fun k : Vec3 =>
        (Real.sqrt ‖k‖ : ℂ) *
          (if ‖k‖ ≤ Λ then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0)) :=
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul
        (Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
          measurable_const measurable_const)
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr ?_
    have hdom : Integrable (fun k : Vec3 => (2 * Λ ^ 2) * (pfCouplingRad Λ ‖k‖) ^ 2) volume :=
      (integrable_pfCouplingRad_sq hΛ).const_mul (2 * Λ ^ 2)
    refine hdom.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable ?_
    have h0 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hle : ‖k‖ ≤ Λ
    · simp only [hle, ↓reduceIte, pfCouplingRad, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt (norm_nonneg k)]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 3 * Real.pi ^ 3),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (2 ^ 3 * Real.pi ^ 3 * (2 * ‖k‖)))]
      have heq : 2 * Λ ^ 2 * (1 / (2 ^ 3 * Real.pi ^ 3 * (2 * ‖k‖))) =
          Λ ^ 2 / ‖k‖ * (2 ^ 3 * Real.pi ^ 3)⁻¹ := by
        field_simp [hkpos.ne', Real.pi_pos.ne']
      rw [heq]
      have hkl : ‖k‖ ≤ Λ ^ 2 / ‖k‖ := by
        rw [le_div_iff₀ hkpos]
        have hsq : ‖k‖ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hle 2
        nlinarith
      exact mul_le_mul_of_nonneg_right hkl (by positivity)
    · simp [hle, pfCouplingRad]
  invSqrtOmega_memLp := by
    have hmeas : Measurable (fun k : Vec3 =>
        ((Real.sqrt ‖k‖ : ℂ)⁻¹) *
          (if ‖k‖ ≤ Λ then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0)) :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).inv.mul
        (Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
          measurable_const measurable_const)
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr ?_
    refine ((integrable_pfCouplingRad_sq hΛ).const_mul 2).congr ?_
    have h0 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    by_cases hle : ‖k‖ ≤ Λ
    · simp only [hle, ↓reduceIte, pfCouplingRad, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt (norm_nonneg k)]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 3 * Real.pi ^ 3),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (2 ^ 3 * Real.pi ^ 3 * (2 * ‖k‖)))]
      field_simp [hkpos.ne', Real.pi_pos.ne']
    · simp [hle, pfCouplingRad]
  invOmega_memLp := by
    have hmeas : Measurable (fun k : Vec3 =>
        ((‖k‖ : ℂ)⁻¹) *
          (if ‖k‖ ≤ Λ then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0)) :=
      (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).inv.mul
        (Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
          measurable_const measurable_const)
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr ?_
    refine ((integrable_pfCouplingDivSqrtRad_sq hΛ).const_mul 2).congr ?_
    have h0 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    by_cases hle : ‖k‖ ≤ Λ
    · simp only [hle, ↓reduceIte, pfCouplingDivSqrtRad, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, div_pow, one_pow, inv_pow]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 3 * Real.pi ^ 3),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 3 * Real.pi ^ 3 * 2)]
      field_simp [hkpos.ne', Real.pi_pos.ne']
    · simp [hle, pfCouplingDivSqrtRad]
  conj_neg := Eventually.of_forall fun k => by
    rw [norm_neg]
    split_ifs <;> simp

/-- Exact identification of the general `MinimalCoupling.couplingVec` at `x = 0` with Paper II's
sharp-cutoff coupling vector `pfCouplingVec hΛ μ`. -/
theorem couplingVec_pfSharpCutoffData_zero {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    couplingVec (pfSharpCutoffData Λ hΛ) 0 μ = pfCouplingVec hΛ μ := by
  apply TransversePhotonSpace.ext_ae
  have h0 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec3)
  filter_upwards [couplingVec_coeFn_ae (pfSharpCutoffData Λ hΛ) 0 μ,
    transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis μ)
      (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ), h0] with k h1 h2 hk
  rw [h1, pfCouplingVec, h2]
  dsimp only [couplingVecFun, pfSharpCutoffData]
  rw [PauliFierzUV.PaperII.PartI.transverseProj_eq_fock, inner_zero_right, Complex.ofReal_zero,
    mul_zero, neg_zero, Complex.exp_zero, mul_one, smul_smul]
  congr 1
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, ↓reduceIte, pfCouplingRad]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 3),
      mul_inv, mul_comm]
  · simp [hle, pfCouplingRad]

/-- Exact equality of one-photon compact-momentum-support cores `boundedMomSub = ballSupportSubmodule 3`. -/
theorem boundedMomSub_eq_ballSupportSubmodule :
    boundedMomSub = ballSupportSubmodule 3 := by
  refine le_antisymm ?_ ?_
  · rintro f ⟨R, hR, hf⟩
    let N : ℕ := Nat.ceil R
    have hRN : R ≤ (N : ℝ) := Nat.le_ceil R
    have hball : ballCutOp 3 N f = f := by
      apply TransversePhotonSpace.ext_ae
      filter_upwards [ballCutOp_coeFn_ae 3 N f, hf] with k h1 h2
      rw [h1]
      by_cases hk : k ∈ ballSet 3 N
      · exact Set.indicator_of_mem hk _
      · rw [Set.indicator_of_notMem hk]
        have hgt : (N : ℝ) < ‖k‖ := not_le.mp hk
        exact (h2 (lt_of_le_of_lt hRN hgt)).symm
    have hmem : f ∈ LinearMap.range (ballCutOp 3 N).toLinearMap := ⟨f, hball⟩
    exact Submodule.mem_iSup_of_mem N hmem
  · intro f hf
    obtain ⟨R, hR⟩ := exists_radius_of_mem_ballSupportSubmodule hf
    exact ⟨(R : ℝ), Nat.cast_nonneg R, hR⟩

/-- Exact equality of finite-particle cores `pfFinCore = ballCore 3`. -/
theorem pfFinCore_eq_ballCore : pfFinCore = ballCore 3 := by
  rw [pfFinCore, ballCore, boundedMomSub_eq_ballSupportSubmodule]

/-- Concrete 3D sharp-cutoff fiber Hamiltonian `H_{m, Λ, e}(P)` on `Fock3` (Paper II, Section 2.1). -/
def pfFiberHamiltonian (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator Fock3 :=
  fiberHamiltonian (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Concrete 3D sharp-cutoff full translation-invariant Hamiltonian `H_{m, Λ, e}` on `L²(ℝ³; Fock3)`. -/
def pfFullHamiltonian (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    SelfAdjointOperator (Lp Fock3 2 (volume : Measure Vec3)) :=
  fullHamiltonian (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos

/-- Ground-state energy `E_{m, Λ, e}(P) = inf σ(H_{m, Λ, e}(P))` for the concrete 3D sharp-cutoff
Pauli–Fierz fiber Hamiltonian (`0` outside the physical parameter region `m > 0, Λ > 0`). -/
def pfFiberEnergy (m Λ e : ℝ) (P : Vec3) : ℝ :=
  if h : 0 < m ∧ 0 < Λ then infSpectrum (pfFiberHamiltonian m Λ e h.1 h.2 P).toPMap else 0

lemma pfFiberEnergy_eq {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    pfFiberEnergy m Λ e P = infSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).toPMap := by
  simp [pfFiberEnergy, hm, hΛ]

/-- **Paper II, Theorem 2.1(ii) (`thm:facts(ii)`, Fiber Diamagnetic Inequality)** on the concrete
3D sharp-cutoff Pauli–Fierz model: `inf σ(H(0)) ≤ inf σ(H(P))` for all `m > 0, Λ > 0, e ∈ ℝ, P ∈ ℝ³`. -/
theorem pfFiberHamiltonian_diamagnetic {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ≤
      infSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).toPMap :=
  fiberHamiltonian_diamagnetic (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

theorem pfFiberEnergy_diamagnetic {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    pfFiberEnergy m Λ e 0 ≤ pfFiberEnergy m Λ e P := by
  rw [pfFiberEnergy_eq hm hΛ 0, pfFiberEnergy_eq hm hΛ P]
  exact pfFiberHamiltonian_diamagnetic hm hΛ P

/-- **Full-Space Ground Energy Equals Zero-Momentum Fiber Energy** on the concrete 3D sharp-cutoff
Pauli–Fierz model: `inf σ(H_{m, Λ, e}) = E_{m, Λ, e}(0)`. -/
theorem pfFullHamiltonian_infSpectrum_eq_fiber_zero {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    infSpectrum (pfFullHamiltonian m Λ e hm hΛ).toPMap = pfFiberEnergy m Λ e 0 := by
  rw [pfFiberEnergy_eq hm hΛ 0]
  exact infSpectrum_fullHamiltonian_eq_fiber_zero (pfSharpCutoffData Λ hΛ) (1 / m) e 1
    (by positivity) one_pos

/-- Charge-sign symmetry `Γ(-1) H_{m, Λ, e}(P) Γ(-1)⁻¹ = H_{m, Λ, -e}(P)`. -/
theorem pfFiberHamiltonian_charge_sign {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator.conjUnitary (fieldReflection Phot3) (pfFiberHamiltonian m Λ e hm hΛ P) =
      pfFiberHamiltonian m Λ (-e) hm hΛ P :=
  fiberHamiltonian_charge_sign (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Charge-sign invariance of the ground energy `E_{m, Λ, -e}(P) = E_{m, Λ, e}(P)`. -/
theorem pfFiberEnergy_charge_sign (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    pfFiberEnergy m Λ (-e) P = pfFiberEnergy m Λ e P := by
  rw [pfFiberEnergy_eq hm hΛ P, pfFiberEnergy_eq hm hΛ P, ← pfFiberHamiltonian_charge_sign hm hΛ P]
  exact infSpectrum_conjUnitary (fieldReflection Phot3) (pfFiberHamiltonian m Λ e hm hΛ P).toPMap

/-- Full `O(3)` rotation covariance `Γ(U_R) H_{m, Λ, e}(P) Γ(U_R)⁻¹ = H_{m, Λ, e}(R P)`. -/
theorem pfFiberHamiltonian_rotUnitary {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (rotUnitary R))
        (pfFiberHamiltonian m Λ e hm hΛ P) =
      pfFiberHamiltonian m Λ e hm hΛ (orthVecEquiv R P) := by
  refine fiberHamiltonian_rotUnitary (pfSharpCutoffData Λ hΛ) (1 / m) e 1
    (by positivity) one_pos P R (Eventually.of_forall fun k => ?_)
  dsimp only [pfSharpCutoffData]
  rw [(orthVecEquiv R⁻¹).norm_map]

/-- Full `O(3)` rotation invariance of the fiber energy `E_{m, Λ, e}(R P) = E_{m, Λ, e}(P)`. -/
theorem pfFiberEnergy_rot {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    pfFiberEnergy m Λ e (orthVecEquiv R P) = pfFiberEnergy m Λ e P := by
  rw [pfFiberEnergy_eq hm hΛ (orthVecEquiv R P), pfFiberEnergy_eq hm hΛ P,
    ← pfFiberHamiltonian_rotUnitary hm hΛ P R]
  exact infSpectrum_conjUnitary (secondQuantUnitary (rotUnitary R))
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap

/-- Helper: congruence of `fieldOp` under equal test vectors and arguments. -/
private lemma fieldOp_congr_arg {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {u v : ℌ} (huv : u = v) {x y : FockSpace ℌ} (hxy : x = y)
    (hx : x ∈ createDomain u) (hy : y ∈ createDomain v) :
    fieldOp u ⟨x, hx⟩ = fieldOp v ⟨y, hy⟩ := by
  subst huv; subst hxy; rfl

/-- Helper: real scaling invariance of `fiberHamiltonian` under `(data, e) ↦ (data', e')` whenever
`couplingVec data 0 μ = ((r : ℝ) : ℂ) • couplingVec data' 0 μ` and `e * r = e'`. -/
private lemma fiberHamiltonian_congr_coupling_real_scale {d : ℕ}
    (data₁ data₂ : CouplingData d) (c e₁ e₂ κ r : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (hu : ∀ μ : Fin d, couplingVec data₁ 0 μ = ((r : ℝ) : ℂ) • couplingVec data₂ 0 μ)
    (he : e₁ * r = e₂) :
    fiberHamiltonian data₁ c e₁ κ hc hκ P = fiberHamiltonian data₂ c e₂ κ hc hκ P := by
  have hkin : ∀ (μ : Fin d) (ψ : fiberFormDomain d),
      fiberKinMap data₁ e₁ P μ ψ = fiberKinMap data₂ e₂ P μ ψ := fun μ ψ => by
    change ((P μ : ℝ) : ℂ) • ψ.1 -
        (Pf d μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ -
        (e₁ : ℂ) • fieldOp (couplingVec data₁ 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data₁ 0 μ ψ.2.2⟩ =
      ((P μ : ℝ) : ℂ) • ψ.1 -
        (Pf d μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ -
        (e₂ : ℂ) • fieldOp (couplingVec data₂ 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data₂ 0 μ ψ.2.2⟩
    congr 1
    have hmem_sum : ψ.1 ∈ createDomain (∑ _ : Unit, ((r : ℝ) : ℂ) • couplingVec data₂ 0 μ) := by
      simpa only [Finset.univ_unique, Finset.sum_singleton, ← hu μ] using
        Hf_form_domain_le_createDomain_couplingVec data₁ 0 μ ψ.2.2
    have hfield_eq : fieldOp (couplingVec data₁ 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data₁ 0 μ ψ.2.2⟩ =
        ((r : ℝ) : ℂ) • fieldOp (couplingVec data₂ 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data₂ 0 μ ψ.2.2⟩ := by
      have h1 : fieldOp (couplingVec data₁ 0 μ)
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data₁ 0 μ ψ.2.2⟩ =
          fieldOp (∑ _ : Unit, ((r : ℝ) : ℂ) • couplingVec data₂ 0 μ) ⟨ψ.1, hmem_sum⟩ :=
        fieldOp_congr_arg (by simpa only [Finset.univ_unique, Finset.sum_singleton] using hu μ) rfl _ _
      rw [h1, fieldOp_sum_real_smul Finset.univ (fun _ : Unit => r) (fun _ => couplingVec data₂ 0 μ)
        (fun _ => Hf_form_domain_le_createDomain_couplingVec data₂ 0 μ ψ.2.2) hmem_sum]
      simp
    rw [hfield_eq, smul_smul, ← Complex.ofReal_mul, he]
  have hU := toSelfAdjointOperator_conjUnitary_smul (LinearIsometryEquiv.refl ℂ _) zero_lt_one
    (fiberForm_isClosed data₁ c e₁ κ hc hκ P) (fiberForm_dense_domain data₁ c e₁ κ hc hκ P)
    (fiberForm_isClosed data₂ c e₂ κ hc hκ P) (fiberForm_dense_domain data₂ c e₂ κ hc hκ P)
    (fun _ => Iff.rfl) (fun ψ => by
      rw [one_mul, fiberForm_eval, fiberForm_eval]
      congr 2
      exact Finset.sum_congr rfl fun μ _ => congrArg (fun v => ‖v‖ ^ 2) (hkin μ ψ))
  rw [smulRealSelfAdjoint_one] at hU
  have hrefl : SelfAdjointOperator.conjUnitary (LinearIsometryEquiv.refl ℂ _)
      (fiberHamiltonian data₁ c e₁ κ hc hκ P) = fiberHamiltonian data₁ c e₁ κ hc hκ P := by
    apply SelfAdjointOperator.ext
    refine LinearPMap.ext (Submodule.ext fun x => ?_) (fun x hx1 hx2 => ?_)
    · change x ∈ (LinearPMap.conjUnitary (LinearIsometryEquiv.refl ℂ _)
        (fiberHamiltonian data₁ c e₁ κ hc hκ P).toPMap).domain ↔ _
      rw [conjUnitary_domain]
      exact ⟨fun ⟨y, hy, h⟩ => by simpa using h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    · exact conjUnitary_apply (LinearIsometryEquiv.refl ℂ _)
        (fiberHamiltonian data₁ c e₁ κ hc hκ P).toPMap ⟨x, hx2⟩
  exact hrefl.symm.trans hU

/-- Helper: composition of positive real scalar multiples `smulRealSelfAdjoint`. -/
private lemma smulRealSelfAdjoint_smulRealSelfAdjoint {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (T : SelfAdjointOperator ℌ) :
    smulRealSelfAdjoint a ha (smulRealSelfAdjoint b hb T) =
      smulRealSelfAdjoint (a * b) (mul_pos ha hb) T := by
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext rfl fun x _ _ => ?_
  change (a : ℂ) • ((b : ℂ) • T.toPMap ⟨x, _⟩) = ((a * b : ℝ) : ℂ) • T.toPMap ⟨x, _⟩
  rw [smul_smul, Complex.ofReal_mul]

/-- **Paper II, Lemma 2.3(i) (`lem:scaling`, Operator Scaling Identity)**:
for every `m > 0`, `Λ > 0`, `e : ℝ`, `a > 0`, and `P : Vec3`, the momentum-dilation unitary
`Γ(D_{a⁻¹})` satisfies
`Γ(D_{a⁻¹}) H_{m, Λ, e}(P) Γ(D_{a⁻¹})⁻¹ = a⁻¹ • H_{a m, a Λ, e}(a P)`. -/
theorem pfFiberHamiltonian_dilateUnitary {m Λ : ℝ} (e : ℝ) {a : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (ha : 0 < a)
    (P : Vec3) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha)))
        (pfFiberHamiltonian m Λ e hm hΛ P) =
      smulRealSelfAdjoint a⁻¹ (inv_pos.mpr ha)
        (pfFiberHamiltonian (a * m) (a * Λ) e (mul_pos ha hm) (mul_pos ha hΛ) (a • P)) := by
  have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
  have hdil := fiberHamiltonian_dilateUnitary (pfSharpCutoffData Λ hΛ) (1 / m) e 1
    (by positivity) one_pos P ha_inv
  have hu_dil : ∀ μ : Fin 3,
      couplingVec ((pfSharpCutoffData Λ hΛ).dilate ha_inv) 0 μ =
        ((a⁻¹ : ℝ) : ℂ) • couplingVec (pfSharpCutoffData (a * Λ) (mul_pos ha hΛ)) 0 μ := fun μ => by
    have hd0 := dilateUnitary_couplingVec (pfSharpCutoffData Λ hΛ) ha_inv 0 μ
    rw [smul_zero] at hd0
    rw [← hd0, couplingVec_pfSharpCutoffData_zero hΛ μ, couplingVec_pfSharpCutoffData_zero (mul_pos ha hΛ) μ]
    have h1 := dilateUnitary_pfCouplingVec ha_inv hΛ μ
    have hdiv : Λ / a⁻¹ = a * Λ := by rw [div_inv_eq_mul, mul_comm]
    have hvec : pfCouplingVec (div_pos hΛ ha_inv) μ = pfCouplingVec (mul_pos ha hΛ) μ := by
      congr 1
    exact h1.trans (congrArg (((a⁻¹ : ℝ) : ℂ) • ·) hvec)
  have hP_eq : a⁻¹⁻¹ • P = a • P := by rw [inv_inv]
  have hκ_pos : 0 < 1 / Real.sqrt a⁻¹ := by positivity
  have hstep1 : fiberHamiltonian ((pfSharpCutoffData Λ hΛ).dilate ha_inv) (1 / m) (a⁻¹⁻¹ * e)
        (1 / Real.sqrt a⁻¹) (by positivity) hκ_pos (a⁻¹⁻¹ • P) =
      fiberHamiltonian (pfSharpCutoffData (a * Λ) (mul_pos ha hΛ)) (1 / m) e
        (1 / Real.sqrt a⁻¹) (by positivity) hκ_pos (a • P) := by
    rw [hP_eq]
    exact fiberHamiltonian_congr_coupling_real_scale _ _ (1 / m) (a⁻¹⁻¹ * e) e
      (1 / Real.sqrt a⁻¹) a⁻¹ (by positivity) hκ_pos (a • P) hu_dil
      (by rw [inv_inv]; field_simp [ha.ne'])
  have hstep2 := fiberHamiltonian_eq_smul_unit_kappa (pfSharpCutoffData (a * Λ) (mul_pos ha hΛ))
    (1 / m) e (1 / Real.sqrt a⁻¹) (by positivity) hκ_pos (a • P)
  have hsq_eq : (1 / Real.sqrt a⁻¹) ^ 2 = a := by
    rw [div_pow, one_pow, Real.sq_sqrt ha_inv.le, one_div, inv_inv]
  have hc_eq : (1 / m) / (1 / Real.sqrt a⁻¹) ^ 2 = 1 / (a * m) := by
    rw [hsq_eq]; field_simp [hm.ne', ha.ne']
  have hcoef : (a⁻¹) ^ 2 * (1 / Real.sqrt a⁻¹) ^ 2 = a⁻¹ := by
    rw [hsq_eq]; field_simp [ha.ne']
  unfold pfFiberHamiltonian
  rw [hdil, hstep1, hstep2, smulRealSelfAdjoint_smulRealSelfAdjoint]
  have hfin : ∀ (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂),
      r₁ = r₂ → c₁ = c₂ →
      smulRealSelfAdjoint r₁ hr₁ (fiberHamiltonian (pfSharpCutoffData (a * Λ) (mul_pos ha hΛ)) c₁ e 1 hc₁ one_pos (a • P)) =
      smulRealSelfAdjoint r₂ hr₂ (fiberHamiltonian (pfSharpCutoffData (a * Λ) (mul_pos ha hΛ)) c₂ e 1 hc₂ one_pos (a • P)) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  exact hfin _ _ _ _ _ _ _ _ hcoef hc_eq

/-- **Paper II, Lemma 2.3(i) (`lem:scaling`, Energy Scaling Law)**:
`E_{m, Λ, e}(P) = a⁻¹ * E_{a m, a Λ, e}(a P)` for all `m > 0, Λ > 0, e ∈ ℝ, a > 0, P ∈ ℝ³`. -/
theorem pfFiberEnergy_scaling (m Λ e a : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (ha : 0 < a) (P : Vec3) :
    pfFiberEnergy m Λ e P = a⁻¹ * pfFiberEnergy (a * m) (a * Λ) e (a • P) := by
  rw [pfFiberEnergy_eq hm hΛ P, pfFiberEnergy_eq (mul_pos ha hm) (mul_pos ha hΛ) (a • P)]
  have hconj := pfFiberHamiltonian_dilateUnitary e hm hΛ ha P
  have hinf1 := infSpectrum_conjUnitary
    (secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha)))
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap
  rw [← hinf1]
  change infSpectrum (SelfAdjointOperator.conjUnitary
      (secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha)))
      (pfFiberHamiltonian m Λ e hm hΛ P)).toPMap = _
  rw [congrArg (fun S : SelfAdjointOperator Fock3 => infSpectrum S.toPMap) hconj]
  exact infSpectrum_smul_pos
    (pfFiberHamiltonian (a * m) (a * Λ) e (mul_pos ha hm) (mul_pos ha hΛ) (a • P)).isSelfAdjoint
    (fiberHamiltonian_bddBelow _ _ _ _ _ _ _) (inv_pos.mpr ha)

/-- **Paper II, Lemma 2.3(i) (`lem:scaling`, Ground-State Existence & Uniqueness Transfer)**:
the momentum-dilation unitary `Γ(D_{a⁻¹})` transfers normalized ground states and uniqueness
between `H_{m, Λ, e}(P)` and `H_{a m, a Λ, e}(a P)`. -/
theorem pfFiberHamiltonian_scaling_transfer {m Λ e a : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (ha : 0 < a)
    (P : Vec3) :
    let U := secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha))
    let T₁ := pfFiberHamiltonian m Λ e hm hΛ P
    let T₂ := pfFiberHamiltonian (a * m) (a * Λ) e (mul_pos ha hm) (mul_pos ha hΛ) (a • P)
    infSpectrum T₁.toPMap = a⁻¹ * infSpectrum T₂.toPMap ∧
    (∀ ψ : Fock3, IsNormalizedGroundState T₁ ψ ↔ IsNormalizedGroundState T₂ (U ψ)) ∧
    ((∃ ψ : Fock3, IsNormalizedGroundState T₁ ψ) ↔ (∃ φ : Fock3, IsNormalizedGroundState T₂ φ)) ∧
    (HasUniqueGroundState T₁ ↔ HasUniqueGroundState T₂) := by
  intro U T₁ T₂
  refine lemma_scaling_operator U T₁ T₂ (fiberHamiltonian_bddBelow _ _ _ _ _ _ _) ha ?_
  have hconj := congrArg SelfAdjointOperator.toPMap (pfFiberHamiltonian_dilateUnitary e hm hΛ ha P)
  exact hconj.trans (LinearPMap.ext rfl fun _ _ _ => rfl)

/-- Polarization-frame unitary equivalence for the 3D sharp-cutoff fiber Hamiltonian. -/
theorem pfFiberHamiltonian_polEquiv (pol : PolarizationFrame 3) {m Λ e : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol))
        (fiberHamiltonianPol pol (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P) =
      pfFiberHamiltonian m Λ e hm hΛ P :=
  fiberHamiltonian_polEquiv pol (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- **Paper II, Section 2.2 (`lem:scaling` + `rem:units`) Concrete Unit Conversions**:
1. `h_ls(m, Λ, e) = h_ls(1, Λ/m, √(4 π α))` and `m_eff(m, Λ, e) = m · h_ls(1, Λ/m, √(4 π α))`,
2. `h_ls(1, λ, √(4 π α)) = h_ls(π/λ, π, -√(4 π α))` (computational band `|k| ≤ π`, `c = λ / π`). -/
theorem paperII_unit_conversions :
    (∀ m Λ e : ℝ, 0 < m → 0 < Λ →
      let α := e ^ 2 / (4 * Real.pi)
      hLsOf (pfFiberEnergy m Λ e) m =
        hLsOf (pfFiberEnergy 1 (Λ / m) (Real.sqrt (4 * Real.pi * α))) 1 ∧
      mEffOf (pfFiberEnergy m Λ e) m =
        ENNReal.ofReal m * hLsOf (pfFiberEnergy 1 (Λ / m) (Real.sqrt (4 * Real.pi * α))) 1) ∧
    (∀ α lam : ℝ, 0 < α → 0 < lam →
      hLsOf (pfFiberEnergy 1 lam (Real.sqrt (4 * Real.pi * α))) 1 =
        hLsOf (pfFiberEnergy (Real.pi / lam) Real.pi (-Real.sqrt (4 * Real.pi * α)))
          (Real.pi / lam)) :=
  paperII_unit_conversions_of_scaling pfFiberEnergy pfFiberEnergy_scaling pfFiberEnergy_charge_sign

/-! #### Concrete `RealFiberSystem` and Core Commutator Hypotheses -/

/-- Velocity operator `V_{Λ, e, μ}` extended to the common fiber form domain `fiberFormDomain 3`. -/
private def pfVelocityFormMap {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3) :
    fiberFormDomain 3 →ₗ[ℂ] Fock3 where
  toFun ψ :=
    (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ +
      (e : ℂ) • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩
  map_add' ψ φ := by
    have hPf : (Pf 3 μ).toPMap ⟨ψ.1 + φ.1, (Submodule.mem_iInf _).mp (ψ + φ).2.1 μ⟩ =
        (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ +
        (Pf 3 μ).toPMap ⟨φ.1, (Submodule.mem_iInf _).mp φ.2.1 μ⟩ :=
      (Pf 3 μ).toPMap.map_add ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩
        ⟨φ.1, (Submodule.mem_iInf _).mp φ.2.1 μ⟩
    have hA : fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨ψ.1 + φ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ (ψ + φ).2.2⟩ =
        fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩ +
        fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ φ.2.2⟩ :=
      (fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)).map_add
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩
        ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ φ.2.2⟩
    change (Pf 3 μ).toPMap ⟨ψ.1 + φ.1, _⟩ + (e : ℂ) • fieldOp _ ⟨ψ.1 + φ.1, _⟩ = _
    rw [hPf, hA, smul_add]
    abel
  map_smul' c ψ := by
    have hPf : (Pf 3 μ).toPMap ⟨c • ψ.1, (Submodule.mem_iInf _).mp (c • ψ).2.1 μ⟩ =
        c • (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ :=
      (Pf 3 μ).toPMap.map_smul c ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩
    have hA : fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨c • ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ (c • ψ).2.2⟩ =
        c • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩ :=
      (fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)).map_smul c
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩
    change (Pf 3 μ).toPMap ⟨c • ψ.1, _⟩ + (e : ℂ) • fieldOp _ ⟨c • ψ.1, _⟩ = _
    rw [hPf, hA, RingHom.id_apply, smul_add, smul_comm (e : ℂ) c]

private lemma fiberKinMap_eq_sub_pfVelocityFormMap {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (P : Vec3)
    (μ : Fin 3) (ψ : fiberFormDomain 3) :
    fiberKinMap (pfSharpCutoffData Λ hΛ) e P μ ψ =
      ((P μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ := by
  change ((P μ : ℝ) : ℂ) • ψ.1 - (Pf 3 μ).toPMap _ - (e : ℂ) • fieldOp _ _ =
    ((P μ : ℝ) : ℂ) • ψ.1 - ((Pf 3 μ).toPMap _ + (e : ℂ) • fieldOp _ _)
  abel

private lemma pfVelocityFormMap_eq_pfVelocity {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3)
    (ψ : (Hf 3).toPMap.domain) (hψ : ψ.1 ∈ fiberFormDomain 3) :
    pfVelocityFormMap hΛ e μ ⟨ψ.1, hψ⟩ = pfVelocity hΛ e μ ψ :=
  congrArg₂ (· + ·)
    (congrArg (Pf 3 μ).toPMap (Subtype.ext rfl))
    (congrArg ((e : ℂ) • ·) (fieldOp_congr_arg (couplingVec_pfSharpCutoffData_zero hΛ μ) rfl _ _))

/-- Concrete `RealFiberSystem 3 Fock3` for the 3D sharp-cutoff Pauli–Fierz model. -/
def pfRealFiberSystem {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    RealFiberSystem 3 Fock3 where
  m := m
  hm := hm
  H P := pfFiberHamiltonian m Λ e hm hΛ (WithLp.toLp 2 P)
  hB P := fiberHamiltonian_bddBelow (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos
    (WithLp.toLp 2 P)
  Qf := fiberFormDomain 3
  hdom P := by
    dsimp only [pfFiberHamiltonian]
    rw [fiberHamiltonian_form_eq]
    rfl
  V μ := pfVelocityFormMap hΛ e μ
  V_symm μ ψ χ := by
    dsimp only [pfVelocityFormMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    have hPf : ⟪ψ.1, (Pf 3 μ).toPMap ⟨χ.1, (Submodule.mem_iInf _).mp χ.2.1 μ⟩⟫_ℂ =
        ⟪(Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩, χ.1⟫_ℂ :=
      ((Pf 3 μ).isSymmetric ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩
        ⟨χ.1, (Submodule.mem_iInf _).mp χ.2.1 μ⟩).symm
    have hA : ⟪ψ.1, fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨χ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ χ.2.2⟩⟫_ℂ =
        ⟪fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩, χ.1⟫_ℂ :=
      (fieldOp_isFormalAdjoint (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩
        ⟨χ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ χ.2.2⟩).symm
    rw [hPf, hA]
  hform_eq P ψ := by
    have heval : ∀ Q : Vec3,
        ((pfFiberHamiltonian m Λ e hm hΛ Q).form
            (fiberHamiltonian_bddBelow _ _ _ _ _ _ _)).eval
          ⟨ψ.1, by dsimp only [pfFiberHamiltonian]; rw [fiberHamiltonian_form_eq]; exact ψ.2⟩ =
        (1 / (2 * m)) * (∑ μ : Fin 3, ‖((Q μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2) +
          ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ.1, ψ.2.2⟩ := fun Q => by
      have hfq := fiberHamiltonian_form_eq (pfSharpCutoffData Λ hΛ) (1 / m) e 1
        (by positivity : 0 < 1 / m) one_pos Q
      have hev_congr : ∀ (q₁ q₂ : SemiboundedForm Fock3) (hq : q₁ = q₂) (h1 : ψ.1 ∈ q₁.domain)
          (h2 : ψ.1 ∈ q₂.domain), q₁.eval ⟨ψ.1, h1⟩ = q₂.eval ⟨ψ.1, h2⟩ := by
        rintro q _ rfl _ _; rfl
      refine (hev_congr _ _ hfq _ ψ.2).trans ?_
      rw [fiberForm_eval]
      simp only [one_pow, one_mul]
      have hdiv : 1 / m / 2 = 1 / (2 * m) := by ring
      rw [hdiv]
      congr 2
      exact Finset.sum_congr rfl fun μ _ =>
        congrArg (fun v => ‖v‖ ^ 2) (fiberKinMap_eq_sub_pfVelocityFormMap hΛ e Q μ ψ)
    have hP := heval (WithLp.toLp 2 P)
    have h0 := heval 0
    have h0_toLp : (WithLp.toLp 2 (0 : Fin 3 → ℝ) : Vec3) = 0 := rfl
    rw [hP, h0_toLp, h0]
    have hsum_exp : ∑ μ : Fin 3, ‖((P μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 =
        (∑ μ : Fin 3, ‖((0 : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2) -
        2 * (∑ μ : Fin 3, P μ * (⟪ψ.1, pfVelocityFormMap hΛ e μ ψ⟫_ℂ).re) +
        (∑ μ : Fin 3, P μ ^ 2) * ‖ψ.1‖ ^ 2 := by
      have hterm : ∀ μ : Fin 3,
          ‖((P μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 =
            ‖((0 : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 -
            2 * (P μ * (⟪ψ.1, pfVelocityFormMap hΛ e μ ψ⟫_ℂ).re) +
            P μ ^ 2 * ‖ψ.1‖ ^ 2 := fun μ => by
        rw [Complex.ofReal_zero, zero_smul, zero_sub, norm_neg, norm_sub_sq (𝕜 := ℂ),
          norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
    have hP_sum : ∑ μ : Fin 3, ‖(((WithLp.toLp 2 P : Vec3) μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 =
        ∑ μ : Fin 3, ‖((P μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 := rfl
    have h0_sum : ∑ μ : Fin 3, ‖(((0 : Vec3) μ : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 =
        ∑ μ : Fin 3, ‖((0 : ℝ) : ℂ) • ψ.1 - pfVelocityFormMap hΛ e μ ψ‖ ^ 2 := rfl
    rw [hP_sum, h0_sum, hsum_exp]
    field_simp [hm.ne']
    ring
  diamagnetic P := pfFiberHamiltonian_diamagnetic hm hΛ (WithLp.toLp 2 P)

/-- `D(H_f) ≤ fiberFormDomain 3` (since `D(H_f) ≤ D(P_{f, μ})` and `D(H_f) ≤ Q(H_f)`). -/
private lemma Hf_domain_le_fiberFormDomain3 : (Hf 3).toPMap.domain ≤ fiberFormDomain 3 := fun _ hψ =>
  ⟨(Submodule.mem_iInf _).mpr fun μ => Hf_domain_le_Pf_domain μ hψ,
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hψ⟩

/-- Domain inclusion `pfFinCore ≤ D(H_{m, Λ, e}(0))`. -/
private lemma pfFinCore_le_pfFiberHamiltonian_zero_domain {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    pfFinCore ≤ (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain :=
  pfFinCore_eq_ballCore ▸
    (fiberHamiltonian_hasCore_ballCore (pfSharpCutoffData Λ hΛ) (1 / m) e 1
      (by positivity) one_pos 0).le_domain

/-- Exact momentum-shift formula on `D(H(0))`:
`H(-k) φ = H(0) φ + (1/m) ∑_ν k_ν V_ν φ + (‖k‖² / (2m)) φ`. -/
private lemma pfFiberHamiltonian_shift {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (k : Vec3) (φ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain) :
    (pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap
        ⟨φ.1, by
          dsimp only [pfFiberHamiltonian]
          rw [fiberHamiltonian_domain_eq]
          exact fiberHamiltonian_mem_inter φ.2⟩ =
      (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ +
        ((1 / m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) •
          pfVelocity hΛ e ν ⟨φ.1, (fiberHamiltonian_mem_inter φ.2).1⟩) +
        ((‖k‖ ^ 2 / (2 * m) : ℝ) : ℂ) • φ.1 := by
  have hmem : φ.1 ∈ (Hf 3).toPMap.domain ⊓ (PfSq 3).toPMap.domain := fiberHamiltonian_mem_inter φ.2
  have h1 := fiberHamiltonian_apply_eq_sum (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos (-k)
    ⟨φ.1, by rw [fiberHamiltonian_domain_eq]; exact hmem⟩
  have h0 := fiberHamiltonian_apply_eq_sum (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0 φ
  have hsub := fiberSumOp_sub (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (-k) 0 ⟨φ.1, hmem⟩
  have hdiff : (pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap
        ⟨φ.1, by dsimp only [pfFiberHamiltonian]; rw [fiberHamiltonian_domain_eq]; exact hmem⟩ -
      (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ =
      (((1 / m / 2) * ‖-k - 0‖ ^ 2 : ℝ) : ℂ) • φ.1 +
      ((1 / m : ℝ) : ℂ) • ∑ ν : Fin 3, ((((-k) ν - (0 : Vec3) ν : ℝ) : ℂ) •
        (shiftedPfMap 0 ν ⟨φ.1, hmem.2.1⟩ -
          (e : ℂ) • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 ν)
            ⟨φ.1, Hf_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 ν hmem.1⟩)) := by
    exact (congrArg₂ (· - ·) h1 h0).trans hsub
  have hterm : ∀ ν : Fin 3,
      ((((-k) ν - (0 : Vec3) ν : ℝ) : ℂ) •
        (shiftedPfMap 0 ν ⟨φ.1, hmem.2.1⟩ -
          (e : ℂ) • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 ν)
            ⟨φ.1, Hf_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 ν hmem.1⟩)) =
      (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hmem.1⟩ := fun ν => by
    have hk_neg : ((-k) ν - (0 : Vec3) ν : ℝ) = -(k ν) := by simp
    have hsh : shiftedPfMap 0 ν ⟨φ.1, hmem.2.1⟩ = -(Pf 3 ν).toPMap ⟨φ.1, Hf_domain_le_Pf_domain ν hmem.1⟩ := by
      dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, zero_sub]
    have hA : fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 ν)
          ⟨φ.1, Hf_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 ν hmem.1⟩ =
        fieldOp (pfCouplingVec hΛ ν) ⟨φ.1, Hf_domain_le_createDomain_pfCoupling hΛ ν hmem.1⟩ :=
      fieldOp_congr_arg (couplingVec_pfSharpCutoffData_zero hΛ ν) rfl _ _
    rw [hk_neg, hsh, hA]
    unfold pfVelocity
    rw [Complex.ofReal_neg, neg_smul, smul_sub, smul_neg, neg_sub, sub_neg_eq_add, add_comm,
      ← smul_add]
  have hnorm : (1 / m / 2) * ‖-k - (0 : Vec3)‖ ^ 2 = ‖k‖ ^ 2 / (2 * m) := by
    rw [sub_zero, norm_neg]; ring
  rw [hnorm] at hdiff
  simp_rw [hterm] at hdiff
  have heq := eq_add_of_sub_eq hdiff
  rw [heq]
  abel

/-- Explicit differential action of `H(0)` on `pfFinCore`:
`H(0) χ = (1/(2m)) ∑_ν V_ν (V_ν χ) + H_f χ`. -/
private lemma pfFiberHamiltonian_zero_apply_pfFinCore {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (χ : Fock3) (hχ : χ ∈ pfFinCore) :
    (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
        ⟨χ, pfFinCore_le_pfFiberHamiltonian_zero_domain hm hΛ e hχ⟩ =
      ((1 / (2 * m) : ℝ) : ℂ) • (∑ ν : Fin 3,
        pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
      (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩ := by
  set lhs : Fock3 := (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
    ⟨χ, pfFinCore_le_pfFiberHamiltonian_zero_domain hm hΛ e hχ⟩
  set rhs : Fock3 :=
    ((1 / (2 * m) : ℝ) : ℂ) • (∑ ν : Fin 3,
      pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
        pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
    (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩
  -- Prove `lhs = rhs` by testing inner products against the dense domain `D(H_f)`.
  have hinner : ∀ φ : (Hf 3).toPMap.domain, ⟪φ.1, lhs - rhs⟫_ℂ = 0 := fun φ => by
    rw [inner_sub_right, sub_eq_zero]
    have hφ_q : φ.1 ∈ (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).domain :=
      Hf_domain_le_fiberFormDomain3 φ.2
    have hχ_q : χ ∈ (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).domain :=
      Hf_domain_le_fiberFormDomain3 (pfFinCore_le_Hf_domain hχ)
    have h1 : ⟪φ.1, lhs⟫_ℂ =
        (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).toSesq
          ⟨φ.1, hφ_q⟩ ⟨χ, hχ_q⟩ :=
      SemiboundedForm.associatedPMap_inner
        (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0)
        (fiberForm_dense_domain (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0)
        ⟨χ, pfFinCore_le_pfFiberHamiltonian_zero_domain hm hΛ e hχ⟩ ⟨φ.1, hφ_q⟩
    have h2 : (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).toSesq
          ⟨φ.1, hφ_q⟩ ⟨χ, hχ_q⟩ =
        ((1 / m / 2 : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨φ.1, hφ_q⟩,
            fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨χ, hχ_q⟩⟫_ℂ) +
        ((1 ^ 2 : ℝ) : ℂ) * ((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨φ.1, hφ_q.2⟩ ⟨χ, hχ_q.2⟩ := rfl
    have hHf_eq : ((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨φ.1, hφ_q.2⟩ ⟨χ, hχ_q.2⟩ =
        ⟪φ.1, (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩⟫_ℂ :=
      selfAdjoint_form_toSesq_eq_inner (Hf_bddBelow 3) ⟨φ.1, hφ_q.2⟩ ⟨χ, pfFinCore_le_Hf_domain hχ⟩
    have hkin_term : ∀ ν : Fin 3,
        ⟪fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨φ.1, hφ_q⟩,
          fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨χ, hχ_q⟩⟫_ℂ =
        ⟪φ.1, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩⟫_ℂ := fun ν => by
      rw [fiberKinMap_eq_sub_pfVelocityFormMap, fiberKinMap_eq_sub_pfVelocityFormMap]
      simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, zero_sub,
        inner_neg_left, inner_neg_right, neg_neg]
      rw [pfVelocityFormMap_eq_pfVelocity hΛ e ν φ hφ_q,
        pfVelocityFormMap_eq_pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩ hχ_q]
      exact pfVelocity_isFormalAdjoint hΛ e ν φ
        ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩
    rw [h1, h2, hHf_eq]
    simp_rw [hkin_term]
    dsimp only [rhs]
    rw [inner_add_right, inner_smul_right, inner_sum]
    have hdiv : (1 / m / 2 : ℝ) = 1 / (2 * m) := by ring
    rw [hdiv]
    simp only [one_pow, Complex.ofReal_one, one_mul]
  have horth : lhs - rhs ∈ ((Hf 3).toPMap.domain)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro φ hφ
    exact hinner ⟨φ, hφ⟩
  have hdense : Dense ((Hf 3).toPMap.domain : Set Fock3) := (Hf 3).isSelfAdjoint.dense_domain
  have hbot : ((Hf 3).toPMap.domain)ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure,
      Submodule.dense_iff_topologicalClosure_eq_top.mp hdense, Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at horth
  exact sub_eq_zero.mp horth

/-- Existence of a countable graph-dense sequence `Φ : ℕ → pfFinCore` for `H(0)`. -/
private lemma exists_countable_graph_dense_pfFinCore {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    ∃ Φ : ℕ → pfFinCore,
      ∀ φ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain,
        (φ.1, (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ) ∈
          closure (Set.range fun n : ℕ =>
            ((Φ n).1, (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
              ⟨(Φ n).1, pfFinCore_le_pfFiberHamiltonian_zero_domain hm hΛ e (Φ n).2⟩)) := by
  let T := pfFiberHamiltonian m Λ e hm hΛ 0
  have hcore_dom : pfFinCore ≤ T.toPMap.domain := pfFinCore_le_pfFiberHamiltonian_zero_domain hm hΛ e
  have hcore : T.toPMap.HasCore pfFinCore :=
    pfFinCore_eq_ballCore ▸
      fiberHamiltonian_hasCore_ballCore (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
  let G : Set (Fock3 × Fock3) :=
    Set.range fun χ : pfFinCore => (χ.1, T.toPMap ⟨χ.1, hcore_dom χ.2⟩)
  have : SecondCountableTopology Fock3 := UniformSpace.secondCountable_of_separable Fock3
  have : SecondCountableTopology (Fock3 × Fock3) := inferInstance
  have : TopologicalSpace.SeparableSpace (↥G) := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥G)
  have hG_ne : G.Nonempty := ⟨((0 : Fock3), T.toPMap ⟨0, hcore_dom pfFinCore.zero_mem⟩), ⟨0, rfl⟩⟩
  have hD_ne : D.Nonempty := by
    have : Nonempty (↥G) := hG_ne.to_subtype
    exact hD_dense.nonempty
  have : Countable (↥D) := hD_count.to_subtype
  have : Nonempty (↥D) := hD_ne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat (↥D)
  have hex : ∀ n : ℕ, ∃ χ : pfFinCore, (χ.1, T.toPMap ⟨χ.1, hcore_dom χ.2⟩) = ((enum n : ↥G) : Fock3 × Fock3) :=
    fun n => (enum n).1.2
  choose Φ hΦ using hex
  refine ⟨Φ, fun φ => ?_⟩
  have hmem : (φ.1, T.toPMap φ) ∈ (T.toPMap.domRestrict pfFinCore).closure.graph := by
    rw [hcore.closure_eq]
    exact T.toPMap.mem_graph φ
  have hcl : (T.toPMap.domRestrict pfFinCore).IsClosable :=
    T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  rw [← hcl.graph_closure_eq_closure_graph] at hmem
  have hG_eq : ((T.toPMap.domRestrict pfFinCore).graph : Set (Fock3 × Fock3)) = G := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, G, Set.mem_range]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨⟨x.1, x.2.1⟩, Prod.ext rfl ?_⟩
      exact (congrArg T.toPMap (Subtype.ext rfl)).symm
    · rintro ⟨χ, hχ⟩
      rcases Prod.mk.inj hχ with ⟨rfl, rfl⟩
      exact ⟨⟨χ.1, χ.2, hcore_dom χ.2⟩, rfl, congrArg T.toPMap (Subtype.ext rfl)⟩
  change (φ.1, T.toPMap φ) ∈ closure ((T.toPMap.domRestrict pfFinCore).graph : Set (Fock3 × Fock3)) at hmem
  rw [hG_eq] at hmem
  have hsub : G ⊆ closure (Set.range fun n : ℕ => ((Φ n).1, T.toPMap ⟨(Φ n).1, hcore_dom (Φ n).2⟩)) := by
    intro y hy
    have hy_cl : (⟨y, hy⟩ : ↥G) ∈ closure D := hD_dense ⟨y, hy⟩
    have hcont : Continuous (Subtype.val : ↥G → Fock3 × Fock3) := continuous_subtype_val
    have him := image_closure_subset_closure_image hcont ⟨⟨y, hy⟩, hy_cl, rfl⟩
    refine closure_mono ?_ him
    rintro z ⟨⟨w, hw⟩, hwD, rfl⟩
    obtain ⟨n, hn⟩ := henum ⟨⟨w, hw⟩, hwD⟩
    exact ⟨n, by dsimp only; rw [hΦ n, hn]⟩
  exact (closure_minimal hsub isClosed_closure) hmem

/-- Bundled witness satisfying every hypothesis of `CoreCommutator.partI_all_corollaries_of_pf_core`
for the concrete 3D sharp-cutoff Pauli–Fierz family `pfFiberEnergy`. -/
private lemma pfRealFiberSystem_core_hypotheses {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    ∃ S : RealFiberSystem 3 Fock3,
      S.m = m ∧
      (∀ P : Vec3, S.E P.ofLp = pfFiberEnergy m Λ e P) ∧
      (∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain) ∧
      ((Hf 3).toPMap.domain ≤ S.Qf) ∧
      (∀ (P : Vec3) (ψ : (Hf 3).toPMap.domain) (hHf : (Hf 3).toPMap.domain ≤ S.Qf),
        S.toFiberFamily.qForm P.ofLp ⟨ψ.1, hHf ψ.2⟩ = pfFiberFormOnHf hΛ S.m e P ψ) ∧
      (∀ (ψ : (S.H 0).toPMap.domain) (μ : Fin 3)
        (hdom : (S.H 0).toPMap.domain ≤ (Hf 3).toPMap.domain),
        S.V μ ⟨ψ.1, S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2⟩ =
          pfVelocity hΛ e μ ⟨ψ.1, hdom ψ.2⟩) ∧
      (∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain) ∧
      (∀ (k : Vec3) (φ : (S.H 0).toPMap.domain)
        (hdom_eq : (S.H (-k.ofLp)).toPMap.domain = (S.H 0).toPMap.domain)
        (hdom_Hf : (S.H 0).toPMap.domain ≤ (Hf 3).toPMap.domain),
        (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq]; exact φ.2⟩ =
          (S.H 0).toPMap φ +
            ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf φ.2⟩) +
            ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1) ∧
      (∀ g : OctElem,
        SelfAdjointOperator.conjUnitary (secondQuantUnitary (octRotUnitary g)) (S.H 0) = S.H 0) ∧
      (∃ hcore_dom : pfFinCore ≤ (S.H 0).toPMap.domain,
        (∀ (χ : Fock3) (hχ : χ ∈ pfFinCore),
          (S.H 0).toPMap ⟨χ, hcore_dom hχ⟩ =
            ((1 / (2 * S.m) : ℝ) : ℂ) • (∑ ν : Fin 3,
              pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
                pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
            (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩) ∧
        ∃ Φ : ℕ → pfFinCore,
          ∀ φ : (S.H 0).toPMap.domain,
            (φ.1, (S.H 0).toPMap φ) ∈
              closure (Set.range fun n : ℕ => ((Φ n).1, (S.H 0).toPMap ⟨(Φ n).1, hcore_dom (Φ n).2⟩))) := by
  let S := pfRealFiberSystem hm hΛ e
  refine ⟨S, rfl, fun P => ?_, fun P => ?_, Hf_domain_le_fiberFormDomain3,
    fun P ψ hHf => ?_, fun ψ μ hdom => ?_, fun k => ?_, fun k φ hdom_eq hdom_Hf => ?_,
    fun g => ?_, ⟨pfFinCore_le_pfFiberHamiltonian_zero_domain hm hΛ e, fun χ hχ => ?_, ?_⟩⟩
  · exact (pfFiberEnergy_eq hm hΛ P).symm
  · intro ψ hψ
    exact (fiberHamiltonian_mem_inter hψ).1
  · have hq := S.toFiberFamily_qForm_eq P.ofLp ⟨ψ.1, hHf ψ.2⟩
    refine hq.trans ?_
    have hfq := fiberHamiltonian_form_eq (pfSharpCutoffData Λ hΛ) (1 / m) e 1
      (by positivity : 0 < 1 / m) one_pos P
    have hev_congr : ∀ (q₁ q₂ : SemiboundedForm Fock3) (hq : q₁ = q₂) (h1 : ψ.1 ∈ q₁.domain)
        (h2 : ψ.1 ∈ q₂.domain), q₁.eval ⟨ψ.1, h1⟩ = q₂.eval ⟨ψ.1, h2⟩ := by
      rintro q _ rfl _ _; rfl
    refine (hev_congr _ _ hfq _ (hHf ψ.2)).trans ?_
    rw [fiberForm_eval]
    unfold pfFiberFormOnHf
    simp only [one_pow, one_mul]
    have hHf_eval : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ.1, (hHf ψ.2).2⟩ =
        (⟪ψ.1, (Hf 3).toPMap ψ⟫_ℂ).re :=
      congrArg Complex.re (selfAdjoint_form_toSesq_eq_inner (Hf_bddBelow 3) ⟨ψ.1, (hHf ψ.2).2⟩ ψ)
    rw [hHf_eval]
    have hdiv : 1 / m / 2 = 1 / (2 * m) := by ring
    rw [hdiv]
    congr 2
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [fiberKinMap_eq_sub_pfVelocityFormMap, pfVelocityFormMap_eq_pfVelocity hΛ e μ ψ (hHf ψ.2)]
  · exact pfVelocityFormMap_eq_pfVelocity hΛ e μ ⟨ψ.1, hdom ψ.2⟩ _
  · change (pfFiberHamiltonian m Λ e hm hΛ (WithLp.toLp 2 (-k))).toPMap.domain =
      (pfFiberHamiltonian m Λ e hm hΛ (WithLp.toLp 2 0)).toPMap.domain
    dsimp only [pfFiberHamiltonian]
    rw [fiberHamiltonian_domain_eq, fiberHamiltonian_domain_eq]
  · exact pfFiberHamiltonian_shift hm hΛ e k φ
  · have hrot := pfFiberHamiltonian_rotUnitary (e := e) hm hΛ 0 (octOrth g)
    have h0 : orthVecEquiv (octOrth g) (0 : Vec3) = 0 := map_zero _
    rw [h0] at hrot
    exact hrot
  · exact pfFiberHamiltonian_zero_apply_pfFinCore hm hΛ e χ hχ
  · exact exists_countable_graph_dense_pfFinCore hm hΛ e

end SharpCutoffModel

/-! ### 3. Unconditional Paper II Part I Main Theorems -/

section PartIMainTheorems

/-- **Paper II, Theorem 3.1 (`thm:partI`)**:
for ALL bare masses `m > 0`, UV cutoffs `Λ > 0`, shell cutoffs `0 < K ≤ Λ`, and charges `e ∈ ℝ`,
with `α = e² / (4 π)` and `σ = K / (2 m)`, without assuming ground-state existence or uniqueness:
1. `E_{m, Λ, e}(P) - E_{m, Λ, e}(0) ≤ (‖P‖² / (2 m)) · (partIBound α σ)⁻¹` for all `P ∈ ℝ³`, and
2. `ENNReal.ofReal (partIBound α σ) ≤ hLsOf (pfFiberEnergy m Λ e) m`. -/
theorem paperII_theorem_3_1 {m Λ K : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hK : 0 < K) (hKΛ : K ≤ Λ)
    (e : ℝ) :
    let α := e ^ 2 / (4 * Real.pi)
    let σ := K / (2 * m)
    (∀ P : Vec3, pfFiberEnergy m Λ e P - pfFiberEnergy m Λ e 0 ≤
      ‖P‖ ^ 2 / (2 * m) * (partIBound α σ)⁻¹) ∧
    ENNReal.ofReal (partIBound α σ) ≤ hLsOf (pfFiberEnergy m Λ e) m := by
  obtain ⟨S, hm_eq, hE_eq, hdom_Hf, hHf_le_Qf, hform_Hf, hV_eq, hdom_eq, hH_shift,
    hOct_H0, hcore_dom, hH0_core, Φ, hΦ_dense⟩ := pfRealFiberSystem_core_hypotheses (e := e) hm hΛ
  have hthm := partI_theorem_3_1_of_pf_core S hΛ hK hKΛ e hdom_Hf hHf_le_Qf
    (fun P ψ => hform_Hf P ψ hHf_le_Qf) (fun ψ μ => hV_eq ψ μ (hdom_Hf 0))
    hdom_eq (fun k φ => hH_shift k φ (hdom_eq k.ofLp) (hdom_Hf 0))
    hOct_H0 hcore_dom hH0_core Φ hΦ_dense
  have hfun : (fun P : Vec3 => S.E P.ofLp) = pfFiberEnergy m Λ e := funext hE_eq
  have hE0 : S.E 0 = pfFiberEnergy m Λ e 0 := hE_eq 0
  refine ⟨fun P => ?_, ?_⟩
  · have h1 := hthm.1 P
    rw [hm_eq, hE_eq P, hE0] at h1
    exact h1
  · have h2 := hthm.2
    rw [hm_eq, hfun] at h2
    exact h2

/-- **Paper II, Definition 2.2 (`h_ls ≥ 1`)**: for ALL `m > 0, Λ > 0, e ∈ ℝ`,
`1 ≤ hLsOf (pfFiberEnergy m Λ e) m` unconditionally. -/
theorem paperII_one_le_hLsOf {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    (1 : ENNReal) ≤ hLsOf (pfFiberEnergy m Λ e) m := by
  have hthm := (paperII_theorem_3_1 hm hΛ hΛ le_rfl e).2
  have h1 : (1 : ℝ) ≤ partIBound (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) := by
    have hα : 0 ≤ e ^ 2 / (4 * Real.pi) := by positivity
    have hσ : 0 < Λ / (2 * m) := by positivity
    have hx : 0 ≤ xK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) := by
      unfold xK
      have hlog : 0 < Real.log (1 + Λ / (2 * m)) := Real.log_pos (by linarith)
      positivity
    have hρ : 0 ≤ ρK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) := ρK_nonneg hα hσ
    unfold partIBound
    have hquot : 0 ≤ 2 * xK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m)) /
        (1 + ρK (e ^ 2 / (4 * Real.pi)) (Λ / (2 * m))) := div_nonneg (by linarith) (by linarith)
    linarith
  exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1).trans hthm

/-- All four Part I corollaries bundled directly from `CoreCommutator.partI_all_corollaries_of_pf_core`. -/
private theorem paperII_partI_all_corollaries :
    (∀ {m Λ e : ℝ}, 0 < m → 0 < Λ → e ≠ 0 →
      (1 : ENNReal) < ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (min Λ m / (2 * m))) ∧
      ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (min Λ m / (2 * m))) ≤
        hLsOf (pfFiberEnergy m Λ e) m) ∧
    (∀ {m Λ e : ℝ}, 0 < m → 0 < Λ → 1 ≤ Λ / m →
      let α := e ^ 2 / (4 * Real.pi)
      ENNReal.ofReal (1 + 0.3441 * α / (1 + 0.2985 * Real.sqrt α + 0.1252 * α)) ≤
        hLsOf (pfFiberEnergy m Λ e) m) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ENNReal.ofReal (8 / (3 * Real.pi) * Real.log (1 + lam / 2)) ≤
        Filter.liminf
          (fun α => (hLsOf (pfFiberEnergy 1 lam (Real.sqrt (4 * Real.pi * α))) 1 - 1) /
            ENNReal.ofReal α)
          (nhdsWithin 0 (Set.Ioi 0))) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ENNReal.ofReal (4 / (3 * Real.pi) * Real.sqrt (6 / Real.pi)) ≤
        Filter.liminf
          (fun α => hLsOf (pfFiberEnergy 1 lam (Real.sqrt (4 * Real.pi * α))) 1 /
            ENNReal.ofReal (Real.sqrt α))
          Filter.atTop) :=
  partI_all_corollaries_of_pf_core pfFiberEnergy (fun {_m _Λ e} hm hΛ =>
    pfRealFiberSystem_core_hypotheses (e := e) hm hΛ)

/-- **Paper II, Theorem 3.1 (Strict Mass Enhancement for `e ≠ 0`)**:
for ALL `m > 0`, `Λ > 0`, and `e ≠ 0`, `1 < ENNReal.ofReal (partIBound α (min Λ m / (2 m))) ≤ h_ls`. -/
theorem paperII_theorem_3_1_strict {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (he : e ≠ 0) :
    (1 : ENNReal) < ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (min Λ m / (2 * m))) ∧
    ENNReal.ofReal (partIBound (e ^ 2 / (4 * Real.pi)) (min Λ m / (2 * m))) ≤
      hLsOf (pfFiberEnergy m Λ e) m :=
  paperII_partI_all_corollaries.1 hm hΛ he

/-- **Paper II, Theorem A (Part 1) / Corollary 3.2 (`cor:partI-explicit`)**:
for ALL `m > 0`, `Λ > 0` with `Λ / m ≥ 1`, and ALL `e ∈ ℝ` (`α = e² / (4 π)`),
`h_ls(m, Λ, e) ≥ 1 + 0.3441 α / (1 + 0.2985 √α + 0.1252 α)`. -/
theorem paperII_corollary_3_2 {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hlam : 1 ≤ Λ / m) :
    let α := e ^ 2 / (4 * Real.pi)
    ENNReal.ofReal (1 + 0.3441 * α / (1 + 0.2985 * Real.sqrt α + 0.1252 * α)) ≤
      hLsOf (pfFiberEnergy m Λ e) m :=
  paperII_partI_all_corollaries.2.1 hm hΛ hlam

/-- **Paper II, Theorem A (Part 2) / Corollary 3.3 (`cor:partI-first-order`)**:
for EVERY `λ = Λ / m > 0`,
`liminf_{α ↓ 0} (h_ls(1, λ, √(4 π α)) - 1) / α ≥ (8 / (3 π)) log(1 + λ / 2)`. -/
theorem paperII_corollary_3_3 {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (8 / (3 * Real.pi) * Real.log (1 + lam / 2)) ≤
      Filter.liminf
        (fun α => (hLsOf (pfFiberEnergy 1 lam (Real.sqrt (4 * Real.pi * α))) 1 - 1) /
          ENNReal.ofReal α)
        (nhdsWithin 0 (Set.Ioi 0)) :=
  paperII_partI_all_corollaries.2.2.1 hlam

/-- **Paper II, Remark 3.4(ii) (`rem:partI-values`, Strong-Coupling Asymptotic)**:
for EVERY `λ = Λ / m > 0`,
`liminf_{α → +∞} h_ls(1, λ, √(4 π α)) / √α ≥ (4 / (3 π)) √(6 / π)`. -/
theorem paperII_remark_3_4_ii {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (4 / (3 * Real.pi) * Real.sqrt (6 / Real.pi)) ≤
      Filter.liminf
        (fun α => hLsOf (pfFiberEnergy 1 lam (Real.sqrt (4 * Real.pi * α))) 1 /
          ENNReal.ofReal (Real.sqrt α))
        Filter.atTop :=
  paperII_partI_all_corollaries.2.2.2 hlam

end PartIMainTheorems

end PauliFierzUV.PaperII.PartI
