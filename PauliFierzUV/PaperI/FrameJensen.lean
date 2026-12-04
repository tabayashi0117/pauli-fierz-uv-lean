import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
import PauliFierzUV.Foundations.Analysis.Basic

/-!
# Paper I, Section 4.3: Frame Jensen Inequality, Singular-Value Trace Equality, and Coherent Integrals

Paper I is arXiv:2610.34122. This module proves the operator-theoretic and integral core of
Section 4.3 (`sec4_upper`):
1. **Positive operator square root & trace on Hilbert space**:
   - Nonnegativity of the real spectrum of every positive bounded operator `B.IsPositive`,
     giving the canonical functional-calculus square root `opSqrt B := cfc Real.sqrt B` with
     `opSqrt B * opSqrt B = B` and `(opSqrt B).IsPositive`.
   - Basis-independent trace `opTrace b T : ℝ≥0∞` for positive operators and the cyclic identity
     `opTrace b₁ (S† ∘L S) = opTrace b₂ (S ∘L S†)`.
   - **Singular-value square-root trace equality (`opTrace_opSqrt_adjoint_mul_self_eq`)**:
     `Tr((T† T)^{1/2}) = Tr((T T†)^{1/2})` in `[0, ∞]` for every bounded operator `T : H₁ →L[ℂ] H₂`,
     proved via polynomial intertwining, `cfc` norm continuity, and monotone convergence (used at
     the start of Proposition 4.3 to pass from `Π' ρ Π'` to `φ Π' φ`).
2. **Lemma 4.2 (`lem:frame`, Jensen's inequality for a frame)**:
   For any measure space `(α, μ)`, measurable frame `Φ : α → H` satisfying
   `∫⁻ a, ENNReal.ofReal (‖⟪Φ a, f⟫‖²) dμ = ENNReal.ofReal (‖f‖²)` for all `f ∈ H`, countable
   Hilbert basis `b`, and bounded positive operator `B : H →L[ℂ] H`,
   `opTrace b (opSqrt B) ≤ ∫⁻ a, ENNReal.ofReal (‖Φ a‖ * √(Re ⟪Φ a, B (Φ a)⟫)) dμ`.
3. **Proposition 4.3 (`prop:coherent`) analytic integrals**:
   - Transverse longitudinal projection bound `‖P_k ξ̂‖ ≤ ‖k - ξ‖ / ‖ξ‖`.
   - Main-term coherent-state radial integral bound `≤ (π / 3) * (3 / t)` for `t ≥ 1`.
   - Exact 3D weight integral `∫_{ℝ³} (1 + |ξ|²)⁻² dξ = π²` and shift bound
     `(1 + |k - η|²)² ≤ (1 + 2π²)² (1 + |η|²)²` for `|k| < π`.
   - Far-field tail integral bound `∫_{τ > t} (R + τ)² exp(-τ² / (8 t²)) dτ ≤ 1160 t (R + t)²`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set Polynomial
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis

section OperatorSqrtAndTrace

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Every positive bounded operator on a complex Hilbert space has nonnegative real spectrum. -/
theorem spectrum_nonneg_of_isPositive {B : H →L[ℂ] H} (hB : B.IsPositive) :
    ∀ r ∈ spectrum ℝ B, 0 ≤ r := by
  intro r hr
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -r := by linarith
  -- Show `T := algebraMap ℝ (H →L[ℂ] H) r - B` is bijective, hence a unit, contradicting `r ∈ σ(B)`.
  set T : H →L[ℂ] H := algebraMap ℝ (H →L[ℂ] H) r - B
  have hbound : ∀ x : H, (-r) * ‖x‖ ^ 2 ≤ -(⟪x, T x⟫_ℂ).re := by
    intro x
    have hBx : 0 ≤ (⟪x, B x⟫_ℂ).re := hB.re_inner_nonneg_right x
    have hTx : T x = r • x - B x := by
      simp [T, Algebra.algebraMap_eq_smul_one]
    have hrx : ⟪x, r • x⟫_ℂ = (r : ℂ) * ⟪x, x⟫_ℂ := by
      rw [← Complex.coe_smul, inner_smul_right]
    have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [hTx, inner_sub_right, hrx, Complex.sub_re, Complex.re_ofReal_mul, hxx]
    linarith
  have hnorm_ge : ∀ x : H, (-r) * ‖x‖ ≤ ‖T x‖ := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := hbound x
      have hcs : -(⟪x, T x⟫_ℂ).re ≤ ‖x‖ * ‖T x‖ := by
        calc -(⟪x, T x⟫_ℂ).re ≤ |(⟪x, T x⟫_ℂ).re| := neg_le_abs _
          _ ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
      nlinarith
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hnorm_ge x
    rw [hx, norm_zero] at h1
    have hnx : ‖x‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (le_antisymm hnx (norm_nonneg x))
  have hanti : AntilipschitzWith ⟨(-r)⁻¹, inv_nonneg.2 hpos.le⟩ T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h1 := hnorm_ge (x - y)
    change ‖x - y‖ ≤ (-r)⁻¹ * ‖T (x - y)‖
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    linarith
  have hclosed : IsClosed (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) := by
    simpa [LinearMap.coe_range] using hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace (LinearMap.range (T : H →ₗ[ℂ] H)) := hclosed.completeSpace_coe
  have horth : (LinearMap.range (T : H →ₗ[ℂ] H))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h0 : ⟪T y, y⟫_ℂ = 0 := hy (T y) ⟨y, rfl⟩
    have h0' : ⟪y, T y⟫_ℂ = 0 := by rw [← inner_conj_symm, h0, map_zero]
    have h1 := hbound y
    rw [h0', Complex.zero_re, neg_zero] at h1
    have hny : ‖y‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg y])
  have hsurj : Function.Surjective T := by
    have htop : LinearMap.range (T : H →ₗ[ℂ] H) = ⊤ := by
      have := Submodule.orthogonal_orthogonal (LinearMap.range (T : H →ₗ[ℂ] H))
      rw [horth, Submodule.bot_orthogonal_eq_top] at this
      exact this.symm
    intro y
    have hy : y ∈ LinearMap.range (T : H →ₗ[ℂ] H) := by rw [htop]; trivial
    exact hy
  have hunit : IsUnit T := T.isUnit_iff_bijective.2 ⟨hinj, hsurj⟩
  exact hr hunit

/-- Positive operator square root `B^{1/2} := cfc Real.sqrt B` on `H →L[ℂ] H`. -/
def opSqrt (B : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (Real.sqrt : ℝ → ℝ) B

lemma isSelfAdjoint_of_isPositive {B : H →L[ℂ] H} (hB : B.IsPositive) : IsSelfAdjoint B :=
  B.isSelfAdjoint_iff_isSymmetric.2 hB.isSymmetric

lemma opSqrt_isSelfAdjoint (B : H →L[ℂ] H) : IsSelfAdjoint (opSqrt B) := by
  unfold opSqrt
  exact cfc_predicate Real.sqrt B

lemma opSqrt_adjoint (B : H →L[ℂ] H) : (opSqrt B).adjoint = opSqrt B :=
  opSqrt_isSelfAdjoint B

lemma opSqrt_mul_self {B : H →L[ℂ] H} (hB : B.IsPositive) : opSqrt B * opSqrt B = B := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_isPositive hB
  unfold opSqrt
  rw [← cfc_mul Real.sqrt Real.sqrt B Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) B = cfc (fun x : ℝ => x) B :=
    cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_isPositive hB x hx)
  rw [hcongr, cfc_id' ℝ B hsa]

lemma opSqrt_comp_self {B : H →L[ℂ] H} (hB : B.IsPositive) :
    (opSqrt B).comp (opSqrt B) = B :=
  opSqrt_mul_self hB

lemma opSqrt_isPositive {B : H →L[ℂ] H} (hB : B.IsPositive) : (opSqrt B).IsPositive := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_isPositive hB
  let Q : H →L[ℂ] H := cfc (fun t : ℝ => Real.sqrt (Real.sqrt t)) B
  have hQsa : IsSelfAdjoint Q := cfc_predicate _ B
  have hQmul : Q * Q = opSqrt B := by
    unfold opSqrt Q
    rw [← cfc_mul (fun t => Real.sqrt (Real.sqrt t)) (fun t => Real.sqrt (Real.sqrt t)) B
      (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn
      (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn]
    exact cfc_congr fun x _ => Real.mul_self_sqrt (Real.sqrt_nonneg x)
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(opSqrt B).isSelfAdjoint_iff_isSymmetric.1 (opSqrt_isSelfAdjoint B), fun x => ?_⟩
  rw [← hQmul]
  have hQsym : (Q : H →ₗ[ℂ] H).IsSymmetric := Q.isSelfAdjoint_iff_isSymmetric.1 hQsa
  have hinner : ⟪(Q * Q) x, x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := hQsym (Q x) x
  rw [hinner]
  have hre : (⟪Q x, Q x⟫_ℂ).re = ‖Q x‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (Q x)
  have him : (⟪Q x, Q x⟫_ℂ).im = 0 := by
    simpa [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) (Q x)
  rw [RCLike.nonneg_iff, RCLike.re_to_complex, RCLike.im_to_complex, hre]
  exact ⟨sq_nonneg _, him⟩

lemma norm_opSqrt_apply_sq {B : H →L[ℂ] H} (hB : B.IsPositive) (x : H) :
    ‖opSqrt B x‖ ^ 2 = (⟪x, B x⟫_ℂ).re := by
  have hsym : (opSqrt B : H →ₗ[ℂ] H).IsSymmetric :=
    (opSqrt B).isSelfAdjoint_iff_isSymmetric.1 (opSqrt_isSelfAdjoint B)
  have hinner : ⟪opSqrt B x, opSqrt B x⟫_ℂ = ⟪x, B x⟫_ℂ := by
    calc ⟪opSqrt B x, opSqrt B x⟫_ℂ
        = ⟪x, opSqrt B (opSqrt B x)⟫_ℂ := hsym x (opSqrt B x)
      _ = ⟪x, B x⟫_ℂ := by rw [← ContinuousLinearMap.comp_apply, opSqrt_comp_self hB]
  have hre := congrArg Complex.re hinner
  have hself : (⟪opSqrt B x, opSqrt B x⟫_ℂ).re = ‖opSqrt B x‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (opSqrt B x)
  rwa [hself] at hre

omit [CompleteSpace H] in
/-- Parseval's identity in `ℝ≥0∞` for any Hilbert basis `b`. -/
lemma parseval_ennreal {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i : ι, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hsum := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  have hpt : (fun i : ι => Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ))
      = fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    funext i
    change (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪b i, x⟫_ℂ‖ ^ 2
    rw [← inner_conj_symm x (b i)]
    have hmul : starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; norm_cast
    rw [hmul, Complex.ofReal_re]
  have hxx : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hsum' : HasSum (fun i : ι => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    rw [← hpt, ← hxx]
    exact hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsum'.summable, hsum'.tsum_eq]

/-- Trace of a bounded operator `T : H →L[ℂ] H` in `ℝ≥0∞` with respect to a Hilbert basis `b`:
`Tr T := ∑' i, ENNReal.ofReal (Re ⟪b i, T (b i)⟫)`. -/
def opTrace {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i : ι, ENNReal.ofReal (⟪b i, T (b i)⟫_ℂ).re

/-- Cyclic trace identity `Tr(S† S) = Tr(S S†)` in `ℝ≥0∞` across arbitrary Hilbert bases. -/
theorem opTrace_adjoint_mul_self_eq {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (S : H₁ →L[ℂ] H₂) :
    opTrace b₁ (S.adjoint.comp S) = opTrace b₂ (S.comp S.adjoint) := by
  have hre₁ : ∀ v : H₁, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hre₂ : ∀ v : H₂, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hlhs : ∀ i : ι₁,
      ENNReal.ofReal (⟪b₁ i, (S.adjoint.comp S) (b₁ i)⟫_ℂ).re
        = ∑' j : ι₂, ENNReal.ofReal (‖⟪b₂ j, S (b₁ i)⟫_ℂ‖ ^ 2) := by
    intro i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      hre₂ (S (b₁ i)), parseval_ennreal b₂ (S (b₁ i))]
  have hrhs : ∀ j : ι₂,
      ENNReal.ofReal (⟪b₂ j, (S.comp S.adjoint) (b₂ j)⟫_ℂ).re
        = ∑' i : ι₁, ENNReal.ofReal (‖⟪b₂ j, S (b₁ i)⟫_ℂ‖ ^ 2) := by
    intro j
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      hre₁ (S.adjoint (b₂ j)), ← parseval_ennreal b₁ (S.adjoint (b₂ j))]
    refine tsum_congr fun i => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      Complex.norm_conj]
  unfold opTrace
  simp_rw [hlhs, hrhs]
  exact ENNReal.tsum_comm

/-- Basis independence of `opTrace` for positive operators `B.IsPositive`. -/
theorem opTrace_eq_of_hilbertBasis {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ H) (b₂ : HilbertBasis ι₂ ℂ H)
    {B : H →L[ℂ] H} (hB : B.IsPositive) :
    opTrace b₁ B = opTrace b₂ B := by
  have h1 : (opSqrt B).adjoint.comp (opSqrt B) = B := by
    rw [opSqrt_adjoint, opSqrt_comp_self hB]
  have h2 : (opSqrt B).comp (opSqrt B).adjoint = B := by
    rw [opSqrt_adjoint, opSqrt_comp_self hB]
  calc opTrace b₁ B = opTrace b₁ ((opSqrt B).adjoint.comp (opSqrt B)) := by rw [h1]
    _ = opTrace b₂ ((opSqrt B).comp (opSqrt B).adjoint) := opTrace_adjoint_mul_self_eq b₁ b₂ _
    _ = opTrace b₂ B := by rw [h2]

/-- Power intertwining `T (T† T)^n = (T T†)^n T`. -/
private lemma intertwine_pow (T : H₁ →L[ℂ] H₂) (n : ℕ) :
    T.comp ((T.adjoint.comp T) ^ n) = ((T.comp T.adjoint) ^ n).comp T := by
  induction n with
  | zero =>
    ext x; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change T.comp (((T.adjoint.comp T) ^ k).comp (T.adjoint.comp T))
      = (((T.comp T.adjoint) ^ k).comp (T.comp T.adjoint)).comp T
    rw [← ContinuousLinearMap.comp_assoc, ih]
    ext x; simp

/-- Polynomial intertwining `T p(T† T) = p(T T†) T`. -/
private lemma intertwine_aeval (T : H₁ →L[ℂ] H₂) (p : ℝ[X]) :
    T.comp (Polynomial.aeval (T.adjoint.comp T) p)
      = (Polynomial.aeval (T.comp T.adjoint) p).comp T := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, intertwine_pow]

/-- Functional-calculus intertwining `T f(T† T) = f(T T†) T` for any continuous `f : ℝ → ℝ`. -/
theorem intertwine_cfc (T : H₁ →L[ℂ] H₂) {f : ℝ → ℝ} (hf : Continuous f) :
    T.comp (cfc f (T.adjoint.comp T)) = (cfc f (T.comp T.adjoint)).comp T := by
  rcases subsingleton_or_nontrivial H₁ with hsub1 | hnt1
  · ext x; rw [Subsingleton.elim x 0]; simp
  rcases subsingleton_or_nontrivial H₂ with hsub2 | hnt2
  · ext x; exact Subsingleton.elim _ _
  set A : H₁ →L[ℂ] H₁ := T.adjoint.comp T
  set B : H₂ →L[ℂ] H₂ := T.comp T.adjoint
  have hApos : A.IsPositive := by
    simpa [A] using ContinuousLinearMap.isPositive_self_comp_adjoint T.adjoint
  have hBpos : B.IsPositive := ContinuousLinearMap.isPositive_self_comp_adjoint T
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_of_isPositive hApos
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_of_isPositive hBpos
  set K : ℝ := max ‖A‖ ‖B‖ + 1
  have hK : 0 < K := by positivity
  -- Prove the norm of the difference is `≤ ε` for every `ε > 0`.
  suffices h0 : ‖T.comp (cfc f A) - (cfc f B).comp T‖ = 0 by
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  have hδpos : 0 < ε / (2 * (‖T‖ + 1)) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-K) K f hf.continuousOn _ hδpos
  have hpA : Polynomial.aeval A p = cfc (fun x : ℝ => p.eval x) A := by
    have hall : ∀ q : ℝ[X], Polynomial.aeval A q = cfc (fun x : ℝ => q.eval x) A := by
      intro q
      induction q using Polynomial.induction_on' with
      | add r s hr hs =>
        have hfn : (fun x : ℝ => (r + s).eval x) = fun x => r.eval x + s.eval x := by
          funext x; exact Polynomial.eval_add
        rw [map_add, hr, hs, hfn, cfc_add A (fun x => r.eval x) (fun x => s.eval x)
          r.continuous.continuousOn s.continuous.continuousOn]
      | monomial n c =>
        have hfn : (fun x : ℝ => (Polynomial.monomial n c).eval x) = fun x => c * x ^ n := by
          funext x; exact Polynomial.eval_monomial
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hfn,
          cfc_const_mul c (fun x : ℝ => x ^ n) A (continuous_pow n).continuousOn,
          cfc_pow_id (R := ℝ) A n hAsa]
    exact hall p
  have hpB : Polynomial.aeval B p = cfc (fun x : ℝ => p.eval x) B := by
    have hall : ∀ q : ℝ[X], Polynomial.aeval B q = cfc (fun x : ℝ => q.eval x) B := by
      intro q
      induction q using Polynomial.induction_on' with
      | add r s hr hs =>
        have hfn : (fun x : ℝ => (r + s).eval x) = fun x => r.eval x + s.eval x := by
          funext x; exact Polynomial.eval_add
        rw [map_add, hr, hs, hfn, cfc_add B (fun x => r.eval x) (fun x => s.eval x)
          r.continuous.continuousOn s.continuous.continuousOn]
      | monomial n c =>
        have hfn : (fun x : ℝ => (Polynomial.monomial n c).eval x) = fun x => c * x ^ n := by
          funext x; exact Polynomial.eval_monomial
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hfn,
          cfc_const_mul c (fun x : ℝ => x ^ n) B (continuous_pow n).continuousOn,
          cfc_pow_id (R := ℝ) B n hBsa]
    exact hall p
  have hspecA : ∀ x ∈ spectrum ℝ A, x ∈ Set.Icc (-K) K := by
    intro x hx
    have hnorm : ‖x‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at hnorm
    have hle : |x| ≤ K := le_trans hnorm (le_trans (le_max_left _ _) (by linarith))
    exact abs_le.1 hle
  have hspecB : ∀ x ∈ spectrum ℝ B, x ∈ Set.Icc (-K) K := by
    intro x hx
    have hnorm : ‖x‖ ≤ ‖B‖ := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at hnorm
    have hle : |x| ≤ K := le_trans hnorm (le_trans (le_max_right _ _) (by linarith))
    exact abs_le.1 hle
  have hdiffA : ‖cfc f A - cfc (fun x => p.eval x) A‖ ≤ ε / (2 * (‖T‖ + 1)) := by
    rw [← cfc_sub f (fun x => p.eval x) A hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le hδpos.le fun x hx => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x (hspecA x hx)).le
  have hdiffB : ‖cfc f B - cfc (fun x => p.eval x) B‖ ≤ ε / (2 * (‖T‖ + 1)) := by
    rw [← cfc_sub f (fun x => p.eval x) B hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le hδpos.le fun x hx => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x (hspecB x hx)).le
  have hint := intertwine_aeval T p
  rw [hpA, hpB] at hint
  have hsplit : T.comp (cfc f A) - (cfc f B).comp T
      = T.comp (cfc f A - cfc (fun x => p.eval x) A)
        - (cfc f B - cfc (fun x => p.eval x) B).comp T := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hint]
    abel
  rw [hsplit]
  calc ‖T.comp (cfc f A - cfc (fun x => p.eval x) A)
          - (cfc f B - cfc (fun x => p.eval x) B).comp T‖
      ≤ ‖T.comp (cfc f A - cfc (fun x => p.eval x) A)‖
        + ‖(cfc f B - cfc (fun x => p.eval x) B).comp T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖cfc f A - cfc (fun x => p.eval x) A‖
        + ‖cfc f B - cfc (fun x => p.eval x) B‖ * ‖T‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖T‖ * (ε / (2 * (‖T‖ + 1))) + (ε / (2 * (‖T‖ + 1))) * ‖T‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hdiffA (norm_nonneg T))
            (mul_le_mul_of_nonneg_right hdiffB (norm_nonneg T))
    _ = ε * (‖T‖ / (‖T‖ + 1)) := by
          have hT1 : (‖T‖ + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hT1]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
    _ = ε := mul_one ε

/-- Monotone convergence for `tsum` in `ℝ≥0∞`. -/
private lemma ennreal_tsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hmon : ∀ i, Monotone fun k => f k i) :
    (∑' i : ι, ⨆ k : ℕ, f k i) = ⨆ k : ℕ, ∑' i : ι, f k i := by
  classical
  have hsum_fin : ∀ s : Finset ι, (∑ i ∈ s, ⨆ k : ℕ, f k i) = ⨆ k : ℕ, ∑ i ∈ s, f k i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, ih]
      apply le_antisymm
      · rw [ENNReal.iSup_add]
        refine iSup_le fun k₁ => ?_
        rw [ENNReal.add_iSup]
        refine iSup_le fun k₂ => ?_
        refine le_trans (add_le_add (hmon a (le_max_left k₁ k₂))
          (Finset.sum_le_sum fun i _ => hmon i (le_max_right k₁ k₂))) ?_
        rw [← Finset.sum_insert ha]
        exact le_iSup (fun k => ∑ i ∈ insert a t, f k i) (max k₁ k₂)
      · refine iSup_le fun k => ?_
        rw [Finset.sum_insert ha]
        exact add_le_add (le_iSup (fun m => f m a) k) (le_iSup (fun m => ∑ i ∈ t, f m i) k)
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [hsum_fin s]
    exact iSup_mono fun k => ENNReal.sum_le_tsum s
  · exact iSup_le fun k => ENNReal.tsum_le_tsum fun i => le_iSup (fun m => f m i) k

/-- Regularized square-root approximant `t / √(max t 0 + 1/(k+1))`. -/
private def opSqrtApprox (k : ℕ) (t : ℝ) : ℝ :=
  t / Real.sqrt (max t 0 + ((k : ℝ) + 1)⁻¹)

private lemma continuous_opSqrtApprox (k : ℕ) : Continuous (opSqrtApprox k) :=
  continuous_id.div
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const))
    fun _ => (Real.sqrt_pos.2 (by positivity)).ne'

/-- Monotone-convergence representation `Tr(X^{1/2}) = ⨆ k, Tr(opSqrtApprox k (X))` for positive `X`. -/
private lemma opTrace_opSqrt_eq_iSup {ι : Type*} (b : HilbertBasis ι ℂ H)
    {X : H →L[ℂ] H} (hX : X.IsPositive) :
    opTrace b (opSqrt X) = ⨆ k : ℕ, opTrace b (cfc (opSqrtApprox k) X) := by
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hεpos : ∀ k, 0 < ε k := fun k => inv_pos.2 (by positivity)
  have hre_self : ∀ v : H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hmono : ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ → ∀ v : H,
      (⟪v, cfc (opSqrtApprox k₁) X v⟫_ℂ).re ≤ (⟪v, cfc (opSqrtApprox k₂) X v⟫_ℂ).re := by
    intro k₁ k₂ hle v
    have hdiff_nn : ∀ t ∈ spectrum ℝ X, 0 ≤ opSqrtApprox k₂ t - opSqrtApprox k₁ t := by
      intro t ht
      have ht0 : 0 ≤ t := spectrum_nonneg_of_isPositive hX t ht
      simp only [opSqrtApprox, max_eq_left ht0]
      have hεle : ε k₂ ≤ ε k₁ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      have hsqle : Real.sqrt (t + ε k₂) ≤ Real.sqrt (t + ε k₁) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiv : t / Real.sqrt (t + ε k₁) ≤ t / Real.sqrt (t + ε k₂) :=
        div_le_div_of_nonneg_left ht0 (Real.sqrt_pos.2 (by have := hεpos k₂; positivity)) hsqle
      simpa [ε] using sub_nonneg.2 hdiv
    let h : ℝ → ℝ := fun t => Real.sqrt (max (opSqrtApprox k₂ t - opSqrtApprox k₁ t) 0)
    have hh_cont : Continuous h :=
      Real.continuous_sqrt.comp
        (((continuous_opSqrtApprox k₂).sub (continuous_opSqrtApprox k₁)).max continuous_const)
    have hsq : cfc h X * cfc h X = cfc (opSqrtApprox k₂) X - cfc (opSqrtApprox k₁) X := by
      rw [← cfc_mul h h X hh_cont.continuousOn hh_cont.continuousOn,
        ← cfc_sub (opSqrtApprox k₂) (opSqrtApprox k₁) X
          (continuous_opSqrtApprox k₂).continuousOn (continuous_opSqrtApprox k₁).continuousOn]
      exact cfc_congr fun t ht => by
        simp only [h, max_eq_left (hdiff_nn t ht), Real.mul_self_sqrt (hdiff_nn t ht)]
    have hadj : (cfc h X).adjoint = cfc h X := cfc_predicate h X
    have hnn : 0 ≤ (⟪v, (cfc (opSqrtApprox k₂) X - cfc (opSqrtApprox k₁) X) v⟫_ℂ).re := by
      rw [← hsq]
      change 0 ≤ (⟪v, (cfc h X) ((cfc h X) v)⟫_ℂ).re
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hre_self]
      exact sq_nonneg _
    rw [sub_apply, inner_sub_right, Complex.sub_re] at hnn
    linarith
  have hle_sqrt : ∀ (k : ℕ) (v : H),
      (⟪v, cfc (opSqrtApprox k) X v⟫_ℂ).re ≤ (⟪v, opSqrt X v⟫_ℂ).re := by
    intro k v
    have hdiff_nn : ∀ t ∈ spectrum ℝ X, 0 ≤ Real.sqrt t - opSqrtApprox k t := by
      intro t ht
      have ht0 : 0 ≤ t := spectrum_nonneg_of_isPositive hX t ht
      simp only [opSqrtApprox, max_eq_left ht0]
      have hsq : Real.sqrt t ≤ Real.sqrt (t + ε k) :=
        Real.sqrt_le_sqrt (by have := hεpos k; linarith)
      have hpos : 0 < Real.sqrt (t + ε k) := Real.sqrt_pos.2 (by have := hεpos k; positivity)
      have hmul : t ≤ Real.sqrt t * Real.sqrt (t + ε k) := by
        calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0).symm
          _ ≤ Real.sqrt t * Real.sqrt (t + ε k) :=
            mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg t)
      have := (div_le_iff₀ hpos).2 hmul
      simpa [ε] using sub_nonneg.2 this
    let h : ℝ → ℝ := fun t => Real.sqrt (max (Real.sqrt t - opSqrtApprox k t) 0)
    have hh_cont : Continuous h :=
      Real.continuous_sqrt.comp
        ((Real.continuous_sqrt.sub (continuous_opSqrtApprox k)).max continuous_const)
    have hsq : cfc h X * cfc h X = opSqrt X - cfc (opSqrtApprox k) X := by
      unfold opSqrt
      rw [← cfc_mul h h X hh_cont.continuousOn hh_cont.continuousOn,
        ← cfc_sub Real.sqrt (opSqrtApprox k) X
          Real.continuous_sqrt.continuousOn (continuous_opSqrtApprox k).continuousOn]
      exact cfc_congr fun t ht => by
        simp only [h, max_eq_left (hdiff_nn t ht), Real.mul_self_sqrt (hdiff_nn t ht)]
    have hadj : (cfc h X).adjoint = cfc h X := cfc_predicate h X
    have hnn : 0 ≤ (⟪v, (opSqrt X - cfc (opSqrtApprox k) X) v⟫_ℂ).re := by
      rw [← hsq]
      change 0 ≤ (⟪v, (cfc h X) ((cfc h X) v)⟫_ℂ).re
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hre_self]
      exact sq_nonneg _
    rw [sub_apply, inner_sub_right, Complex.sub_re] at hnn
    linarith
  have hnorm_diff : ∀ k : ℕ, ‖opSqrt X - cfc (opSqrtApprox k) X‖ ≤ Real.sqrt (ε k) := by
    intro k
    unfold opSqrt
    rw [← cfc_sub Real.sqrt (opSqrtApprox k) X
      Real.continuous_sqrt.continuousOn (continuous_opSqrtApprox k).continuousOn]
    refine norm_cfc_le (Real.sqrt_nonneg _) fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_isPositive hX t ht
    have hεk := hεpos k
    simp only [opSqrtApprox, max_eq_left ht0, Real.norm_eq_abs]
    change |Real.sqrt t - t / Real.sqrt (t + ε k)| ≤ Real.sqrt (ε k)
    have hden : 0 < Real.sqrt (t + ε k) := Real.sqrt_pos.2 (by linarith)
    have hsq_le : Real.sqrt (t + ε k) ≤ Real.sqrt t + Real.sqrt (ε k) := by
      have h1 : (Real.sqrt (t + ε k)) ^ 2 ≤ (Real.sqrt t + Real.sqrt (ε k)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt ht0, Real.sq_sqrt hεk.le]
        nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg (ε k)]
      nlinarith [Real.sqrt_nonneg (t + ε k), Real.sqrt_nonneg t, Real.sqrt_nonneg (ε k)]
    have hge0 : 0 ≤ Real.sqrt t - t / Real.sqrt (t + ε k) := by
      rw [sub_nonneg, div_le_iff₀ hden]
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0).symm
        _ ≤ Real.sqrt t * Real.sqrt (t + ε k) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg t)
    rw [abs_of_nonneg hge0]
    have hrew : Real.sqrt t - t / Real.sqrt (t + ε k)
        = Real.sqrt t * (Real.sqrt (t + ε k) - Real.sqrt t) / Real.sqrt (t + ε k) := by
      have ht_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
      field_simp [hden.ne']
      nlinarith
    rw [hrew, div_le_iff₀ hden]
    have hsub : Real.sqrt (t + ε k) - Real.sqrt t ≤ Real.sqrt (ε k) := by linarith
    calc Real.sqrt t * (Real.sqrt (t + ε k) - Real.sqrt t)
        ≤ Real.sqrt t * Real.sqrt (ε k) := mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg t)
      _ ≤ Real.sqrt (t + ε k) * Real.sqrt (ε k) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (ε k) * Real.sqrt (t + ε k) := mul_comm _ _
  have hpt_sup : ∀ i : ι,
      ENNReal.ofReal (⟪b i, opSqrt X (b i)⟫_ℂ).re
        = ⨆ k : ℕ, ENNReal.ofReal (⟪b i, cfc (opSqrtApprox k) X (b i)⟫_ℂ).re := by
    intro i
    apply le_antisymm
    · have htend : Tendsto (fun k => (⟪b i, cfc (opSqrtApprox k) X (b i)⟫_ℂ).re) atTop
          (nhds (⟪b i, opSqrt X (b i)⟫_ℂ).re) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹ ^ 2)
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle_sqrt k (b i)))]
        have hsub : (⟪b i, opSqrt X (b i)⟫_ℂ).re - (⟪b i, cfc (opSqrtApprox k) X (b i)⟫_ℂ).re
            = (⟪b i, (opSqrt X - cfc (opSqrtApprox k) X) (b i)⟫_ℂ).re := by
          rw [sub_apply, inner_sub_right, Complex.sub_re]
        rw [hsub]
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have h1 : (⟪b i, (opSqrt X - cfc (opSqrtApprox k) X) (b i)⟫_ℂ).re ≤ Real.sqrt (ε k) := by
          calc (⟪b i, (opSqrt X - cfc (opSqrtApprox k) X) (b i)⟫_ℂ).re
              ≤ ‖⟪b i, (opSqrt X - cfc (opSqrtApprox k) X) (b i)⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖b i‖ * ‖(opSqrt X - cfc (opSqrtApprox k) X) (b i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖b i‖ * (‖opSqrt X - cfc (opSqrtApprox k) X‖ * ‖b i‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖opSqrt X - cfc (opSqrtApprox k) X‖ := by rw [hbi]; ring
            _ ≤ Real.sqrt (ε k) := hnorm_diff k
        have h2 : Real.sqrt (ε k) < δ := by
          rw [Real.sqrt_lt' hδ]
          have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hinv : ε k < δ ^ 2 := by
            simp only [ε]
            rw [inv_lt_comm₀ (by positivity) (sq_pos_of_pos hδ), ← inv_pow]
            linarith
          exact hinv
        linarith
      have htendE : Tendsto (fun k => ENNReal.ofReal (⟪b i, cfc (opSqrtApprox k) X (b i)⟫_ℂ).re) atTop
          (nhds (ENNReal.ofReal (⟪b i, opSqrt X (b i)⟫_ℂ).re)) :=
        (ENNReal.continuous_ofReal.tendsto _).comp htend
      exact le_of_tendsto htendE (Eventually.of_forall fun k => le_iSup
        (fun m => ENNReal.ofReal (⟪b i, cfc (opSqrtApprox m) X (b i)⟫_ℂ).re) k)
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (hle_sqrt k (b i))
  unfold opTrace
  simp_rw [hpt_sup]
  have hmon_enn : ∀ i : ι,
      Monotone fun k => ENNReal.ofReal (⟪b i, cfc (opSqrtApprox k) X (b i)⟫_ℂ).re :=
    fun i _ _ hle => ENNReal.ofReal_le_ofReal (hmono _ _ hle (b i))
  exact ennreal_tsum_iSup_of_monotone hmon_enn

/-- **Singular-value square-root trace equality**:
for every bounded operator `T : H₁ →L[ℂ] H₂` and Hilbert bases `b₁, b₂`,
`Tr((T† T)^{1/2}) = Tr((T T†)^{1/2})` in `ℝ≥0∞`. -/
theorem opTrace_opSqrt_adjoint_mul_self_eq {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (T : H₁ →L[ℂ] H₂) :
    opTrace b₁ (opSqrt (T.adjoint.comp T)) = opTrace b₂ (opSqrt (T.comp T.adjoint)) := by
  set A : H₁ →L[ℂ] H₁ := T.adjoint.comp T
  set B : H₂ →L[ℂ] H₂ := T.comp T.adjoint
  have hApos : A.IsPositive := by
    simpa [A] using ContinuousLinearMap.isPositive_self_comp_adjoint T.adjoint
  have hBpos : B.IsPositive := ContinuousLinearMap.isPositive_self_comp_adjoint T
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_of_isPositive hApos
  have hBsa : IsSelfAdjoint B := isSelfAdjoint_of_isPositive hBpos
  let f : ℕ → ℝ → ℝ := fun k t => ((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹
  have hf_cont : ∀ k, Continuous (f k) := fun k => by
    refine Continuous.inv₀ ?_ fun _ => (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact ((continuous_id.max continuous_const).add continuous_const).rpow_const fun _ => Or.inr (by norm_num)
  have htrace_eq : ∀ k : ℕ, opTrace b₁ (cfc (opSqrtApprox k) A) = opTrace b₂ (cfc (opSqrtApprox k) B) := by
    intro k
    let S : H₁ →L[ℂ] H₂ := T.comp (cfc (f k) A)
    have hS_alt : S = (cfc (f k) B).comp T := intertwine_cfc T (hf_cont k)
    have hfk_sq : ∀ t : ℝ, f k t * (t * f k t) = opSqrtApprox k t := by
      intro t
      have hpos : 0 < max t 0 + ((k : ℝ) + 1)⁻¹ := by positivity
      simp only [f, opSqrtApprox]
      have hmul : (((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹) *
            (((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹)
          = (Real.sqrt (max t 0 + ((k : ℝ) + 1)⁻¹))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hpos, Real.sqrt_eq_rpow]
        norm_num
      calc ((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹ *
              (t * ((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹)
          = t * (((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹ *
              ((max t 0 + ((k : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ))⁻¹) := by ring
        _ = t * (Real.sqrt (max t 0 + ((k : ℝ) + 1)⁻¹))⁻¹ := by rw [hmul]
        _ = t / Real.sqrt (max t 0 + ((k : ℝ) + 1)⁻¹) := (div_eq_mul_inv _ _).symm
    have hS1 : S.adjoint.comp S = cfc (opSqrtApprox k) A := by
      have hfA_adj : (cfc (f k) A).adjoint = cfc (f k) A := cfc_predicate (f k) A
      have h1 : S.adjoint.comp S = cfc (f k) A * (A * cfc (f k) A) := by
        simp only [S, A, ContinuousLinearMap.adjoint_comp, hfA_adj]
        ext x; simp
      rw [h1]
      have h2 : A * cfc (f k) A = cfc (fun t => t * f k t) A := by
        conv_lhs => lhs; rw [← cfc_id' ℝ A hAsa]
        rw [← cfc_mul (fun t => t) (f k) A continuous_id.continuousOn (hf_cont k).continuousOn]
      rw [h2, ← cfc_mul (f k) (fun t => t * f k t) A (hf_cont k).continuousOn
        (continuous_id.mul (hf_cont k)).continuousOn]
      exact cfc_congr fun t _ => hfk_sq t
    have hS2 : S.comp S.adjoint = cfc (opSqrtApprox k) B := by
      have hfB_adj : (cfc (f k) B).adjoint = cfc (f k) B := cfc_predicate (f k) B
      have h1 : S.comp S.adjoint = cfc (f k) B * (B * cfc (f k) B) := by
        rw [hS_alt]
        simp only [B, ContinuousLinearMap.adjoint_comp, hfB_adj]
        ext x; simp
      rw [h1]
      have h2 : B * cfc (f k) B = cfc (fun t => t * f k t) B := by
        conv_lhs => lhs; rw [← cfc_id' ℝ B hBsa]
        rw [← cfc_mul (fun t => t) (f k) B continuous_id.continuousOn (hf_cont k).continuousOn]
      rw [h2, ← cfc_mul (f k) (fun t => t * f k t) B (hf_cont k).continuousOn
        (continuous_id.mul (hf_cont k)).continuousOn]
      exact cfc_congr fun t _ => hfk_sq t
    rw [← hS1, ← hS2]
    exact opTrace_adjoint_mul_self_eq b₁ b₂ S
  rw [opTrace_opSqrt_eq_iSup b₁ hApos, opTrace_opSqrt_eq_iSup b₂ hBpos]
  exact iSup_congr htrace_eq

/-- **Lemma 4.2 (`lem:frame`, Jensen's inequality for a frame)**:
Let `(α, μ)` be a measure space, `Φ : α → H` a family with `f ↦ ⟪Φ ·, f⟫` measurable for all
`f ∈ H` and satisfying the Parseval frame identity
`∫⁻ a, ENNReal.ofReal (‖⟪Φ a, f⟫‖²) ∂μ = ENNReal.ofReal (‖f‖²)` for all `f ∈ H`.
Then for any countable Hilbert basis `b` of `H` and every bounded positive operator `B : H →L[ℂ] H`,
`Tr(B^{1/2}) ≤ ∫⁻ a, ENNReal.ofReal (‖Φ a‖ * √(Re ⟪Φ a, B (Φ a)⟫)) ∂μ`. -/
theorem paperI_lemma_4_2_frame {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    (Φ : α → H)
    (hmeas : ∀ f : H, AEMeasurable (fun a => ⟪Φ a, f⟫_ℂ) μ)
    (hframe : ∀ f : H, ∫⁻ a, ENNReal.ofReal (‖⟪Φ a, f⟫_ℂ‖ ^ 2) ∂μ = ENNReal.ofReal (‖f‖ ^ 2))
    {B : H →L[ℂ] H} (hB : B.IsPositive) :
    opTrace b (opSqrt B)
      ≤ ∫⁻ a, ENNReal.ofReal (‖Φ a‖ * Real.sqrt (⟪Φ a, B (Φ a)⟫_ℂ).re) ∂μ := by
  let S : H →L[ℂ] H := opSqrt B
  have hSpos : S.IsPositive := opSqrt_isPositive hB
  let Q : H →L[ℂ] H := opSqrt S
  have hQadj : Q.adjoint = Q := opSqrt_adjoint S
  -- Step 1: Express `opTrace b S = ∫⁻ a, ENNReal.ofReal (Re ⟪Φ a, S (Φ a)⟫) ∂μ` via Tonelli.
  have hterm : ∀ i : ι,
      ENNReal.ofReal (⟪b i, S (b i)⟫_ℂ).re
        = ∫⁻ a, ENNReal.ofReal (‖⟪Φ a, Q (b i)⟫_ℂ‖ ^ 2) ∂μ := by
    intro i
    rw [← norm_opSqrt_apply_sq hSpos (b i), ← hframe (Q (b i))]
  have hmeas_term : ∀ i : ι,
      AEMeasurable (fun a => ENNReal.ofReal (‖⟪Φ a, Q (b i)⟫_ℂ‖ ^ 2)) μ := fun i =>
    ((hmeas (Q (b i))).norm.pow_const 2).ennreal_ofReal
  have htrace_int : opTrace b S = ∫⁻ a, ENNReal.ofReal (⟪Φ a, S (Φ a)⟫_ℂ).re ∂μ := by
    unfold opTrace
    simp_rw [hterm]
    rw [← lintegral_tsum hmeas_term]
    refine lintegral_congr fun a => ?_
    have hparseval : (∑' i : ι, ENNReal.ofReal (‖⟪Φ a, Q (b i)⟫_ℂ‖ ^ 2))
        = ENNReal.ofReal (‖Q (Φ a)‖ ^ 2) := by
      rw [← parseval_ennreal b (Q (Φ a))]
      refine tsum_congr fun i => ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, hQadj, ← inner_conj_symm, Complex.norm_conj]
    rw [hparseval, norm_opSqrt_apply_sq hSpos (Φ a)]
  -- Step 2: Pointwise Cauchy–Schwarz `Re ⟪Φ a, S (Φ a)⟫ ≤ ‖Φ a‖ * √(Re ⟪Φ a, B (Φ a)⟫)`.
  rw [htrace_int]
  refine lintegral_mono fun a => ENNReal.ofReal_le_ofReal ?_
  have hcs : (⟪Φ a, S (Φ a)⟫_ℂ).re ≤ ‖Φ a‖ * ‖S (Φ a)‖ := by
    calc (⟪Φ a, S (Φ a)⟫_ℂ).re ≤ ‖⟪Φ a, S (Φ a)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖Φ a‖ * ‖S (Φ a)‖ := norm_inner_le_norm _ _
  have hnormS : ‖S (Φ a)‖ = Real.sqrt (⟪Φ a, B (Φ a)⟫_ℂ).re := by
    rw [← norm_opSqrt_apply_sq hB (Φ a), Real.sqrt_sq (norm_nonneg _)]
  rwa [hnormS] at hcs

end OperatorSqrtAndTrace

section CoherentIntegrals

/-- Orthogonal projection `P_k v = v - (⟪k, v⟫ / ‖k‖²) k` onto `k^⊥` in `ℝ³` (`P_0 = id`). -/
def transverseProjVec (k v : Vec3) : Vec3 :=
  if k = 0 then v else v - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) • k

lemma norm_transverseProjVec_le (k v : Vec3) : ‖transverseProjVec k v‖ ≤ ‖v‖ := by
  unfold transverseProjVec
  split_ifs with hk
  · exact le_rfl
  · have hk2 : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.2 hk) 2
    have hsq : ‖v - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) • k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm v k]
      have hterm : 2 * (⟪k, v⟫_ℝ / ‖k‖ ^ 2 * ⟪k, v⟫_ℝ)
          - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) ^ 2 * ‖k‖ ^ 2 = ⟪k, v⟫_ℝ ^ 2 / ‖k‖ ^ 2 := by
        field_simp [hk2.ne']; ring
      have hnn : 0 ≤ ⟪k, v⟫_ℝ ^ 2 / ‖k‖ ^ 2 := by positivity
      have hcomm : ⟪v, k⟫_ℝ = ⟪k, v⟫_ℝ := real_inner_comm k v
      rw [hcomm] at *
      linarith
    nlinarith [norm_nonneg (v - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) • k), norm_nonneg v]

/-- **Proposition 4.3 (`prop:coherent`), longitudinal suppression bound**:
For `k ≠ 0`, `ξ ≠ 0`, `‖P_k (‖ξ‖⁻¹ • ξ)‖ ≤ ‖k - ξ‖ / ‖ξ‖`. -/
theorem coherent_transverse_projection_sin_bound {k ξ : Vec3} (hk : k ≠ 0) (hξ : ξ ≠ 0) :
    ‖transverseProjVec k (‖ξ‖⁻¹ • ξ)‖ ≤ ‖k - ξ‖ / ‖ξ‖ := by
  have hk2 : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.2 hk) 2
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hkill : transverseProjVec k (‖ξ‖⁻¹ • ξ) = transverseProjVec k (‖ξ‖⁻¹ • (ξ - k)) := by
    unfold transverseProjVec
    simp only [hk, ↓reduceIte, smul_sub, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcancel : ‖ξ‖⁻¹ * ‖k‖ ^ 2 / ‖k‖ ^ 2 = ‖ξ‖⁻¹ := by field_simp [hk2.ne']
    rw [sub_div, hcancel, sub_smul]
    abel
  rw [hkill]
  calc ‖transverseProjVec k (‖ξ‖⁻¹ • (ξ - k))‖
      ≤ ‖‖ξ‖⁻¹ • (ξ - k)‖ := norm_transverseProjVec_le k _
    _ = ‖ξ‖⁻¹ * ‖ξ - k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hξpos)]
    _ = ‖k - ξ‖ / ‖ξ‖ := by rw [norm_sub_rev, div_eq_inv_mul]

/-- **Proposition 4.3 (`prop:coherent`), weight shift bound**:
For `‖k‖ < π` and any `η ∈ ℝ³`, `(1 + ‖k - η‖²)² ≤ (1 + 2π²)² (1 + ‖η‖²)²`. -/
theorem coherent_weight_shift {k η : Vec3} (hk : ‖k‖ < π) :
    (1 + ‖k - η‖ ^ 2) ^ 2 ≤ (1 + 2 * π ^ 2) ^ 2 * (1 + ‖η‖ ^ 2) ^ 2 := by
  have hpi := pi_pos
  have hnorm : ‖k - η‖ ^ 2 ≤ 2 * ‖k‖ ^ 2 + 2 * ‖η‖ ^ 2 := by
    have htri : ‖k - η‖ ≤ ‖k‖ + ‖η‖ := norm_sub_le k η
    have hsq : ‖k - η‖ ^ 2 ≤ (‖k‖ + ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖k‖ - ‖η‖)]
  have hk2 : ‖k‖ ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.le 2
  have h1 : 1 + ‖k - η‖ ^ 2 ≤ (1 + 2 * π ^ 2) * (1 + ‖η‖ ^ 2) := by
    have h2le : 2 ≤ 1 + 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg ‖η‖]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- Exact 3D weight integral `∫_{ℝ³} (1 + ‖ξ‖²)⁻² dξ = π²` (Proposition 4.3, `sec4_upper`). -/
theorem coherent_weight_integral :
    ∫ ξ : Vec3, ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹ = π ^ 2 := by
  have hpi := pi_pos
  have hvol : (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * π / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, one_pow, ENNReal.ofReal_one, one_mul, Nat.cast_ofNat]
    have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √π := by
      rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hsqrt : √π ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = 4 * π / 3 := by
      rw [hGamma]
      have hsq : √π ^ 2 = π := Real.sq_sqrt hpi.le
      have hsp : √π ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
      have h3 : √π ^ 3 = π * √π := by rw [pow_succ, hsq, mul_comm]
      rw [h3]; field_simp
    rw [hsqrt, ENNReal.toReal_ofReal (by positivity)]
  change ∫ ξ : Vec3, (fun r : ℝ => ((1 + r ^ 2) ^ 2)⁻¹) ‖ξ‖ = π ^ 2
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3))
    (fun r : ℝ => ((1 + r ^ 2) ^ 2)⁻¹)]
  have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [hdim, hvol]
  simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  -- Evaluate `∫ r in Ioi 0, r² / (1 + r²)² = π / 4` via explicit antiderivative `(arctan r - r / (1 + r²)) / 2`.
  let F : ℝ → ℝ := fun r => (Real.arctan r - r / (1 + r ^ 2)) / 2
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹) r := by
    intro r _
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    have h1 := Real.hasDerivAt_arctan r
    have h2 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
        ((1 * (1 + r ^ 2) - r * (2 * r)) / (1 + r ^ 2) ^ 2) r := by
      have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_pow 2 r)
      exact (hasDerivAt_id' r).div hd hden
    have h3 := (h1.fun_sub h2).div_const 2
    convert h3 using 1
    field_simp [hden]; ring
  have hFinf : Tendsto F atTop (nhds (π / 4)) := by
    have harc : Tendsto Real.arctan atTop (nhds (π / 2)) :=
      tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hrat : Tendsto (fun r : ℝ => r / (1 + r ^ 2)) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have : 0 < r := hr; positivity
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [div_le_iff₀ (by positivity)]
        have : r⁻¹ * (1 + r ^ 2) = r⁻¹ + r := by field_simp [hr.ne']
        nlinarith [inv_pos.2 hr]
    have hcomb := (harc.sub hrat).div_const 2
    simpa [F, sub_zero, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hcomb
  have h1d : ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹ = π / 4 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r _ => by positivity) hFinf
    simpa [F] using h
  rw [h1d]; ring

/-- 1D Gaussian moment integrals on `(0, ∞)` needed for Proposition 4.3 (`prop:coherent`). -/
private lemma integral_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫ τ in Ioi (0 : ℝ), τ * Real.exp (-a * τ ^ 2) = 1 / (2 * a) := by
  let F : ℝ → ℝ := fun τ => -Real.exp (-a * τ ^ 2) / (2 * a)
  have hderiv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt F (τ * Real.exp (-a * τ ^ 2)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-a * (2 * τ)) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_mul (-a)
    have h2 := h1.exp
    have h3 := h2.fun_neg.div_const (2 * a)
    convert h3 using 1
    field_simp [ha.ne']
  have hFinf : Tendsto F atTop (nhds 0) := by
    have hsq : Tendsto (fun τ : ℝ => a * τ ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha
    have hexp : Tendsto (fun τ : ℝ => Real.exp (-a * τ ^ 2)) atTop (nhds 0) := by
      simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    simpa [F] using hexp.neg.div_const (2 * a)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun τ hτ => mul_nonneg (le_of_lt hτ) (Real.exp_nonneg _)) hFinf
  rw [h]
  simp only [F, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
  ring

private lemma integral_Ioi_sq_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫ τ in Ioi (0 : ℝ), τ ^ 2 * Real.exp (-a * τ ^ 2) = √(π / a) / (4 * a) := by
  -- Use `d/dτ (-τ exp(-a τ²) / (2a)) = τ² exp(-a τ²) - (1/(2a)) exp(-a τ²)`.
  let G : ℝ → ℝ := fun τ => -τ * Real.exp (-a * τ ^ 2) / (2 * a)
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt G (τ ^ 2 * Real.exp (-a * τ ^ 2) - (1 / (2 * a)) * Real.exp (-a * τ ^ 2)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-a * (2 * τ)) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_mul (-a)
    have h2 := h1.exp
    have h3 := ((hasDerivAt_id' τ).fun_neg.fun_mul h2).div_const (2 * a)
    convert h3 using 1
    field_simp [ha.ne']; ring
  have hGinf : Tendsto G atTop (nhds 0) := by
    -- `|G τ| ≤ (1 / (2a)) * τ / (1 + a τ²) → 0` using `exp(x) ≥ 1 + x`.
    have hbound : ∀ᶠ τ : ℝ in atTop, ‖G τ‖ ≤ (2 * a ^ 2)⁻¹ * τ⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * a), abs_mul, abs_neg,
        abs_of_pos hτ, abs_of_pos (Real.exp_pos _)]
      have hexp : a * τ ^ 2 ≤ Real.exp (a * τ ^ 2) := by
        linarith [Real.add_one_le_exp (a * τ ^ 2)]
      have hinv : Real.exp (-a * τ ^ 2) ≤ (a * τ ^ 2)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (by positivity) hexp
      calc τ * Real.exp (-a * τ ^ 2) / (2 * a)
          ≤ τ * (a * τ ^ 2)⁻¹ / (2 * a) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hτ.le) (by positivity)
        _ = (2 * a ^ 2)⁻¹ * τ⁻¹ := by field_simp [ha.ne', hτ.ne']
    have ht0 : Tendsto (fun τ : ℝ => (2 * a ^ 2)⁻¹ * τ⁻¹) atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (2 * a ^ 2)⁻¹
      rwa [mul_zero] at h
    exact squeeze_zero_norm' hbound ht0
  have hint_exp : IntegrableOn (fun τ : ℝ => Real.exp (-a * τ ^ 2)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint_sq : IntegrableOn (fun τ : ℝ => τ ^ 2 * Real.exp (-a * τ ^ 2)) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun τ : ℝ => (4 / a) * Real.exp (-(a / 2) * τ ^ 2)) (Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (4 / a)).integrableOn
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg τ) (Real.exp_nonneg _))]
    have hexp : (a / 2) * τ ^ 2 ≤ Real.exp ((a / 2) * τ ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * τ ^ 2)]
    have hmul : τ ^ 2 * Real.exp (-a * τ ^ 2) ≤ (2 / a) * Real.exp (-(a / 2) * τ ^ 2) := by
      have hsplit : Real.exp (-a * τ ^ 2) = Real.exp (-(a / 2) * τ ^ 2) * (Real.exp ((a / 2) * τ ^ 2))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have h1 : τ ^ 2 * (Real.exp ((a / 2) * τ ^ 2))⁻¹ ≤ 2 / a := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have : (2 / a) * ((a / 2) * τ ^ 2) = τ ^ 2 := by field_simp [ha.ne']
        nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / a by positivity)]
      calc τ ^ 2 * (Real.exp (-(a / 2) * τ ^ 2) * (Real.exp ((a / 2) * τ ^ 2))⁻¹)
          = (τ ^ 2 * (Real.exp ((a / 2) * τ ^ 2))⁻¹) * Real.exp (-(a / 2) * τ ^ 2) := by ring
        _ ≤ (2 / a) * Real.exp (-(a / 2) * τ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    have h24 : (2 / a) * Real.exp (-(a / 2) * τ ^ 2) ≤ (4 / a) * Real.exp (-(a / 2) * τ ^ 2) :=
      mul_le_mul_of_nonneg_right (by apply div_le_div_of_nonneg_right (by norm_num) ha.le) (Real.exp_nonneg _)
    exact hmul.trans h24
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint_sq.sub (hint_exp.const_mul (1 / (2 * a)))) hGinf
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero, integral_sub hint_sq (hint_exp.const_mul (1 / (2 * a))), integral_const_mul,
    integral_gaussian_Ioi a] at hftc
  linarith [show (1 / (2 * a)) * (√(π / a) / 2) = √(π / a) / (4 * a) by ring]

/-- **Proposition 4.3 (`prop:coherent`), main-term error integral bound**:
For every `t ≥ 1`,
`(4π / (2π)³) ∫₀^π (√3 / (2 t r)) r² dr + (12π / (2π)³) ∫_{0}^∞ (π + τ)² exp(-t² τ²) dτ ≤ (π / 3) (3 / t)`. -/
theorem coherent_main_integral_bound {t : ℝ} (ht : 1 ≤ t) :
    (4 * π / (2 * π) ^ 3) * (∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2)
      + (12 * π / (2 * π) ^ 3) * (∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2))
      ≤ (π / 3) * (3 / t) := by
  have hpi := pi_pos
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  -- Part 1: `∫₀^π (√3 / (2 t r)) r² dr = √3 π² / (4 t)`.
  have h1 : ∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2 = √3 * π ^ 2 / (4 * t) := by
    have heq : EqOn (fun r : ℝ => √3 / (2 * t * r) * r ^ 2)
        (fun r : ℝ => (√3 / (2 * t)) * r) (Set.Ioc 0 π) := by
      intro r hr
      have hrpos : 0 < r := hr.1
      field_simp [htpos.ne', hrpos.ne']
    rw [intervalIntegral.integral_of_le hpi.le, setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_const_mul,
      integral_id]
    field_simp [htpos.ne']; ring
  -- Part 2: expand `(π + τ)² = π² + 2π τ + τ²` and integrate term by term on `(0, ∞)`.
  have hint0 : IntegrableOn (fun τ : ℝ => π ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) (Ioi 0) volume :=
    ((integrable_exp_neg_mul_sq ht2).const_mul (π ^ 2)).integrableOn
  have hint1 : IntegrableOn (fun τ : ℝ => (2 * π) * (τ * Real.exp (-t ^ 2 * τ ^ 2))) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun τ : ℝ => (2 * π) * ((1 / t) * Real.exp (-(t ^ 2 / 2) * τ ^ 2))) (Ioi 0) volume :=
      (((integrable_exp_neg_mul_sq (half_pos ht2)).const_mul (1 / t)).const_mul (2 * π)).integrableOn
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτpos : 0 < τ := hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hexp : (t ^ 2 / 2) * τ ^ 2 ≤ Real.exp ((t ^ 2 / 2) * τ ^ 2) := by
      linarith [Real.add_one_le_exp ((t ^ 2 / 2) * τ ^ 2)]
    have hsplit : Real.exp (-t ^ 2 * τ ^ 2)
        = Real.exp (-(t ^ 2 / 2) * τ ^ 2) * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hτ_le : τ * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹ ≤ 1 / t := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hsq : t * τ ≤ 1 + (t ^ 2 / 2) * τ ^ 2 := by nlinarith [sq_nonneg (t * τ - 1)]
      have hexp' : 1 + (t ^ 2 / 2) * τ ^ 2 ≤ Real.exp ((t ^ 2 / 2) * τ ^ 2) :=
        by linarith [Real.add_one_le_exp ((t ^ 2 / 2) * τ ^ 2)]
      have hcomb : t * τ ≤ Real.exp ((t ^ 2 / 2) * τ ^ 2) := le_trans hsq hexp'
      rw [one_div, inv_mul_eq_div, le_div_iff₀ htpos]
      linarith
    calc τ * (Real.exp (-(t ^ 2 / 2) * τ ^ 2) * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹)
        = (τ * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) := by ring
      _ ≤ (1 / t) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) :=
          mul_le_mul_of_nonneg_right hτ_le (Real.exp_nonneg _)
  have hint2 : IntegrableOn (fun τ : ℝ => τ ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun τ : ℝ => (4 / t ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2)) (Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (half_pos ht2)).const_mul (4 / t ^ 2)).integrableOn
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg τ) (Real.exp_nonneg _))]
    have hexp : (t ^ 2 / 2) * τ ^ 2 ≤ Real.exp ((t ^ 2 / 2) * τ ^ 2) := by
      linarith [Real.add_one_le_exp ((t ^ 2 / 2) * τ ^ 2)]
    have hsplit : Real.exp (-t ^ 2 * τ ^ 2)
        = Real.exp (-(t ^ 2 / 2) * τ ^ 2) * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hτ2 : τ ^ 2 * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹ ≤ 2 / t ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have : (2 / t ^ 2) * ((t ^ 2 / 2) * τ ^ 2) = τ ^ 2 := by field_simp [ht2.ne']
      nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / t ^ 2 by positivity)]
    calc τ ^ 2 * (Real.exp (-(t ^ 2 / 2) * τ ^ 2) * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹)
        = (τ ^ 2 * (Real.exp ((t ^ 2 / 2) * τ ^ 2))⁻¹) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) := by ring
      _ ≤ (2 / t ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) :=
          mul_le_mul_of_nonneg_right hτ2 (Real.exp_nonneg _)
      _ ≤ (4 / t ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) ht2.le) (Real.exp_nonneg _)
  have hexpand : (fun τ : ℝ => (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2))
      = fun τ => (π ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) + (2 * π) * (τ * Real.exp (-t ^ 2 * τ ^ 2)))
          + τ ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) := by
    funext τ; ring
  have h2 : ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)
      = π ^ 2 * (√π / (2 * t)) + π / t ^ 2 + √π / (4 * t ^ 3) := by
    rw [hexpand,
      integral_add (f := fun τ => π ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) + (2 * π) * (τ * Real.exp (-t ^ 2 * τ ^ 2)))
        (g := fun τ => τ ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) (Integrable.add hint0 hint1) hint2,
      integral_add (f := fun τ => π ^ 2 * Real.exp (-t ^ 2 * τ ^ 2))
        (g := fun τ => (2 * π) * (τ * Real.exp (-t ^ 2 * τ ^ 2))) hint0 hint1,
      integral_const_mul, integral_const_mul, integral_gaussian_Ioi (t ^ 2),
      integral_Ioi_mul_exp_neg_sq ht2, integral_Ioi_sq_exp_neg_sq ht2]
    have hrt : √(π / t ^ 2) = √π / t := by
      rw [Real.sqrt_div hpi.le, Real.sqrt_sq htpos.le]
    rw [hrt]
    field_simp [htpos.ne']
  rw [h1, h2]
  -- Simplify and bound using `t ≥ 1`, `√3 < 2`, `√π < 2`, `3 < π`.
  have hsqrt3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtpi : √π < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hpi3 : 3 < π := Real.pi_gt_three
  have hterm1 : (4 * π / (2 * π) ^ 3) * (√3 * π ^ 2 / (4 * t)) = √3 / (8 * t) := by
    field_simp [hpi.ne', htpos.ne']; ring
  have hterm2 : (12 * π / (2 * π) ^ 3) * (π ^ 2 * (√π / (2 * t)) + π / t ^ 2 + √π / (4 * t ^ 3))
      = (3 * √π / 4 + 3 / (2 * π * t) + 3 * √π / (8 * π ^ 2 * t ^ 2)) / t := by
    field_simp [hpi.ne', htpos.ne']; ring
  rw [hterm1, hterm2]
  have hinv_t : 1 / t ≤ 1 := (div_le_one htpos).2 ht
  have hinv_t2 : 1 / t ^ 2 ≤ 1 := (div_le_one ht2).2 (by nlinarith)
  have hb1 : √3 / 8 ≤ 1 / 4 := by linarith
  have hb2 : 3 * √π / 4 ≤ 3 / 2 := by linarith
  have hb3 : 3 / (2 * π * t) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb4 : 3 * √π / (8 * π ^ 2 * t ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (1 : ℝ) ≤ t ^ 2 by nlinarith]
  have hsum : √3 / 8 + (3 * √π / 4 + 3 / (2 * π * t) + 3 * √π / (8 * π ^ 2 * t ^ 2)) ≤ π := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum htpos.le
  calc √3 / (8 * t) + (3 * √π / 4 + 3 / (2 * π * t) + 3 * √π / (8 * π ^ 2 * t ^ 2)) / t
      = (√3 / 8 + (3 * √π / 4 + 3 / (2 * π * t) + 3 * √π / (8 * π ^ 2 * t ^ 2))) / t := by ring
    _ ≤ π / t := hdiv
    _ = π / 3 * (3 / t) := by ring

/-- **Proposition 4.3 (`prop:coherent`), far-field tail integral bound**:
For every `R ≥ 0` and `t ≥ 1`,
`∫ τ in Ioi t, (R + τ)² exp(-τ² / (8 t²)) ≤ 1160 * t * (R + t)²`. -/
theorem coherent_tail_integral_bound {R t : ℝ} (hR : 0 ≤ R) (ht : 1 ≤ t) :
    ∫ τ in Ioi t, (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2))
      ≤ 1160 * t * (R + t) ^ 2 := by
  have htpos : 0 < t := by linarith
  -- Majorant on `Ioi t`: `(R + τ)² ≤ ((R + t)/t)² τ²` and `exp(-τ²/(8t²)) ≤ exp(-τ/(8t))`.
  let M : ℝ → ℝ := fun τ => ((R + t) / t) ^ 2 * (τ ^ 2 * Real.exp (-τ / (8 * t)))
  -- Exact antiderivative of `τ² exp(-τ / (8 t))` is `-(8 t τ² + 128 t² τ + 1024 t³) exp(-τ / (8 t))`.
  let F : ℝ → ℝ := fun τ =>
    -(8 * t * τ ^ 2 + 128 * t ^ 2 * τ + 1024 * t ^ 3) * Real.exp (-τ / (8 * t))
  have hFderiv : ∀ τ ∈ Ici t, HasDerivAt F (τ ^ 2 * Real.exp (-τ / (8 * t))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ => -(8 * t * s ^ 2 + 128 * t ^ 2 * s + 1024 * t ^ 3))
        (-(8 * t * (2 * τ) + 128 * t ^ 2)) τ := by
      have ha := (hasDerivAt_pow 2 τ).const_mul (8 * t)
      have hb := (hasDerivAt_id' τ).const_mul (128 * t ^ 2)
      have hc := ((ha.fun_add hb).fun_add (hasDerivAt_const τ (1024 * t ^ 3))).fun_neg
      convert hc using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / (8 * t)))
        (Real.exp (-τ / (8 * t)) * ((-1 : ℝ) / (8 * t))) τ := by
      have hl : HasDerivAt (fun s : ℝ => -s / (8 * t)) ((-1 : ℝ) / (8 * t)) τ :=
        (hasDerivAt_id' τ).fun_neg.div_const (8 * t)
      exact hl.exp
    have h3 := h1.fun_mul h2
    convert h3 using 1
    field_simp [htpos.ne']; ring
  have hFt : F t = -(1160 * t ^ 3 * Real.exp (-(1 / 8 : ℝ))) := by
    simp only [F]
    have harg : -t / (8 * t) = -(1 / 8 : ℝ) := by field_simp [htpos.ne']
    rw [harg]; ring
  have hFinf : Tendsto F atTop (nhds 0) := by
    -- For `τ > 0`, `exp(τ/(8t)) ≥ (τ/(8t))⁴ / 24`, so `|F τ| ≤ C / τ → 0`.
    have hbound : ∀ᶠ τ : ℝ in atTop,
        ‖F τ‖ ≤ (1160 * (8 * t) ^ 4 * 24) * τ⁻¹ := by
      filter_upwards [eventually_ge_atTop t] with τ hτ
      have hτpos : 0 < τ := lt_of_lt_of_le htpos hτ
      have hu : 0 < τ / (8 * t) := by positivity
      have hexp4 : (τ / (8 * t)) ^ 4 / 24 ≤ Real.exp (τ / (8 * t)) := by
        have h := Real.sum_le_exp_of_nonneg hu.le 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        have h1 : 0 ≤ 1 + τ / (8 * t) + (τ / (8 * t)) ^ 2 / 2 + (τ / (8 * t)) ^ 3 / 6 := by
          positivity
        linarith
      have hinv : Real.exp (-τ / (8 * t)) ≤ 24 * (8 * t) ^ 4 / τ ^ 4 := by
        rw [neg_div, Real.exp_neg]
        have h1 : (Real.exp (τ / (8 * t)))⁻¹ ≤ ((τ / (8 * t)) ^ 4 / 24)⁻¹ :=
          inv_anti₀ (by positivity) hexp4
        have h2 : ((τ / (8 * t)) ^ 4 / 24)⁻¹ = 24 * (8 * t) ^ 4 / τ ^ 4 := by
          field_simp [htpos.ne', hτpos.ne']
        rwa [h2] at h1
      have hpoly : 8 * t * τ ^ 2 + 128 * t ^ 2 * τ + 1024 * t ^ 3 ≤ 1160 * τ ^ 3 := by
        have h1 : t * τ ^ 2 ≤ τ ^ 3 := by nlinarith
        have h2 : t ^ 2 * τ ≤ τ ^ 3 := by nlinarith
        have h3 : t ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ htpos.le hτ 3
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      calc (8 * t * τ ^ 2 + 128 * t ^ 2 * τ + 1024 * t ^ 3) * Real.exp (-τ / (8 * t))
          ≤ (1160 * τ ^ 3) * (24 * (8 * t) ^ 4 / τ ^ 4) :=
            mul_le_mul hpoly hinv (Real.exp_nonneg _) (by positivity)
        _ = (1160 * (8 * t) ^ 4 * 24) * τ⁻¹ := by field_simp [hτpos.ne']
    have ht0 : Tendsto (fun τ : ℝ => (1160 * (8 * t) ^ 4 * 24) * τ⁻¹) atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (1160 * (8 * t) ^ 4 * 24)
      rwa [mul_zero] at h
    exact squeeze_zero_norm' hbound ht0
  have hint_core : IntegrableOn (fun τ : ℝ => τ ^ 2 * Real.exp (-τ / (8 * t))) (Ioi t) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hFderiv (fun τ _ => by positivity) hFinf
  have hval_core : ∫ τ in Ioi t, τ ^ 2 * Real.exp (-τ / (8 * t))
      = 1160 * t ^ 3 * Real.exp (-(1 / 8 : ℝ)) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hFderiv (fun τ _ => by positivity) hFinf
    rw [hFt] at h
    simpa using h
  have hintM : IntegrableOn M (Ioi t) volume := hint_core.const_mul (((R + t) / t) ^ 2)
  have hpt : ∀ τ ∈ Ioi t, (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2)) ≤ M τ := by
    intro τ hτ
    have hτgt : t < τ := hτ
    have hτpos : 0 < τ := lt_trans htpos hτgt
    have h1 : R + τ ≤ ((R + t) / t) * τ := by
      have : ((R + t) / t) * τ = (R / t) * τ + τ := by field_simp [htpos.ne']
      rw [this]
      have hRt : R ≤ (R / t) * τ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ htpos]
        exact mul_le_mul_of_nonneg_left hτgt.le hR
      linarith
    have hsq : (R + τ) ^ 2 ≤ ((R + t) / t) ^ 2 * τ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h1 2
    have hexp : Real.exp (-τ ^ 2 / (8 * t ^ 2)) ≤ Real.exp (-τ / (8 * t)) := by
      apply Real.exp_le_exp.2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hτgt (show 0 < 8 * t * τ by positivity)
      nlinarith
    calc (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2))
        ≤ (((R + t) / t) ^ 2 * τ ^ 2) * Real.exp (-τ / (8 * t)) :=
          mul_le_mul hsq hexp (Real.exp_nonneg _) (by positivity)
      _ = M τ := by simp only [M]; ring
  have hint_lhs : IntegrableOn (fun τ : ℝ => (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2)))
      (Ioi t) volume := by
    refine hintM.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτpos : 0 < τ := lt_trans htpos hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt τ hτ
  have hle_int := setIntegral_mono_on hint_lhs hintM measurableSet_Ioi hpt
  have hM_val : ∫ τ in Ioi t, M τ = 1160 * t * (R + t) ^ 2 * Real.exp (-(1 / 8 : ℝ)) := by
    simp only [M, integral_const_mul, hval_core]
    field_simp [htpos.ne']
  have hexp1 : Real.exp (-(1 / 8 : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  calc ∫ τ in Ioi t, (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2))
      ≤ ∫ τ in Ioi t, M τ := hle_int
    _ = 1160 * t * (R + t) ^ 2 * Real.exp (-(1 / 8 : ℝ)) := hM_val
    _ ≤ 1160 * t * (R + t) ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
    _ = 1160 * t * (R + t) ^ 2 := mul_one _

end CoherentIntegrals

end PauliFierzUV.PaperI
