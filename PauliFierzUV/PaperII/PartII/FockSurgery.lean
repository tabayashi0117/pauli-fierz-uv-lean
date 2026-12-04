import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PauliFierzUV.Foundations.Fock.Bogoliubov.Oscillator
import PauliFierzUV.Foundations.Gaussian.FiniteSchrodinger
import PauliFierzUV.PaperII.PartII.HardyLocalized
import PauliFierzUV.PaperII.PartII.LevelMargin

/-!
# Paper II, Part II: Concrete Fock-Space Surgery (`lem:Xin`, `lem:seam`, `cor:margin`, `thm:gauge`)

This module bridges the finite-dimensional coupled oscillator normal form
(`Foundations.Fock.Bogoliubov.Oscillator`), the finite-mode Schrödinger representation
(`Foundations.Gaussian.FiniteSchrodinger`), and the localized Hardy/oscillator inequalities
(`PaperII.PartII.HardyLocalized`, `PaperII.PartII.LevelMargin`) directly into the concrete
bosonic Fock-space surgery of Paper II (`arXiv:2610.34125`, Sections 6 and 8, Appendix B):

1. **Concrete Lemma 8.2 (`lem:Xin`) — Canonical Symplectic Fock Factorization**:
   - `fockProdEquiv_weylOp`, `fockProdEquiv_expField_left`, `fockProdEquiv_expField_right`:
     exact factorization of Weyl and field-exponential operators under `fockProdEquiv`.
   - `symplecticScaleBogoliubov`: explicit real-matrix `BogoliubovData (coordConj n)` for any
     invertible real matrix `L : Matrix (Fin n) (Fin n) ℝ`, intertwining `expField t x` with
     `expField t (L x)` and `expField t (i • x)` with `expField t (i • (Lᵀ)⁻¹ x)`.
   - `exists_biorthogonal_matrix`: for any `M ≤ n` and biorthogonal real vectors
     `g, h : Fin M → (Fin n → ℝ)` (`g_i · h_j = δ_{ij}`), constructs an invertible real matrix
     `L` mapping `e_m ↦ g_m`, `(Lᵀ)⁻¹ e_m ↦ h_m`, and mapping `H_⊥` and `G_⊥` into the
     complementary `n - M` modes.
   - `lem_Xin_canonical_factorization`: for any complex Hilbert space `(ℌ, J)` and any `J`-real
     biorthogonal canonical pairs `g, h : Fin M → ℌ` (`⟪g_i, h_j⟫ = δ_{ij}`), constructs an
     explicit unitary equivalence `U : FockSpace ℌ ≃ₗᵢ[ℂ] HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦`
     mapping `expField t (g_m)` and `expField t (i • h_m)` onto the first factor while every
     commuting field (`u ⊥ {h_m}` or `i • v` with `v ⊥ {g_m}`) acts solely in `𝒦`.
2. **Concrete Lemma 6.11 (`lem:seam`) — Shifted Oscillator & Fiberwise Seam Bound**:
   - `shifted_oscillator_form_lower_bound`: translation-invariant lower bound
     `½ ∫ ‖∇ψ‖² + ½ ∫ |ψ|² ⟨q + y, K (q + y)⟩ ≥ ½ tr(K^{1/2}) ∫ |ψ|²` on `C¹_c(ℝ^M; ℂ)`.
   - `lem_seam_schrodinger_pointwise` & `lem_seam_fiber_integral`: exact completing-the-square
     seam bound `H_ie[Ψ] ≥ -δ (H_ee[Ψ] - E_0 ‖Ψ‖²) - δ⁻¹ T_Σ[Ψ]` for every `δ > 0`.
3. **Concrete Corollary 8.5 (`cor:margin`), Lemma 8.6(b) (`lem:level`), and Lemma 8.4(i)
   Infinite-Mode Truncation**:
   - `trace_posDefSqrt_mul_le_of_le_smul`: `tr(K^{1/2} B) ≤ Λ tr(B)` for `0 < K ≤ Λ² I`, `B ≥ 0`.
   - `cor_margin_schrodinger`: combines `lem_hardy_iii_oscillator_form` with `lem_hardy_i_fin_dim`
     across a weighted block family `{Q_j}` with arbitrary internal shifts `b_j`.
   - `lem_level_b_schrodinger`: inserts `LevelMargin.lem_level_a` into `cor_margin_schrodinger`
     to yield the deterministic energy margin `μ_w(g)` and lower bound `-B_-`.
   - `lem_hardy_i_infinite_mode_truncation`: monotone convergence `g'_N ↑ g'_e` and eventual
     strict positivity for trace-class singular-value expansions.
4. **Concrete Theorem 8.8 (`thm:gauge`) External Ground-State Expectations**:
   - `external_ground_state_linear_zero` and `external_ground_state_quad_eq_half_inv` for
     `Ω_ee = finiteSchrodingerVacuum ω hω` (`ω = posDefSqrt hK`), giving `⟨Ω_ee, r_e(x) Ω_ee⟩ = 0`
     and `⟨Ω_ee, |r_e(x)|² Ω_ee⟩ = ½ ∑_l ⟨r_l(x), ω_ee⁻¹ r_l(x)⟩`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real Matrix
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal TensorProduct Matrix

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### 1. Canonical Symplectic Fock Factorization (Paper II, Lemma 8.2 `lem:Xin`) -/

section CanonicalFactorization

/-! #### 1a. Hilbert-tensor associator and Weyl factorization under `fockProdEquiv` -/

/-- Coerce a linear isometry equivalence directly to a continuous linear map without going
through `FiniteDimensional`. -/
private abbrev lieCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) : E →L[ℂ] F :=
  e.toLinearIsometry.toContinuousLinearMap

private lemma continuous_tmulHilbert_left {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (b : B) :
    Continuous (fun a : A => tmulHilbert a b) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / (‖b‖ + 1), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsub : tmulHilbert y b - tmulHilbert x b = tmulHilbert (y - x) b := by
    simp only [tmulHilbert]
    rw [← UniformSpace.Completion.coe_sub, ← TensorProduct.sub_tmul]
  rw [hsub, norm_tmulHilbert]
  calc ‖y - x‖ * ‖b‖ ≤ ‖y - x‖ * (‖b‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖b‖ + 1)) * (‖b‖ + 1) :=
        mul_lt_mul_of_pos_right hy (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma continuous_tmulHilbert_right {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (a : A) :
    Continuous (fun b : B => tmulHilbert a b) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / (‖a‖ + 1), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsub : tmulHilbert a y - tmulHilbert a x = tmulHilbert a (y - x) := by
    simp only [tmulHilbert]
    rw [← UniformSpace.Completion.coe_sub, ← TensorProduct.tmul_sub]
  rw [hsub, norm_tmulHilbert]
  calc ‖a‖ * ‖y - x‖ ≤ (‖a‖ + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖a‖ + 1) * (ε / (‖a‖ + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tmulHilbert_add_left {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (a₁ a₂ : A) (b : B) :
    tmulHilbert (a₁ + a₂) b = tmulHilbert a₁ b + tmulHilbert a₂ b := by
  simp only [tmulHilbert, TensorProduct.add_tmul]
  exact UniformSpace.Completion.coe_add _ _

private lemma tmulHilbert_add_right {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (a : A) (b₁ b₂ : B) :
    tmulHilbert a (b₁ + b₂) = tmulHilbert a b₁ + tmulHilbert a b₂ := by
  simp only [tmulHilbert, TensorProduct.tmul_add]
  exact UniformSpace.Completion.coe_add _ _

private lemma hilbertTensor_ext_triple {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {L₁ L₂ : HilbertTensor A (HilbertTensor B C) →L[ℂ] D}
    (h : ∀ (a : A) (b : B) (c : C),
      L₁ (tmulHilbert a (tmulHilbert b c)) = L₂ (tmulHilbert a (tmulHilbert b c))) :
    L₁ = L₂ := by
  apply ContinuousLinearMap.ext; intro w
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq L₁.continuous L₂.continuous
  | ih u =>
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      rw [UniformSpace.Completion.coe_add, map_add, map_add, hu₁, hu₂]
    | tmul a bc =>
      induction bc using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (L₁.continuous.comp (continuous_tmulHilbert_right a))
          (L₂.continuous.comp (continuous_tmulHilbert_right a))
      | ih bc_alg =>
        induction bc_alg using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ =>
          rw [UniformSpace.Completion.coe_add]
          change L₁ (tmulHilbert a ((v₁ : HilbertTensor B C) + (v₂ : HilbertTensor B C))) =
            L₂ (tmulHilbert a ((v₁ : HilbertTensor B C) + (v₂ : HilbertTensor B C)))
          rw [tmulHilbert_add_right, map_add, map_add]
          exact congrArg₂ (· + ·) hv₁ hv₂
        | tmul b c => exact h a b c

/-- Associativity unitary equivalence for Hilbert tensor products:
`HilbertTensor (HilbertTensor A B) C ≃ₗᵢ[ℂ] HilbertTensor A (HilbertTensor B C)`. -/
def hilbertTensorAssoc (A B C : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] :
    HilbertTensor (HilbertTensor A B) C ≃ₗᵢ[ℂ] HilbertTensor A (HilbertTensor B C) := by
  let S_left : Submodule ℂ (HilbertTensor (HilbertTensor A B) C) :=
    Submodule.span ℂ (Set.range fun p : (A × B) × C =>
      tmulHilbert (tmulHilbert p.1.1 p.1.2) p.2)
  have hd_left : S_left.topologicalClosure = ⊤ := by
    have hbot : S_leftᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have horth_c : ∀ (a : A) (b : B) (c : C),
          ⟪tmulHilbert (tmulHilbert a b) c, z⟫_ℂ = 0 := fun a b c =>
        hz _ (Submodule.subset_span ⟨((a, b), c), rfl⟩)
      have horth_ab : ∀ (u : HilbertTensor A B) (c : C), ⟪tmulHilbert u c, z⟫_ℂ = 0 := by
        intro u c
        induction u using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq ((continuous_tmulHilbert_left c).inner continuous_const) continuous_const
        | ih w =>
          induction w using TensorProduct.inductionOn with
          | tmul a b => exact horth_c a b c
          | add u₁ u₂ hu₁ hu₂ =>
            rw [UniformSpace.Completion.coe_add, tmulHilbert_add_left, inner_add_left, hu₁, hu₂, add_zero]
      have horth_all : ∀ w : HilbertTensor (HilbertTensor A B) C, ⟪w, z⟫_ℂ = 0 := by
        intro w
        induction w using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
        | ih u =>
          induction u using TensorProduct.inductionOn with
          | tmul ab c => exact horth_ab ab c
          | add u₁ u₂ hu₁ hu₂ =>
            rw [UniformSpace.Completion.coe_add, inner_add_left, hu₁, hu₂, add_zero]
      exact inner_self_eq_zero.mp (horth_all z)
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
  let S_right : Submodule ℂ (HilbertTensor A (HilbertTensor B C)) :=
    Submodule.span ℂ (Set.range fun p : (A × B) × C =>
      tmulHilbert p.1.1 (tmulHilbert p.1.2 p.2))
  have hd_right : S_right.topologicalClosure = ⊤ := by
    have hbot : S_rightᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have horth_c : ∀ (a : A) (b : B) (c : C),
          ⟪tmulHilbert a (tmulHilbert b c), z⟫_ℂ = 0 := fun a b c =>
        hz _ (Submodule.subset_span ⟨((a, b), c), rfl⟩)
      have horth_bc : ∀ (a : A) (u : HilbertTensor B C), ⟪tmulHilbert a u, z⟫_ℂ = 0 := by
        intro a u
        induction u using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq ((continuous_tmulHilbert_right a).inner continuous_const) continuous_const
        | ih w =>
          induction w using TensorProduct.inductionOn with
          | tmul b c => exact horth_c a b c
          | add u₁ u₂ hu₁ hu₂ =>
            rw [UniformSpace.Completion.coe_add, tmulHilbert_add_right, inner_add_left, hu₁, hu₂, add_zero]
      have horth_all : ∀ w : HilbertTensor A (HilbertTensor B C), ⟪w, z⟫_ℂ = 0 := by
        intro w
        induction w using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
        | ih u =>
          induction u using TensorProduct.inductionOn with
          | tmul a bc => exact horth_bc a bc
          | add u₁ u₂ hu₁ hu₂ =>
            rw [UniformSpace.Completion.coe_add, inner_add_left, hu₁, hu₂, add_zero]
      exact inner_self_eq_zero.mp (horth_all z)
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
  exact unitaryOfInner
    (fun p : (A × B) × C => tmulHilbert (tmulHilbert p.1.1 p.1.2) p.2)
    (fun p : (A × B) × C => tmulHilbert p.1.1 (tmulHilbert p.1.2 p.2))
    hd_left hd_right
    (fun p q => by simp only [inner_tmulHilbert]; ring)

@[simp]
lemma hilbertTensorAssoc_tmul {A B C : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (a : A) (b : B) (c : C) :
    hilbertTensorAssoc A B C (tmulHilbert (tmulHilbert a b) c) =
      tmulHilbert a (tmulHilbert b c) :=
  unitaryOfInner_apply _ _ _ _ _ ((a, b), c)

/-- Exact factorization of Weyl operators under `fockProdEquiv`:
`fockProdEquiv (weylOp (f₁, f₂) ψ) = mapCLM (weylOp f₁) (weylOp f₂) (fockProdEquiv ψ)`. -/
theorem fockProdEquiv_weylOp {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (f₁ : ℌ₁) (f₂ : ℌ₂) (ψ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂))) :
    fockProdEquiv (weylOp (WithLp.toLp 2 (f₁, f₂)) ψ) =
      HilbertTensor.mapCLM (lieCLM (weylOp f₁)) (lieCLM (weylOp f₂))
        (fockProdEquiv ψ) := by
  let L₁ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    (lieCLM fockProdEquiv).comp (lieCLM (weylOp (WithLp.toLp 2 (f₁, f₂))))
  let L₂ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) →L[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    (HilbertTensor.mapCLM (lieCLM (weylOp f₁))
      (lieCLM (weylOp f₂))).comp (lieCLM fockProdEquiv)
  have heq : L₁ = L₂ := ext_expVec fun g => by
    obtain ⟨g₁, g₂⟩ := g
    change fockProdEquiv (weylOp (WithLp.toLp 2 (f₁, f₂)) (expVec (WithLp.toLp 2 (g₁, g₂)))) =
      HilbertTensor.mapCLM (lieCLM (weylOp f₁)) (lieCLM (weylOp f₂))
        (fockProdEquiv (expVec (WithLp.toLp 2 (g₁, g₂))))
    rw [weylOp_apply_expVec, fockProdEquiv_expVec, HilbertTensor.mapCLM_tmulHilbert]
    change fockProdEquiv _ = tmulHilbert (weylOp f₁ (expVec g₁)) (weylOp f₂ (expVec g₂))
    rw [weylOp_apply_expVec, weylOp_apply_expVec]
    have hadd : WithLp.toLp 2 (g₁, g₂) + WithLp.toLp 2 (f₁, f₂) = WithLp.toLp 2 (g₁ + f₁, g₂ + f₂) := rfl
    rw [map_smul, hadd, fockProdEquiv_expVec]
    have hsmul : ∀ (c₁ c₂ : ℂ) (x : FockSpace ℌ₁) (y : FockSpace ℌ₂),
        tmulHilbert (c₁ • x) (c₂ • y) = (c₁ * c₂) • tmulHilbert x y := fun c₁ c₂ x y => by
      simp only [tmulHilbert]
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm c₂ c₁,
        UniformSpace.Completion.coe_smul]
    rw [hsmul, ← Complex.exp_add]
    congr 2
    have hnorm : ‖WithLp.toLp 2 (f₁, f₂)‖ ^ 2 = ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 (f₁, f₂))
      rw [WithLp.prod_inner_apply, RCLike.re_to_complex, Complex.add_re,
        ← RCLike.re_to_complex, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq (𝕜 := ℂ) f₁, inner_self_eq_norm_sq (𝕜 := ℂ) f₂] at h
      exact h.symm
    rw [← Complex.ofReal_pow, hnorm, WithLp.prod_inner_apply]
    push_cast; ring
  exact congrArg (fun T => T ψ) heq

lemma fockProdEquiv_weylOp_left {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (f₁ : ℌ₁) (ψ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂))) :
    fockProdEquiv (weylOp (WithLp.toLp 2 (f₁, (0 : ℌ₂))) ψ) =
      HilbertTensor.rTensor (FockSpace ℌ₂) (lieCLM (weylOp f₁))
        (fockProdEquiv ψ) := by
  rw [fockProdEquiv_weylOp, weylOp_zero]
  rfl

lemma fockProdEquiv_weylOp_right {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (f₂ : ℌ₂) (ψ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂))) :
    fockProdEquiv (weylOp (WithLp.toLp 2 ((0 : ℌ₁), f₂)) ψ) =
      HilbertTensor.lTensor (FockSpace ℌ₁) (lieCLM (weylOp f₂))
        (fockProdEquiv ψ) := by
  rw [fockProdEquiv_weylOp, weylOp_zero]
  rfl

lemma fockProdEquiv_expField_left {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (t : ℝ) (f₁ : ℌ₁) (ψ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂))) :
    fockProdEquiv (expField t (WithLp.toLp 2 (f₁, (0 : ℌ₂))) ψ) =
      HilbertTensor.rTensor (FockSpace ℌ₂) (lieCLM (expField t f₁))
        (fockProdEquiv ψ) := by
  have hsm : (Complex.I * (t : ℂ)) • WithLp.toLp 2 (f₁, (0 : ℌ₂)) =
      WithLp.toLp 2 ((Complex.I * (t : ℂ)) • f₁, (0 : ℌ₂)) := by
    apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero _)
  change fockProdEquiv (weylOp ((Complex.I * (t : ℂ)) • WithLp.toLp 2 (f₁, (0 : ℌ₂))) ψ) = _
  rw [hsm]
  exact fockProdEquiv_weylOp_left ((Complex.I * (t : ℂ)) • f₁) ψ

lemma fockProdEquiv_expField_right {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (t : ℝ) (f₂ : ℌ₂) (ψ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂))) :
    fockProdEquiv (expField t (WithLp.toLp 2 ((0 : ℌ₁), f₂)) ψ) =
      HilbertTensor.lTensor (FockSpace ℌ₁) (lieCLM (expField t f₂))
        (fockProdEquiv ψ) := by
  have hsm : (Complex.I * (t : ℂ)) • WithLp.toLp 2 ((0 : ℌ₁), f₂) =
      WithLp.toLp 2 ((0 : ℌ₁), (Complex.I * (t : ℂ)) • f₂) := by
    apply WithLp.ofLp_injective 2; exact Prod.ext (smul_zero _) rfl
  change fockProdEquiv (weylOp ((Complex.I * (t : ℂ)) • WithLp.toLp 2 ((0 : ℌ₁), f₂)) ψ) = _
  rw [hsm]
  exact fockProdEquiv_weylOp_right ((Complex.I * (t : ℂ)) • f₂) ψ

/-! #### 1b. Real-matrix symplectic Bogoliubov data `symplecticScaleBogoliubov` -/

/-- Real-matrix symplectic Bogoliubov data associated with any invertible real `n × n` matrix `L`
(`L.det ≠ 0`): `U₁ = ½ (L + (Lᵀ)⁻¹)` and `V₁ = ½ (L - (Lᵀ)⁻¹)`, satisfying
`U₁ + V₁ = L` on real position vectors and `U₁ - V₁ = (Lᵀ)⁻¹` on real momentum vectors. -/
def symplecticScaleBogoliubov {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0) :
    BogoliubovData (coordConj n) := by
  have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  have hunitLT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact hunitL
  let A : Matrix (Fin n) (Fin n) ℝ := L
  let B : Matrix (Fin n) (Fin n) ℝ := Lᵀ⁻¹
  have hATB : Aᵀ * B = 1 := Matrix.mul_nonsing_inv Lᵀ hunitLT
  have hBTA : Bᵀ * A = 1 := by
    have h1 := congrArg Matrix.transpose hATB
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h1
    exact h1
  have hABT : A * Bᵀ = 1 := by
    have h1 : B * Aᵀ = 1 := Matrix.nonsing_inv_mul Lᵀ hunitLT
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h2
    exact h2
  have hBAT : B * Aᵀ = 1 := Matrix.nonsing_inv_mul Lᵀ hunitLT
  let U : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + B)
  let V : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A - B)
  refine
    { U₁ := realMatCLM U
      V₁ := realMatCLM V
      K_V := realMatHSKernel V
      V₁_eq := (hsOp_realMatHSKernel V).symm
      comm_U₁ := realMatCLM_commutes U
      comm_V₁ := realMatCLM_commutes V
      adj_mul_sub := ?_
      mul_adj_sub := ?_
      adj_sym := ?_
      sym_adj := ?_ }
  · rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul,
      ← realMatCLM_sub, ← realMatCLM_one]
    congr 1
    dsimp only [U, V]
    rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have hcalc : (Aᵀ * A + Aᵀ * B + (Bᵀ * A + Bᵀ * B)) - (Aᵀ * A - Aᵀ * B - (Bᵀ * A - Bᵀ * B)) =
        (2 : ℝ) • (Aᵀ * B + Bᵀ * A) := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hATB, hBTA, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul,
      ← realMatCLM_sub, ← realMatCLM_one]
    congr 1
    dsimp only [U, V]
    rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have hcalc : (A * Aᵀ + A * Bᵀ + (B * Aᵀ + B * Bᵀ)) - (A * Aᵀ - A * Bᵀ - (B * Aᵀ - B * Bᵀ)) =
        (2 : ℝ) • (A * Bᵀ + B * Aᵀ) := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hABT, hBAT, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul]
    congr 1
    dsimp only [U, V]
    rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      smul_mul_smul_comm, smul_mul_smul_comm]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      hATB, hBTA]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  · rw [realMatCLM_adjoint, realMatCLM_adjoint, ← realMatCLM_mul, ← realMatCLM_mul]
    congr 1
    dsimp only [U, V]
    rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      smul_mul_smul_comm, smul_mul_smul_comm]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      hABT, hBAT]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

lemma symplecticScaleBogoliubov_U₁ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0) :
    (symplecticScaleBogoliubov L hL).U₁ = realMatCLM ((1 / 2 : ℝ) • (L + Lᵀ⁻¹)) := rfl

lemma symplecticScaleBogoliubov_V₁ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0) :
    (symplecticScaleBogoliubov L hL).V₁ = realMatCLM ((1 / 2 : ℝ) • (L - Lᵀ⁻¹)) := rfl

private lemma bogoliubov_expField_real_eq {n : ℕ} (B : BogoliubovData (coordConj n))
    (L : Matrix (Fin n) (Fin n) ℝ) (hsum : B.U₁ + B.V₁ = realMatCLM L)
    (t : ℝ) {x : EuclideanSpace ℂ (Fin n)} (hx : (coordConj n).IsReal x)
    (ψ : FockSpace (EuclideanSpace ℂ (Fin n))) :
    bogoliubovUnitary B (expField t x ((bogoliubovUnitary B).symm ψ)) =
      expField t (realMatCLM L x) ψ := by
  rw [bogoliubovUnitary_expField_isReal B t hx ψ, hsum]

private lemma bogoliubov_expField_imag_eq {n : ℕ} (B : BogoliubovData (coordConj n))
    (M : Matrix (Fin n) (Fin n) ℝ) (hdiff : B.U₁ - B.V₁ = realMatCLM M)
    (t : ℝ) {x : EuclideanSpace ℂ (Fin n)} (hx : (coordConj n).IsReal x)
    (ψ : FockSpace (EuclideanSpace ℂ (Fin n))) :
    bogoliubovUnitary B (expField t (Complex.I • x) ((bogoliubovUnitary B).symm ψ)) =
      expField t (Complex.I • realMatCLM M x) ψ := by
  rw [expField, expField, bogoliubovUnitary_weylOp B]
  refine congrArg (fun v => weylOp v ψ) ?_
  have hscal : (Complex.I * (t : ℂ)) • (Complex.I • x) = (-(t : ℂ)) • x := by
    rw [smul_smul]; congr 1; linear_combination (t : ℂ) * Complex.I_sq
  have hscal2 : (Complex.I * (t : ℂ)) • (Complex.I • realMatCLM M x) =
      (-(t : ℂ)) • realMatCLM M x := by
    rw [smul_smul]; congr 1; linear_combination (t : ℂ) * Complex.I_sq
  rw [hscal, hscal2, map_smul, map_smul, map_smulₛₗ, map_neg, Complex.conj_ofReal,
    B.comm_V₁ x, hx, ← smul_sub, ← _root_.sub_apply, hdiff]

/-- Forward action of `symplecticScaleBogoliubov L hL` on `J`-real field exponentials:
`𝒰 (expField t x) 𝒰⁻¹ = expField t (realMatCLM L x)`. -/
theorem symplecticScale_expField_real {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0)
    (t : ℝ) {x : EuclideanSpace ℂ (Fin n)} (hx : (coordConj n).IsReal x)
    (ψ : FockSpace (EuclideanSpace ℂ (Fin n))) :
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL)
    𝒰 (expField t x (𝒰.symm ψ)) = expField t (realMatCLM L x) ψ := by
  have hsum : (symplecticScaleBogoliubov L hL).U₁ + (symplecticScaleBogoliubov L hL).V₁ =
      realMatCLM L := by
    rw [symplecticScaleBogoliubov_U₁, symplecticScaleBogoliubov_V₁, ← realMatCLM_add]
    refine congrArg realMatCLM ?_
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact bogoliubov_expField_real_eq (symplecticScaleBogoliubov L hL) L hsum t hx ψ

/-- Forward action of `symplecticScaleBogoliubov L hL` on purely imaginary (momentum) exponentials:
`𝒰 (expField t (i • x)) 𝒰⁻¹ = expField t (i • realMatCLM (Lᵀ)⁻¹ x)`. -/
theorem symplecticScale_expField_imag {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0)
    (t : ℝ) {x : EuclideanSpace ℂ (Fin n)} (hx : (coordConj n).IsReal x)
    (ψ : FockSpace (EuclideanSpace ℂ (Fin n))) :
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL)
    𝒰 (expField t (Complex.I • x) (𝒰.symm ψ)) =
      expField t (Complex.I • realMatCLM Lᵀ⁻¹ x) ψ := by
  have hdiff : (symplecticScaleBogoliubov L hL).U₁ - (symplecticScaleBogoliubov L hL).V₁ =
      realMatCLM Lᵀ⁻¹ := by
    rw [symplecticScaleBogoliubov_U₁, symplecticScaleBogoliubov_V₁, ← realMatCLM_sub]
    refine congrArg realMatCLM ?_
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact bogoliubov_expField_imag_eq (symplecticScaleBogoliubov L hL) Lᵀ⁻¹ hdiff t hx ψ

/-- Inverse action of `symplecticScaleBogoliubov L hL` on `J`-real field exponentials:
`𝒰⁻¹ (expField t x) 𝒰 = expField t (realMatCLM L⁻¹ x)`. -/
theorem symplecticScale_symm_expField_real {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0)
    (t : ℝ) {x : EuclideanSpace ℂ (Fin n)} (hx : (coordConj n).IsReal x)
    (ψ : FockSpace (EuclideanSpace ℂ (Fin n))) :
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL)
    𝒰.symm (expField t x (𝒰 ψ)) = expField t (realMatCLM L⁻¹ x) ψ := by
  intro 𝒰
  have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  have hreal : (coordConj n).IsReal (realMatCLM L⁻¹ x) := by
    change (coordConj n).toEquiv (realMatCLM L⁻¹ x) = realMatCLM L⁻¹ x
    rw [realMatCLM_commutes, hx]
  have h1 := symplecticScale_expField_real L hL t hreal (𝒰 ψ)
  dsimp only at h1
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  have hLL : realMatCLM L (realMatCLM L⁻¹ x) = x := by
    rw [← mul_apply_eq_comp, ← realMatCLM_mul, Matrix.mul_nonsing_inv L hunitL, realMatCLM_one]
    rfl
  rw [hLL] at h1
  apply 𝒰.injective
  rw [LinearIsometryEquiv.apply_symm_apply, h1]

/-- Inverse action of `symplecticScaleBogoliubov L hL` on purely imaginary exponentials:
`𝒰⁻¹ (expField t (i • x)) 𝒰 = expField t (i • realMatCLM Lᵀ x)`. -/
theorem symplecticScale_symm_expField_imag {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0)
    (t : ℝ) {x : EuclideanSpace ℂ (Fin n)} (hx : (coordConj n).IsReal x)
    (ψ : FockSpace (EuclideanSpace ℂ (Fin n))) :
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL)
    𝒰.symm (expField t (Complex.I • x) (𝒰 ψ)) =
      expField t (Complex.I • realMatCLM Lᵀ x) ψ := by
  intro 𝒰
  have hunitLT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hL
  have hreal : (coordConj n).IsReal (realMatCLM Lᵀ x) := by
    change (coordConj n).toEquiv (realMatCLM Lᵀ x) = realMatCLM Lᵀ x
    rw [realMatCLM_commutes, hx]
  have h1 := symplecticScale_expField_imag L hL t hreal (𝒰 ψ)
  dsimp only at h1
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  have hLT : realMatCLM Lᵀ⁻¹ (realMatCLM Lᵀ x) = x := by
    rw [← mul_apply_eq_comp, ← realMatCLM_mul, Matrix.nonsing_inv_mul Lᵀ hunitLT, realMatCLM_one]
    rfl
  rw [hLT] at h1
  apply 𝒰.injective
  rw [LinearIsometryEquiv.apply_symm_apply, h1]

/-! #### 1c. Biorthogonal completion matrix `exists_biorthogonal_matrix` -/

/-- **Biorthogonal canonical-pair matrix completion**: given `M ≤ n` and biorthogonal families
`g, h : Fin M → (Fin n → ℝ)` (`dotProduct (g i) (h j) = δ_{ij}`), there exists an invertible
real `n × n` matrix `L` (`L.det ≠ 0`) such that:
1. `L *ᵥ e_m = g m` and `(Lᵀ)⁻¹ *ᵥ e_m = h m` for every `m : Fin M`;
2. `(L⁻¹ *ᵥ u) m = 0` for every `u` orthogonal to `{h_m}`;
3. `(Lᵀ *ᵥ v) m = 0` for every `v` orthogonal to `{g_m}`. -/
theorem exists_biorthogonal_matrix {M n : ℕ} (hMn : M ≤ n)
    (g h : Fin M → (Fin n → ℝ))
    (hbiorth : ∀ i j : Fin M, dotProduct (g i) (h j) = if i = j then 1 else 0) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ),
      L.det ≠ 0 ∧
      (∀ m : Fin M, L *ᵥ Pi.single (Fin.castLE hMn m) 1 = g m) ∧
      (∀ m : Fin M, Lᵀ⁻¹ *ᵥ Pi.single (Fin.castLE hMn m) 1 = h m) ∧
      (∀ u : Fin n → ℝ, (∀ m : Fin M, dotProduct (h m) u = 0) →
        ∀ m : Fin M, (L⁻¹ *ᵥ u) (Fin.castLE hMn m) = 0) ∧
      (∀ v : Fin n → ℝ, (∀ m : Fin M, dotProduct (g m) v = 0) →
        ∀ m : Fin M, (Lᵀ *ᵥ v) (Fin.castLE hMn m) = 0) := by
  let G : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range g)
  let Hperp : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x : Fin n → ℝ | ∀ m : Fin M, dotProduct (h m) x = 0}
      zero_mem' := fun m => by simp
      add_mem' := fun hx hy m => by rw [dotProduct_add, hx m, hy m, add_zero]
      smul_mem' := fun c x hx m => by rw [dotProduct_smul, hx m, smul_zero] }
  have hg_li : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdot := congrArg (fun x : Fin n → ℝ => dotProduct x (h j)) hc
    simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hbiorth,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
    exact hdot
  have hcompl : IsCompl G Hperp := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxG, hxH⟩
      dsimp only [G] at hxG
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hxG
      obtain ⟨c, rfl⟩ := hxG
      have hc0 : ∀ j : Fin M, c j = 0 := fun j => by
        have h0 := hxH j
        rw [dotProduct_comm, sum_dotProduct] at h0
        simp only [smul_dotProduct, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
        exact h0
      simp [hc0]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      let xG : Fin n → ℝ := ∑ m : Fin M, dotProduct (h m) x • g m
      have hxG : xG ∈ G :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      have hxH : x - xG ∈ Hperp := fun j => by
        rw [dotProduct_sub, dotProduct_comm (h j) xG]
        dsimp only [xG]
        rw [sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
      have hx_eq : x = xG + (x - xG) := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hxG hxH
  have hrankG : Module.finrank ℝ G = M := by
    have h1 := finrank_span_eq_card hg_li
    simpa [G, Fintype.card_fin] using h1
  have hrankH : Module.finrank ℝ Hperp = n - M := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hrankG, Module.finrank_fin_fun] at hadd
    omega
  let bH := Module.finBasisOfFinrankEq ℝ Hperp hrankH
  let col : Fin n → (Fin n → ℝ) := fun j =>
    if hj : j.1 < M then g ⟨j.1, hj⟩ else (bH ⟨j.1 - M, by omega⟩ : Fin n → ℝ)
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => col j i
  have hL_mulVec : ∀ c : Fin n → ℝ, L *ᵥ c = ∑ j : Fin n, c j • col j := fun c => by
    ext i
    simp [L, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hcol_li : LinearIndependent ℝ col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let sG : Fin n → ℝ := ∑ j : Fin n, if j.1 < M then c j • col j else 0
    let sH : Fin n → ℝ := ∑ j : Fin n, if j.1 < M then 0 else c j • col j
    have hsG_mem : sG ∈ G := Submodule.sum_mem _ fun j _ => by
      split_ifs with hj
      · dsimp only [col]; rw [dite_eq_left hj]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
      · exact Submodule.zero_mem _
    have hsH_mem : sH ∈ Hperp := Submodule.sum_mem _ fun j _ => by
      split_ifs with hj
      · exact Submodule.zero_mem _
      · dsimp only [col]; rw [dite_eq_right hj]
        exact Submodule.smul_mem _ _ (bH ⟨j.1 - M, by omega⟩).2
    have hsum_eq : sG + sH = 0 := by
      dsimp only [sG, sH]
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hc
      split_ifs <;> simp
    have hsG0 : sG = 0 := by
      have hmem : sG ∈ G ⊓ Hperp := ⟨hsG_mem, by
        have : sG = -sH := eq_neg_of_add_eq_zero_left hsum_eq
        rw [this]; exact Submodule.neg_mem _ hsH_mem⟩
      rw [hcompl.inf_eq_bot] at hmem
      exact hmem
    have hsH0 : sH = 0 := by
      have : sH = -sG := eq_neg_of_add_eq_zero_right hsum_eq
      rw [this, hsG0, neg_zero]
    -- Show `c j = 0` for `j.1 < M` and for `j.1 ≥ M`.
    have hc_lt : ∀ m : Fin M, c (Fin.castLE hMn m) = 0 := by
      have hsG_eq : sG = ∑ m : Fin M, c (Fin.castLE hMn m) • g m := by
        dsimp only [sG]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin M))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun m _ => ⟨Fin.castLE hMn m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩,
            Fin.ext rfl⟩)
          (fun j hj => by
            have hlt : j.1 < M := (Finset.mem_filter.mp hj).2
            dsimp only [col]; rw [dite_eq_left hlt]; rfl)
      rw [hsG_eq] at hsG0
      exact Fintype.linearIndependent_iff.mp hg_li (fun m => c (Fin.castLE hMn m)) hsG0
    have hc_ge : ∀ k : Fin (n - M), c ⟨M + k.1, by omega⟩ = 0 := by
      have hsH_eq : sH = ∑ k : Fin (n - M), c ⟨M + k.1, by omega⟩ • (bH k : Fin n → ℝ) := by
        dsimp only [sH]
        have hfilt : (∑ j : Fin n, if j.1 < M then (0 : Fin n → ℝ) else c j • col j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < M), c j • col j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [hfilt]
        refine Finset.sum_bij (fun j hj => (⟨j.1 - M, by
            have hge := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - M)))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h
            exact Fin.ext (by dsimp at hv; omega))
          (fun k _ => ⟨⟨M + k.1, by have hk := k.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj => by
            have hge : ¬ j.1 < M := (Finset.mem_filter.mp hj).2
            dsimp only [col]; rw [dite_eq_right hge]
            have hjeq : (⟨M + (j.1 - M), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hjeq])
      rw [hsH_eq] at hsH0
      have hbH_sub : ∑ k : Fin (n - M), c ⟨M + k.1, by omega⟩ • bH k = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact hsH0
      exact Fintype.linearIndependent_iff.mp bH.linearIndependent _ hbH_sub
    intro j
    by_cases hj : j.1 < M
    · exact hc_lt ⟨j.1, hj⟩
    · have hjeq : j = ⟨M + (j.1 - M), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]
      exact hc_ge ⟨j.1 - M, by omega⟩
  have hL_det : L.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [hL_mulVec] at hc_zero
    have hall := Fintype.linearIndependent_iff.mp hcol_li c hc_zero
    exact hc_ne (funext hall)
  have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det
  have hunitLT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact hunitL
  have hL_single : ∀ m : Fin M, L *ᵥ Pi.single (Fin.castLE hMn m) 1 = g m := fun m => by
    rw [hL_mulVec]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, col, Fin.val_castLE, m.2, ↓reduceDIte, Fin.eta]
  have hLT_h : ∀ m : Fin M, Lᵀ *ᵥ h m = Pi.single (Fin.castLE hMn m) 1 := fun m => by
    ext j
    have hdot : (Lᵀ *ᵥ h m) j = dotProduct (col j) (h m) := by
      simp [L, Matrix.mulVec, dotProduct]
    rw [hdot, Pi.single_apply]
    by_cases hj : j.1 < M
    · dsimp only [col]; rw [dite_eq_left hj, hbiorth]
      have hiff : (⟨j.1, hj⟩ : Fin M) = m ↔ j = Fin.castLE hMn m := by
        constructor <;> intro h' <;> exact Fin.ext (by simpa using congrArg Fin.val h')
      by_cases hjm : j = Fin.castLE hMn m
      · rw [ite_eq_left (hiff.mpr hjm), ite_eq_left hjm]
      · rw [ite_eq_right (mt hiff.mp hjm), ite_eq_right hjm]
    · dsimp only [col]; rw [dite_eq_right hj, dotProduct_comm, (bH ⟨j.1 - M, by omega⟩).2 m]
      have hne : j ≠ Fin.castLE hMn m := fun h' => hj (by rw [h']; exact m.2)
      rw [ite_eq_right hne]
  have hLTinv_h : ∀ m : Fin M, Lᵀ⁻¹ *ᵥ Pi.single (Fin.castLE hMn m) 1 = h m := fun m => by
    rw [← hLT_h m, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Lᵀ hunitLT, Matrix.one_mulVec]
  refine ⟨L, hL_det, hL_single, hLTinv_h, ?_, ?_⟩
  · intro u hu m
    have h1 : (L⁻¹ *ᵥ u) (Fin.castLE hMn m) =
        dotProduct (Pi.single (Fin.castLE hMn m) 1) (L⁻¹ *ᵥ u) := by
      simp [dotProduct, Pi.single_apply]
    have hinvT : L⁻¹ᵀ = Lᵀ⁻¹ := Matrix.transpose_nonsing_inv L
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvT, hLTinv_h m, hu m]
  · intro v hv m
    have hdot : (Lᵀ *ᵥ v) (Fin.castLE hMn m) = dotProduct (g m) v := by
      simp [L, col, Matrix.mulVec, dotProduct, m.2]
    rw [hdot, hv m]

/-! #### 1d. Splitting `EuclideanSpace ℂ (Fin n)` into `Fin M × Fin (n - M)` -/

/-- Unitary splitting of `EuclideanSpace ℂ (Fin n)` into the first `M` and last `n - M` coordinates. -/
def euclidFinSplit {M n : ℕ} (hMn : M ≤ n) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin (n - M))) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x =>
        WithLp.toLp 2
          (WithLp.toLp 2 (fun m : Fin M => x.ofLp (Fin.castLE hMn m)),
           WithLp.toLp 2 (fun k : Fin (n - M) => x.ofLp ⟨M + k.1, by omega⟩))
      invFun := fun p =>
        WithLp.toLp 2 (fun j : Fin n =>
          if hj : j.1 < M then (WithLp.ofLp p).1.ofLp ⟨j.1, hj⟩
          else (WithLp.ofLp p).2.ofLp ⟨j.1 - M, by omega⟩)
      left_inv := fun x => by
        ext j; dsimp only; split_ifs with hj
        · rfl
        · have hjeq : (⟨M + (j.1 - M), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          exact congrArg (fun idx => x.ofLp idx) hjeq
      right_inv := fun p => by
        obtain ⟨x₁, x₂⟩ := p
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · ext m; dsimp only; simp [m.2]
        · ext k; dsimp only
          have hnot : ¬ (M + k.1 < M) := by omega
          simp only [hnot, ↓reduceDIte]
          have hkeq : (⟨M + k.1 - M, by have hk := k.2; omega⟩ : Fin (n - M)) = k :=
            Fin.ext (by dsimp; omega)
          exact congrArg (fun idx => x₂.ofLp idx) hkeq
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (by ext m; rfl) (by ext k; rfl)
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (by ext m; rfl) (by ext k; rfl) }
    (fun x => by
      have hsq : ‖WithLp.toLp 2
          (WithLp.toLp 2 (fun m : Fin M => x.ofLp (Fin.castLE hMn m)),
           WithLp.toLp 2 (fun k : Fin (n - M) => x.ofLp ⟨M + k.1, by omega⟩))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        have hpart : ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 =
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < M), ‖x.ofLp j‖ ^ 2) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < M), ‖x.ofLp j‖ ^ 2) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < M) _).symm
        rw [hpart]
        congr 1
        · refine (Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin M))
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun m _ => ⟨Fin.castLE hMn m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩,
              Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        · refine (Finset.sum_bij (fun j hj => (⟨j.1 - M, by
              have hge := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - M)))
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ h => by
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hv := congrArg Fin.val h
              exact Fin.ext (by dsimp at hv; omega))
            (fun k _ => ⟨⟨M + k.1, by have hk := k.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun j hj => by
              have hge := (Finset.mem_filter.mp hj).2
              have hjeq : (⟨M + (j.1 - M), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
              exact congrArg (fun idx => ‖x.ofLp idx‖ ^ 2) hjeq.symm)).symm
      change ‖WithLp.toLp 2
          (WithLp.toLp 2 (fun m : Fin M => x.ofLp (Fin.castLE hMn m)),
           WithLp.toLp 2 (fun k : Fin (n - M) => x.ofLp ⟨M + k.1, by omega⟩))‖ ≤ ‖x‖
      nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2
          (WithLp.toLp 2 (fun m : Fin M => x.ofLp (Fin.castLE hMn m)),
           WithLp.toLp 2 (fun k : Fin (n - M) => x.ofLp ⟨M + k.1, by omega⟩)))])
    (fun p => by
      obtain ⟨x₁, x₂⟩ := p
      have hsq : ‖WithLp.toLp 2 (fun j : Fin n =>
          if hj : j.1 < M then x₁.ofLp ⟨j.1, hj⟩ else x₂.ofLp ⟨j.1 - M, by omega⟩)‖ ^ 2 =
          ‖WithLp.toLp 2 (x₁, x₂)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        have hpart : ∑ j : Fin n, ‖if hj : j.1 < M then x₁.ofLp ⟨j.1, hj⟩ else x₂.ofLp ⟨j.1 - M, by omega⟩‖ ^ 2 =
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < M),
              ‖if hj : j.1 < M then x₁.ofLp ⟨j.1, hj⟩ else x₂.ofLp ⟨j.1 - M, by omega⟩‖ ^ 2) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < M),
              ‖if hj : j.1 < M then x₁.ofLp ⟨j.1, hj⟩ else x₂.ofLp ⟨j.1 - M, by omega⟩‖ ^ 2) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < M) _).symm
        rw [hpart]
        congr 1
        · refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin M))
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun m _ => ⟨Fin.castLE hMn m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩,
              Fin.ext rfl⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        · refine Finset.sum_bij (fun j hj => (⟨j.1 - M, by
              have hge := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - M)))
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ h => by
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hv := congrArg Fin.val h
              exact Fin.ext (by dsimp at hv; omega))
            (fun k _ => ⟨⟨M + k.1, by have hk := k.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      change ‖WithLp.toLp 2 (fun j : Fin n =>
          if hj : j.1 < M then x₁.ofLp ⟨j.1, hj⟩ else x₂.ofLp ⟨j.1 - M, by omega⟩)‖ ≤
          ‖WithLp.toLp 2 (x₁, x₂)‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (x₁, x₂)), norm_nonneg (WithLp.toLp 2 (fun j : Fin n =>
          if hj : j.1 < M then x₁.ofLp ⟨j.1, hj⟩ else x₂.ofLp ⟨j.1 - M, by omega⟩))])

/-- Unitary Fock-space split `FockSpace (ℂ^n) ≃ₗᵢ[ℂ] HilbertTensor (FockSpace (ℂ^M)) (FockSpace (ℂ^{n-M}))`. -/
def fockFinSplitEquiv {M n : ℕ} (hMn : M ≤ n) :
    FockSpace (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ]
      HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M)))
        (FockSpace (EuclideanSpace ℂ (Fin (n - M)))) :=
  (secondQuantUnitary (euclidFinSplit hMn)).trans fockProdEquiv

lemma euclidFinSplit_single_lt {M n : ℕ} (hMn : M ≤ n) (m : Fin M) (c : ℂ) :
    euclidFinSplit hMn (EuclideanSpace.single (Fin.castLE hMn m) c) =
      WithLp.toLp 2 (EuclideanSpace.single m c, (0 : EuclideanSpace ℂ (Fin (n - M)))) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · ext m'
    change (EuclideanSpace.single (Fin.castLE hMn m) c).ofLp (Fin.castLE hMn m') =
      (EuclideanSpace.single m c).ofLp m'
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases h : m' = m
    · subst h; simp
    · have hne : (Fin.castLE hMn m' : Fin n) ≠ Fin.castLE hMn m :=
        fun heq => h (Fin.ext (by simpa using congrArg (Fin.val : Fin n → ℕ) heq))
      simp [h, hne]
  · ext k
    change (EuclideanSpace.single (Fin.castLE hMn m) c).ofLp ⟨M + k.1, by omega⟩ = 0
    simp only [EuclideanSpace.single, PiLp.single_apply]
    have hne : (⟨M + k.1, by omega⟩ : Fin n) ≠ Fin.castLE hMn m := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [hne]

lemma euclidFinSplit_of_first_zero {M n : ℕ} (hMn : M ≤ n) (x : EuclideanSpace ℂ (Fin n))
    (hx : ∀ m : Fin M, x.ofLp (Fin.castLE hMn m) = 0) :
    euclidFinSplit hMn x =
      WithLp.toLp 2 ((0 : EuclideanSpace ℂ (Fin M)),
        WithLp.toLp 2 (fun k : Fin (n - M) => x.ofLp ⟨M + k.1, by omega⟩)) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ rfl
  ext m
  exact hx m

/-! #### 1e. Full Fock-Space Lemma 8.2 (`lem:Xin`) Canonical Factorization Theorem -/

private def hilbertSubspaceEmbed {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] ℌ :=
  { toFun := fun x => ∑ i : Fin n, x.ofLp i • e_C i
    map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.smul_sum, smul_smul]
    norm_map' := fun x => by
      change ‖∑ i : Fin n, x.ofLp i • e_C i‖ = ‖x‖
      have hsq : ‖∑ i : Fin n, x.ofLp i • e_C i‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
        simp only [inner_sum, inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp heC_orth, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [RCLike.re_to_complex, Complex.re_sum, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
        ring
      nlinarith [norm_nonneg x, norm_nonneg (∑ i : Fin n, x.ofLp i • e_C i)] }

private lemma hilbertSubspaceEmbed_mem {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) (x : EuclideanSpace ℂ (Fin n)) :
    hilbertSubspaceEmbed e_C heC_orth x ∈ Submodule.span ℂ (Set.range e_C) := by
  change (∑ i : Fin n, x.ofLp i • e_C i) ∈ Submodule.span ℂ (Set.range e_C)
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma hilbertSubspaceEmbed_inner {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) (i : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) :
    ⟪e_C i, hilbertSubspaceEmbed e_C heC_orth x⟫_ℂ = x.ofLp i := by
  change ⟪e_C i, ∑ j : Fin n, x.ofLp j • e_C j⟫_ℂ = x.ofLp i
  rw [inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp heC_orth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma hilbertSubspaceEmbed_surj {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C)
    {y : ℌ} (hy : y ∈ Submodule.span ℂ (Set.range e_C)) :
    hilbertSubspaceEmbed e_C heC_orth (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ)) = y := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨k, rfl⟩
    change ∑ i : Fin n, ⟪e_C i, e_C k⟫_ℂ • e_C i = e_C k
    simp only [orthonormal_iff_ite.mp heC_orth, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | zero =>
    change ∑ i : Fin n, ⟪e_C i, (0 : ℌ)⟫_ℂ • e_C i = 0
    simp
  | add a b _ _ iha ihb =>
    have hadd : WithLp.toLp 2 (fun i => ⟪e_C i, a + b⟫_ℂ) =
        WithLp.toLp 2 (fun i => ⟪e_C i, a⟫_ℂ) + WithLp.toLp 2 (fun i => ⟪e_C i, b⟫_ℂ) := by
      ext i; exact inner_add_right _ _ _
    rw [hadd, map_add, iha, ihb]
  | smul c a _ iha =>
    have hsm : WithLp.toLp 2 (fun i => ⟪e_C i, c • a⟫_ℂ) =
        c • WithLp.toLp 2 (fun i => ⟪e_C i, a⟫_ℂ) := by
      ext i; exact inner_smul_right _ _ _
    rw [hsm, map_smul, iha]

private lemma hilbertSubspaceEmbed_sub_mem_orth {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) (y : ℌ) :
    y - hilbertSubspaceEmbed e_C heC_orth (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ)) ∈
      (Submodule.span ℂ (Set.range e_C))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [← hilbertSubspaceEmbed_surj e_C heC_orth hz, inner_sub_right]
  have h1 : ⟪hilbertSubspaceEmbed e_C heC_orth (WithLp.toLp 2 (fun i => ⟪e_C i, z⟫_ℂ)), y⟫_ℂ =
      ∑ i : Fin n, starRingEnd ℂ ⟪e_C i, z⟫_ℂ * ⟪e_C i, y⟫_ℂ := by
    change ⟪∑ i : Fin n, ⟪e_C i, z⟫_ℂ • e_C i, y⟫_ℂ = _
    rw [sum_inner]; simp_rw [inner_smul_left]
  have h2 : ⟪hilbertSubspaceEmbed e_C heC_orth (WithLp.toLp 2 (fun i => ⟪e_C i, z⟫_ℂ)),
      hilbertSubspaceEmbed e_C heC_orth (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ))⟫_ℂ =
      ∑ i : Fin n, starRingEnd ℂ ⟪e_C i, z⟫_ℂ * ⟪e_C i, y⟫_ℂ := by
    rw [(hilbertSubspaceEmbed e_C heC_orth).inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [h1, h2, sub_self]

private def hilbertSubspaceSplitEquiv {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) :
    WithLp 2 (EuclideanSpace ℂ (Fin n) × ((Submodule.span ℂ (Set.range e_C))ᗮ : Submodule ℂ ℌ)) ≃ₗᵢ[ℂ] ℌ :=
  let Φ₁ := hilbertSubspaceEmbed e_C heC_orth
  LinearIsometryEquiv.ofBounds
    { toFun := fun p => Φ₁ (WithLp.ofLp p).1 + ((WithLp.ofLp p).2 : ℌ)
      invFun := fun y =>
        WithLp.toLp 2
          (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ),
           ⟨y - Φ₁ (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ)),
            hilbertSubspaceEmbed_sub_mem_orth e_C heC_orth y⟩)
      left_inv := fun p => by
        obtain ⟨x, y⟩ := p
        apply WithLp.ofLp_injective 2
        have hy_orth : ∀ i : Fin n, ⟪e_C i, (y : ℌ)⟫_ℂ = 0 := fun i =>
          y.2 (e_C i) (Submodule.subset_span ⟨i, rfl⟩)
        have hcoord : WithLp.toLp 2 (fun i => ⟪e_C i, Φ₁ x + (y : ℌ)⟫_ℂ) = x := by
          ext i
          change ⟪e_C i, Φ₁ x + (y : ℌ)⟫_ℂ = x.ofLp i
          rw [inner_add_right, hilbertSubspaceEmbed_inner, hy_orth, add_zero]
        refine Prod.ext hcoord ?_
        apply Subtype.ext
        change (Φ₁ x + (y : ℌ)) - Φ₁ (WithLp.toLp 2 (fun i => ⟪e_C i, Φ₁ x + (y : ℌ)⟫_ℂ)) = (y : ℌ)
        rw [hcoord]; abel
      right_inv := fun y => by
        change Φ₁ (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ)) +
          (y - Φ₁ (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ))) = y
        abel
      map_add' := fun p q => by
        obtain ⟨x₁, y₁⟩ := p; obtain ⟨x₂, y₂⟩ := q
        change Φ₁ (x₁ + x₂) + ((y₁ : ℌ) + (y₂ : ℌ)) = (Φ₁ x₁ + (y₁ : ℌ)) + (Φ₁ x₂ + (y₂ : ℌ))
        rw [map_add]; abel
      map_smul' := fun c p => by
        obtain ⟨x, y⟩ := p
        change Φ₁ (c • x) + c • (y : ℌ) = c • (Φ₁ x + (y : ℌ))
        rw [map_smul, smul_add] }
    (fun p => by
      obtain ⟨x, y⟩ := p
      have horth : ⟪Φ₁ x, (y : ℌ)⟫_ℂ = 0 := y.2 (Φ₁ x) (hilbertSubspaceEmbed_mem e_C heC_orth x)
      have hsq : ‖Φ₁ x + (y : ℌ)‖ ^ 2 = ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), horth, WithLp.prod_norm_sq_eq_of_L2, Φ₁.norm_map]
        simp
      change ‖Φ₁ x + (y : ℌ)‖ ≤ ‖WithLp.toLp 2 (x, y)‖
      nlinarith [norm_nonneg (Φ₁ x + (y : ℌ)), norm_nonneg (WithLp.toLp 2 (x, y))])
    (fun y => by
      let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ)
      have hperp := hilbertSubspaceEmbed_sub_mem_orth e_C heC_orth y
      have horth : ⟪Φ₁ x, y - Φ₁ x⟫_ℂ = 0 := hperp (Φ₁ x) (hilbertSubspaceEmbed_mem e_C heC_orth x)
      have hsq : ‖WithLp.toLp 2 (x, (⟨y - Φ₁ x, hperp⟩ : (Submodule.span ℂ (Set.range e_C))ᗮ))‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖x‖ ^ 2 + ‖y - Φ₁ x‖ ^ 2 = ‖y‖ ^ 2
        rw [← Φ₁.norm_map x]
        have hy_split : y = Φ₁ x + (y - Φ₁ x) := by abel
        conv_rhs => rw [hy_split, norm_add_sq (𝕜 := ℂ), horth]
        simp
      change ‖WithLp.toLp 2 (x, (⟨y - Φ₁ x, hperp⟩ : (Submodule.span ℂ (Set.range e_C))ᗮ))‖ ≤ ‖y‖
      nlinarith [norm_nonneg y,
        norm_nonneg (WithLp.toLp 2 (x, (⟨y - Φ₁ x, hperp⟩ : (Submodule.span ℂ (Set.range e_C))ᗮ)))])

private lemma hilbertSubspaceSplitEquiv_symm_fst {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) (y : ℌ) (i : Fin n) :
    ((WithLp.ofLp ((hilbertSubspaceSplitEquiv e_C heC_orth).symm y)).1).ofLp i = ⟪e_C i, y⟫_ℂ := rfl

private lemma hilbertSubspaceSplitEquiv_symm_mem {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C)
    {y : ℌ} (hy : y ∈ Submodule.span ℂ (Set.range e_C)) :
    (hilbertSubspaceSplitEquiv e_C heC_orth).symm y =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ), 0) := by
  apply (hilbertSubspaceSplitEquiv e_C heC_orth).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change y = hilbertSubspaceEmbed e_C heC_orth (WithLp.toLp 2 (fun i => ⟪e_C i, y⟫_ℂ)) + 0
  rw [add_zero, hilbertSubspaceEmbed_surj e_C heC_orth hy]

private lemma tripleFactor_apply_tmul {H A B C X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (U₁ : H ≃ₗᵢ[ℂ] HilbertTensor X C)
    (V : X ≃ₗᵢ[ℂ] HilbertTensor A B)
    (x : X) (c : C) (a : A) (b : B) (hVx : V x = tmulHilbert a b) :
    ((U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ C))).trans
      (hilbertTensorAssoc A B C)) (U₁.symm (tmulHilbert x c)) =
      tmulHilbert a (tmulHilbert b c) := by
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, HilbertTensor.congrIsometry_tmulHilbert,
    hVx, hilbertTensorAssoc_tmul]
  rfl

private lemma tripleFactor_symm_tmul {H A B C X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (U₁ : H ≃ₗᵢ[ℂ] HilbertTensor X C)
    (V : X ≃ₗᵢ[ℂ] HilbertTensor A B)
    (a : A) (b : B) (c : C) :
    ((U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ C))).trans
      (hilbertTensorAssoc A B C)).symm (tmulHilbert a (tmulHilbert b c)) =
      U₁.symm (tmulHilbert (V.symm (tmulHilbert a b)) c) := by
  let U := (U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ C))).trans
    (hilbertTensorAssoc A B C)
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (tripleFactor_apply_tmul U₁ V (V.symm (tmulHilbert a b)) c a b
    (LinearIsometryEquiv.apply_symm_apply V _)).symm

private lemma tripleFactor_conj_rTensor {H A B C X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (U₁ : H ≃ₗᵢ[ℂ] HilbertTensor X C)
    (V : X ≃ₗᵢ[ℂ] HilbertTensor A B)
    (T : H ≃ₗᵢ[ℂ] H) (T_X : X ≃ₗᵢ[ℂ] X) (T_A : A ≃ₗᵢ[ℂ] A)
    (h1 : ∀ (x : X) (c : C), U₁ (T (U₁.symm (tmulHilbert x c))) = tmulHilbert (T_X x) c)
    (h2 : ∀ (a : A) (b : B), V (T_X (V.symm (tmulHilbert a b))) = tmulHilbert (T_A a) b) :
    let U := (U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ C))).trans
      (hilbertTensorAssoc A B C)
    ∀ z, U (T (U.symm z)) = HilbertTensor.rTensor (HilbertTensor B C) (lieCLM T_A) z := by
  intro U z
  let LHS : HilbertTensor A (HilbertTensor B C) →L[ℂ] HilbertTensor A (HilbertTensor B C) :=
    (lieCLM U).comp ((lieCLM T).comp (lieCLM U.symm))
  let RHS := HilbertTensor.rTensor (HilbertTensor B C) (lieCLM T_A)
  suffices hclm : LHS = RHS by exact congrArg (fun L => L z) hclm
  refine hilbertTensor_ext_triple fun a b c => ?_
  change U (T (U.symm (tmulHilbert a (tmulHilbert b c)))) =
    HilbertTensor.rTensor (HilbertTensor B C) (lieCLM T_A) (tmulHilbert a (tmulHilbert b c))
  rw [HilbertTensor.rTensor_tmulHilbert, tripleFactor_symm_tmul]
  have hT : T (U₁.symm (tmulHilbert (V.symm (tmulHilbert a b)) c)) =
      U₁.symm (tmulHilbert (T_X (V.symm (tmulHilbert a b))) c) := by
    apply U₁.injective
    rw [LinearIsometryEquiv.apply_symm_apply, h1]
  rw [hT]
  exact tripleFactor_apply_tmul U₁ V (T_X (V.symm (tmulHilbert a b))) c (T_A a) b (h2 a b)

private lemma tripleFactor_conj_lTensor {H A B C X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (U₁ : H ≃ₗᵢ[ℂ] HilbertTensor X C)
    (V : X ≃ₗᵢ[ℂ] HilbertTensor A B)
    (T : H ≃ₗᵢ[ℂ] H) (T_X : X ≃ₗᵢ[ℂ] X) (T_B : B ≃ₗᵢ[ℂ] B) (T_C : C ≃ₗᵢ[ℂ] C)
    (h1 : ∀ (x : X) (c : C), U₁ (T (U₁.symm (tmulHilbert x c))) = tmulHilbert (T_X x) (T_C c))
    (h2 : ∀ (a : A) (b : B), V (T_X (V.symm (tmulHilbert a b))) = tmulHilbert a (T_B b)) :
    let U := (U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ C))).trans
      (hilbertTensorAssoc A B C)
    ∀ z, U (T (U.symm z)) =
      HilbertTensor.lTensor A (HilbertTensor.mapCLM (lieCLM T_B) (lieCLM T_C)) z := by
  intro U z
  let LHS : HilbertTensor A (HilbertTensor B C) →L[ℂ] HilbertTensor A (HilbertTensor B C) :=
    (lieCLM U).comp ((lieCLM T).comp (lieCLM U.symm))
  let RHS := HilbertTensor.lTensor A (HilbertTensor.mapCLM (lieCLM T_B) (lieCLM T_C))
  suffices hclm : LHS = RHS by exact congrArg (fun L => L z) hclm
  refine hilbertTensor_ext_triple fun a b c => ?_
  change U (T (U.symm (tmulHilbert a (tmulHilbert b c)))) =
    HilbertTensor.lTensor A (HilbertTensor.mapCLM (lieCLM T_B) (lieCLM T_C))
      (tmulHilbert a (tmulHilbert b c))
  rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.mapCLM_tmulHilbert, tripleFactor_symm_tmul]
  have hT : T (U₁.symm (tmulHilbert (V.symm (tmulHilbert a b)) c)) =
      U₁.symm (tmulHilbert (T_X (V.symm (tmulHilbert a b))) (T_C c)) := by
    apply U₁.injective
    rw [LinearIsometryEquiv.apply_symm_apply, h1]
  rw [hT]
  exact tripleFactor_apply_tmul U₁ V (T_X (V.symm (tmulHilbert a b))) (T_C c) a (T_B b) (h2 a b)

private lemma secondQuant_prod_conj_left {H H₁ H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] H)
    (t : ℝ) (f : H) (f₁ : H₁) (hf : Φ.symm f = WithLp.toLp 2 (f₁, 0))
    (x : FockSpace H₁) (c : FockSpace H₂) :
    ((secondQuantUnitary Φ.symm).trans fockProdEquiv)
      (expField t f (((secondQuantUnitary Φ.symm).trans fockProdEquiv).symm (tmulHilbert x c))) =
      tmulHilbert (expField t f₁ x) c := by
  change fockProdEquiv (secondQuantUnitary Φ.symm (expField t f
    ((secondQuantUnitary Φ.symm).symm (fockProdEquiv.symm (tmulHilbert x c))))) = _
  rw [expField, secondQuantUnitary_weylOp, LinearIsometryEquiv.apply_symm_apply, map_smul, hf]
  have hleft := fockProdEquiv_expField_left t f₁ (fockProdEquiv.symm (tmulHilbert x c))
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertTensor.rTensor_tmulHilbert] at hleft
  exact hleft

private lemma secondQuant_prod_conj_both {H H₁ H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] H)
    (t : ℝ) (f : H) (f₁ : H₁) (f₂ : H₂) (hf : Φ.symm f = WithLp.toLp 2 (f₁, f₂))
    (x : FockSpace H₁) (c : FockSpace H₂) :
    ((secondQuantUnitary Φ.symm).trans fockProdEquiv)
      (expField t f (((secondQuantUnitary Φ.symm).trans fockProdEquiv).symm (tmulHilbert x c))) =
      tmulHilbert (expField t f₁ x) (expField t f₂ c) := by
  change fockProdEquiv (secondQuantUnitary Φ.symm (expField t f
    ((secondQuantUnitary Φ.symm).symm (fockProdEquiv.symm (tmulHilbert x c))))) = _
  rw [expField, secondQuantUnitary_weylOp, LinearIsometryEquiv.apply_symm_apply, map_smul, hf]
  have hsm : (Complex.I * (t : ℂ)) • WithLp.toLp 2 (f₁, f₂) =
      WithLp.toLp 2 ((Complex.I * (t : ℂ)) • f₁, (Complex.I * (t : ℂ)) • f₂) := rfl
  rw [hsm]
  have hfact := fockProdEquiv_weylOp ((Complex.I * (t : ℂ)) • f₁) ((Complex.I * (t : ℂ)) • f₂)
    (fockProdEquiv.symm (tmulHilbert x c))
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertTensor.mapCLM_tmulHilbert] at hfact
  exact hfact

private lemma bogoliubov_split_conj_left {M n : ℕ} (hMn : M ≤ n)
    (𝒰 : FockSpace (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin n)))
    (t : ℝ) (f₁ v_n : EuclideanSpace ℂ (Fin n)) (v : EuclideanSpace ℂ (Fin M))
    (h𝒰_act : ∀ ψ, 𝒰.symm (expField t f₁ (𝒰 ψ)) = expField t v_n ψ)
    (hv : euclidFinSplit hMn v_n = WithLp.toLp 2 (v, 0))
    (a : FockSpace (EuclideanSpace ℂ (Fin M)))
    (b : FockSpace (EuclideanSpace ℂ (Fin (n - M)))) :
    (𝒰.symm.trans (fockFinSplitEquiv hMn))
      (expField t f₁ ((𝒰.symm.trans (fockFinSplitEquiv hMn)).symm (tmulHilbert a b))) =
      tmulHilbert (expField t v a) b := by
  change fockFinSplitEquiv hMn (𝒰.symm (expField t f₁ (𝒰 ((fockFinSplitEquiv hMn).symm (tmulHilbert a b))))) = _
  rw [h𝒰_act]
  change fockProdEquiv (secondQuantUnitary (euclidFinSplit hMn)
    (expField t v_n
      ((secondQuantUnitary (euclidFinSplit hMn)).symm (fockProdEquiv.symm (tmulHilbert a b))))) = _
  rw [expField, secondQuantUnitary_weylOp, LinearIsometryEquiv.apply_symm_apply, map_smul, hv]
  have hleft := fockProdEquiv_expField_left t v (fockProdEquiv.symm (tmulHilbert a b))
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertTensor.rTensor_tmulHilbert] at hleft
  exact hleft

private lemma bogoliubov_split_conj_right {M n : ℕ} (hMn : M ≤ n)
    (𝒰 : FockSpace (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin n)))
    (t : ℝ) (f₁ f₁_rot : EuclideanSpace ℂ (Fin n))
    (h𝒰_act : ∀ ψ, 𝒰.symm (expField t f₁ (𝒰 ψ)) = expField t f₁_rot ψ)
    (hf_zero : ∀ m : Fin M, f₁_rot.ofLp (Fin.castLE hMn m) = 0)
    (a : FockSpace (EuclideanSpace ℂ (Fin M)))
    (b : FockSpace (EuclideanSpace ℂ (Fin (n - M)))) :
    let f₁' : EuclideanSpace ℂ (Fin (n - M)) :=
      WithLp.toLp 2 (fun k : Fin (n - M) => f₁_rot.ofLp ⟨M + k.1, by omega⟩)
    (𝒰.symm.trans (fockFinSplitEquiv hMn))
      (expField t f₁ ((𝒰.symm.trans (fockFinSplitEquiv hMn)).symm (tmulHilbert a b))) =
      tmulHilbert a (expField t f₁' b) := by
  intro f₁'
  change fockFinSplitEquiv hMn (𝒰.symm (expField t f₁ (𝒰 ((fockFinSplitEquiv hMn).symm (tmulHilbert a b))))) = _
  rw [h𝒰_act]
  change fockProdEquiv (secondQuantUnitary (euclidFinSplit hMn)
    (expField t f₁_rot
      ((secondQuantUnitary (euclidFinSplit hMn)).symm (fockProdEquiv.symm (tmulHilbert a b))))) = _
  rw [expField, secondQuantUnitary_weylOp, LinearIsometryEquiv.apply_symm_apply, map_smul,
    euclidFinSplit_of_first_zero hMn _ hf_zero]
  have hright := fockProdEquiv_expField_right t f₁' (fockProdEquiv.symm (tmulHilbert a b))
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertTensor.lTensor_tmulHilbert] at hright
  exact hright

private lemma exists_real_onb_covering_biorth {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) {M : ℕ} (g h : Fin M → ℌ)
    (hg_real : ∀ m, J.IsReal (g m)) (hh_real : ∀ m, J.IsReal (h m))
    (hbiorth : ∀ i j : Fin M, ⟪g i, h j⟫_ℂ = if i = j then 1 else 0) :
    ∃ (n : ℕ) (_ : M ≤ n) (e_C : Fin n → ℌ),
      Orthonormal ℂ e_C ∧
      (∀ i : Fin n, J.IsReal (e_C i)) ∧
      (∀ m : Fin M, g m ∈ Submodule.span ℂ (Set.range e_C)) ∧
      (∀ m : Fin M, h m ∈ Submodule.span ℂ (Set.range e_C)) := by
  classical
  let : InnerProductSpace ℝ ℌ := InnerProductSpace.complexToReal
  let V_R : Submodule ℝ ℌ := Submodule.span ℝ (Set.range g ∪ Set.range h)
  have hVR_fin : FiniteDimensional ℝ V_R :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range g).union (Set.finite_range h))
  have hVR_real : ∀ x ∈ V_R, J.IsReal x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact hg_real m
      · exact hh_real m
    | zero => exact map_zero J.toEquiv
    | add a b _ _ iha ihb =>
      change J.toEquiv (a + b) = a + b
      rw [map_add, iha, ihb]
    | smul r a _ iha =>
      change J.toEquiv (r • a) = r • a
      have hr : r • a = (r : ℂ) • a := (Complex.coe_smul r a).symm
      rw [hr, map_smulₛₗ, Complex.conj_ofReal, iha]
  let n : ℕ := Module.finrank ℝ V_R
  let e_R : OrthonormalBasis (Fin n) ℝ V_R := stdOrthonormalBasis ℝ V_R
  let e_C : Fin n → ℌ := fun i => (e_R i : ℌ)
  have heC_real : ∀ i : Fin n, J.IsReal (e_C i) := fun i => hVR_real _ (e_R i).2
  have hinner_real : ∀ x y : ℌ, J.IsReal x → J.IsReal y →
      ⟪x, y⟫_ℂ = ((⟪x, y⟫_ℝ : ℝ) : ℂ) := fun x y hx hy => by
    have hconj : starRingEnd ℂ ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
      rw [inner_conj_symm, ← J.inner_map_map y x, hx, hy]
    have him : (⟪x, y⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    apply Complex.ext
    · rfl
    · simp [him]
  have heC_orth : Orthonormal ℂ e_C := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner_real _ _ (heC_real i) (heC_real j)]
    have hre : ⟪e_C i, e_C j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp e_R.orthonormal i j
    rw [hre]; split_ifs <;> simp
  have hg_mem_VR : ∀ m : Fin M, g m ∈ V_R := fun m =>
    Submodule.subset_span (Set.mem_union_left _ ⟨m, rfl⟩)
  have hh_mem_VR : ∀ m : Fin M, h m ∈ V_R := fun m =>
    Submodule.subset_span (Set.mem_union_right _ ⟨m, rfl⟩)
  have hg_li_R : LinearIndependent ℝ (fun m : Fin M => (⟨g m, hg_mem_VR m⟩ : V_R)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcoe : ∑ m : Fin M, (c m : ℂ) • g m = 0 := by
      have h1 := congrArg (Subtype.val : V_R → ℌ) hc
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at h1
      simpa only [← Complex.coe_smul] using h1
    have hin := congrArg (fun x : ℌ => ⟪x, h j⟫_ℂ) hcoe
    rw [inner_zero_left, sum_inner] at hin
    simp only [inner_smul_left, Complex.conj_ofReal, hbiorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hin
    exact Complex.ofReal_eq_zero.mp hin
  have hMn : M ≤ n := by
    have hcard := hg_li_R.fintype_card_le_finrank
    simpa [n, Fintype.card_fin] using hcard
  have hVR_le_H1 : ∀ x ∈ V_R, x ∈ Submodule.span ℂ (Set.range e_C) := by
    intro x hx
    have hcoe : ∑ i : Fin n, ((⟪e_R i, ⟨x, hx⟩⟫_ℝ : ℝ) : ℂ) • e_C i = x := by
      have h1 := congrArg (Subtype.val : V_R → ℌ) (e_R.sum_repr' ⟨x, hx⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h1
      simpa only [e_C, ← Complex.coe_smul] using h1
    rw [← hcoe]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (⟨i, rfl⟩ : e_C i ∈ Set.range e_C))
  exact ⟨n, hMn, e_C, heC_orth, heC_real,
    fun m => hVR_le_H1 _ (hg_mem_VR m), fun m => hVR_le_H1 _ (hh_mem_VR m)⟩

private lemma lem_Xin_ext_pos.{u} {ℌ : Type u}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {M n : ℕ} (hMn : M ≤ n) (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C)
    (g : Fin M → ℌ) (gR : Fin M → (Fin n → ℝ))
    (L : Matrix (Fin n) (Fin n) ℝ) (hL_det : L.det ≠ 0)
    (hg_Φ : ∀ m : Fin M, (hilbertSubspaceSplitEquiv e_C heC_orth).symm (g m) =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i => (gR m i : ℂ)), 0))
    (hL_g : ∀ m : Fin M, L *ᵥ Pi.single (Fin.castLE hMn m) (1 : ℝ) = gR m) :
    let Φ := hilbertSubspaceSplitEquiv e_C heC_orth
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL_det)
    let U₁ := (secondQuantUnitary Φ.symm).trans fockProdEquiv
    let V := 𝒰.symm.trans (fockFinSplitEquiv hMn)
    let 𝒦 := HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin (n - M))))
      (FockSpace ((Submodule.span ℂ (Set.range e_C))ᗮ : Submodule ℂ ℌ))
    let U := (U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ _))).trans
      (hilbertTensorAssoc _ _ _)
    ∀ (t : ℝ) (m : Fin M) (z : HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦),
      U (expField t (g m) (U.symm z)) =
        HilbertTensor.rTensor 𝒦 (lieCLM (expField t (EuclideanSpace.single m (1 : ℂ)))) z := by
  intro Φ 𝒰 U₁ V 𝒦 U t m
  have hgx : realMatCLM L (EuclideanSpace.single (Fin.castLE hMn m) (1 : ℂ)) =
      WithLp.toLp 2 (fun i => (gR m i : ℂ)) := by
    ext i; rw [realMatCLM_apply]
    have hcol := congrFun (hL_g m) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
    simp only [EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrArg ((↑) : ℝ → ℂ) hcol
  have hreal_g : (coordConj n).IsReal (WithLp.toLp 2 (fun i => (gR m i : ℂ))) := by
    ext i; simp [coordConj_apply]
  have hLinv_g : realMatCLM L⁻¹ (WithLp.toLp 2 (fun i => (gR m i : ℂ))) =
      EuclideanSpace.single (Fin.castLE hMn m) (1 : ℂ) := by
    rw [← hgx, ← mul_apply_eq_comp, ← realMatCLM_mul,
      Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL_det), realMatCLM_one]; rfl
  exact tripleFactor_conj_rTensor U₁ V
    (expField t (g m)) (expField t (WithLp.toLp 2 (fun i => (gR m i : ℂ))))
    (expField t (EuclideanSpace.single m (1 : ℂ)))
    (fun x c => secondQuant_prod_conj_left Φ t (g m) _ (hg_Φ m) x c)
    (fun a b => bogoliubov_split_conj_left hMn 𝒰 t _ _ _
      (fun ψ => by rw [symplecticScale_symm_expField_real L hL_det t hreal_g, hLinv_g])
      (euclidFinSplit_single_lt hMn m (1 : ℂ)) a b)

private lemma lem_Xin_ext_mom.{u} {ℌ : Type u}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {M n : ℕ} (hMn : M ≤ n) (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C)
    (h : Fin M → ℌ) (hR : Fin M → (Fin n → ℝ))
    (L : Matrix (Fin n) (Fin n) ℝ) (hL_det : L.det ≠ 0)
    (hh_Φ : ∀ m : Fin M, (hilbertSubspaceSplitEquiv e_C heC_orth).symm (h m) =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i => (hR m i : ℂ)), 0))
    (hLTinv_h : ∀ m : Fin M, Lᵀ⁻¹ *ᵥ Pi.single (Fin.castLE hMn m) (1 : ℝ) = hR m) :
    let Φ := hilbertSubspaceSplitEquiv e_C heC_orth
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL_det)
    let U₁ := (secondQuantUnitary Φ.symm).trans fockProdEquiv
    let V := 𝒰.symm.trans (fockFinSplitEquiv hMn)
    let 𝒦 := HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin (n - M))))
      (FockSpace ((Submodule.span ℂ (Set.range e_C))ᗮ : Submodule ℂ ℌ))
    let U := (U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ _))).trans
      (hilbertTensorAssoc _ _ _)
    ∀ (t : ℝ) (m : Fin M) (z : HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦),
      U (expField t (Complex.I • h m) (U.symm z)) =
        HilbertTensor.rTensor 𝒦
          (lieCLM (expField t (Complex.I • EuclideanSpace.single m (1 : ℂ)))) z := by
  intro Φ 𝒰 U₁ V 𝒦 U t m
  have hhx : realMatCLM Lᵀ⁻¹ (EuclideanSpace.single (Fin.castLE hMn m) (1 : ℂ)) =
      WithLp.toLp 2 (fun i => (hR m i : ℂ)) := by
    ext i; rw [realMatCLM_apply]
    have hcol := congrFun (hLTinv_h m) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
    simp only [EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrArg ((↑) : ℝ → ℂ) hcol
  have hreal_h : (coordConj n).IsReal (WithLp.toLp 2 (fun i => (hR m i : ℂ))) := by
    ext i; simp [coordConj_apply]
  have hLT_h_eq : realMatCLM Lᵀ (WithLp.toLp 2 (fun i => (hR m i : ℂ))) =
      EuclideanSpace.single (Fin.castLE hMn m) (1 : ℂ) := by
    have hunitLT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hL_det
    rw [← hhx, ← mul_apply_eq_comp, ← realMatCLM_mul,
      Matrix.mul_nonsing_inv Lᵀ hunitLT, realMatCLM_one]; rfl
  have hIh_Φ : Φ.symm (Complex.I • h m) =
      WithLp.toLp 2 (Complex.I • WithLp.toLp 2 (fun i => (hR m i : ℂ)), 0) := by
    rw [map_smul, hh_Φ]; apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero _)
  have hsplit_I : euclidFinSplit hMn (Complex.I • EuclideanSpace.single (Fin.castLE hMn m) (1 : ℂ)) =
      WithLp.toLp 2 (Complex.I • EuclideanSpace.single m (1 : ℂ), 0) := by
    rw [map_smul, euclidFinSplit_single_lt]; apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero _)
  exact tripleFactor_conj_rTensor U₁ V
    (expField t (Complex.I • h m))
    (expField t (Complex.I • WithLp.toLp 2 (fun i => (hR m i : ℂ))))
    (expField t (Complex.I • EuclideanSpace.single m (1 : ℂ)))
    (fun x c => secondQuant_prod_conj_left Φ t (Complex.I • h m) _ hIh_Φ x c)
    (fun a b => bogoliubov_split_conj_left hMn 𝒰 t _ _ _
      (fun ψ => by rw [symplecticScale_symm_expField_imag L hL_det t hreal_h, hLT_h_eq])
      hsplit_I a b)

private lemma lem_Xin_internal_intertwine.{u} {ℌ : Type u}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) {M n : ℕ} (hMn : M ≤ n)
    (e_C : Fin n → ℌ) (heC_orth : Orthonormal ℂ e_C) (heC_real : ∀ i : Fin n, J.IsReal (e_C i))
    (g h : Fin M → ℌ) (gR hR : Fin M → (Fin n → ℝ))
    (L : Matrix (Fin n) (Fin n) ℝ) (hL_det : L.det ≠ 0)
    (hg_Φ : ∀ m : Fin M, (hilbertSubspaceSplitEquiv e_C heC_orth).symm (g m) =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i => (gR m i : ℂ)), 0))
    (hh_Φ : ∀ m : Fin M, (hilbertSubspaceSplitEquiv e_C heC_orth).symm (h m) =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i => (hR m i : ℂ)), 0))
    (hLinv_orth : ∀ (w : Fin n → ℝ), (∀ m : Fin M, dotProduct (hR m) w = 0) →
      ∀ m : Fin M, (L⁻¹ *ᵥ w) (Fin.castLE hMn m) = 0)
    (hLT_orth : ∀ (w : Fin n → ℝ), (∀ m : Fin M, dotProduct (gR m) w = 0) →
      ∀ m : Fin M, (Lᵀ *ᵥ w) (Fin.castLE hMn m) = 0) :
    let Φ := hilbertSubspaceSplitEquiv e_C heC_orth
    let 𝒰 := bogoliubovUnitary (symplecticScaleBogoliubov L hL_det)
    let U₁ := (secondQuantUnitary Φ.symm).trans fockProdEquiv
    let V := 𝒰.symm.trans (fockFinSplitEquiv hMn)
    let 𝒦 := HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin (n - M))))
      (FockSpace ((Submodule.span ℂ (Set.range e_C))ᗮ : Submodule ℂ ℌ))
    let U := (U₁.trans (HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ _))).trans
      (hilbertTensorAssoc _ _ _)
    (∀ (u : ℌ), J.IsReal u → (∀ m : Fin M, ⟪h m, u⟫_ℂ = 0) →
      ∀ t : ℝ, ∃ T_u : 𝒦 →L[ℂ] 𝒦,
        ∀ z, U (expField t u (U.symm z)) =
          HilbertTensor.lTensor (FockSpace (EuclideanSpace ℂ (Fin M))) T_u z) ∧
    (∀ (v : ℌ), J.IsReal v → (∀ m : Fin M, ⟪g m, v⟫_ℂ = 0) →
      ∀ t : ℝ, ∃ T_v : 𝒦 →L[ℂ] 𝒦,
        ∀ z, U (expField t (Complex.I • v) (U.symm z)) =
          HilbertTensor.lTensor (FockSpace (EuclideanSpace ℂ (Fin M))) T_v z) := by
  intro Φ 𝒰 U₁ V 𝒦 U
  have hinner_real : ∀ x y : ℌ, J.IsReal x → J.IsReal y →
      ⟪x, y⟫_ℂ = (((⟪x, y⟫_ℂ).re : ℝ) : ℂ) := fun x y hx hy => by
    have hconj : starRingEnd ℂ ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
      rw [inner_conj_symm, ← J.inner_map_map y x, hx, hy]
    have him : (⟪x, y⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    exact Complex.ext rfl (by simp [him])
  constructor
  · intro u hu_real hu_orth t
    let u₁ : EuclideanSpace ℂ (Fin n) := (WithLp.ofLp (Φ.symm u)).1
    let u₂ : ((Submodule.span ℂ (Set.range e_C))ᗮ : Submodule ℂ ℌ) := (WithLp.ofLp (Φ.symm u)).2
    have hu₁_coord : ∀ i : Fin n, u₁.ofLp i = ⟪e_C i, u⟫_ℂ := fun i =>
      hilbertSubspaceSplitEquiv_symm_fst e_C heC_orth u i
    have hu₁_real : (coordConj n).IsReal u₁ := by
      ext i
      rw [coordConj_apply, hu₁_coord, hinner_real (e_C i) u (heC_real i) hu_real, Complex.conj_ofReal]
    let u₁R : Fin n → ℝ := fun i => (u₁.ofLp i).re
    have hu₁R_eq : ∀ i, (u₁R i : ℂ) = u₁.ofLp i := fun i => by
      dsimp only [u₁R]; rw [hu₁_coord, hinner_real (e_C i) u (heC_real i) hu_real, Complex.ofReal_re]
    have hu₁_orth_hR : ∀ m : Fin M, dotProduct (hR m) u₁R = 0 := fun m => by
      have hin : ⟪h m, u⟫_ℂ = ((dotProduct (hR m) u₁R : ℝ) : ℂ) := by
        rw [← Φ.symm.inner_map_map, hh_Φ, show Φ.symm u = WithLp.toLp 2 (u₁, u₂) from rfl,
          WithLp.prod_inner_apply, inner_zero_left, add_zero, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [← hu₁R_eq k, mul_comm]
      rw [hu_orth m] at hin
      exact Complex.ofReal_eq_zero.mp hin.symm
    have hLinv_zero : ∀ m : Fin M, (realMatCLM L⁻¹ u₁).ofLp (Fin.castLE hMn m) = 0 := fun m => by
      rw [realMatCLM_apply]
      have h0 := hLinv_orth u₁R hu₁_orth_hR m
      have heq : ∑ j : Fin n, (L⁻¹ (Fin.castLE hMn m) j : ℂ) * u₁.ofLp j =
          (((L⁻¹ *ᵥ u₁R) (Fin.castLE hMn m) : ℝ) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [hu₁R_eq j]
      rw [heq, h0, Complex.ofReal_zero]
    let u₁' : EuclideanSpace ℂ (Fin (n - M)) :=
      WithLp.toLp 2 (fun k : Fin (n - M) => (realMatCLM L⁻¹ u₁).ofLp ⟨M + k.1, by omega⟩)
    exact ⟨HilbertTensor.mapCLM (lieCLM (expField t u₁')) (lieCLM (expField t u₂)),
      tripleFactor_conj_lTensor U₁ V
        (expField t u) (expField t u₁) (expField t u₁') (expField t u₂)
        (fun x c => secondQuant_prod_conj_both Φ t u u₁ u₂ rfl x c)
        (fun a b => bogoliubov_split_conj_right hMn 𝒰 t u₁ (realMatCLM L⁻¹ u₁)
          (fun ψ => symplecticScale_symm_expField_real L hL_det t hu₁_real ψ) hLinv_zero a b)⟩
  · intro v hv_real hv_orth t
    let v₁ : EuclideanSpace ℂ (Fin n) := (WithLp.ofLp (Φ.symm v)).1
    let v₂ : ((Submodule.span ℂ (Set.range e_C))ᗮ : Submodule ℂ ℌ) := (WithLp.ofLp (Φ.symm v)).2
    have hv₁_coord : ∀ i : Fin n, v₁.ofLp i = ⟪e_C i, v⟫_ℂ := fun i =>
      hilbertSubspaceSplitEquiv_symm_fst e_C heC_orth v i
    have hv₁_real : (coordConj n).IsReal v₁ := by
      ext i
      rw [coordConj_apply, hv₁_coord, hinner_real (e_C i) v (heC_real i) hv_real, Complex.conj_ofReal]
    let v₁R : Fin n → ℝ := fun i => (v₁.ofLp i).re
    have hv₁R_eq : ∀ i, (v₁R i : ℂ) = v₁.ofLp i := fun i => by
      dsimp only [v₁R]; rw [hv₁_coord, hinner_real (e_C i) v (heC_real i) hv_real, Complex.ofReal_re]
    have hv₁_orth_gR : ∀ m : Fin M, dotProduct (gR m) v₁R = 0 := fun m => by
      have hin : ⟪g m, v⟫_ℂ = ((dotProduct (gR m) v₁R : ℝ) : ℂ) := by
        rw [← Φ.symm.inner_map_map, hg_Φ, show Φ.symm v = WithLp.toLp 2 (v₁, v₂) from rfl,
          WithLp.prod_inner_apply, inner_zero_left, add_zero, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [← hv₁R_eq k, mul_comm]
      rw [hv_orth m] at hin
      exact Complex.ofReal_eq_zero.mp hin.symm
    have hLT_zero : ∀ m : Fin M, (Complex.I • realMatCLM Lᵀ v₁).ofLp (Fin.castLE hMn m) = 0 := fun m => by
      change Complex.I * (realMatCLM Lᵀ v₁).ofLp (Fin.castLE hMn m) = 0
      rw [realMatCLM_apply]
      have h0 := hLT_orth v₁R hv₁_orth_gR m
      have heq : ∑ j : Fin n, (Lᵀ (Fin.castLE hMn m) j : ℂ) * v₁.ofLp j =
          (((Lᵀ *ᵥ v₁R) (Fin.castLE hMn m) : ℝ) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [hv₁R_eq j]
      rw [heq, h0, Complex.ofReal_zero, mul_zero]
    have hIv_split : Φ.symm (Complex.I • v) = WithLp.toLp 2 (Complex.I • v₁, Complex.I • v₂) := by
      rw [map_smul]; rfl
    let v₁' : EuclideanSpace ℂ (Fin (n - M)) :=
      WithLp.toLp 2 (fun k : Fin (n - M) => (Complex.I • realMatCLM Lᵀ v₁).ofLp ⟨M + k.1, by omega⟩)
    exact ⟨HilbertTensor.mapCLM (lieCLM (expField t v₁')) (lieCLM (expField t (Complex.I • v₂))),
      tripleFactor_conj_lTensor U₁ V
        (expField t (Complex.I • v)) (expField t (Complex.I • v₁))
        (expField t v₁') (expField t (Complex.I • v₂))
        (fun x c => secondQuant_prod_conj_both Φ t (Complex.I • v) (Complex.I • v₁) (Complex.I • v₂) hIv_split x c)
        (fun a b => bogoliubov_split_conj_right hMn 𝒰 t (Complex.I • v₁) (Complex.I • realMatCLM Lᵀ v₁)
          (fun ψ => symplecticScale_symm_expField_imag L hL_det t hv₁_real ψ) hLT_zero a b)⟩

/-- **Paper II, Lemma 8.2 (`lem:Xin`), Constructive Canonical Fock Factorization**:
for ANY complex Hilbert space `(ℌ, J)` and ANY finite biorthogonal system of `J`-real vectors
`g, h : Fin M → ℌ` (`⟪g i, h j⟫ = δ_{ij}`), there exists a Hilbert space `𝒦` and a unitary
equivalence `U : FockSpace ℌ ≃ₗᵢ[ℂ] HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦`
such that for every `t : ℝ` and `z : HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦`:
1. Each external position exponential `expField t (g m)` acts purely in the `M`-mode factor as
   `expField t (e_m) ⊗̂ 1`;
2. Each external momentum exponential `expField t (i • h m)` acts purely in the `M`-mode factor as
   `expField t (i • e_m) ⊗̂ 1`;
3. Every `J`-real internal position field `u` (`∀ m, ⟪h m, u⟫ = 0`) has `expField t u` acting
   purely in `𝒦` (`1 ⊗̂ W_u`);
4. Every `J`-real internal momentum field `i • v` (`∀ m, ⟪g m, v⟫ = 0`) has `expField t (i • v)`
   acting purely in `𝒦` (`1 ⊗̂ W'_v`). -/
theorem lem_Xin_canonical_factorization.{u} {ℌ : Type u}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) {M : ℕ} (g h : Fin M → ℌ)
    (hg_real : ∀ m, J.IsReal (g m)) (hh_real : ∀ m, J.IsReal (h m))
    (hbiorth : ∀ i j : Fin M, ⟪g i, h j⟫_ℂ = if i = j then 1 else 0) :
    ∃ (𝒦 : Type u) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦) (_ : CompleteSpace 𝒦)
      (U : FockSpace ℌ ≃ₗᵢ[ℂ] HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦),
        (∀ (t : ℝ) (m : Fin M) (z : HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦),
          U (expField t (g m) (U.symm z)) =
            HilbertTensor.rTensor 𝒦
              (lieCLM (expField t (EuclideanSpace.single m (1 : ℂ)))) z) ∧
        (∀ (t : ℝ) (m : Fin M) (z : HilbertTensor (FockSpace (EuclideanSpace ℂ (Fin M))) 𝒦),
          U (expField t (Complex.I • h m) (U.symm z)) =
            HilbertTensor.rTensor 𝒦
              (lieCLM (expField t (Complex.I • EuclideanSpace.single m (1 : ℂ)))) z) ∧
        (∀ (u : ℌ), J.IsReal u → (∀ m : Fin M, ⟪h m, u⟫_ℂ = 0) →
          ∀ t : ℝ, ∃ T_u : 𝒦 →L[ℂ] 𝒦,
            ∀ z, U (expField t u (U.symm z)) =
              HilbertTensor.lTensor (FockSpace (EuclideanSpace ℂ (Fin M))) T_u z) ∧
        (∀ (v : ℌ), J.IsReal v → (∀ m : Fin M, ⟪g m, v⟫_ℂ = 0) →
          ∀ t : ℝ, ∃ T_v : 𝒦 →L[ℂ] 𝒦,
            ∀ z, U (expField t (Complex.I • v) (U.symm z)) =
              HilbertTensor.lTensor (FockSpace (EuclideanSpace ℂ (Fin M))) T_v z) := by
  obtain ⟨n, hMn, e_C, heC_orth, heC_real, hg_mem, hh_mem⟩ :=
    exists_real_onb_covering_biorth J g h hg_real hh_real hbiorth
  have hinner_real : ∀ x y : ℌ, J.IsReal x → J.IsReal y →
      ⟪x, y⟫_ℂ = (((⟪x, y⟫_ℂ).re : ℝ) : ℂ) := fun x y hx hy => by
    have hconj : starRingEnd ℂ ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
      rw [inner_conj_symm, ← J.inner_map_map y x, hx, hy]
    have him : (⟪x, y⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    exact Complex.ext rfl (by simp [him])
  let Φ := hilbertSubspaceSplitEquiv e_C heC_orth
  let gR : Fin M → (Fin n → ℝ) := fun m i => (⟪e_C i, g m⟫_ℂ).re
  let hR : Fin M → (Fin n → ℝ) := fun m i => (⟪e_C i, h m⟫_ℂ).re
  have hg_Φ : ∀ m : Fin M, Φ.symm (g m) = WithLp.toLp 2 (WithLp.toLp 2 (fun i => (gR m i : ℂ)), 0) := by
    intro m
    rw [hilbertSubspaceSplitEquiv_symm_mem e_C heC_orth (hg_mem m)]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
    ext i; exact hinner_real (e_C i) (g m) (heC_real i) (hg_real m)
  have hh_Φ : ∀ m : Fin M, Φ.symm (h m) = WithLp.toLp 2 (WithLp.toLp 2 (fun i => (hR m i : ℂ)), 0) := by
    intro m
    rw [hilbertSubspaceSplitEquiv_symm_mem e_C heC_orth (hh_mem m)]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
    ext i; exact hinner_real (e_C i) (h m) (heC_real i) (hh_real m)
  have hbiorthR : ∀ i j : Fin M, dotProduct (gR i) (hR j) = if i = j then 1 else 0 := by
    intro i j
    have hin : ⟪g i, h j⟫_ℂ = ((dotProduct (gR i) (hR j) : ℝ) : ℂ) := by
      rw [← Φ.symm.inner_map_map, hg_Φ, hh_Φ, WithLp.prod_inner_apply, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hbiorth] at hin
    have hre := congrArg Complex.re hin
    simpa [apply_ite Complex.re] using hre.symm
  obtain ⟨L, hL_det, hL_g, hLTinv_h, hLinv_orth, hLT_orth⟩ := exists_biorthogonal_matrix hMn gR hR hbiorthR
  have h1 := lem_Xin_ext_pos hMn e_C heC_orth g gR L hL_det hg_Φ hL_g
  have h2 := lem_Xin_ext_mom hMn e_C heC_orth h hR L hL_det hh_Φ hLTinv_h
  obtain ⟨h3, h4⟩ := lem_Xin_internal_intertwine J hMn e_C heC_orth heC_real g h gR hR L hL_det
    hg_Φ hh_Φ hLinv_orth hLT_orth
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, h1, h2, h3, h4⟩

end CanonicalFactorization

/-! ### 2. Concrete Shifted Oscillator & Seam Lemma (Paper II, Lemma 6.11 `lem:seam`) -/

section ConcreteSeam

/-- **Shifted Harmonic Oscillator Ground-State Bound**:
for every positive-definite real symmetric `K : Matrix (Fin n) (Fin n) ℝ`, every shift `y : Vec n`,
and every `ψ ∈ C¹_c(ℝ^n; ℂ)`,
`½ tr(K^{1/2}) ∫ |ψ(q)|² ≤ ½ ∫ |∇ψ(q)|² + ½ ∫ |ψ(q)|² ⟨q + y, K (q + y)⟩`. -/
theorem shifted_oscillator_form_lower_bound {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (y : Vec n) {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    ((1 / 2 : ℝ) * (posDefSqrt hK).trace) * (∫ q : Vec n, ‖ψ q‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ q : Vec n, gradMatrixForm 1 ψ q) +
        (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct (q + y).ofLp (K *ᵥ (q + y).ofLp)) := by
  let φ : Vec n → ℂ := fun z => ψ (z - y)
  have hφ : ContDiff ℝ 1 φ := hψ.comp (contDiff_id.sub contDiff_const)
  have hcs_φ : HasCompactSupport φ := hcs.comp_homeomorph (Homeomorph.subRight y)
  have hosc := harmonic_oscillator_form_lower_bound Matrix.PosDef.one hK hφ hcs_φ
  have hA1 : posDefSqrt (Matrix.PosDef.one (n := Fin n) (R := ℝ)) = 1 :=
    posDef_sqrt_unique (posDefSqrt_posDef Matrix.PosDef.one) Matrix.PosDef.one
      ((posDefSqrt_mul_self Matrix.PosDef.one).trans (Matrix.one_mul 1).symm)
  have hR_eq : posDefSqrt (posDef_conj_of_posDef (posDefSqrt_posDef Matrix.PosDef.one) hK) =
      posDefSqrt hK := by
    refine posDef_sqrt_unique (posDefSqrt_posDef _) (posDefSqrt_posDef hK) ?_
    rw [posDefSqrt_mul_self, posDefSqrt_mul_self, hA1, Matrix.one_mul, Matrix.mul_one]
  rw [hR_eq] at hosc
  have hmp : MeasurePreserving (fun q : Vec n => q + y) volume volume :=
    MeasureTheory.measurePreserving_add_right volume y
  have hnorm_eq : ∫ z : Vec n, ‖φ z‖ ^ 2 = ∫ q : Vec n, ‖ψ q‖ ^ 2 := by
    rw [← hmp.integral_comp' (f := MeasurableEquiv.addRight y)]
    refine integral_congr_ae (ae_of_all _ fun q => by simp [φ])
  have hpot_eq : ∫ z : Vec n, ‖φ z‖ ^ 2 * dotProduct z.ofLp (K *ᵥ z.ofLp) =
      ∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct (q + y).ofLp (K *ᵥ (q + y).ofLp) := by
    rw [← hmp.integral_comp' (f := MeasurableEquiv.addRight y)]
    refine integral_congr_ae (ae_of_all _ fun q => by simp [φ])
  have hgrad_eq : ∫ z : Vec n, gradMatrixForm 1 φ z = ∫ q : Vec n, gradMatrixForm 1 ψ q := by
    rw [← hmp.integral_comp' (f := MeasurableEquiv.addRight y)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have hfd : fderiv ℝ φ (q + y) = fderiv ℝ ψ q := by
      have h1 : HasFDerivAt (fun z : Vec n => z - y) (ContinuousLinearMap.id ℝ (Vec n)) (q + y) := by
        have hsub := (hasFDerivAt_id (𝕜 := ℝ) (q + y)).sub (hasFDerivAt_const (𝕜 := ℝ) y (q + y))
        rw [sub_zero] at hsub
        exact hsub
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ q) ((fun z : Vec n => z - y) (q + y)) := by
        simpa only [add_sub_cancel_right] using (hψ.differentiable (by simp) q).hasFDerivAt
      have h3 : HasFDerivAt φ ((fderiv ℝ ψ q).comp (ContinuousLinearMap.id ℝ (Vec n))) (q + y) :=
        h2.comp (q + y) h1
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3.fderiv
    change gradMatrixForm 1 φ (q + y) = gradMatrixForm 1 ψ q
    simp only [gradMatrixForm, hfd]
  rwa [hnorm_eq, hpot_eq, hgrad_eq] at hosc

/-- **Paper II, Lemma 6.11 (`lem:seam`), concrete Schrödinger completing-the-square inequality**:
for any positive-definite `K : Matrix (Fin n) (Fin n) ℝ`, any `δ > 0`, any seam coupling vector
`w : Vec n` (representing `K_ieᵀ q_i` at a fixed internal configuration), and any `ψ ∈ C¹_c(ℝ^n; ℂ)`:
`∫ |ψ(q)|² ⟨w, q⟩ ≥ -δ (H_ee[ψ] - E_0 ‖ψ‖²) - (2 δ)⁻¹ ⟨w, K⁻¹ w⟩ ‖ψ‖²`. -/
theorem lem_seam_schrodinger_pointwise {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {δ : ℝ} (hδ : 0 < δ) (w : Vec n)
    {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    let E₀ : ℝ := (1 / 2 : ℝ) * (posDefSqrt hK).trace
    let H_ee : ℝ := (1 / 2 : ℝ) * (∫ q : Vec n, gradMatrixForm 1 ψ q) +
      (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp))
    let T_seam : ℝ := (1 / 2 : ℝ) * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp) * (∫ q : Vec n, ‖ψ q‖ ^ 2)
    (-δ) * (H_ee - E₀ * (∫ q : Vec n, ‖ψ q‖ ^ 2)) - δ⁻¹ * T_seam ≤
      ∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp := by
  intro E₀ H_ee T_seam
  have hunitK : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  have hKT : Kᵀ = K := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1
  let y : Vec n := WithLp.toLp 2 (δ⁻¹ • (K⁻¹ *ᵥ w.ofLp))
  have hKy : K *ᵥ y.ofLp = δ⁻¹ • w.ofLp := by
    change K *ᵥ (δ⁻¹ • (K⁻¹ *ᵥ w.ofLp)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hunitK, Matrix.one_mulVec]
  have hshift := shifted_oscillator_form_lower_bound hK y hψ hcs
  have hquad_pt : ∀ q : Vec n,
      dotProduct (q + y).ofLp (K *ᵥ (q + y).ofLp) =
        dotProduct q.ofLp (K *ᵥ q.ofLp) + 2 * δ⁻¹ * dotProduct w.ofLp q.ofLp +
          δ⁻¹ ^ 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp) := fun q => by
    have hadd : (q + y).ofLp = q.ofLp + y.ofLp := rfl
    rw [hadd, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hKy]
    have hcross1 : dotProduct q.ofLp (δ⁻¹ • w.ofLp) = δ⁻¹ * dotProduct w.ofLp q.ofLp := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hcross2 : dotProduct y.ofLp (K *ᵥ q.ofLp) = δ⁻¹ * dotProduct w.ofLp q.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKT, hKy, smul_dotProduct, smul_eq_mul]
    have hconst : dotProduct y.ofLp (δ⁻¹ • w.ofLp) = δ⁻¹ ^ 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp) := by
      change dotProduct (δ⁻¹ • (K⁻¹ *ᵥ w.ofLp)) (δ⁻¹ • w.ofLp) = _
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
      ring
    rw [hcross1, hcross2, hconst]; ring
  have hcont_n : Continuous (fun q : Vec n => ‖ψ q‖ ^ 2) := hψ.continuous.norm.pow 2
  have hcs_n : HasCompactSupport (fun q : Vec n => ‖ψ q‖ ^ 2) :=
    hcs.norm.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have hint_n : Integrable (fun q : Vec n => ‖ψ q‖ ^ 2) volume :=
    hcont_n.integrable_of_hasCompactSupport hcs_n
  have hint_qKq : Integrable (fun q : Vec n => ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) volume := by
    have hcont : Continuous (fun q : Vec n => dotProduct q.ofLp (K *ᵥ q.ofLp)) := by
      unfold dotProduct Matrix.mulVec
      exact continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
    exact (hcont_n.mul hcont).integrable_of_hasCompactSupport hcs_n.mul_right
  have hint_wq : Integrable (fun q : Vec n => ‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp) volume := by
    have hcont : Continuous (fun q : Vec n => dotProduct w.ofLp q.ofLp) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (hcont_n.mul hcont).integrable_of_hasCompactSupport hcs_n.mul_right
  have hexpand : ∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct (q + y).ofLp (K *ᵥ (q + y).ofLp) =
      (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) +
        (2 * δ⁻¹) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp) +
        (δ⁻¹ ^ 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp)) * (∫ q : Vec n, ‖ψ q‖ ^ 2) := by
    let p1 : Vec n → ℝ := fun q => ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)
    let p2 : Vec n → ℝ := fun q => (2 * δ⁻¹) * (‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp)
    let p3 : Vec n → ℝ := fun q => (δ⁻¹ ^ 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp)) * ‖ψ q‖ ^ 2
    let p12 : Vec n → ℝ := fun q => p1 q + p2 q
    have hp12 : Integrable p12 volume := hint_qKq.add (hint_wq.const_mul (2 * δ⁻¹))
    have hfun : (fun q : Vec n => ‖ψ q‖ ^ 2 * dotProduct (q + y).ofLp (K *ᵥ (q + y).ofLp)) =
        fun q => p12 q + p3 q := by
      ext q; dsimp only [p12, p1, p2, p3]; rw [hquad_pt q]; ring
    rw [hfun, integral_add hp12 (hint_n.const_mul (δ⁻¹ ^ 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp)))]
    have h12 : ∫ q : Vec n, p12 q = (∫ q : Vec n, p1 q) + ∫ q : Vec n, p2 q :=
      integral_add hint_qKq (hint_wq.const_mul (2 * δ⁻¹))
    rw [h12]
    dsimp only [p1, p2, p3]
    rw [integral_const_mul, integral_const_mul]
  rw [hexpand] at hshift
  have hmul := mul_le_mul_of_nonneg_left hshift hδ.le
  have hδne : δ ≠ 0 := hδ.ne'
  have hδinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδne
  have hδinv2 : δ * δ⁻¹ ^ 2 = δ⁻¹ := by rw [sq, ← mul_assoc, hδinv, one_mul]
  have h_rhs : δ * ((1 / 2 * ∫ q : Vec n, gradMatrixForm 1 ψ q) +
      1 / 2 * (((∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) +
          2 * δ⁻¹ * ∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp) +
        δ⁻¹ ^ 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp) * ∫ q : Vec n, ‖ψ q‖ ^ 2)) =
      δ * ((1 / 2 * ∫ q : Vec n, gradMatrixForm 1 ψ q) +
          1 / 2 * ∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) +
        (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp) +
        δ⁻¹ * (1 / 2 * dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp) * ∫ q : Vec n, ‖ψ q‖ ^ 2) := by
    have hA : δ * (1 / 2 * (2 * δ⁻¹)) = 1 := by
      rw [show (1 / 2 : ℝ) * (2 * δ⁻¹) = δ⁻¹ by ring, hδinv]
    have hB : δ * (1 / 2 * δ⁻¹ ^ 2) = δ⁻¹ * (1 / 2) := by
      calc δ * (1 / 2 * δ⁻¹ ^ 2) = (1 / 2) * (δ * δ⁻¹ ^ 2) := by ring
        _ = (1 / 2) * δ⁻¹ := by rw [hδinv2]
        _ = δ⁻¹ * (1 / 2) := by ring
    linear_combination (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct w.ofLp q.ofLp) * hA +
      (dotProduct w.ofLp (K⁻¹ *ᵥ w.ofLp) * ∫ q : Vec n, ‖ψ q‖ ^ 2) * hB
  rw [h_rhs] at hmul
  dsimp only [E₀, H_ee, T_seam]
  linarith

/-- **Paper II, Lemma 6.11 (`lem:seam`), integrated over the internal spectral space `(Ξ, ν)`**:
for any fiberwise family `Ψ : Ξ → Vec n → ℂ` with `Ψ ξ ∈ C¹_c(ℝ^n)` and seam field `w : Ξ → Vec n`,
integrating `lem_seam_schrodinger_pointwise` yields the exact full-space form inequality
`H_ie[Ψ] ≥ -δ (H_ee[Ψ] - E_0 ‖Ψ‖²) - δ⁻¹ T_Σ[Ψ]`. -/
theorem lem_seam_fiber_integral {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (w : Ξ → Vec n) (Ψ : Ξ → Vec n → ℂ)
    (hΨ : ∀ ξ, ContDiff ℝ 1 (Ψ ξ)) (hcs : ∀ ξ, HasCompactSupport (Ψ ξ))
    (hint_norm : Integrable (fun ξ => ∫ q : Vec n, ‖Ψ ξ q‖ ^ 2) ν)
    (hint_grad : Integrable (fun ξ => ∫ q : Vec n, gradMatrixForm 1 (Ψ ξ) q) ν)
    (hint_pot : Integrable (fun ξ => ∫ q : Vec n, ‖Ψ ξ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) ν)
    (hint_T : Integrable (fun ξ =>
      (1 / 2 : ℝ) * dotProduct (w ξ).ofLp (K⁻¹ *ᵥ (w ξ).ofLp) * (∫ q : Vec n, ‖Ψ ξ q‖ ^ 2)) ν)
    (hint_Hie : Integrable (fun ξ =>
      ∫ q : Vec n, ‖Ψ ξ q‖ ^ 2 * dotProduct (w ξ).ofLp q.ofLp) ν) :
    let E₀ : ℝ := (1 / 2 : ℝ) * (posDefSqrt hK).trace
    let N_Ψ : ℝ := ∫ ξ, (∫ q : Vec n, ‖Ψ ξ q‖ ^ 2) ∂ν
    let H_ee : ℝ := (1 / 2 : ℝ) * (∫ ξ, (∫ q : Vec n, gradMatrixForm 1 (Ψ ξ) q) ∂ν) +
      (1 / 2 : ℝ) * (∫ ξ, (∫ q : Vec n, ‖Ψ ξ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)) ∂ν)
    let T_seam : ℝ := ∫ ξ, (1 / 2 : ℝ) * dotProduct (w ξ).ofLp (K⁻¹ *ᵥ (w ξ).ofLp) *
      (∫ q : Vec n, ‖Ψ ξ q‖ ^ 2) ∂ν
    (-δ) * (H_ee - E₀ * N_Ψ) - δ⁻¹ * T_seam ≤
      ∫ ξ, (∫ q : Vec n, ‖Ψ ξ q‖ ^ 2 * dotProduct (w ξ).ofLp q.ofLp) ∂ν := by
  intro E₀ N_Ψ H_ee T_seam
  let g1 : Ξ → ℝ := fun ξ => (1 / 2 : ℝ) * ∫ q : Vec n, gradMatrixForm 1 (Ψ ξ) q
  let g2 : Ξ → ℝ := fun ξ => (1 / 2 : ℝ) * ∫ q : Vec n, ‖Ψ ξ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp)
  let g3 : Ξ → ℝ := fun ξ => E₀ * ∫ q : Vec n, ‖Ψ ξ q‖ ^ 2
  let g4 : Ξ → ℝ := fun ξ => (1 / 2 : ℝ) * dotProduct (w ξ).ofLp (K⁻¹ *ᵥ (w ξ).ofLp) * ∫ q : Vec n, ‖Ψ ξ q‖ ^ 2
  let g12 : Ξ → ℝ := fun ξ => g1 ξ + g2 ξ
  let g123 : Ξ → ℝ := fun ξ => g12 ξ - g3 ξ
  let fL : Ξ → ℝ := fun ξ => (-δ) * g123 ξ - δ⁻¹ * g4 ξ
  have hint1 : Integrable g1 ν := hint_grad.const_mul (1 / 2)
  have hint2 : Integrable g2 ν := hint_pot.const_mul (1 / 2)
  have hint3 : Integrable g3 ν := hint_norm.const_mul E₀
  have hint12 : Integrable g12 ν := hint1.add hint2
  have hint123 : Integrable g123 ν := hint12.sub hint3
  have hint_fL : Integrable fL ν := (hint123.const_mul (-δ)).sub (hint_T.const_mul δ⁻¹)
  have hmono := integral_mono hint_fL hint_Hie fun ξ =>
    lem_seam_schrodinger_pointwise hK hδ (w ξ) (hΨ ξ) (hcs ξ)
  have hL_eq : ∫ ξ, fL ξ ∂ν = -δ * (H_ee - E₀ * N_Ψ) - δ⁻¹ * T_seam := by
    change ∫ ξ, ((-δ) * g123 ξ - δ⁻¹ * g4 ξ) ∂ν = _
    rw [integral_sub (hint123.const_mul (-δ)) (hint_T.const_mul δ⁻¹),
      integral_const_mul (-δ) g123, integral_const_mul δ⁻¹ g4]
    have h123 : ∫ ξ, g123 ξ ∂ν = (∫ ξ, g12 ξ ∂ν) - ∫ ξ, g3 ξ ∂ν := integral_sub hint12 hint3
    have h12 : ∫ ξ, g12 ξ ∂ν = (∫ ξ, g1 ξ ∂ν) + ∫ ξ, g2 ξ ∂ν := integral_add hint1 hint2
    rw [h123, h12]
    dsimp only [g1, g2, g3, g4, H_ee, N_Ψ, T_seam]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rwa [hL_eq] at hmono

end ConcreteSeam

/-! ### 3. Concrete Hardy Margin (`cor:margin`, `lem:level(b)`) & Infinite-Mode Truncation -/

section ConcreteHardyMargin

/-- **Upper trace bound for `K^{1/2}` under `K ≤ Λ² I`**:
if `K > 0` satisfies `⟨x, K x⟩ ≤ Λ² ‖x‖²` (`Λ > 0`) and `B ≥ 0` is real symmetric positive
semidefinite, then `tr(K^{1/2} B) ≤ Λ tr(B)`. -/
theorem trace_posDefSqrt_mul_le_of_le_smul {n : ℕ} {K B : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (hB : B.PosSemidef) {Λ : ℝ} (hΛ : 0 < Λ)
    (hK_le : ∀ x : Fin n → ℝ, dotProduct x (K *ᵥ x) ≤ Λ ^ 2 * dotProduct x x) :
    (posDefSqrt hK * B).trace ≤ Λ * B.trace := by
  have heig : ∀ i : Fin n, hK.1.eigenvalues i ≤ Λ ^ 2 := fun i => by
    have hv := hK_le (hK.1.eigenvectorBasis i).ofLp
    have hnorm : dotProduct (hK.1.eigenvectorBasis i).ofLp (hK.1.eigenvectorBasis i).ofLp = 1 := by
      have h1 := hK.1.eigenvectorBasis.orthonormal.1 i
      have h2 := real_inner_self_eq_norm_sq (hK.1.eigenvectorBasis i)
      rw [h1, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [star_trivial] using h2
    have hq := hK.1.eigenvalues_eq i
    rw [hnorm, mul_one] at hv
    simpa [star_trivial, hq] using hv
  have hdiff_psd : (Λ • (1 : Matrix (Fin n) (Fin n) ℝ) - posDefSqrt hK).PosSemidef := by
    have heq : Λ • (1 : Matrix (Fin n) (Fin n) ℝ) - posDefSqrt hK =
        hermMap hK.1 (fun t => Λ * 1 - Real.sqrt t) := by
      unfold posDefSqrt
      rw [hermMap_sub, hermMap_smul, hermMap_one]
    rw [heq]
    refine hermMap_posSemidef hK.1 fun i => ?_
    have hsq : Real.sqrt (hK.1.eigenvalues i) ≤ Λ := by
      rw [Real.sqrt_le_left hΛ.le]; exact heig i
    linarith
  have htr_nn : 0 ≤ ((Λ • (1 : Matrix (Fin n) (Fin n) ℝ) - posDefSqrt hK) * B).trace :=
    trace_mul_nonneg_of_posSemidef hdiff_psd hB
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr_nn
  linarith

/-- Real Gram matrix `(L^* L)_{ik} = ⟪L e_i, L e_k⟫_ℝ` of a real linear map `L : Vec n →L[ℝ] H`. -/
def linGramMatrix {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => ⟪L (Foundations.Analysis.stdBasis i), L (Foundations.Analysis.stdBasis k)⟫_ℝ

lemma linGramMatrix_isHermitian {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) : (linGramMatrix L).IsHermitian := by
  ext i k
  simp [linGramMatrix, real_inner_comm]

lemma linGramMatrix_quad_eq {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) (x : Vec n) :
    dotProduct x.ofLp (linGramMatrix L *ᵥ x.ofLp) = ‖L x‖ ^ 2 := by
  have hx : x = ∑ i : Fin n, x.ofLp i • Foundations.Analysis.stdBasis i := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hstd : ∀ i : Fin n, (Foundations.Analysis.stdBasis i).ofLp j = if j = i then 1 else 0 := fun i => by
      simp [Foundations.Analysis.stdBasis, EuclideanSpace.single, PiLp.single_apply]
    simp only [hstd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [hx, map_sum]
  simp_rw [map_smul]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, linGramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma linGramMatrix_posSemidef {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) : (linGramMatrix L).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨linGramMatrix_isHermitian L, fun x => ?_⟩
  simp only [star_trivial]
  have h := linGramMatrix_quad_eq L (WithLp.toLp 2 x)
  rw [h]; exact sq_nonneg _

lemma gradMatrixForm_linGramMatrix {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Vec n →L[ℝ] H) (ψ : Vec n → ℂ) (q : Vec n) :
    gradMatrixForm (linGramMatrix L) ψ q =
      ‖L (gradRe ψ q)‖ ^ 2 + ‖L (gradIm ψ q)‖ ^ 2 := by
  have hre : (gradRe ψ q).ofLp = fun i => (fderiv ℝ ψ q (Foundations.Analysis.stdBasis i)).re := by
    ext i
    simp only [gradRe, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hstd : ∀ j : Fin n, (Foundations.Analysis.stdBasis j).ofLp i = if i = j then 1 else 0 := fun j => by
      simp [Foundations.Analysis.stdBasis, EuclideanSpace.single, PiLp.single_apply]
    simp only [hstd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have him : (gradIm ψ q).ofLp = fun i => (fderiv ℝ ψ q (Foundations.Analysis.stdBasis i)).im := by
    ext i
    simp only [gradIm, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hstd : ∀ j : Fin n, (Foundations.Analysis.stdBasis j).ofLp i = if i = j then 1 else 0 := fun j => by
      simp [Foundations.Analysis.stdBasis, EuclideanSpace.single, PiLp.single_apply]
    simp only [hstd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← linGramMatrix_quad_eq L (gradRe ψ q), ← linGramMatrix_quad_eq L (gradIm ψ q), hre, him]
  rfl

/-- **Paper II, Corollary 8.5 (`cor:margin`) in concrete Schrödinger representation**:
for a positive-definite oscillator matrix `K : Matrix (Fin n) (Fin n) ℝ`, a finite family of
blocks `j : Fin J` with weights `a j ≥ 0` (`a_max > 0`), block linear projections
`L j : Vec n →L[ℝ] H j` with arbitrary internal shifts `b j : H j`, gaps
`trGram (L j) - 2 ‖L j‖² ≥ g_min > 0`, and combined kinetic weight matrix
`M := ∑ j, (a j / a_max) • linGramMatrix (L j)` satisfying `M ≤ 1`, every `ψ ∈ C¹_c(ℝ^n; ℂ)` and
`0 ≤ ε_H ≤ 1` satisfy:
`H_ee[ψ] - E_0 ‖ψ‖² ≥ ε_H ( (g_min² / 8) ∑ j (a j / a_max) ∫ |ψ(q)|² / ‖L j q + b j‖² - (1 + ε_H) (¼ tr(K^{1/2} M)) ‖ψ‖² )`. -/
theorem cor_margin_schrodinger {n J : ℕ} {H : Fin J → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (L : (j : Fin J) → (Vec n →L[ℝ] H j)) (b : (j : Fin J) → H j)
    {a : Fin J → ℝ} (ha : ∀ j, 0 ≤ a j) {a_max g_min ε_H : ℝ}
    (hamax : 0 < a_max) (hg_pos : 0 < g_min)
    (hg_ge : ∀ j : Fin J, g_min ≤ trGram (L j) - 2 * ‖L j‖ ^ 2)
    (hε0 : 0 ≤ ε_H) (hε1 : ε_H ≤ 1)
    (hM_le : ∀ x : Fin n → ℝ,
      dotProduct x ((∑ j : Fin J, (a j / a_max) • linGramMatrix (L j)) *ᵥ x) ≤ dotProduct x x)
    {ψ : Vec n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    let M : Matrix (Fin n) (Fin n) ℝ := ∑ j : Fin J, (a j / a_max) • linGramMatrix (L j)
    let E₀ : ℝ := (1 / 2 : ℝ) * (posDefSqrt hK).trace
    let H_ee : ℝ := (1 / 2 : ℝ) * (∫ q : Vec n, gradMatrixForm 1 ψ q) +
      (1 / 2 : ℝ) * (∫ q : Vec n, ‖ψ q‖ ^ 2 * dotProduct q.ofLp (K *ᵥ q.ofLp))
    let T_M0 : ℝ := (1 / 4 : ℝ) * (posDefSqrt hK * M).trace
    (∀ j : Fin J, Integrable (fun q : Vec n => ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2) volume) ∧
    ε_H * ((g_min ^ 2 / 8) *
        (∑ j : Fin J, (a j / a_max) * ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2) -
      (1 + ε_H) * T_M0 * (∫ q : Vec n, ‖ψ q‖ ^ 2)) ≤
      H_ee - E₀ * (∫ q : Vec n, ‖ψ q‖ ^ 2) := by
  intro M E₀ H_ee T_M0
  have hM_symm : M.IsHermitian := by
    dsimp only [M]
    ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact congrFun (congrFun (linGramMatrix_isHermitian (L j)) i) k
  have hM_nn : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (M *ᵥ x) := fun x => by
    dsimp only [M]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn := (linGramMatrix_posSemidef (L j)).re_dotProduct_nonneg x
    exact mul_nonneg (div_nonneg (ha j) hamax.le) (by simpa using hnn)
  have hhardy : ∀ j : Fin J,
      Integrable (fun q : Vec n => ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2) volume ∧
      (g_min ^ 2 / 8) * ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∫ q : Vec n, gradMatrixForm (linGramMatrix (L j)) ψ q := fun j => by
    have hgj : 0 < trGram (L j) - 2 * ‖L j‖ ^ 2 := lt_of_lt_of_le hg_pos (hg_ge j)
    obtain ⟨hint, hle⟩ := lem_hardy_i_fin_dim (L j) (b j) hgj hψ hcs
    refine ⟨hint, ?_⟩
    have hrew : (∫ q : Vec n, gradMatrixForm (linGramMatrix (L j)) ψ q) =
        ∫ q : Vec n, (‖L j (gradRe ψ q)‖ ^ 2 + ‖L j (gradIm ψ q)‖ ^ 2) :=
      integral_congr_ae (ae_of_all _ fun q => gradMatrixForm_linGramMatrix (L j) ψ q)
    rw [hrew]
    set g := trGram (L j) - 2 * ‖L j‖ ^ 2
    have hmul : (g ^ 2 / 8) * ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∫ q : Vec n, (‖L j (gradRe ψ q)‖ ^ 2 + ‖L j (gradIm ψ q)‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ g ^ 2 / 8 by positivity)
      have h2 : (g ^ 2 / 8) * ((4 / g ^ 2) * ∫ q : Vec n, (‖L j (gradRe ψ q)‖ ^ 2 + ‖L j (gradIm ψ q)‖ ^ 2)) =
          (1 / 2 : ℝ) * ∫ q : Vec n, (‖L j (gradRe ψ q)‖ ^ 2 + ‖L j (gradIm ψ q)‖ ^ 2) := by
        field_simp [hgj.ne']; ring
      linarith
    have hg_sq : g_min ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hg_pos.le (hg_ge j) 2
    have hint_nn : 0 ≤ ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2 :=
      integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (g_min ^ 2 / 8) * ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2
        ≤ (g ^ 2 / 8) * ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg_sq (by norm_num)) hint_nn
      _ ≤ (1 / 2 : ℝ) * ∫ q : Vec n, (‖L j (gradRe ψ q)‖ ^ 2 + ‖L j (gradIm ψ q)‖ ^ 2) := hmul
  refine ⟨fun j => (hhardy j).1, ?_⟩
  -- Apply `lem_hardy_iii_oscillator_form` and split `gradMatrixForm (1 - ε_H • M) = gradMatrixForm 1 - ε_H gradMatrixForm M`.
  have hosc := lem_hardy_iii_oscillator_form hK hM_symm (fun x => ⟨hM_nn x, hM_le x⟩) hε0 hε1 hψ hcs
  have hdu_cont : ∀ i : Fin n, Continuous (fun q : Vec n => fderiv ℝ ψ q (stdBasis i)) := fun i =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint_g : ∀ B : Matrix (Fin n) (Fin n) ℝ, Integrable (fun q : Vec n => gradMatrixForm B ψ q) volume := fun B => by
    have hcont : Continuous (fun q : Vec n => gradMatrixForm B ψ q) := by
      unfold gradMatrixForm dotProduct Matrix.mulVec
      exact (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_re.comp (hdu_cont i)).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_re.comp (hdu_cont j)))).add
        (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (hdu_cont i)).mul
            (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_im.comp (hdu_cont j))))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)).isCompact fun q hq => ?_)
    rw [Function.mem_support] at hq
    by_contra hnot
    have h0 : fderiv ℝ ψ q = 0 := by
      by_contra hne; exact hnot (subset_tsupport _ (Function.mem_support.2 hne))
    exact hq (by simp [gradMatrixForm, dotProduct, Matrix.mulVec, h0])
  have hsplit_grad : ∫ q : Vec n, gradMatrixForm (1 - ε_H • M) ψ q =
      (∫ q : Vec n, gradMatrixForm 1 ψ q) - ε_H * (∫ q : Vec n, gradMatrixForm M ψ q) := by
    have hpt : ∀ q : Vec n, gradMatrixForm (1 - ε_H • M) ψ q =
        gradMatrixForm 1 ψ q - ε_H * gradMatrixForm M ψ q := fun q => by
      simp only [gradMatrixForm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]; ring
    simp_rw [hpt]
    rw [integral_sub (hint_g 1) ((hint_g M).const_mul ε_H), integral_const_mul]
  have hM_sum : ∫ q : Vec n, gradMatrixForm M ψ q =
      ∑ j : Fin J, (a j / a_max) * ∫ q : Vec n, gradMatrixForm (linGramMatrix (L j)) ψ q := by
    have hpt : ∀ q : Vec n, gradMatrixForm M ψ q =
        ∑ j : Fin J, (a j / a_max) * gradMatrixForm (linGramMatrix (L j)) ψ q := fun q => by
      dsimp only [M]
      simp only [gradMatrixForm, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
        dotProduct_smul, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ => (hint_g _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hsum_hardy : (g_min ^ 2 / 8) *
      (∑ j : Fin J, (a j / a_max) * ∫ q : Vec n, ‖ψ q‖ ^ 2 / ‖L j q + b j‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∫ q : Vec n, gradMatrixForm M ψ q := by
    rw [hM_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hhardy j).2 (div_nonneg (ha j) hamax.le)
    linarith
  rw [hsplit_grad] at hosc
  have hmul_ε := mul_le_mul_of_nonneg_left hsum_hardy hε0
  dsimp only [E₀, H_ee, T_M0]
  linarith

/-- **Paper II, Lemma 8.6(b) (`lem:level(b)`) in concrete Schrödinger representation**:
for any configuration `q` where the saturated level `g(q) := (∑ a_j sat_τ(u_{Q_j}(q))) / a_Σ`
satisfies `g(q) ≤ g_c < (1 - e⁻¹) τ`, inserting `LevelMargin.lem_level_a` pointwise into
`cor_margin_schrodinger` gives the deterministic Hardy margin `μ_w(g_c)` everywhere on the
depression event and `-B_-` globally. -/
theorem lem_level_b_pointwise_lower {J : ℕ} {a uQ : Fin J → ℝ}
    {a_max Qvol κ_e ρ_m ε_H e_star τ g_c : ℝ}
    (ha : ∀ j, 0 ≤ a j) (ha_sum_pos : 0 < ∑ j : Fin J, a j)
    (hamax : 0 < a_max) (hQ : 0 < Qvol) (hε0 : 0 ≤ ε_H) (hτ : 0 < τ)
    (huQ : ∀ j, 0 < uQ j)
    (hgc_pos : 0 < g_c) (hgc_lt : g_c < (1 - Real.exp (-1)) * τ)
    (hg_le : (∑ j : Fin J, a j * sat τ (uQ j)) / (∑ j : Fin J, a j) ≤ g_c) :
    let a_sum := ∑ j : Fin J, a j
    let q_gc := 1 - g_c / ((1 - Real.exp (-1)) * τ)
    let μ_w := ε_H * (a_sum / a_max) * Qvol *
      (((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * q_gc ^ 2) / (8 * g_c) -
        ((1 + ε_H) * e_star) / 2)
    μ_w ≤ ε_H * ((κ_e ^ 2 * ρ_m ^ 2 * Qvol ^ 2 / 8) *
        (∑ j : Fin J, (a j / a_max) / (Qvol * uQ j)) -
      (1 + ε_H) * ((e_star / 2) * (a_sum / a_max) * Qvol)) := by
  intro a_sum q_gc μ_w
  have h1e : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  set g : ℝ := (∑ j : Fin J, a j * sat τ (uQ j)) / a_sum
  have hg_pos : 0 < g := by
    refine div_pos ?_ ha_sum_pos
    have hex : ∃ j : Fin J, 0 < a j := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : Fin J, a j ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    have hsat_pos : ∀ j, 0 < sat τ (uQ j) := fun j => sat_pos hτ (huQ j)
    calc (0 : ℝ) < a j₀ * sat τ (uQ j₀) := mul_pos hj₀ (hsat_pos j₀)
      _ ≤ ∑ j : Fin J, a j * sat τ (uQ j) :=
          Finset.single_le_sum (fun j _ => mul_nonneg (ha j) (hsat_pos j).le) (Finset.mem_univ j₀)
  have hg_lt : g < (1 - Real.exp (-1)) * τ := lt_of_le_of_lt hg_le hgc_lt
  have hlev := level_margin_finset (Finset.univ : Finset (Fin J)) hτ
    (fun j _ => ha j) ha_sum_pos (fun j _ => huQ j) hg_lt
  dsimp only [levelResidual] at hlev
  have hq_ge : q_gc ≤ 1 - g / ((1 - Real.exp (-1)) * τ) := by
    dsimp only [q_gc]
    linarith [div_le_div_of_nonneg_right hg_le (mul_nonneg h1e.le hτ.le)]
  have hq_gc_pos : 0 < q_gc := by
    dsimp only [q_gc]; rw [sub_pos, div_lt_one (mul_pos h1e hτ)]; exact hgc_lt
  have hq_sq : q_gc ^ 2 / g_c ≤ (1 - g / ((1 - Real.exp (-1)) * τ)) ^ 2 / g := by
    calc q_gc ^ 2 / g_c ≤ (1 - g / ((1 - Real.exp (-1)) * τ)) ^ 2 / g_c :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hq_gc_pos.le hq_ge 2) hgc_pos.le
      _ ≤ (1 - g / ((1 - Real.exp (-1)) * τ)) ^ 2 / g :=
          div_le_div_of_nonneg_left (sq_nonneg _) hg_pos hg_le
  have hsum_eq : ∑ j : Fin J, (a j / a_max) / (Qvol * uQ j) =
      (a_max * Qvol)⁻¹ * ∑ j : Fin J, a j / uQ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hamax.ne', hQ.ne', (huQ j).ne']
  rw [hsum_eq]
  have hcore : ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * q_gc ^ 2) / (8 * g_c) *
        ((a_sum / a_max) * Qvol) ≤
      (κ_e ^ 2 * ρ_m ^ 2 * Qvol ^ 2 / 8) * ((a_max * Qvol)⁻¹ * ∑ j : Fin J, a j / uQ j) := by
    have hcoeff_nn : 0 ≤ (1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * Qvol * a_sum / (8 * a_max) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left hq_sq hcoeff_nn
    have h2 : (κ_e ^ 2 * ρ_m ^ 2 * Qvol ^ 2 / 8) * ((a_max * Qvol)⁻¹ * ∑ j : Fin J, a j / uQ j) =
        (κ_e ^ 2 * ρ_m ^ 2 * Qvol / (8 * a_max)) * ∑ j : Fin J, a j / uQ j := by
      field_simp [hamax.ne', hQ.ne']
    rw [h2]
    have h3 : (κ_e ^ 2 * ρ_m ^ 2 * Qvol / (8 * a_max)) *
        ((1 - Real.exp (-1)) * (1 - g / ((1 - Real.exp (-1)) * τ)) ^ 2 * a_sum / g) ≤
        (κ_e ^ 2 * ρ_m ^ 2 * Qvol / (8 * a_max)) * ∑ j : Fin J, a j / uQ j :=
      mul_le_mul_of_nonneg_left hlev (by positivity)
    have h4 : ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * q_gc ^ 2) / (8 * g_c) *
        ((a_sum / a_max) * Qvol) =
        ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * Qvol * a_sum / (8 * a_max)) * (q_gc ^ 2 / g_c) := by
      field_simp [hamax.ne', hgc_pos.ne']
    have h5 : (κ_e ^ 2 * ρ_m ^ 2 * Qvol / (8 * a_max)) *
        ((1 - Real.exp (-1)) * (1 - g / ((1 - Real.exp (-1)) * τ)) ^ 2 * a_sum / g) =
        ((1 - Real.exp (-1)) * κ_e ^ 2 * ρ_m ^ 2 * Qvol * a_sum / (8 * a_max)) *
          ((1 - g / ((1 - Real.exp (-1)) * τ)) ^ 2 / g) := by
      field_simp [hamax.ne', hg_pos.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcore hε0
  dsimp only [μ_w]
  linarith

/-- **Paper II, Appendix B Proof of Lemma 8.4(i) (`lem:hardy(i)`), Infinite-Mode Truncation**:
for any square-summable non-increasing singular values `σ : ℕ → ℝ` (`σ_0 ≥ σ_k ≥ 0`) with
`g'_e := (∑' k, σ_k²) - 2 σ_0² > 0`, the finite-mode gaps `g'_N := (∑_{k < N} σ_k²) - 2 σ_0²`
satisfy `g'_N ↑ g'_e` as `N → ∞`, and `g'_N > 0` for all sufficiently large `N`. -/
theorem lem_hardy_i_infinite_mode_truncation {σ : ℕ → ℝ}
    (hs : Summable fun k : ℕ => (σ k) ^ 2)
    (hg : 0 < (∑' k : ℕ, (σ k) ^ 2) - 2 * (σ 0) ^ 2) :
    let g_N : ℕ → ℝ := fun N => (∑ k ∈ Finset.range N, (σ k) ^ 2) - 2 * (σ 0) ^ 2
    Monotone g_N ∧
    Tendsto g_N atTop (𝓝 ((∑' k : ℕ, (σ k) ^ 2) - 2 * (σ 0) ^ 2)) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < g_N N := by
  intro g_N
  have hmono : Monotone g_N := fun N₁ N₂ hle => by
    dsimp only [g_N]
    have hsum : ∑ k ∈ Finset.range N₁, (σ k) ^ 2 ≤ ∑ k ∈ Finset.range N₂, (σ k) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => sq_nonneg _
    linarith
  have htend : Tendsto g_N atTop (𝓝 ((∑' k : ℕ, (σ k) ^ 2) - 2 * (σ 0) ^ 2)) :=
    (hs.hasSum.tendsto_sum_nat).sub tendsto_const_nhds
  have hev : ∀ᶠ N : ℕ in atTop, 0 < g_N N :=
    htend.eventually (Ioi_mem_nhds hg)
  rw [Filter.eventually_atTop] at hev
  exact ⟨hmono, htend, hev⟩

end ConcreteHardyMargin

/-! ### 4. Concrete External Ground-State Expectations (Paper II, Theorem 8.8 `thm:gauge`) -/

section ExternalGroundState

/-- **Paper II, Theorem 8.8 (`thm:gauge`) Step 2**:
the harmonic-oscillator ground state `Ω_ee = finiteSchrodingerVacuum (posDefSqrt hK)` has exact
zero expectation for every linear external-field functional `⟨u, q⟩` (in particular for every
component of `r_e(x)` and of the seam operator `H_ie`). -/
theorem external_ground_state_linear_zero {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.PosDef) (u : EuclideanSpace ℝ (Fin M)) :
    let ω := posDefSqrt hK
    let hω := posDefSqrt_posDef hK
    ∫ q : EuclideanSpace ℝ (Fin M),
        ⟪u, q⟫_ℝ * ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin M) → ℂ) q‖ ^ 2 = 0 :=
  integral_inner_mul_norm_sq_finiteSchrodingerVacuum (posDefSqrt hK) (posDefSqrt_posDef hK) u

/-- **Paper II, Theorem 8.8 (`thm:gauge`) Step 5 (`c^{(r)}` identity)**:
for any 3-component linear external vector potential `r_e(x)_l(q) = ⟪r_l(x), q⟫_ℝ` (`l : Fin 3`),
its exact expectation in the external oscillator ground state `Ω_ee` equals
`½ ∑_{l : Fin 3} ⟨r_l(x), ω_ee⁻¹ r_l(x)⟩` where `ω_ee = K^{1/2}`. -/
theorem external_ground_state_quad_eq_half_inv {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.PosDef) (r : Fin 3 → EuclideanSpace ℝ (Fin M)) :
    let ω := posDefSqrt hK
    let hω := posDefSqrt_posDef hK
    ∑ l : Fin 3, ∫ q : EuclideanSpace ℝ (Fin M),
        (⟪r l, q⟫_ℝ) ^ 2 * ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin M) → ℂ) q‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ l : Fin 3, dotProduct (r l).ofLp (ω⁻¹ *ᵥ (r l).ofLp) := by
  intro ω hω
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := integral_inner_mul_inner_norm_sq_finiteSchrodingerVacuum ω hω (r l) (r l)
  simpa only [sq] using h

end ExternalGroundState

end PauliFierzUV.PaperII
