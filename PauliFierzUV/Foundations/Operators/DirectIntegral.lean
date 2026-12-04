import PauliFierzUV.Foundations.Operators.FunctionalCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Direct Integrals of Hilbert Spaces and Self-Adjoint Operators

This file develops the constant-fiber direct integral `∫^⊕_X K dμ := Lp K 2 μ` and its theory
of decomposable bounded operators, measurable families of unbounded self-adjoint operators,
functional calculus / heat semigroup / square root commutation, and the spectral bottom
identity:
- `DirectIntegral μ K := Lp K 2 μ` (constant-fiber direct integral).
- `aestronglyMeasurable_apply_of_strong`: strong measurability of `x ↦ B x (f x)` for any
  strongly measurable family `B : X → (K₁ →L[ℂ] K₂)` and any `AEStronglyMeasurable` `f : X → K₁`,
  without requiring separability of `K₁`.
- `decomposableCLM`: bounded decomposable operator `∫^⊕ B(x) dμ`, closed under sums,
  compositions, adjoints, continuous functional calculus (`decomposableCLM_cfc`), and strong
  a.e. limits (`tendsto_decomposableCLM_strong_of_ae`).
- `decomposableUnitary`: decomposable unitary operator `∫^⊕ U(x) dμ`.
- `directIntegralOp`: direct integral `∫^⊕ A(x) dμ` of a measurable family of self-adjoint
  operators, proven self-adjoint via the `±i` resolvent criterion, with exact commutation
  for resolvents (`resolvent_directIntegralOp_*`), heat semigroups
  (`expNegSemigroup_directIntegralOp`), square roots (`sqrtOp_directIntegralOp`), quadratic
  forms (`directIntegralOp_form_eval_eq_integral`), and unitary conjugation
  (`directIntegralOp_conjUnitary`).
- `infSpectrum_directIntegral_eq_essInf`:
  `infSpectrum (directIntegralOp μ A hA).toPMap = essInf (fun x => infSpectrum (A x).toPMap) μ`
  for `σ`-finite nonzero measures and separable nontrivial fiber Hilbert spaces, together with
  the continuity upper bound `infSpectrum_directIntegral_le_of_continuousAt`.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearPMap ENNReal Polynomial Classical
open Filter Topology MeasureTheory

namespace PauliFierzUV.Foundations.Operators

/-! ### Constant-Fiber Direct Integral `DirectIntegral` -/

/-- Constant-fiber direct integral Hilbert space `∫^⊕_X K dμ := L²(X, μ; K)`. -/
abbrev DirectIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :=
  Lp K 2 μ

/-- `StarModule ℝ` for bounded operators on `DirectIntegral μ K` (bridging `Lp.instSMul` and
`Complex.ofReal` via `ContinuousLinearMap.isScalarTower`), unlocking real `cfc` on `Lp K 2 μ`. -/
instance DirectIntegral.instStarModuleReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    StarModule ℝ (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) where
  star_smul r T := by
    have hr1 : star (r • (1 : ℂ)) = r • (1 : ℂ) := by simp [Complex.real_smul]
    rw [← smul_one_smul ℂ r T, star_smul, hr1, smul_one_smul, star_trivial r]

private lemma directIntegral_algebraReal_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    (inferInstance : Algebra ℝ (Lp K 2 μ →L[ℂ] Lp K 2 μ)) =
      @Algebra.complexToReal (Lp K 2 μ →L[ℂ] Lp K 2 μ) _ _ := by
  apply Algebra.algebra_ext
  intro r
  ext1 f
  change r • f = (r : ℂ) • f
  rw [← smul_one_smul ℂ r f]; simp [Complex.real_smul]

/-- `IsScalarTower ℝ A A` for `A = DirectIntegral μ K →L[ℂ] DirectIntegral μ K`. -/
instance DirectIntegral.instIsScalarTowerReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    IsScalarTower ℝ (DirectIntegral μ K →L[ℂ] DirectIntegral μ K)
      (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) where
  smul_assoc _ _ _ := by ext1 _; rfl

/-- `SMulCommClass ℝ A A` for `A = DirectIntegral μ K →L[ℂ] DirectIntegral μ K`. -/
instance DirectIntegral.instSMulCommClassReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    SMulCommClass ℝ (DirectIntegral μ K →L[ℂ] DirectIntegral μ K)
      (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) where
  smul_comm r S T := by
    ext1 f
    change r • S (T f) = S (r • T f)
    rw [← smul_one_smul ℂ r (T f), map_smul, smul_one_smul]

/-- Real isometric continuous functional calculus on `DirectIntegral μ K →L[ℂ] DirectIntegral μ K`,
transported propositionally from `Algebra.complexToReal` via `directIntegral_algebraReal_eq`
(zero data diamonds). -/
instance DirectIntegral.instIsometricCFCReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    IsometricContinuousFunctionalCalculus ℝ (DirectIntegral μ K →L[ℂ] DirectIntegral μ K)
      IsSelfAdjoint := by
  have h := @directIntegral_algebraReal_eq X _ μ K _ _
  have hinst : @IsometricContinuousFunctionalCalculus ℝ
      (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) IsSelfAdjoint
      _ _ _ _ _ _ _ _ (@Algebra.complexToReal (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) _ _) :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  exact @Eq.ndrec (Algebra ℝ (DirectIntegral μ K →L[ℂ] DirectIntegral μ K))
    (@Algebra.complexToReal (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) _ _)
    (fun inst => @IsometricContinuousFunctionalCalculus ℝ
      (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) IsSelfAdjoint _ _ _ _ _ _ _ _ inst)
    hinst _ h.symm

/-- Non-unital real continuous functional calculus on `DirectIntegral μ K →L[ℂ] DirectIntegral μ K`. -/
instance DirectIntegral.instNonUnitalCFCReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    NonUnitalContinuousFunctionalCalculus ℝ (DirectIntegral μ K →L[ℂ] DirectIntegral μ K)
      IsSelfAdjoint :=
  ContinuousFunctionalCalculus.toNonUnital

/-- `cfc` depends only on the propositional value of `Algebra R A`. -/
private lemma cfc_eq_of_algebra_eq {R A : Type*} {p : A → Prop}
    [CommSemiring R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
    [Ring A] [StarRing A] [TopologicalSpace A]
    {alg₁ alg₂ : Algebra R A} (halg : alg₁ = alg₂)
    {cfc₁ : @ContinuousFunctionalCalculus R A p _ _ _ _ _ _ _ _ alg₁}
    {cfc₂ : @ContinuousFunctionalCalculus R A p _ _ _ _ _ _ _ _ alg₂}
    (g : R → R) (T : A) :
    @cfc R A p _ _ _ _ _ _ _ _ alg₁ cfc₁ g T =
    @cfc R A p _ _ _ _ _ _ _ _ alg₂ cfc₂ g T := by
  subst halg; rfl

section BasicL2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {K K₁ K₂ : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- The squared norm of `f ∈ DirectIntegral μ K` equals `∫ x, ‖f x‖ ^ 2 ∂μ`. -/
theorem DirectIntegral.norm_sq_eq_integral (f : DirectIntegral μ K) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, MeasureTheory.L2.inner_def]
  have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f
  have hcomm := Complex.reCLM.integral_comp_comm hint
  change Complex.reCLM (∫ x, ⟪f x, f x⟫_ℂ ∂μ) = ∫ x, ‖f x‖ ^ 2 ∂μ
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

/-- For `f ∈ DirectIntegral μ K`, `x ↦ ‖f x‖ ^ 2` is integrable. -/
theorem DirectIntegral.integrable_norm_sq (f : DirectIntegral μ K) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have hint := Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)
  refine hint.congr (Eventually.of_forall fun x => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

/-- If `μ ≠ 0` is `σ`-finite and `K` is nontrivial, then `DirectIntegral μ K` is nontrivial. -/
theorem DirectIntegral.nontrivial_of_sigmaFinite [SigmaFinite μ] [Nontrivial K] (hμ : μ ≠ 0) :
    Nontrivial (DirectIntegral μ K) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  have hset : ∃ s : Set X, MeasurableSet s ∧ 0 < μ s ∧ μ s < ∞ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ n : ℕ, μ (spanningSets μ n) = 0 := fun n => by
      have hlt : μ (spanningSets μ n) < ∞ := measure_spanningSets_lt_top μ n
      have hle := hall (spanningSets μ n) (measurableSet_spanningSets μ n)
      by_contra hne
      exact not_le_of_gt hlt (hle (pos_iff_ne_zero.mpr hne))
    have huniv : μ Set.univ = 0 := by
      rw [← iUnion_spanningSets μ]
      exact measure_iUnion_null hzero
    exact hμ (Measure.measure_univ_eq_zero.mp huniv)
  obtain ⟨s, hs, hpos, hlt⟩ := hset
  refine ⟨⟨indicatorConstLp 2 hs hlt.ne v, 0, fun h => ?_⟩⟩
  have hnorm : ‖indicatorConstLp 2 hs hlt.ne v‖ ^ 2 = μ.real s * ‖v‖ ^ 2 := by
    have h1 : (⟪indicatorConstLp 2 hs hlt.ne v, indicatorConstLp 2 hs hlt.ne v⟫_ℂ).re =
        ‖indicatorConstLp 2 hs hlt.ne v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hv_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← h1, L2.inner_indicatorConstLp_indicatorConstLp hs hs hlt.ne hlt.ne v v, Set.inter_self,
      Complex.real_smul, Complex.re_ofReal_mul, hv_sq]
  rw [h, norm_zero, zero_pow two_ne_zero] at hnorm
  have hμreal : 0 < μ.real s := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hvsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  linarith [mul_pos hμreal hvsq]

omit [CompleteSpace K₁] [CompleteSpace K₂] in
/-- Strong measurability of pointwise operator application `x ↦ B x (f x)` for any strongly
measurable operator family `B : X → (K₁ →L[ℂ] K₂)` and any `AEStronglyMeasurable` `f : X → K₁`,
with no separability assumption on `K₁`. -/
theorem aestronglyMeasurable_apply_of_strong {B : X → (K₁ →L[ℂ] K₂)} {f : X → K₁}
    (hB : ∀ v : K₁, AEStronglyMeasurable (fun x => B x v) μ)
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => B x (f x)) μ := by
  let g : X → K₁ := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have happrox_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x => B x (hg_sm.approx n x)) μ := by
    intro n
    let s : SimpleFunc X K₁ := hg_sm.approx n
    have hsum_eq : (fun x => B x (s x)) =
        fun x => ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun y => B y v) x := by
      ext x
      rw [Finset.sum_eq_single (s x)]
      · simp
      · intro v _ hne
        rw [Set.indicator_of_notMem]
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using Ne.symm hne
      · intro hnot
        exact (hnot (s.mem_range_self x)).elim
    rw [hsum_eq]
    refine Finset.aestronglyMeasurable_fun_sum s.range fun v _ => ?_
    exact (hB v).indicator (s.measurableSet_fiber v)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => B x (hg_sm.approx n x)) atTop (nhds (B x (g x))) :=
    Eventually.of_forall fun x => ((B x).continuous.tendsto (g x)).comp (hg_sm.tendsto_approx x)
  have hg_meas : AEStronglyMeasurable (fun x => B x (g x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop happrox_meas hlim
  exact hg_meas.congr (hfg.mono fun x hx => by dsimp only; rw [hx])

end BasicL2

/-! ### Decomposable Bounded Operators `decomposableCLM` -/

section DecomposableCLM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {K K₁ K₂ K₃ : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]

/-- A family of bounded linear operators `B : X → (K₁ →L[ℂ] K₂)` is strongly measurable if
`x ↦ B x v` is `AEStronglyMeasurable` for every `v : K₁`. -/
def IsStronglyMeasurableFamily (μ : Measure X) (B : X → (K₁ →L[ℂ] K₂)) : Prop :=
  ∀ v : K₁, AEStronglyMeasurable (fun x => B x v) μ

/-- A family of bounded linear operators `B : X → (K₁ →L[ℂ] K₂)` is essentially bounded by `M ≥ 0`. -/
def IsEssBoundedFamily (μ : Measure X) (B : X → (K₁ →L[ℂ] K₂)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ᵐ x ∂μ, ‖B x‖ ≤ M

omit [CompleteSpace K₁] [CompleteSpace K₂] in
theorem IsStronglyMeasurableFamily.congr_ae {B₁ B₂ : X → (K₁ →L[ℂ] K₂)}
    (h₁ : IsStronglyMeasurableFamily μ B₁) (h : B₁ =ᵐ[μ] B₂) :
    IsStronglyMeasurableFamily μ B₂ := fun v =>
  (h₁ v).congr (h.mono fun _ hx => by dsimp only; rw [hx])

omit [CompleteSpace K₁] [CompleteSpace K₂] in
theorem IsEssBoundedFamily.congr_ae {B₁ B₂ : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (h₁ : IsEssBoundedFamily μ B₁ M) (h : B₁ =ᵐ[μ] B₂) :
    IsEssBoundedFamily μ B₂ M :=
  ⟨h₁.1, h₁.2.mp (h.mono fun _ hx hle => hx ▸ hle)⟩

omit [CompleteSpace K₁] [CompleteSpace K₂] in
theorem IsEssBoundedFamily.mono {B : X → (K₁ →L[ℂ] K₂)} {M₁ M₂ : ℝ}
    (h₁ : IsEssBoundedFamily μ B M₁) (hM : M₁ ≤ M₂) :
    IsEssBoundedFamily μ B M₂ :=
  ⟨h₁.1.trans hM, h₁.2.mono fun _ h => h.trans hM⟩

omit [CompleteSpace K₂] in
private theorem memLp_apply_decomposable {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas : IsStronglyMeasurableFamily μ B) (hbdd : IsEssBoundedFamily μ B M)
    (f : DirectIntegral μ K₁) :
    MemLp (fun x => B x (f x)) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := M)
    (aestronglyMeasurable_apply_of_strong hmeas (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hbdd.2] with x hx
  exact ((B x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg (f x)))

/-- The bounded decomposable operator `∫^⊕ B(x) dμ : DirectIntegral μ K₁ →L[ℂ] DirectIntegral μ K₂`
acting fiberwise by `(decomposableCLM μ hmeas hbdd f) x = B x (f x)` a.e. -/
def decomposableCLM (μ : Measure X) {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas : IsStronglyMeasurableFamily μ B) (hbdd : IsEssBoundedFamily μ B M) :
    DirectIntegral μ K₁ →L[ℂ] DirectIntegral μ K₂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_apply_decomposable hmeas hbdd f).toLp (fun x => B x (f x))
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_apply_decomposable hmeas hbdd (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_apply_decomposable hmeas hbdd f).toLp _)
            ((memLp_apply_decomposable hmeas hbdd g).toLp _),
          (memLp_apply_decomposable hmeas hbdd f).coeFn_toLp,
          (memLp_apply_decomposable hmeas hbdd g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, map_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_apply_decomposable hmeas hbdd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_apply_decomposable hmeas hbdd f).toLp _),
          (memLp_apply_decomposable hmeas hbdd f).coeFn_toLp,
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4, map_smul] }
    M fun f => by
      set g : DirectIntegral μ K₂ :=
        (memLp_apply_decomposable hmeas hbdd f).toLp (fun x => B x (f x))
      have hsq : ‖g‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        rw [DirectIntegral.norm_sq_eq_integral g, mul_pow, DirectIntegral.norm_sq_eq_integral f,
          ← integral_const_mul]
        refine integral_mono_ae (DirectIntegral.integrable_norm_sq g)
          ((DirectIntegral.integrable_norm_sq f).const_mul (M ^ 2)) ?_
        filter_upwards [(memLp_apply_decomposable hmeas hbdd f).coeFn_toLp, hbdd.2] with x hgx hBx
        rw [hgx]
        have hle : ‖B x (f x)‖ ≤ M * ‖f x‖ :=
          ((B x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hBx (norm_nonneg _))
        calc ‖B x (f x)‖ ^ 2 ≤ (M * ‖f x‖) ^ 2 := by gcongr
          _ = M ^ 2 * ‖f x‖ ^ 2 := mul_pow _ _ _
      change ‖g‖ ≤ M * ‖f‖
      nlinarith [norm_nonneg g, mul_nonneg hbdd.1 (norm_nonneg f)]

theorem decomposableCLM_coeFn {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas : IsStronglyMeasurableFamily μ B) (hbdd : IsEssBoundedFamily μ B M)
    (f : DirectIntegral μ K₁) :
    (decomposableCLM μ hmeas hbdd f : X → K₂) =ᵐ[μ] fun x => B x (f x) :=
  (memLp_apply_decomposable hmeas hbdd f).coeFn_toLp

theorem norm_decomposableCLM_le {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas : IsStronglyMeasurableFamily μ B) (hbdd : IsEssBoundedFamily μ B M) :
    ‖decomposableCLM μ hmeas hbdd‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hbdd.1 _

theorem decomposableCLM_congr_ae {B₁ B₂ : X → (K₁ →L[ℂ] K₂)} {M₁ M₂ : ℝ}
    (h₁ : IsStronglyMeasurableFamily μ B₁) (hb₁ : IsEssBoundedFamily μ B₁ M₁)
    (h₂ : IsStronglyMeasurableFamily μ B₂) (hb₂ : IsEssBoundedFamily μ B₂ M₂)
    (heq : B₁ =ᵐ[μ] B₂) :
    decomposableCLM μ h₁ hb₁ = decomposableCLM μ h₂ hb₂ := by
  ext1 f
  apply Lp.ext
  filter_upwards [decomposableCLM_coeFn h₁ hb₁ f, decomposableCLM_coeFn h₂ hb₂ f, heq]
    with x hx₁ hx₂ hB
  rw [hx₁, hx₂, hB]

theorem decomposableCLM_one :
    decomposableCLM μ (B := fun _ : X => (1 : K →L[ℂ] K)) (M := 1)
      (fun _ => aestronglyMeasurable_const)
      ⟨zero_le_one, Eventually.of_forall fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun v => by simp⟩ = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [decomposableCLM_coeFn (μ := μ)
    (B := fun _ : X => (1 : K →L[ℂ] K)) (M := 1)
    (fun _ => aestronglyMeasurable_const)
    ⟨zero_le_one, Eventually.of_forall fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v => by simp⟩ f] with x hx
  simpa using hx

theorem decomposableCLM_const_smul (c : ℂ) {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas : IsStronglyMeasurableFamily μ B) (hbdd : IsEssBoundedFamily μ B M) :
    decomposableCLM μ (B := fun x => c • B x) (M := ‖c‖ * M)
      (fun v => (hmeas v).const_smul c)
      ⟨mul_nonneg (norm_nonneg c) hbdd.1, hbdd.2.mono fun x hx => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)⟩ =
      c • decomposableCLM μ hmeas hbdd := by
  ext1 f
  apply Lp.ext
  filter_upwards [decomposableCLM_coeFn (μ := μ) (B := fun x => c • B x) (M := ‖c‖ * M)
      (fun v => (hmeas v).const_smul c)
      ⟨mul_nonneg (norm_nonneg c) hbdd.1, hbdd.2.mono fun x hx => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)⟩ f,
    Lp.coeFn_smul c (decomposableCLM μ hmeas hbdd f),
    decomposableCLM_coeFn hmeas hbdd f] with x h1 h2 h3
  simpa [h2, h3] using h1

theorem decomposableCLM_real_smul (c : ℝ) {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas : IsStronglyMeasurableFamily μ B) (hbdd : IsEssBoundedFamily μ B M) :
    decomposableCLM μ (B := fun x => c • B x) (M := |c| * M)
      (fun v => (hmeas v).const_smul c)
      ⟨mul_nonneg (abs_nonneg c) hbdd.1, hbdd.2.mono fun x hx => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)⟩ =
      c • decomposableCLM μ hmeas hbdd := by
  ext1 f
  apply Lp.ext
  filter_upwards [decomposableCLM_coeFn (μ := μ) (B := fun x => c • B x) (M := |c| * M)
      (fun v => (hmeas v).const_smul c)
      ⟨mul_nonneg (abs_nonneg c) hbdd.1, hbdd.2.mono fun x hx => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)⟩ f,
    Lp.coeFn_smul c (decomposableCLM μ hmeas hbdd f),
    decomposableCLM_coeFn hmeas hbdd f] with x h1 h2 h3
  simpa [h2, h3] using h1

theorem decomposableCLM_add {B₁ B₂ : X → (K₁ →L[ℂ] K₂)} {M₁ M₂ : ℝ}
    (h₁ : IsStronglyMeasurableFamily μ B₁) (hb₁ : IsEssBoundedFamily μ B₁ M₁)
    (h₂ : IsStronglyMeasurableFamily μ B₂) (hb₂ : IsEssBoundedFamily μ B₂ M₂) :
    decomposableCLM μ (B := fun x => B₁ x + B₂ x) (M := M₁ + M₂)
      (fun v => (h₁ v).add (h₂ v))
      ⟨add_nonneg hb₁.1 hb₂.1, hb₁.2.mp (hb₂.2.mono fun _ hx₂ hx₁ =>
        (norm_add_le _ _).trans (add_le_add hx₁ hx₂))⟩ =
      decomposableCLM μ h₁ hb₁ + decomposableCLM μ h₂ hb₂ := by
  ext1 f
  apply Lp.ext
  filter_upwards [decomposableCLM_coeFn (μ := μ) (B := fun x => B₁ x + B₂ x) (M := M₁ + M₂)
      (fun v => (h₁ v).add (h₂ v))
      ⟨add_nonneg hb₁.1 hb₂.1, hb₁.2.mp (hb₂.2.mono fun _ hx₂ hx₁ =>
        (norm_add_le _ _).trans (add_le_add hx₁ hx₂))⟩ f,
    Lp.coeFn_add (decomposableCLM μ h₁ hb₁ f) (decomposableCLM μ h₂ hb₂ f),
    decomposableCLM_coeFn h₁ hb₁ f, decomposableCLM_coeFn h₂ hb₂ f] with _ h1 h2 h3 h4
  change ((decomposableCLM μ _ _) f) _ = (decomposableCLM μ h₁ hb₁ f + decomposableCLM μ h₂ hb₂ f) _
  rw [h1, h2, Pi.add_apply, h3, h4]
  rfl

theorem decomposableCLM_comp {B₁ : X → (K₂ →L[ℂ] K₃)} {B₂ : X → (K₁ →L[ℂ] K₂)} {M₁ M₂ : ℝ}
    (h₁ : IsStronglyMeasurableFamily μ B₁) (hb₁ : IsEssBoundedFamily μ B₁ M₁)
    (h₂ : IsStronglyMeasurableFamily μ B₂) (hb₂ : IsEssBoundedFamily μ B₂ M₂) :
    decomposableCLM μ (B := fun x => B₁ x ∘L B₂ x) (M := M₁ * M₂)
      (fun v => (aestronglyMeasurable_apply_of_strong h₁ (h₂ v)).congr
        (Eventually.of_forall fun _ => rfl))
      ⟨mul_nonneg hb₁.1 hb₂.1, hb₁.2.mp (hb₂.2.mono fun _ hx₂ hx₁ =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hx₁ hx₂ (norm_nonneg _) hb₁.1))⟩ =
      decomposableCLM μ h₁ hb₁ ∘L decomposableCLM μ h₂ hb₂ := by
  ext1 f
  apply Lp.ext
  filter_upwards [decomposableCLM_coeFn (μ := μ) (B := fun x => B₁ x ∘L B₂ x) (M := M₁ * M₂)
      (fun v => (aestronglyMeasurable_apply_of_strong h₁ (h₂ v)).congr
        (Eventually.of_forall fun _ => rfl))
      ⟨mul_nonneg hb₁.1 hb₂.1, hb₁.2.mp (hb₂.2.mono fun _ hx₂ hx₁ =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hx₁ hx₂ (norm_nonneg _) hb₁.1))⟩ f,
    decomposableCLM_coeFn h₁ hb₁ (decomposableCLM μ h₂ hb₂ f),
    decomposableCLM_coeFn h₂ hb₂ f] with _ h1 h2 h3
  change _ = (decomposableCLM μ h₁ hb₁ (decomposableCLM μ h₂ hb₂ f)) _
  rw [h1, h2, h3]
  rfl

theorem decomposableCLM_adjoint {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hB : IsStronglyMeasurableFamily μ B) (hbB : IsEssBoundedFamily μ B M)
    (hBadj : IsStronglyMeasurableFamily μ (fun x => (B x).adjoint)) :
    (decomposableCLM μ hB hbB).adjoint =
      decomposableCLM μ hBadj ⟨hbB.1, hbB.2.mono fun x hx => by
        rwa [LinearIsometryEquiv.norm_map]⟩ := by
  ext1 g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [decomposableCLM_coeFn hB hbB f,
    decomposableCLM_coeFn hBadj ⟨hbB.1, hbB.2.mono fun x hx => by
      rwa [LinearIsometryEquiv.norm_map]⟩ g] with x hfx hgx
  rw [hfx, hgx, ContinuousLinearMap.adjoint_inner_right]

theorem decomposableCLM_isSelfAdjoint {B : X → (K →L[ℂ] K)} {M : ℝ}
    (hB : IsStronglyMeasurableFamily μ B) (hbB : IsEssBoundedFamily μ B M)
    (hsa : ∀ᵐ x ∂μ, IsSelfAdjoint (B x)) :
    IsSelfAdjoint (decomposableCLM μ hB hbB) := by
  change (decomposableCLM μ hB hbB).adjoint = decomposableCLM μ hB hbB
  have hBadj : IsStronglyMeasurableFamily μ (fun x => (B x).adjoint) :=
    hB.congr_ae (hsa.mono fun x hx => hx.symm)
  rw [decomposableCLM_adjoint hB hbB hBadj]
  exact decomposableCLM_congr_ae _ _ hB hbB (hsa.mono fun x hx => hx)

theorem decomposableCLM_nonneg {B : X → (K →L[ℂ] K)} {M : ℝ}
    (hB : IsStronglyMeasurableFamily μ B) (hbB : IsEssBoundedFamily μ B M)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ B x) :
    0 ≤ decomposableCLM μ hB hbB := by
  have hsa : ∀ᵐ x ∂μ, IsSelfAdjoint (B x) := hnn.mono fun x hx => IsSelfAdjoint.of_nonneg hx
  have hTsa : IsSelfAdjoint (decomposableCLM μ hB hbB) := decomposableCLM_isSelfAdjoint hB hbB hsa
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hTsa, fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, MeasureTheory.L2.inner_def]
  have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (decomposableCLM μ hB hbB f) f
  have hre : (∫ x, ⟪(decomposableCLM μ hB hbB f) x, f x⟫_ℂ ∂μ).re =
      ∫ x, (⟪(decomposableCLM μ hB hbB f) x, f x⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint).symm
  change 0 ≤ (∫ x, ⟪(decomposableCLM μ hB hbB f) x, f x⟫_ℂ ∂μ).re
  rw [hre]
  refine integral_nonneg_of_ae ?_
  filter_upwards [decomposableCLM_coeFn hB hbB f, hnn] with x hfx hxnn
  rw [hfx]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hxnn).re_inner_nonneg_left (f x)

/-- Polynomial evaluation on a bounded self-adjoint operator equals real `cfc`. -/
private theorem cfc_polynomial_eval {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A]
    [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    {T : A} (hT : IsSelfAdjoint T) (p : ℝ[X]) :
    cfc (fun r : ℝ => p.eval r) T = Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcontP : ContinuousOn (fun r : ℝ => p.eval r) (spectrum ℝ T) := p.continuous.continuousOn
    have hcontQ : ContinuousOn (fun r : ℝ => q.eval r) (spectrum ℝ T) := q.continuous.continuousOn
    calc cfc (fun r : ℝ => (p + q).eval r) T
        = cfc (fun r : ℝ => p.eval r + q.eval r) T :=
          cfc_congr fun r _ => Polynomial.eval_add
      _ = cfc (fun r : ℝ => p.eval r) T + cfc (fun r : ℝ => q.eval r) T :=
          cfc_add T _ _ hcontP hcontQ
      _ = Polynomial.aeval T p + Polynomial.aeval T q := by rw [hp, hq]
      _ = Polynomial.aeval T (p + q) := (map_add _ p q).symm
  | monomial n a =>
    have hpow : cfc (fun r : ℝ => r ^ n) T = T ^ n := cfc_pow_id (R := ℝ) T n hT
    calc cfc (fun r : ℝ => (Polynomial.monomial n a).eval r) T
        = cfc (fun r : ℝ => a * r ^ n) T :=
          cfc_congr fun r _ => Polynomial.eval_monomial
      _ = a • cfc (fun r : ℝ => r ^ n) T :=
          cfc_const_mul a (fun r : ℝ => r ^ n) T (by fun_prop)
      _ = a • T ^ n := by rw [hpow]
      _ = Polynomial.aeval T (Polynomial.monomial n a) := by
          rw [Polynomial.aeval_monomial, Algebra.smul_def]

/-- Helper: `spectrum ℝ T ⊆ Set.Icc (-M) M` whenever `‖T‖ ≤ M`. -/
private theorem spectrum_real_subset_Icc_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {M : ℝ} (hT : ‖T‖ ≤ M) :
    spectrum ℝ T ⊆ Set.Icc (-M) M := fun r hr => by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hnorm : |r| ≤ M := by
    have hmem := spectrum.norm_le_norm_mul_of_mem hr
    rw [Real.norm_eq_abs] at hmem
    calc |r| ≤ ‖T‖ * ‖(1 : H →L[ℂ] H)‖ := hmem
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg T)
      _ = ‖T‖ := mul_one _
      _ ≤ M := hT
  exact abs_le.mp hnorm

/-- Polynomial `aeval` commutes with `decomposableCLM`. -/
private theorem decomposableCLM_aeval {B : X → (K →L[ℂ] K)} {M : ℝ}
    (hB : IsStronglyMeasurableFamily μ B) (hbB : IsEssBoundedFamily μ B M) (p : ℝ[X]) :
    ∃ (hmeas : IsStronglyMeasurableFamily μ (fun x => Polynomial.aeval (B x) p))
      (M' : ℝ) (hbdd : IsEssBoundedFamily μ (fun x => Polynomial.aeval (B x) p) M'),
      Polynomial.aeval (decomposableCLM μ hB hbB) p = decomposableCLM μ hmeas hbdd := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hp_m, Mp, hp_b, hp_eq⟩ := hp
    obtain ⟨hq_m, Mq, hq_b, hq_eq⟩ := hq
    refine ⟨fun v => ((hp_m v).add (hq_m v)).congr (Eventually.of_forall fun x => by
        simp [map_add]),
      Mp + Mq,
      ⟨add_nonneg hp_b.1 hq_b.1, hp_b.2.mp (hq_b.2.mono fun x hq_x hp_x => by
        dsimp only
        rw [map_add (Polynomial.aeval (B x)) p q]
        exact (norm_add_le _ _).trans (add_le_add hp_x hq_x))⟩, ?_⟩
    rw [map_add, hp_eq, hq_eq, ← decomposableCLM_add hp_m hp_b hq_m hq_b]
    exact (decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun x =>
      map_add (Polynomial.aeval (B x)) p q)).symm
  | monomial n a =>
    have hpow : ∀ k : ℕ, ∃ (hk_m : IsStronglyMeasurableFamily μ (fun x => (B x) ^ k))
        (hk_b : IsEssBoundedFamily μ (fun x => (B x) ^ k) (M ^ k)),
        (decomposableCLM μ hB hbB) ^ k = decomposableCLM μ hk_m hk_b := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun _ => aestronglyMeasurable_const,
          ⟨by norm_num, Eventually.of_forall fun _ =>
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩, ?_⟩
        simpa [pow_zero] using decomposableCLM_one (μ := μ) (K := K).symm
      | succ k ih =>
        obtain ⟨hk_m, hk_b, hk_eq⟩ := ih
        refine ⟨fun v => (aestronglyMeasurable_apply_of_strong hk_m (hB v)).congr
            (Eventually.of_forall fun x => by simp [pow_succ]),
          ⟨pow_nonneg hbB.1 (k + 1), hk_b.2.mp (hbB.2.mono fun x hx hxk => by
            dsimp only
            rw [pow_succ]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hxk hx (norm_nonneg _) hk_b.1))⟩, ?_⟩
        rw [pow_succ, hk_eq]
        change decomposableCLM μ hk_m hk_b ∘L decomposableCLM μ hB hbB = _
        rw [← decomposableCLM_comp hk_m hk_b hB hbB]
        exact decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun _ => rfl)
    obtain ⟨hn_m, hn_b, hn_eq⟩ := hpow n
    have haeval : ∀ T : K →L[ℂ] K, Polynomial.aeval T (Polynomial.monomial n a) = a • T ^ n :=
      fun T => by rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    have haeval_T : Polynomial.aeval (decomposableCLM μ hB hbB) (Polynomial.monomial n a) =
        a • (decomposableCLM μ hB hbB) ^ n := by
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    refine ⟨fun v => ((hn_m v).const_smul a).congr (Eventually.of_forall fun x => by
        simp [haeval]),
      |a| * M ^ n,
      ⟨mul_nonneg (abs_nonneg a) hn_b.1, hn_b.2.mono fun x hx => by
        dsimp only
        rw [haeval, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)⟩, ?_⟩
    rw [haeval_T, hn_eq, ← decomposableCLM_real_smul a hn_m hn_b]
    exact decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun x => (haeval (B x)).symm)

/-- **Continuous functional calculus commutes with direct integrals (`decomposableCLM_cfc`)**:
for any strongly measurable, essentially bounded family of self-adjoint operators `B` with
`‖B x‖ ≤ M` a.e. and any `g : ℝ → ℝ` continuous on `[-M, M]`, `x ↦ cfc g (B x)` is strongly
measurable, essentially bounded, and satisfies
`cfc g (decomposableCLM μ hB hbB) = decomposableCLM μ _ _`. -/
theorem decomposableCLM_cfc {B : X → (K →L[ℂ] K)} {M : ℝ}
    (hB : IsStronglyMeasurableFamily μ B) (hbB : IsEssBoundedFamily μ B M)
    (hsa : ∀ᵐ x ∂μ, IsSelfAdjoint (B x))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-M) M)) :
    ∃ (hmeas : IsStronglyMeasurableFamily μ (fun x => cfc g (B x)))
      (C : ℝ) (hbdd : IsEssBoundedFamily μ (fun x => cfc g (B x)) C),
      cfc g (decomposableCLM μ hB hbB) = decomposableCLM μ hmeas hbdd := by
  set T := decomposableCLM μ hB hbB
  have hTsa : IsSelfAdjoint T := decomposableCLM_isSelfAdjoint hB hbB hsa
  have hTnorm : ‖T‖ ≤ M := norm_decomposableCLM_le hB hbB
  have hTspec : spectrum ℝ T ⊆ Set.Icc (-M) M := spectrum_real_subset_Icc_of_norm_le hTnorm
  have hpoly : ∀ n : ℕ, ∃ p : ℝ[X], ∀ r ∈ Set.Icc (-M) M, |p.eval r - g r| < ((n : ℝ) + 1)⁻¹ :=
    fun n => exists_polynomial_near_of_continuousOn (-M) M g hg ((n : ℝ) + 1)⁻¹ (by positivity)
  choose p hp using hpoly
  have hC_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc (-M) M, |g r| ≤ C := by
    have hcomp : IsCompact (Set.Icc (-M) M) := isCompact_Icc
    have hne : (Set.Icc (-M) M).Nonempty := ⟨0, by linarith [hbB.1], hbB.1⟩
    obtain ⟨r₀, hr₀, hmax⟩ := hcomp.exists_isMaxOn hne hg.norm
    refine ⟨‖g r₀‖, norm_nonneg _, fun r hr => ?_⟩
    simpa [Real.norm_eq_abs] using hmax hr
  obtain ⟨C, hC0, hC⟩ := hC_ex
  have hBspec_ae : ∀ᵐ x ∂μ, spectrum ℝ (B x) ⊆ Set.Icc (-M) M :=
    hbB.2.mono fun _ hx => spectrum_real_subset_Icc_of_norm_le hx
  have herr_ae : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ‖Polynomial.aeval (B x) (p n) - cfc g (B x)‖ ≤ ((n : ℝ) + 1)⁻¹ := fun n => by
    filter_upwards [hsa, hBspec_ae] with x hx_sa hx_spec
    rw [← cfc_polynomial_eval hx_sa (p n),
      ← cfc_sub (fun r => (p n).eval r) g (B x) (p n).continuous.continuousOn (hg.mono hx_spec)]
    exact norm_cfc_le (by positivity) fun r hr => by
      rw [Real.norm_eq_abs]; exact (hp n r (hx_spec hr)).le
  have hmeas : IsStronglyMeasurableFamily μ (fun x => cfc g (B x)) := by
    intro v
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x => Polynomial.aeval (B x) (p n) v) μ :=
      fun n => (decomposableCLM_aeval hB hbB (p n)).choose v
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Polynomial.aeval (B x) (p n) v) atTop
        (nhds (cfc g (B x) v)) := by
      have hall : ∀ᵐ x ∂μ, ∀ n : ℕ,
          ‖Polynomial.aeval (B x) (p n) - cfc g (B x)‖ ≤ ((n : ℝ) + 1)⁻¹ :=
        ae_all_iff.mpr herr_ae
      filter_upwards [hall] with x hx
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      calc ‖(Polynomial.aeval (B x) (p n) - cfc g (B x)) v‖
          ≤ ‖Polynomial.aeval (B x) (p n) - cfc g (B x)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ ≤ ((n : ℝ) + 1)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right (hx n) (norm_nonneg v)
        _ < ε := by
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [inv_mul_eq_div, div_lt_iff₀ hpos]
            have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h1 : ‖v‖ < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
            nlinarith
    exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas hlim
  have hbdd : IsEssBoundedFamily μ (fun x => cfc g (B x)) C := by
    refine ⟨hC0, ?_⟩
    filter_upwards [hsa, hBspec_ae] with x _ hx_spec
    exact norm_cfc_le hC0 fun r hr => by rw [Real.norm_eq_abs]; exact hC r (hx_spec hr)
  refine ⟨hmeas, C, hbdd, ?_⟩
  set S := decomposableCLM μ hmeas hbdd
  have hdiff_le : ∀ n : ℕ, ‖cfc g T - S‖ ≤ 2 * ((n : ℝ) + 1)⁻¹ := fun n => by
    obtain ⟨hpn_m, Mpn, hpn_b, hpn_eq⟩ := decomposableCLM_aeval hB hbB (p n)
    have h1 : ‖cfc g T - Polynomial.aeval T (p n)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [← cfc_polynomial_eval hTsa (p n),
        ← cfc_sub g (fun r => (p n).eval r) T (hg.mono hTspec) (p n).continuous.continuousOn]
      exact norm_cfc_le (by positivity) fun r hr => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp n r (hTspec hr)).le
    have h2 : ‖Polynomial.aeval T (p n) - S‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      have hsub_m : IsStronglyMeasurableFamily μ
          (fun x => Polynomial.aeval (B x) (p n) - cfc g (B x)) :=
        fun v => ((hpn_m v).sub (hmeas v)).congr (Eventually.of_forall fun _ => rfl)
      have hsub_b : IsEssBoundedFamily μ
          (fun x => Polynomial.aeval (B x) (p n) - cfc g (B x)) ((n : ℝ) + 1)⁻¹ :=
        ⟨by positivity, herr_ae n⟩
      have hsub_eq : Polynomial.aeval T (p n) - S = decomposableCLM μ hsub_m hsub_b := by
        ext1 f
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (Polynomial.aeval T (p n) f) (S f),
          hpn_eq ▸ decomposableCLM_coeFn hpn_m hpn_b f,
          decomposableCLM_coeFn hmeas hbdd f,
          decomposableCLM_coeFn hsub_m hsub_b f] with x h1' h2' h3' h4'
        change (Polynomial.aeval T (p n) f - S f) x = _
        rw [h1', Pi.sub_apply, h2', h3', h4']
        rfl
      rw [hsub_eq]
      exact norm_decomposableCLM_le hsub_m hsub_b
    calc ‖cfc g T - S‖
        = ‖(cfc g T - Polynomial.aeval T (p n)) + (Polynomial.aeval T (p n) - S)‖ := by
          congr 1; abel
      _ ≤ ‖cfc g T - Polynomial.aeval T (p n)‖ + ‖Polynomial.aeval T (p n) - S‖ :=
          norm_add_le _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ := add_le_add h1 h2
      _ = 2 * ((n : ℝ) + 1)⁻¹ := by ring
  have hzero : ‖cfc g T - S‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖cfc g T - S‖)
    have hle := hdiff_le N
    have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 2 < ‖cfc g T - S‖ * (N : ℝ) := (div_lt_iff₀ hpos).mp hN |>.trans_eq (mul_comm _ _)
    have h2 : ‖cfc g T - S‖ * ((N : ℝ) + 1) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hle hposN.le
      rwa [mul_assoc, inv_mul_cancel₀ hposN.ne', mul_one] at this
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Strong convergence of uniformly bounded decomposable operators from fiberwise a.e. strong
convergence, with no separability hypothesis on `K₁`. -/
theorem tendsto_decomposableCLM_strong_of_ae {B_seq : ℕ → X → (K₁ →L[ℂ] K₂)}
    {B : X → (K₁ →L[ℂ] K₂)} {M : ℝ}
    (hmeas_n : ∀ n, IsStronglyMeasurableFamily μ (B_seq n))
    (hbdd_n : ∀ n, IsEssBoundedFamily μ (B_seq n) M)
    (hmeas : IsStronglyMeasurableFamily μ B)
    (hbdd : IsEssBoundedFamily μ B M)
    (htend : ∀ v : K₁, ∀ᵐ x ∂μ, Tendsto (fun n => B_seq n x v) atTop (nhds (B x v))) :
    ∀ f : DirectIntegral μ K₁,
      Tendsto (fun n => decomposableCLM μ (hmeas_n n) (hbdd_n n) f) atTop
        (nhds (decomposableCLM μ hmeas hbdd f)) := by
  set Tn : ℕ → DirectIntegral μ K₁ →L[ℂ] DirectIntegral μ K₂ :=
    fun n => decomposableCLM μ (hmeas_n n) (hbdd_n n)
  set T : DirectIntegral μ K₁ →L[ℂ] DirectIntegral μ K₂ := decomposableCLM μ hmeas hbdd
  have hsimple : ∀ s : Lp.simpleFunc K₁ 2 μ,
      Tendsto (fun n => Tn n (s : DirectIntegral μ K₁)) atTop (nhds (T (s : DirectIntegral μ K₁))) := by
    intro s
    let sf : SimpleFunc X K₁ := Lp.simpleFunc.toSimpleFunc s
    have hsf_eq : ((s : DirectIntegral μ K₁) : X → K₁) =ᵐ[μ] sf :=
      (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
    have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => ‖B_seq n x (sf x) - B x (sf x)‖ ^ 2) atTop (nhds 0) := by
      have hfin : ∀ᵐ x ∂μ, ∀ v ∈ sf.range, Tendsto (fun n => B_seq n x v) atTop (nhds (B x v)) :=
        (ae_ball_iff sf.range.countable_toSet).mpr fun v _ => htend v
      filter_upwards [hfin] with x hx
      have hlim := hx (sf x) (sf.mem_range_self x)
      have hsub : Tendsto (fun n => B_seq n x (sf x) - B x (sf x)) atTop (nhds 0) := by
        simpa [sub_self] using hlim.sub (tendsto_const_nhds (x := B x (sf x)))
      simpa using hsub.norm.pow 2
    have hsq_tend : Tendsto (fun n => ‖Tn n (s : DirectIntegral μ K₁) - T (s : DirectIntegral μ K₁)‖ ^ 2)
        atTop (nhds 0) := by
      have heq : ∀ n, ‖Tn n (s : DirectIntegral μ K₁) - T (s : DirectIntegral μ K₁)‖ ^ 2 =
          ∫ x, ‖B_seq n x (sf x) - B x (sf x)‖ ^ 2 ∂μ := fun n => by
        rw [DirectIntegral.norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Tn n s) (T s),
          decomposableCLM_coeFn (hmeas_n n) (hbdd_n n) s,
          decomposableCLM_coeFn hmeas hbdd s, hsf_eq] with x h1 h2 h3 h4
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3, h4]
      simp_rw [heq]
      have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence
        (fun x => (2 * M) ^ 2 * ‖((s : DirectIntegral μ K₁) : X → K₁) x‖ ^ 2)
        (fun n => ?_) ((DirectIntegral.integrable_norm_sq (s : DirectIntegral μ K₁)).const_mul _)
        (fun n => ?_) hpt
      · exact (((aestronglyMeasurable_apply_of_strong (hmeas_n n) sf.aestronglyMeasurable).sub
          (aestronglyMeasurable_apply_of_strong hmeas sf.aestronglyMeasurable)).norm.aemeasurable.pow_const
          2).aestronglyMeasurable
      · filter_upwards [(hbdd_n n).2, hbdd.2, hsf_eq] with x hBn hBx h4
        rw [Real.norm_of_nonneg (sq_nonneg _), ← h4]
        have hle : ‖B_seq n x ((s : DirectIntegral μ K₁) x) - B x ((s : DirectIntegral μ K₁) x)‖ ≤
            (2 * M) * ‖((s : DirectIntegral μ K₁) : X → K₁) x‖ := by
          calc ‖B_seq n x _ - B x _‖
              ≤ ‖B_seq n x _‖ + ‖B x _‖ := norm_sub_le _ _
            _ ≤ ‖B_seq n x‖ * ‖_‖ + ‖B x‖ * ‖_‖ :=
                add_le_add ((B_seq n x).le_opNorm _) ((B x).le_opNorm _)
            _ ≤ M * ‖_‖ + M * ‖_‖ :=
                add_le_add (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hBx (norm_nonneg _))
            _ = (2 * M) * ‖_‖ := by ring
        calc ‖B_seq n x _ - B x _‖ ^ 2 ≤ ((2 * M) * ‖_‖) ^ 2 := by gcongr
          _ = (2 * M) ^ 2 * ‖_‖ ^ 2 := mul_pow _ _ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun n => Real.sqrt (‖Tn n (s : DirectIntegral μ K₁) - T (s : DirectIntegral μ K₁)‖ ^ 2))
        atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      simpa [Function.comp_def, Real.sqrt_zero] using h1
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : Dense (Lp.simpleFunc K₁ 2 μ : Set (DirectIntegral μ K₁)) :=
    Lp.simpleFunc.dense ENNReal.ofNat_ne_top
  obtain ⟨g, hg_ball, hg_mem⟩ := Metric.dense_iff.mp hdense f (ε / (3 * (M + 1))) (by
    have := hbdd.1; positivity)
  have hdist : ‖g - f‖ < ε / (3 * (M + 1)) := by rwa [Metric.mem_ball, dist_eq_norm] at hg_ball
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsimple ⟨g, hg_mem⟩) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  change ‖Tn n f - T f‖ < ε
  have hfg_norm : ‖f - g‖ = ‖g - f‖ := norm_sub_rev f g
  have h1 : ‖Tn n (f - g)‖ ≤ M * ‖g - f‖ := by
    rw [← hfg_norm]
    exact (Tn n).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (norm_decomposableCLM_le _ _) (norm_nonneg _))
  have h2 : ‖T (g - f)‖ ≤ M * ‖g - f‖ :=
    T.le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (norm_decomposableCLM_le _ _) (norm_nonneg _))
  have h3 : ‖Tn n g - T g‖ < ε / 3 := by simpa [dist_eq_norm] using hN n hn
  have htri : ‖Tn n f - T f‖ ≤ ‖Tn n (f - g)‖ + ‖Tn n g - T g‖ + ‖T (g - f)‖ := by
    have heq : Tn n f - T f = Tn n (f - g) + (Tn n g - T g) + T (g - f) := by
      simp only [map_sub]; abel
    rw [heq]
    linarith [norm_add_le (Tn n (f - g) + (Tn n g - T g)) (T (g - f)),
      norm_add_le (Tn n (f - g)) (Tn n g - T g)]
  have hMlt : M * ‖g - f‖ < ε / 3 := by
    have hM1 : 0 < M + 1 := by linarith [hbdd.1]
    calc M * ‖g - f‖ ≤ (M + 1) * ‖g - f‖ := by nlinarith [norm_nonneg (g - f)]
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hdist hM1
      _ = ε / 3 := by field_simp
  linarith

/-- Pointwise a.e. nonnegativity of fiber operators from nonnegativity of `decomposableCLM`. -/
theorem fiber_inner_nonneg_of_decomposableCLM_nonneg [SigmaFinite μ]
    {B : X → (K →L[ℂ] K)} {M : ℝ}
    (hB : IsStronglyMeasurableFamily μ B) (hbB : IsEssBoundedFamily μ B M)
    (hnn : 0 ≤ decomposableCLM μ hB hbB) (v : K) :
    ∀ᵐ x ∂μ, 0 ≤ (⟪v, B x v⟫_ℂ).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hnn
  have hmeas_fn : AEStronglyMeasurable (fun x => (⟪v, B x v⟫_ℂ).re) μ :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.inner (hB v))
  refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite (fun s hs hμs => ?_) fun s hs hμs => ?_
  · refine IntegrableOn.of_bound (measure_lt_top_of_subset Set.Subset.rfl hμs.ne)
      hmeas_fn.restrict (M * ‖v‖ ^ 2) ?_
    filter_upwards [ae_restrict_of_ae hbB.2] with x hx
    rw [Real.norm_eq_abs]
    calc |(⟪v, B x v⟫_ℂ).re| ≤ ‖⟪v, B x v⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖B x v‖ := norm_inner_le_norm v (B x v)
      _ ≤ ‖v‖ * (‖B x‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((B x).le_opNorm v) (norm_nonneg v)
      _ ≤ ‖v‖ * (M * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg v)) (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 := by ring
  · let f : DirectIntegral μ K := indicatorConstLp 2 hs hμs.ne v
    have h0 : 0 ≤ (⟪f, decomposableCLM μ hB hbB f⟫_ℂ).re := hpos.re_inner_nonneg_right f
    have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f (decomposableCLM μ hB hbB f)
    have heq : (⟪f, decomposableCLM μ hB hbB f⟫_ℂ).re = ∫ x in s, (⟪v, B x v⟫_ℂ).re ∂μ := by
      rw [MeasureTheory.L2.inner_def,
        show (∫ x, ⟪f x, (decomposableCLM μ hB hbB f) x⟫_ℂ ∂μ).re =
          ∫ x, (⟪f x, (decomposableCLM μ hB hbB f) x⟫_ℂ).re ∂μ from
            (Complex.reCLM.integral_comp_comm hint).symm,
        ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := s) (hs := hs) (hμs := hμs.ne)
        (c := v), decomposableCLM_coeFn hB hbB f] with x hf1 hf2
      by_cases hxs : x ∈ s
      · simp [f, hf1, hf2, hxs]
      · simp [f, hf1, hf2, hxs]
    rwa [← heq]

/-- Decomposable unitary equivalence `∫^⊕ U(x) dμ : DirectIntegral μ K₁ ≃ₗᵢ[ℂ] DirectIntegral μ K₂`
from a strongly measurable family of fiber unitaries `U` whose inverses are also strongly
measurable. -/
def decomposableUnitary (μ : Measure X) (U : X → (K₁ ≃ₗᵢ[ℂ] K₂))
    (hU : IsStronglyMeasurableFamily μ (fun x => (U x).toLinearIsometry.toContinuousLinearMap))
    (hUinv : IsStronglyMeasurableFamily μ (fun x => (U x).symm.toLinearIsometry.toContinuousLinearMap)) :
    DirectIntegral μ K₁ ≃ₗᵢ[ℂ] DirectIntegral μ K₂ := by
  have hbU : IsEssBoundedFamily μ (fun x => (U x).toLinearIsometry.toContinuousLinearMap) 1 :=
    ⟨zero_le_one, Eventually.of_forall fun x =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩
  have hbUinv : IsEssBoundedFamily μ (fun x => (U x).symm.toLinearIsometry.toContinuousLinearMap) 1 :=
    ⟨zero_le_one, Eventually.of_forall fun x =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩
  let F := decomposableCLM μ hU hbU
  let G := decomposableCLM μ hUinv hbUinv
  have hGF : G ∘L F = 1 := by
    rw [← decomposableCLM_comp hUinv hbUinv hU hbU]
    calc decomposableCLM μ _ _ = decomposableCLM μ (B := fun _ : X => (1 : K₁ →L[ℂ] K₁)) (M := 1)
          (fun _ => aestronglyMeasurable_const)
          ⟨zero_le_one, Eventually.of_forall fun _ =>
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩ :=
          decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun x => by
            ext v; simp)
      _ = 1 := decomposableCLM_one
  have hFG : F ∘L G = 1 := by
    rw [← decomposableCLM_comp hU hbU hUinv hbUinv]
    calc decomposableCLM μ _ _ = decomposableCLM μ (B := fun _ : X => (1 : K₂ →L[ℂ] K₂)) (M := 1)
          (fun _ => aestronglyMeasurable_const)
          ⟨zero_le_one, Eventually.of_forall fun _ =>
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩ :=
          decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun x => by
            ext v; simp)
      _ = 1 := decomposableCLM_one
  exact
    { toLinearEquiv :=
        { toFun := F
          map_add' := F.map_add
          map_smul' := F.map_smul
          invFun := G
          left_inv := fun f => by
            have := congrArg (fun L : DirectIntegral μ K₁ →L[ℂ] DirectIntegral μ K₁ => L f) hGF
            simpa using this
          right_inv := fun g => by
            have := congrArg (fun L : DirectIntegral μ K₂ →L[ℂ] DirectIntegral μ K₂ => L g) hFG
            simpa using this }
      norm_map' := fun f => by
        have hsq : ‖F f‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [DirectIntegral.norm_sq_eq_integral (F f), DirectIntegral.norm_sq_eq_integral f]
          refine integral_congr_ae ?_
          filter_upwards [decomposableCLM_coeFn hU hbU f] with x hx
          rw [hx]
          simp
        change ‖F f‖ = ‖f‖
        nlinarith [norm_nonneg (F f), norm_nonneg f] }

theorem decomposableUnitary_coeFn (U : X → (K₁ ≃ₗᵢ[ℂ] K₂))
    (hU : IsStronglyMeasurableFamily μ (fun x => (U x).toLinearIsometry.toContinuousLinearMap))
    (hUinv : IsStronglyMeasurableFamily μ (fun x => (U x).symm.toLinearIsometry.toContinuousLinearMap))
    (f : DirectIntegral μ K₁) :
    ((decomposableUnitary μ U hU hUinv f : DirectIntegral μ K₂) : X → K₂) =ᵐ[μ]
      fun x => U x (f x) :=
  decomposableCLM_coeFn hU ⟨zero_le_one, Eventually.of_forall fun _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩ f

theorem decomposableUnitary_symm_coeFn (U : X → (K₁ ≃ₗᵢ[ℂ] K₂))
    (hU : IsStronglyMeasurableFamily μ (fun x => (U x).toLinearIsometry.toContinuousLinearMap))
    (hUinv : IsStronglyMeasurableFamily μ (fun x => (U x).symm.toLinearIsometry.toContinuousLinearMap))
    (g : DirectIntegral μ K₂) :
    (((decomposableUnitary μ U hU hUinv).symm g : DirectIntegral μ K₁) : X → K₁) =ᵐ[μ]
      fun x => (U x).symm (g x) :=
  decomposableCLM_coeFn hUinv ⟨zero_le_one, Eventually.of_forall fun _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩ g

end DecomposableCLM

/-! ### Measurable Families of Unbounded Self-Adjoint Operators & `directIntegralOp` -/

section DirectIntegralOp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {K K₁ K₂ : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- A family `A : X → SelfAdjointOperator K` is measurable with respect to `μ` if both
resolvent families `x ↦ (A x - i)⁻¹` and `x ↦ (A x + i)⁻¹` are strongly measurable. -/
def IsMeasurableOperatorFamily (μ : Measure X) (A : X → SelfAdjointOperator K) : Prop :=
  IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap Complex.I) ∧
  IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap (-Complex.I))

/-- Resolvent at `z` (`z.im ≠ 0`) expressed as real + imaginary `cfc` of a real resolvent `R(a)`. -/
private theorem resolvent_of_real_resolvent_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    {m a : ℝ} (hm : T.toPMap.IsSemiboundedBelow m) (ha : a < m) {z : ℂ} (hz : z.im ≠ 0) :
    let R := resolvent T.toPMap (a : ℂ)
    let u := z.re - a
    let v := z.im
    resolvent T.toPMap z =
      cfc (fun r : ℝ => r * (1 - u * r) / ((1 - u * r) ^ 2 + (v * r) ^ 2)) R +
      Complex.I • cfc (fun r : ℝ => (v * r ^ 2) / ((1 - u * r) ^ 2 + (v * r) ^ 2)) R := by
  intro R u v
  have hres_a : (a : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hm ha).1
  have hres_z : z ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint hz).1
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint hres_a
  have hden_pos : ∀ r : ℝ, 0 < (1 - u * r) ^ 2 + (v * r) ^ 2 := fun r => by
    by_cases hr : r = 0
    · subst hr; norm_num
    · have : 0 < (v * r) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hz hr)
      linarith [sq_nonneg (1 - u * r)]
  let f1 : ℝ → ℝ := fun r => r * (1 - u * r) / ((1 - u * r) ^ 2 + (v * r) ^ 2)
  let f2 : ℝ → ℝ := fun r => (v * r ^ 2) / ((1 - u * r) ^ 2 + (v * r) ^ 2)
  have hf1_cont : Continuous f1 :=
    (by fun_prop : Continuous fun r : ℝ => r * (1 - u * r)).div (by fun_prop)
      fun r => (hden_pos r).ne'
  have hf2_cont : Continuous f2 :=
    (by fun_prop : Continuous fun r : ℝ => v * r ^ 2).div (by fun_prop)
      fun r => (hden_pos r).ne'
  let P1 : H →L[ℂ] H := cfc f1 R
  let P2 : H →L[ℂ] H := cfc f2 R
  let Q : H →L[ℂ] H := P1 + Complex.I • P2
  have hz_eq : z - (a : ℂ) = (u : ℂ) + Complex.I * (v : ℂ) := by
    apply Complex.ext <;> simp [u, v]
  have huR : (u : ℂ) • R = cfc (fun r : ℝ => u * r) R := by
    calc (u : ℂ) • R = u • R := Complex.coe_smul u R
      _ = u • cfc id R := by rw [cfc_id ℝ R]
      _ = cfc (fun r : ℝ => u * id r) R := (cfc_const_mul u id R continuousOn_id).symm
      _ = cfc (fun r : ℝ => u * r) R := rfl
  have h1uR : (1 : H →L[ℂ] H) - (u : ℂ) • R = cfc (fun r : ℝ => 1 - u * r) R := by
    rw [huR, ← cfc_const_one ℝ R, ← cfc_sub (fun _ => (1 : ℝ)) (fun r => u * r) R
      continuousOn_const (by fun_prop)]
  have hvR : (v : ℂ) • R = cfc (fun r : ℝ => v * r) R := by
    calc (v : ℂ) • R = v • R := Complex.coe_smul v R
      _ = v • cfc id R := by rw [cfc_id ℝ R]
      _ = cfc (fun r : ℝ => v * id r) R := (cfc_const_mul v id R continuousOn_id).symm
      _ = cfc (fun r : ℝ => v * r) R := rfl
  have hre_id : cfc (fun r : ℝ => 1 - u * r) R * P1 + cfc (fun r : ℝ => v * r) R * P2 = R := by
    rw [← cfc_mul _ _ R (by fun_prop) hf1_cont.continuousOn,
      ← cfc_mul _ _ R (by fun_prop) hf2_cont.continuousOn,
      ← cfc_add R _ _ (by fun_prop) (by fun_prop)]
    calc cfc (fun r => (1 - u * r) * f1 r + v * r * f2 r) R
        = cfc id R := cfc_congr fun r _ => by
            dsimp only [f1, f2, id]
            have hd := (hden_pos r).ne'
            rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]
            ring
      _ = R := cfc_id ℝ R
  have him_id : cfc (fun r : ℝ => 1 - u * r) R * P2 - cfc (fun r : ℝ => v * r) R * P1 = 0 := by
    rw [← cfc_mul _ _ R (by fun_prop) hf2_cont.continuousOn,
      ← cfc_mul _ _ R (by fun_prop) hf1_cont.continuousOn,
      ← cfc_sub _ _ R (by fun_prop) (by fun_prop)]
    calc cfc (fun r => (1 - u * r) * f2 r - v * r * f1 r) R
        = cfc (fun _ => (0 : ℝ)) R := cfc_congr fun r _ => by
            dsimp only [f1, f2]
            have hd := (hden_pos r).ne'
            rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hd]
            ring
      _ = 0 := cfc_const_zero ℝ R
  have hcomm1 : (1 - (z - (a : ℂ)) • R) * Q = R := by
    have hsplit : (1 : H →L[ℂ] H) - (z - (a : ℂ)) • R =
        cfc (fun r : ℝ => 1 - u * r) R - Complex.I • cfc (fun r : ℝ => v * r) R := by
      rw [hz_eq, add_smul, ← h1uR, ← hvR, mul_smul]
      abel
    rw [hsplit]
    have hmul : (cfc (fun r : ℝ => 1 - u * r) R - Complex.I • cfc (fun r : ℝ => v * r) R) *
        (P1 + Complex.I • P2) =
        (cfc (fun r : ℝ => 1 - u * r) R * P1 + cfc (fun r : ℝ => v * r) R * P2) +
        Complex.I • (cfc (fun r : ℝ => 1 - u * r) R * P2 - cfc (fun r : ℝ => v * r) R * P1) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
        neg_one_smul, smul_sub]
      abel
    rw [hmul, hre_id, him_id, smul_zero, add_zero]
  have hR_z_factor : resolvent T.toPMap z * (1 - (z - (a : ℂ)) • R) = R := by
    ext w
    have hRw : R w ∈ T.toPMap.domain := resolvent_mem_domain hres_a w
    have h1 := subScalar_resolvent_apply hres_a w
    have hsub : T.toPMap ⟨R w, hRw⟩ - z • R w = (1 - (z - (a : ℂ)) • R) w := by
      simp only [sub_apply, one_apply_eq_self, smul_apply, sub_smul]
      have : T.toPMap ⟨R w, hRw⟩ = w + (a : ℂ) • R w := eq_add_of_sub_eq h1
      rw [this]; abel
    change resolvent T.toPMap z ((1 - (z - (a : ℂ)) • R) w) = R w
    rw [← hsub]
    exact resolvent_subScalar_apply hres_z ⟨R w, hRw⟩
  have hmulR : resolvent T.toPMap z * R = Q * R := by
    calc resolvent T.toPMap z * R
        = resolvent T.toPMap z * ((1 - (z - (a : ℂ)) • R) * Q) := by rw [hcomm1]
      _ = (resolvent T.toPMap z * (1 - (z - (a : ℂ)) • R)) * Q := (mul_assoc _ _ _).symm
      _ = R * Q := by rw [hR_z_factor]
      _ = Q * R := by
          have h1 : R * P1 = P1 * R := by
            calc R * P1 = cfc id R * cfc f1 R := by rw [cfc_id ℝ R]
              _ = cfc (fun r => id r * f1 r) R := (cfc_mul id f1 R continuousOn_id hf1_cont.continuousOn).symm
              _ = cfc (fun r => f1 r * id r) R := cfc_congr fun r _ => mul_comm _ _
              _ = cfc f1 R * cfc id R := cfc_mul f1 id R hf1_cont.continuousOn continuousOn_id
              _ = P1 * R := by rw [cfc_id ℝ R]
          have h2 : R * P2 = P2 * R := by
            calc R * P2 = cfc id R * cfc f2 R := by rw [cfc_id ℝ R]
              _ = cfc (fun r => id r * f2 r) R := (cfc_mul id f2 R continuousOn_id hf2_cont.continuousOn).symm
              _ = cfc (fun r => f2 r * id r) R := cfc_congr fun r _ => mul_comm _ _
              _ = cfc f2 R * cfc id R := cfc_mul f2 id R hf2_cont.continuousOn continuousOn_id
              _ = P2 * R := by rw [cfc_id ℝ R]
          dsimp only [Q]
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  have hdense : Dense (Set.range R) := by
    have hrange : Set.range R = (T.toPMap.domain : Set H) := by
      have h := range_resolvent_eq_domain hres_a
      exact congrArg SetLike.coe h
    rw [hrange]
    exact T.isSelfAdjoint.dense_domain
  ext1 y
  exact congrFun (Continuous.ext_on hdense (resolvent T.toPMap z).continuous Q.continuous
    fun x ⟨w, hw⟩ => by subst hw; exact congrArg (fun L : H →L[ℂ] H => L w) hmulR) y

/-- If a family `A` is uniformly semibounded below by `m` and its real resolvent `R_x(a)` at some
`a < m` is strongly measurable, then `A` is a measurable operator family. -/
theorem isMeasurableOperatorFamily_of_resolvent_real {A : X → SelfAdjointOperator K}
    {m a : ℝ} (hm : ∀ᵐ x ∂μ, (A x).toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hRa : IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap (a : ℂ))) :
    IsMeasurableOperatorFamily μ A := by
  have hM : 0 ≤ (m - a)⁻¹ := inv_nonneg.mpr (by linarith)
  have hbRa : IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap (a : ℂ)) (m - a)⁻¹ := by
    refine ⟨hM, hm.mono fun x hx => ?_⟩
    exact (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint hx ha).2
  have hRsa : ∀ᵐ x ∂μ, IsSelfAdjoint (resolvent (A x).toPMap (a : ℂ)) :=
    hm.mono fun x hx =>
      resolvent_real_isSelfAdjoint (A x).isSelfAdjoint
        (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint hx ha).1
  have hof_z : ∀ z : ℂ, z.im ≠ 0 →
      IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap z) := fun z hz => by
    let u := z.re - a
    let v := z.im
    have hden_pos : ∀ r : ℝ, 0 < (1 - u * r) ^ 2 + (v * r) ^ 2 := fun r => by
      by_cases hr : r = 0
      · subst hr; norm_num
      · have : 0 < (v * r) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hz hr)
        linarith [sq_nonneg (1 - u * r)]
    let f1 : ℝ → ℝ := fun r => r * (1 - u * r) / ((1 - u * r) ^ 2 + (v * r) ^ 2)
    let f2 : ℝ → ℝ := fun r => (v * r ^ 2) / ((1 - u * r) ^ 2 + (v * r) ^ 2)
    have hf1 : ContinuousOn f1 (Set.Icc (-(m - a)⁻¹) (m - a)⁻¹) :=
      ((by fun_prop : Continuous fun r : ℝ => r * (1 - u * r)).div (by fun_prop)
        fun r => (hden_pos r).ne').continuousOn
    have hf2 : ContinuousOn f2 (Set.Icc (-(m - a)⁻¹) (m - a)⁻¹) :=
      ((by fun_prop : Continuous fun r : ℝ => v * r ^ 2).div (by fun_prop)
        fun r => (hden_pos r).ne').continuousOn
    obtain ⟨h1_m, _, _, _⟩ := decomposableCLM_cfc hRa hbRa hRsa hf1
    obtain ⟨h2_m, _, _, _⟩ := decomposableCLM_cfc hRa hbRa hRsa hf2
    have hsum : IsStronglyMeasurableFamily μ
        (fun x => cfc f1 (resolvent (A x).toPMap (a : ℂ)) +
          Complex.I • cfc f2 (resolvent (A x).toPMap (a : ℂ))) :=
      fun w => ((h1_m w).add ((h2_m w).const_smul Complex.I)).congr
        (Eventually.of_forall fun _ => rfl)
    refine hsum.congr_ae ?_
    filter_upwards [hm] with x hx
    exact (resolvent_of_real_resolvent_cfc (A x) hx ha hz).symm
  exact ⟨hof_z Complex.I (by simp), hof_z (-Complex.I) (by simp)⟩

/-- Domain of the direct integral operator `∫^⊕ A(x) dμ`: functions `f ∈ L²(X, μ; K)` such that
`f x ∈ D(A x)` a.e. and `x ↦ (A x) (f x)` lies in `L²(X, μ; K)`. -/
def directIntegralDomain (μ : Measure X) (A : X → SelfAdjointOperator K) :
    Submodule ℂ (DirectIntegral μ K) where
  carrier := {f : DirectIntegral μ K |
    (∀ᵐ x ∂μ, f x ∈ (A x).toPMap.domain) ∧
    MemLp (fun x => if h : f x ∈ (A x).toPMap.domain then (A x).toPMap ⟨f x, h⟩ else 0) 2 μ}
  zero_mem' := by
    refine ⟨(Lp.coeFn_zero K 2 μ).mono fun x hx => by
      simp only [Pi.zero_apply] at hx; rw [hx]; exact (A x).toPMap.domain.zero_mem, ?_⟩
    refine (MemLp.zero (p := 2) (μ := μ)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero K 2 μ] with x hx
    simp only [Pi.zero_apply] at hx
    have h0 : (0 : K) ∈ (A x).toPMap.domain := (A x).toPMap.domain.zero_mem
    simp only [hx, h0, ↓reduceDIte]
    exact ((A x).toPMap.map_zero).symm
  add_mem' := by
    rintro f g ⟨hf_dom, hf_lp⟩ ⟨hg_dom, hg_lp⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_add f g, hf_dom, hg_dom] with x hadd hf hg
      simp only [Pi.add_apply] at hadd
      rw [hadd]
      exact (A x).toPMap.domain.add_mem hf hg
    · refine (hf_lp.add hg_lp).ae_eq ?_
      filter_upwards [Lp.coeFn_add f g, hf_dom, hg_dom] with x hadd hf hg
      simp only [Pi.add_apply] at hadd ⊢
      have hfg : (f + g) x ∈ (A x).toPMap.domain := hadd ▸ (A x).toPMap.domain.add_mem hf hg
      simp only [hf, hg, hfg, ↓reduceDIte]
      have hmk : (⟨(f + g) x, hfg⟩ : (A x).toPMap.domain) = ⟨f x, hf⟩ + ⟨g x, hg⟩ :=
        Subtype.ext hadd
      rw [hmk, (A x).toPMap.map_add]
  smul_mem' := by
    rintro c f ⟨hf_dom, hf_lp⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c f, hf_dom] with x hsm hf
      simp only [Pi.smul_apply] at hsm
      rw [hsm]
      exact (A x).toPMap.domain.smul_mem c hf
    · refine (hf_lp.const_smul c).ae_eq ?_
      filter_upwards [Lp.coeFn_smul c f, hf_dom] with x hsm hf
      simp only [Pi.smul_apply] at hsm ⊢
      have hcf : (c • f) x ∈ (A x).toPMap.domain := hsm ▸ (A x).toPMap.domain.smul_mem c hf
      simp only [hf, hcf, ↓reduceDIte]
      have hmk : (⟨(c • f) x, hcf⟩ : (A x).toPMap.domain) = c • ⟨f x, hf⟩ := Subtype.ext hsm
      rw [hmk, (A x).toPMap.map_smul]

/-- Underlying unbounded linear operator `∫^⊕ A(x) dμ` on `DirectIntegral μ K`. -/
def directIntegralPMap (μ : Measure X) (A : X → SelfAdjointOperator K) :
    DirectIntegral μ K →ₗ.[ℂ] DirectIntegral μ K where
  domain := directIntegralDomain μ A
  toFun :=
    { toFun := fun f => f.2.2.toLp
        (fun x => if h : (f : DirectIntegral μ K) x ∈ (A x).toPMap.domain
          then (A x).toPMap ⟨(f : DirectIntegral μ K) x, h⟩ else 0)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(f + g).2.2.coeFn_toLp,
          Lp.coeFn_add (f.2.2.toLp _) (g.2.2.toLp _), f.2.2.coeFn_toLp, g.2.2.coeFn_toLp,
          Lp.coeFn_add (f : DirectIntegral μ K) (g : DirectIntegral μ K), f.2.1, g.2.1]
          with x h1 h2 h3 h4 h5 hfd hgd
        simp only [Pi.add_apply] at h2 h5
        have hfg : ((f : DirectIntegral μ K) + (g : DirectIntegral μ K)) x ∈ (A x).toPMap.domain :=
          h5 ▸ (A x).toPMap.domain.add_mem hfd hgd
        rw [h1, h2, h3, h4]
        change (if h : ((f : DirectIntegral μ K) + (g : DirectIntegral μ K)) x ∈ (A x).toPMap.domain
            then (A x).toPMap ⟨_, h⟩ else 0) = _
        simp only [hfd, hgd, hfg, ↓reduceDIte]
        have hmk : (⟨((f : DirectIntegral μ K) + (g : DirectIntegral μ K)) x, hfg⟩ :
            (A x).toPMap.domain) =
            ⟨(f : DirectIntegral μ K) x, hfd⟩ + ⟨(g : DirectIntegral μ K) x, hgd⟩ :=
          Subtype.ext h5
        rw [hmk, (A x).toPMap.map_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(c • f).2.2.coeFn_toLp,
          Lp.coeFn_smul c (f.2.2.toLp _), f.2.2.coeFn_toLp,
          Lp.coeFn_smul c (f : DirectIntegral μ K), f.2.1] with x h1 h2 h3 h4 hfd
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        have hcf : (c • (f : DirectIntegral μ K)) x ∈ (A x).toPMap.domain :=
          h4 ▸ (A x).toPMap.domain.smul_mem c hfd
        rw [h1, h2, h3]
        change (if h : (c • (f : DirectIntegral μ K)) x ∈ (A x).toPMap.domain
            then (A x).toPMap ⟨_, h⟩ else 0) = _
        simp only [hfd, hcf, ↓reduceDIte]
        have hmk : (⟨(c • (f : DirectIntegral μ K)) x, hcf⟩ : (A x).toPMap.domain) =
            c • ⟨(f : DirectIntegral μ K) x, hfd⟩ := Subtype.ext h4
        rw [hmk, (A x).toPMap.map_smul] }

theorem directIntegralPMap_coeFn (A : X → SelfAdjointOperator K)
    (f : (directIntegralPMap μ A).domain) :
    ((directIntegralPMap μ A f : DirectIntegral μ K) : X → K) =ᵐ[μ]
      fun x => if h : (f : DirectIntegral μ K) x ∈ (A x).toPMap.domain
        then (A x).toPMap ⟨(f : DirectIntegral μ K) x, h⟩ else 0 :=
  f.2.2.coeFn_toLp

theorem directIntegralPMap_isSymmetric (A : X → SelfAdjointOperator K) :
    (directIntegralPMap μ A).IsSymmetric := by
  intro f g
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [directIntegralPMap_coeFn A f, directIntegralPMap_coeFn A g, f.2.1, g.2.1]
    with x hf hg hfd hgd
  rw [hf, hg]
  simp only [hfd, hgd, ↓reduceDIte]
  exact (A x).isSymmetric ⟨(f : DirectIntegral μ K) x, hfd⟩ ⟨(g : DirectIntegral μ K) x, hgd⟩

/-- Self-adjointness of `directIntegralPMap μ A` for any measurable family `A`. -/
theorem directIntegralPMap_isSelfAdjoint (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) :
    IsSelfAdjoint (directIntegralPMap μ A) := by
  have hsym := directIntegralPMap_isSymmetric (μ := μ) A
  have hbdd_pm : ∀ s : ℝ, |s| = 1 →
      IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap ((s : ℂ) * Complex.I)) 1 := fun s hs => by
    refine ⟨zero_le_one, Eventually.of_forall fun x => ?_⟩
    have him : ((s : ℂ) * Complex.I).im ≠ 0 := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact abs_ne_zero.mp (by rw [hs]; exact one_ne_zero)
    have hle := (mem_operatorResolventSet_of_im_ne_zero (A x).isSelfAdjoint him).2
    simpa [hs] using hle
  have hsurj : ∀ (z : ℂ), z.im ≠ 0 →
      IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap z) →
      IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap z) |z.im|⁻¹ →
      LinearMap.range ((directIntegralPMap μ A).subScalar z).toFun = ⊤ := by
    intro z hz hmeas hbdd
    rw [Submodule.eq_top_iff']
    intro g
    set f : DirectIntegral μ K := decomposableCLM μ hmeas hbdd g
    have hf_eq := decomposableCLM_coeFn hmeas hbdd g
    have hres : ∀ x, z ∈ operatorResolventSet (A x).toPMap := fun x =>
      (mem_operatorResolventSet_of_im_ne_zero (A x).isSelfAdjoint hz).1
    have hf_dom : ∀ᵐ x ∂μ, f x ∈ (A x).toPMap.domain :=
      hf_eq.mono fun x hx => hx ▸ resolvent_mem_domain (hres x) (g x)
    have hA_ae : (fun x => if h : f x ∈ (A x).toPMap.domain then (A x).toPMap ⟨f x, h⟩ else 0) =ᵐ[μ]
        fun x => g x + z • f x := by
      filter_upwards [hf_eq, hf_dom] with x hx hfd
      simp only [hfd, ↓reduceDIte]
      have hmk : (⟨f x, hfd⟩ : (A x).toPMap.domain) =
          ⟨resolvent (A x).toPMap z (g x), resolvent_mem_domain (hres x) (g x)⟩ := Subtype.ext hx
      rw [hmk]
      have hsub := subScalar_resolvent_apply (hres x) (g x)
      rw [eq_add_of_sub_eq hsub, hx]
    have hf_lp : MemLp (fun x => if h : f x ∈ (A x).toPMap.domain
        then (A x).toPMap ⟨f x, h⟩ else 0) 2 μ :=
      ((Lp.memLp g).add ((Lp.memLp f).const_smul z)).ae_eq hA_ae.symm
    refine ⟨⟨f, hf_dom, hf_lp⟩, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (directIntegralPMap μ A ⟨f, hf_dom, hf_lp⟩) (z • f),
      directIntegralPMap_coeFn A ⟨f, hf_dom, hf_lp⟩, Lp.coeFn_smul z f, hA_ae]
      with x h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.smul_apply] at h1 h3
    change (directIntegralPMap μ A ⟨f, hf_dom, hf_lp⟩ - z • f) x = g x
    rw [h1, h2, h3, h4]
    abel
  refine isSelfAdjoint_of_range_subScalar_pm_I hsym one_ne_zero ?_ ?_
  · have h1 : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by simp
    rw [h1]
    exact hsurj Complex.I (by simp) hA.1 (by simpa using hbdd_pm 1 (by norm_num))
  · have h1 : -(((1 : ℝ) : ℂ) * Complex.I) = -Complex.I := by simp
    rw [h1]
    exact hsurj (-Complex.I) (by simp) hA.2 (by simpa using hbdd_pm (-1) (by norm_num))

/-- The direct integral self-adjoint operator `∫^⊕_X A(x) dμ` on `DirectIntegral μ K`. -/
def directIntegralOp (μ : Measure X) (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) :
    SelfAdjointOperator (DirectIntegral μ K) where
  toPMap := directIntegralPMap μ A
  isSelfAdjoint := directIntegralPMap_isSelfAdjoint A hA

/-- General resolvent formula for `directIntegralOp`: whenever `z` lies in the resolvent set of
`A x` a.e. and `x ↦ resolvent (A x) z` is strongly measurable and essentially bounded,
`resolvent (directIntegralOp μ A hA) z = decomposableCLM (fun x => resolvent (A x) z)`. -/
theorem resolvent_directIntegralOp_of_decomposable (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) {z : ℂ} {M : ℝ}
    (hres : ∀ᵐ x ∂μ, z ∈ operatorResolventSet (A x).toPMap)
    (hmeas : IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap z))
    (hbdd : IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap z) M) :
    resolvent (directIntegralOp μ A hA).toPMap z = decomposableCLM μ hmeas hbdd := by
  set R := decomposableCLM μ hmeas hbdd
  refine resolvent_eq_of_spec (fun g => ?_) (fun f => ?_)
  · have hf_eq := decomposableCLM_coeFn hmeas hbdd g
    have hf_dom : ∀ᵐ x ∂μ, (R g) x ∈ (A x).toPMap.domain :=
      hf_eq.mp (hres.mono fun x hrx hx => hx ▸ resolvent_mem_domain hrx (g x))
    have hA_ae : (fun x => if h : (R g) x ∈ (A x).toPMap.domain
        then (A x).toPMap ⟨(R g) x, h⟩ else 0) =ᵐ[μ] fun x => g x + z • (R g) x := by
      filter_upwards [hf_eq, hf_dom, hres] with x hx hfd hrx
      simp only [hfd, ↓reduceDIte]
      have hmk : (⟨(R g) x, hfd⟩ : (A x).toPMap.domain) =
          ⟨resolvent (A x).toPMap z (g x), resolvent_mem_domain hrx (g x)⟩ := Subtype.ext hx
      rw [hmk]
      have hsub := subScalar_resolvent_apply hrx (g x)
      rw [eq_add_of_sub_eq hsub, hx]
    have hf_lp : MemLp (fun x => if h : (R g) x ∈ (A x).toPMap.domain
        then (A x).toPMap ⟨(R g) x, h⟩ else 0) 2 μ :=
      ((Lp.memLp g).add ((Lp.memLp (R g)).const_smul z)).ae_eq hA_ae.symm
    refine ⟨⟨hf_dom, hf_lp⟩, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (directIntegralPMap μ A ⟨R g, hf_dom, hf_lp⟩) (z • R g),
      directIntegralPMap_coeFn A ⟨R g, hf_dom, hf_lp⟩, Lp.coeFn_smul z (R g), hA_ae]
      with x h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.smul_apply] at h1 h3
    change (directIntegralPMap μ A ⟨R g, hf_dom, hf_lp⟩ - z • R g) x = g x
    rw [h1, h2, h3, h4]
    abel
  · apply Lp.ext
    filter_upwards [decomposableCLM_coeFn hmeas hbdd
        ((directIntegralOp μ A hA).toPMap f - z • (f : DirectIntegral μ K)),
      Lp.coeFn_sub ((directIntegralOp μ A hA).toPMap f) (z • (f : DirectIntegral μ K)),
      directIntegralPMap_coeFn A f, Lp.coeFn_smul z (f : DirectIntegral μ K), f.2.1, hres]
      with x h1 h2 h3 h4 hfd hrx
    simp only [Pi.sub_apply, Pi.smul_apply] at h2 h4
    rw [h1, h2]
    change resolvent (A x).toPMap z
      ((directIntegralPMap μ A f : DirectIntegral μ K) x - (z • (f : DirectIntegral μ K)) x) = _
    rw [h3, h4]
    simp only [hfd, ↓reduceDIte]
    exact resolvent_subScalar_apply hrx ⟨(f : DirectIntegral μ K) x, hfd⟩

theorem resolvent_directIntegralOp_I (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) :
    resolvent (directIntegralOp μ A hA).toPMap Complex.I =
      decomposableCLM μ hA.1 ⟨zero_le_one, Eventually.of_forall fun x => by
        simpa using (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I)
          (A x).isSelfAdjoint (by simp)).2⟩ :=
  resolvent_directIntegralOp_of_decomposable A hA
    (Eventually.of_forall fun x =>
      (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) (A x).isSelfAdjoint (by simp)).1)
    hA.1 _

theorem resolvent_directIntegralOp_neg_I (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) :
    resolvent (directIntegralOp μ A hA).toPMap (-Complex.I) =
      decomposableCLM μ hA.2 ⟨zero_le_one, Eventually.of_forall fun x => by
        simpa using (mem_operatorResolventSet_of_im_ne_zero (z := -Complex.I)
          (A x).isSelfAdjoint (by simp)).2⟩ :=
  resolvent_directIntegralOp_of_decomposable A hA
    (Eventually.of_forall fun x =>
      (mem_operatorResolventSet_of_im_ne_zero (z := -Complex.I) (A x).isSelfAdjoint (by simp)).1)
    hA.2 _

/-- Uniform semiboundedness below passes to the direct integral operator. -/
theorem directIntegralOp_isSemiboundedBelow (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) {m : ℝ}
    (hm : ∀ᵐ x ∂μ, (A x).toPMap.IsSemiboundedBelow m) :
    (directIntegralOp μ A hA).toPMap.IsSemiboundedBelow m := by
  refine ⟨(directIntegralOp μ A hA).isSymmetric, fun f => ?_⟩
  rw [DirectIntegral.norm_sq_eq_integral (f : DirectIntegral μ K), ← integral_const_mul,
    MeasureTheory.L2.inner_def]
  have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (f : DirectIntegral μ K)
    ((directIntegralOp μ A hA).toPMap f)
  have hre : (∫ x, ⟪(f : DirectIntegral μ K) x, ((directIntegralOp μ A hA).toPMap f) x⟫_ℂ ∂μ).re =
      ∫ x, (⟪(f : DirectIntegral μ K) x, ((directIntegralOp μ A hA).toPMap f) x⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine integral_mono_ae ((DirectIntegral.integrable_norm_sq (f : DirectIntegral μ K)).const_mul m)
    (Complex.reCLM.integrable_comp hint) ?_
  filter_upwards [directIntegralPMap_coeFn A f, f.2.1, hm] with x hfx hfd hmx
  change m * ‖(f : DirectIntegral μ K) x‖ ^ 2 ≤
    (⟪(f : DirectIntegral μ K) x, (directIntegralPMap μ A f : DirectIntegral μ K) x⟫_ℂ).re
  rw [hfx]
  simp only [hfd, ↓reduceDIte]
  exact hmx.2 ⟨(f : DirectIntegral μ K) x, hfd⟩

/-- Real resolvent of a uniformly semibounded measurable family is strongly measurable and
commutes with `directIntegralOp`. -/
theorem resolvent_directIntegralOp_real (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) {m a : ℝ}
    (hm : ∀ᵐ x ∂μ, (A x).toPMap.IsSemiboundedBelow m) (ha : a < m) :
    ∃ (hmeas : IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap (a : ℂ)))
      (hbdd : IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap (a : ℂ)) (m - a)⁻¹),
      resolvent (directIntegralOp μ A hA).toPMap (a : ℂ) = decomposableCLM μ hmeas hbdd := by
  -- Analytic continuation step along Neumann series inside the common resolvent set
  have hstep : ∀ {z₀ z₁ : ℂ} {M₀ : ℝ},
      (∀ᵐ x ∂μ, z₀ ∈ operatorResolventSet (A x).toPMap) →
      (∀ᵐ x ∂μ, z₁ ∈ operatorResolventSet (A x).toPMap) →
      IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap z₀) →
      IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap z₀) M₀ →
      ‖z₁ - z₀‖ * M₀ < 1 →
      IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap z₁) := by
    intro z₀ z₁ M₀ hrz₀ hrz₁ hm₀ hb₀ hlt
    have hpow_meas : ∀ k : ℕ, IsStronglyMeasurableFamily μ
        (fun x => (resolvent (A x).toPMap z₀) ^ (k + 1)) := by
      intro k
      induction k with
      | zero => simpa using hm₀
      | succ k ih =>
        intro v
        have hcomp := aestronglyMeasurable_apply_of_strong ih (hm₀ v)
        exact hcomp.congr (Eventually.of_forall fun x => by simp [pow_succ])
    have hsum_meas : ∀ N : ℕ, IsStronglyMeasurableFamily μ
        (fun x => ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent (A x).toPMap z₀) ^ (k + 1)) := by
      intro N v
      have heq : (fun x => (∑ k ∈ Finset.range N,
          (z₁ - z₀) ^ k • (resolvent (A x).toPMap z₀) ^ (k + 1)) v) =
          fun x => ∑ k ∈ Finset.range N,
            (z₁ - z₀) ^ k • (((resolvent (A x).toPMap z₀) ^ (k + 1)) v) := by
        ext x; simp
      rw [heq]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hpow_meas k v).const_smul _
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun N => ∑ k ∈ Finset.range N,
        (z₁ - z₀) ^ k • (resolvent (A x).toPMap z₀) ^ (k + 1)) atTop
        (nhds (resolvent (A x).toPMap z₁)) := by
      filter_upwards [hrz₀, hrz₁, hb₀.2] with x hz₀x hz₁x hbx
      set R₀ := resolvent (A x).toPMap z₀
      set R₁ := resolvent (A x).toPMap z₁
      have hres_id : R₁ - R₀ = (z₁ - z₀) • (R₀ * R₁) := by
        have h := resolvent_sub_resolvent hz₁x hz₀x
        rw [resolvent_commute hz₁x hz₀x] at h
        exact h
      have hrem : ∀ N : ℕ, R₁ - ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • R₀ ^ (k + 1) =
          (z₁ - z₀) ^ N • (R₀ ^ N * R₁) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
          calc (z₁ - z₀) ^ N • (R₀ ^ N * R₁) - (z₁ - z₀) ^ N • R₀ ^ (N + 1)
              = (z₁ - z₀) ^ N • (R₀ ^ N * (R₁ - R₀)) := by
                rw [pow_succ, mul_sub, smul_sub]
            _ = (z₁ - z₀) ^ N • (R₀ ^ N * ((z₁ - z₀) • (R₀ * R₁))) := by rw [hres_id]
            _ = (z₁ - z₀) ^ (N + 1) • (R₀ ^ (N + 1) * R₁) := by
                rw [mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hq : 0 ≤ ‖z₁ - z₀‖ * M₀ := mul_nonneg (norm_nonneg _) hb₀.1
      have hgeom : Tendsto (fun N : ℕ => (‖z₁ - z₀‖ * M₀) ^ N * ‖R₁‖) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const ‖R₁‖
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hgeom
      rw [norm_sub_rev, hrem N, norm_smul, norm_pow, mul_pow]
      have hpow_le : ‖R₀ ^ N * R₁‖ ≤ M₀ ^ N * ‖R₁‖ := by
        calc ‖R₀ ^ N * R₁‖ ≤ ‖R₀ ^ N‖ * ‖R₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M₀ ^ N * ‖R₁‖ := by
              gcongr
              induction N with
              | zero =>
                simpa using ContinuousLinearMap.opNorm_le_bound (1 : K →L[ℂ] K) zero_le_one
                  fun v => by simp
              | succ N ih =>
                rw [pow_succ, pow_succ]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul ih hbx (norm_nonneg _) (pow_nonneg hb₀.1 N))
      calc ‖z₁ - z₀‖ ^ N * ‖R₀ ^ N * R₁‖
          ≤ ‖z₁ - z₀‖ ^ N * (M₀ ^ N * ‖R₁‖) :=
            mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (norm_nonneg _) N)
        _ = ‖z₁ - z₀‖ ^ N * M₀ ^ N * ‖R₁‖ := by ring
    intro v
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun N => hsum_meas N v)
      (hlim.mono fun x hx => ((ContinuousLinearMap.apply ℂ K v).continuous.tendsto _).comp hx)
  -- Step 1: Move horizontally from `i` to `a + i` in steps of size `≤ 1/2`
  have hhoriz : ∀ (n : ℕ) (t : ℝ), |t| ≤ (n : ℝ) / 2 →
      IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap ((t : ℂ) + Complex.I)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm (by simpa using ht) (abs_nonneg t))
      subst ht0
      simpa using hA.1
    | succ n ih =>
      intro t ht
      set s : ℝ := max (-(n : ℝ) / 2) (min ((n : ℝ) / 2) t)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      have hs : |s| ≤ (n : ℝ) / 2 := by
        rw [abs_le]
        refine ⟨by rw [← neg_div]; exact le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hts : |t - s| ≤ 1 / 2 := by
        have ht_le : -(n : ℝ) / 2 - 1 / 2 ≤ t ∧ t ≤ (n : ℝ) / 2 + 1 / 2 := by
          have h1 := abs_le.mp ht
          push_cast at h1
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        rw [abs_le]
        dsimp [s]
        rcases le_total t ((n : ℝ) / 2) with h1 | h1
        · rw [min_eq_right h1]
          rcases le_total (-(n : ℝ) / 2) t with h2 | h2
          · rw [max_eq_right h2]; constructor <;> linarith
          · rw [max_eq_left h2]; constructor <;> linarith
        · rw [min_eq_left h1, max_eq_right (by linarith)]
          constructor <;> linarith
      have hstep_dist : ‖((t : ℂ) + Complex.I) - ((s : ℂ) + Complex.I)‖ * 1 < 1 := by
        rw [mul_one, show ((t : ℂ) + Complex.I) - ((s : ℂ) + Complex.I) = ((t - s : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        linarith
      refine hstep (M₀ := 1)
        (Eventually.of_forall fun x =>
          (mem_operatorResolventSet_of_im_ne_zero (z := (s : ℂ) + Complex.I)
            (A x).isSelfAdjoint (by simp)).1)
        (Eventually.of_forall fun x =>
          (mem_operatorResolventSet_of_im_ne_zero (z := (t : ℂ) + Complex.I)
            (A x).isSelfAdjoint (by simp)).1)
        (ih s hs)
        ⟨zero_le_one, Eventually.of_forall fun x => by
          simpa using (mem_operatorResolventSet_of_im_ne_zero (z := (s : ℂ) + Complex.I)
            (A x).isSelfAdjoint (by simp)).2⟩
        hstep_dist
  -- Step 2: Uniform bound `‖R(a + i y)‖ ≤ (m - a)⁻¹` on the vertical segment `y ∈ [0, 1]`
  have hbound_vert : ∀ y : ℝ, ∀ᵐ x ∂μ,
      (a : ℂ) + (y : ℂ) * Complex.I ∈ operatorResolventSet (A x).toPMap ∧
      ‖resolvent (A x).toPMap ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (m - a)⁻¹ := fun y => by
    filter_upwards [hm] with x hx
    by_cases hy : y = 0
    · subst hy
      simpa using mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint hx ha
    · have him : ((a : ℂ) + (y : ℂ) * Complex.I).im ≠ 0 := by simpa using hy
      have hres := (mem_operatorResolventSet_of_im_ne_zero (A x).isSelfAdjoint him).1
      refine ⟨hres, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (by linarith)) fun v => ?_⟩
      set u : (A x).toPMap.domain :=
        ⟨resolvent (A x).toPMap ((a : ℂ) + (y : ℂ) * Complex.I) v, resolvent_mem_domain hres v⟩
      have hsub : (A x).toPMap u - ((a : ℂ) + (y : ℂ) * Complex.I) • (u : K) = v :=
        subScalar_resolvent_apply hres v
      have hpyth := (A x).isSymmetric.norm_subScalar_sq ((a : ℂ) + (y : ℂ) * Complex.I) u
      change ‖(A x).toPMap u - ((a : ℂ) + (y : ℂ) * Complex.I) • (u : K)‖ ^ 2 =
        ‖(A x).toPMap u - ((((a : ℂ) + (y : ℂ) * Complex.I).re : ℝ) : ℂ) • (u : K)‖ ^ 2 +
          ((a : ℂ) + (y : ℂ) * Complex.I).im ^ 2 * ‖(u : K)‖ ^ 2 at hpyth
      rw [hsub] at hpyth
      have hre_ge : (m - a) * ‖(u : K)‖ ^ 2 ≤ (⟪(u : K), (A x).toPMap u - (a : ℂ) • (u : K)⟫_ℂ).re := by
        have hu_sq : (⟪(u : K), (u : K)⟫_ℂ).re = ‖(u : K)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u : K)
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hu_sq]
        linarith [hx.2 u]
      have hcs : (⟪(u : K), (A x).toPMap u - (a : ℂ) • (u : K)⟫_ℂ).re ≤
          ‖(u : K)‖ * ‖(A x).toPMap u - (a : ℂ) • (u : K)‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hlower : (m - a) * ‖(u : K)‖ ≤ ‖(A x).toPMap u - (a : ℂ) • (u : K)‖ := by
        by_cases hu0 : ‖(u : K)‖ = 0
        · rw [hu0, mul_zero]; exact norm_nonneg _
        · have hupos : 0 < ‖(u : K)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
          nlinarith
      have hnorm_a : ‖(A x).toPMap u - (a : ℂ) • (u : K)‖ ≤ ‖v‖ := by
        have hv2 : ‖(A x).toPMap u - (a : ℂ) • (u : K)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          have h1 : (((a : ℂ) + (y : ℂ) * Complex.I).re : ℂ) = (a : ℂ) := by simp
          rw [h1] at hpyth
          nlinarith [sq_nonneg (((a : ℂ) + (y : ℂ) * Complex.I).im * ‖(u : K)‖)]
        nlinarith [norm_nonneg v, norm_nonneg ((A x).toPMap u - (a : ℂ) • (u : K))]
      have hma : 0 < m - a := by linarith
      change ‖(u : K)‖ ≤ (m - a)⁻¹ * ‖v‖
      rw [inv_mul_eq_div, le_div_iff₀ hma]
      nlinarith
  have hvert : ∀ (n : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 →
      1 - y ≤ (n : ℝ) * ((m - a) / 2) →
      IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap ((a : ℂ) + (y : ℂ) * Complex.I)) := by
    intro n
    induction n with
    | zero =>
      intro y _ hy1 hle
      have hy : y = 1 := by linarith
      subst hy
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * |a|)
      have h1 := hhoriz N a (by linarith)
      simpa using h1
    | succ n ih =>
      intro y hy0 hy1 hle
      by_cases hprev : 1 - y ≤ (n : ℝ) * ((m - a) / 2)
      · exact ih y hy0 hy1 hprev
      · set y₀ : ℝ := min 1 (y + (m - a) / 2)
        have hy₀0 : 0 ≤ y₀ := le_min zero_le_one (by linarith)
        have hy₀1 : y₀ ≤ 1 := min_le_left _ _
        have hy₀_prev : 1 - y₀ ≤ (n : ℝ) * ((m - a) / 2) := by
          dsimp [y₀]
          rcases min_cases 1 (y + (m - a) / 2) with ⟨h1, _⟩ | ⟨h2, _⟩
          · rw [h1, sub_self]; exact mul_nonneg (Nat.cast_nonneg n) (by linarith)
          · rw [h2]; push_cast at hle; linarith
        have hstep_dist : ‖((a : ℂ) + (y : ℂ) * Complex.I) - ((a : ℂ) + (y₀ : ℂ) * Complex.I)‖ *
            (m - a)⁻¹ < 1 := by
          have hsub : ((a : ℂ) + (y : ℂ) * Complex.I) - ((a : ℂ) + (y₀ : ℂ) * Complex.I) =
              ((y - y₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hdiff : |y - y₀| ≤ (m - a) / 2 := by
            dsimp [y₀]
            rw [abs_of_nonpos (by linarith [le_min hy1 (by linarith : y ≤ y + (m - a) / 2)])]
            linarith [min_le_right 1 (y + (m - a) / 2)]
          have hma : 0 < m - a := by linarith
          calc |y - y₀| * (m - a)⁻¹ ≤ ((m - a) / 2) * (m - a)⁻¹ :=
                mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr hma.le)
            _ = 1 / 2 := by field_simp
            _ < 1 := by norm_num
        refine hstep (M₀ := (m - a)⁻¹)
          ((hbound_vert y₀).mono fun _ h => h.1)
          ((hbound_vert y).mono fun _ h => h.1)
          (ih y₀ hy₀0 hy₀1 hy₀_prev)
          ⟨inv_nonneg.mpr (by linarith), (hbound_vert y₀).mono fun _ h => h.2⟩
          hstep_dist
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (m - a))
  have hma : 0 < m - a := by linarith
  have hmeas_a : IsStronglyMeasurableFamily μ (fun x => resolvent (A x).toPMap (a : ℂ)) := by
    have h1 := hvert N 0 le_rfl zero_le_one (by
      have := (div_le_iff₀ hma).mp hN
      linarith)
    simpa using h1
  have hbdd_a : IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap (a : ℂ)) (m - a)⁻¹ :=
    ⟨inv_nonneg.mpr hma.le, hm.mono fun x hx =>
      (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint hx ha).2⟩
  refine ⟨hmeas_a, hbdd_a, resolvent_directIntegralOp_of_decomposable A hA
    (hm.mono fun x hx => (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint hx ha).1)
    hmeas_a hbdd_a⟩

/-- Unitary conjugation by a decomposable unitary commutes with `directIntegralOp`. -/
theorem directIntegralOp_conjUnitary (U : X → (K₁ ≃ₗᵢ[ℂ] K₂))
    (hU : IsStronglyMeasurableFamily μ (fun x => (U x).toLinearIsometry.toContinuousLinearMap))
    (hUinv : IsStronglyMeasurableFamily μ (fun x => (U x).symm.toLinearIsometry.toContinuousLinearMap))
    (A : X → SelfAdjointOperator K₁) (hA : IsMeasurableOperatorFamily μ A) :
    ∃ hconj : IsMeasurableOperatorFamily μ (fun x => (A x).conjUnitary (U x)),
      (directIntegralOp μ A hA).conjUnitary (decomposableUnitary μ U hU hUinv) =
        directIntegralOp μ (fun x => (A x).conjUnitary (U x)) hconj := by
  have hres_conj : ∀ (z : ℂ), z.im ≠ 0 →
      ∀ x, resolvent ((A x).conjUnitary (U x)).toPMap z =
        (U x).toLinearIsometry.toContinuousLinearMap ∘L resolvent (A x).toPMap z ∘L
          (U x).symm.toLinearIsometry.toContinuousLinearMap := fun z hz x =>
    resolvent_conjUnitary (U x) (A x).toPMap
      (mem_operatorResolventSet_of_im_ne_zero (A x).isSelfAdjoint hz).1
  have hconj : IsMeasurableOperatorFamily μ (fun x => (A x).conjUnitary (U x)) := by
    constructor
    · intro v
      have h1 := aestronglyMeasurable_apply_of_strong hU
        (aestronglyMeasurable_apply_of_strong hA.1 (hUinv v))
      exact h1.congr (Eventually.of_forall fun x => by
        dsimp only
        rw [hres_conj Complex.I (by simp) x]; rfl)
    · intro v
      have h1 := aestronglyMeasurable_apply_of_strong hU
        (aestronglyMeasurable_apply_of_strong hA.2 (hUinv v))
      exact h1.congr (Eventually.of_forall fun x => by
        dsimp only
        rw [hres_conj (-Complex.I) (by simp) x]; rfl)
  refine ⟨hconj, ?_⟩
  apply SelfAdjointOperator.ext
  have hI_lhs : resolvent ((directIntegralOp μ A hA).conjUnitary
      (decomposableUnitary μ U hU hUinv)).toPMap Complex.I =
      (decomposableUnitary μ U hU hUinv).toLinearIsometry.toContinuousLinearMap ∘L
        resolvent (directIntegralOp μ A hA).toPMap Complex.I ∘L
        (decomposableUnitary μ U hU hUinv).symm.toLinearIsometry.toContinuousLinearMap :=
    resolvent_conjUnitary (decomposableUnitary μ U hU hUinv) (directIntegralOp μ A hA).toPMap
      (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I)
        (directIntegralOp μ A hA).isSelfAdjoint (by simp)).1
  have hbA1 : IsEssBoundedFamily μ (fun x => resolvent (A x).toPMap Complex.I) 1 :=
    ⟨zero_le_one, Eventually.of_forall fun x => by
      simpa using (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I)
        (A x).isSelfAdjoint (by simp)).2⟩
  have hbconj1 : IsEssBoundedFamily μ
      (fun x => resolvent ((A x).conjUnitary (U x)).toPMap Complex.I) 1 :=
    ⟨zero_le_one, Eventually.of_forall fun x => by
      simpa using (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I)
        ((A x).conjUnitary (U x)).isSelfAdjoint (by simp)).2⟩
  have hI_eq : resolvent ((directIntegralOp μ A hA).conjUnitary
      (decomposableUnitary μ U hU hUinv)).toPMap Complex.I =
      resolvent (directIntegralOp μ (fun x => (A x).conjUnitary (U x)) hconj).toPMap Complex.I := by
    rw [hI_lhs, resolvent_directIntegralOp_I A hA, resolvent_directIntegralOp_I _ hconj]
    ext1 g
    apply Lp.ext
    filter_upwards [decomposableUnitary_coeFn U hU hUinv
        (decomposableCLM μ hA.1 hbA1 ((decomposableUnitary μ U hU hUinv).symm g)),
      decomposableCLM_coeFn hA.1 hbA1 ((decomposableUnitary μ U hU hUinv).symm g),
      decomposableUnitary_symm_coeFn U hU hUinv g,
      decomposableCLM_coeFn hconj.1 hbconj1 g] with x h1 h2 h3 h4
    change ((decomposableUnitary μ U hU hUinv)
      (decomposableCLM μ hA.1 hbA1 ((decomposableUnitary μ U hU hUinv).symm g))) x = _
    rw [h1, h2, h3, h4, hres_conj Complex.I (by simp) x]
    rfl
  set S := (directIntegralOp μ A hA).conjUnitary (decomposableUnitary μ U hU hUinv)
  set T := directIntegralOp μ (fun x => (A x).conjUnitary (U x)) hconj
  have hresS := (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) S.isSelfAdjoint (by simp)).1
  have hresT := (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) T.isSelfAdjoint (by simp)).1
  refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le S.isSelfAdjoint T.isSelfAdjoint ⟨?_, ?_⟩
  · intro f hf
    set w := S.toPMap ⟨f, hf⟩ - Complex.I • f
    have hfR : resolvent S.toPMap Complex.I w = f := resolvent_subScalar_apply hresS ⟨f, hf⟩
    rw [hI_eq] at hfR
    rw [← hfR]
    exact resolvent_mem_domain hresT w
  · intro x y hxy
    set w := S.toPMap x - Complex.I • (x : DirectIntegral μ K₂)
    have hxR : resolvent T.toPMap Complex.I w = (x : DirectIntegral μ K₂) := by
      rw [← hI_eq]; exact resolvent_subScalar_apply hresS x
    have hy_eq : y = ⟨resolvent T.toPMap Complex.I w, resolvent_mem_domain hresT w⟩ :=
      Subtype.ext (hxy.symm.trans hxR.symm)
    rw [hy_eq]
    have hTw := eq_add_of_sub_eq (subScalar_resolvent_apply hresT w)
    have hSw : S.toPMap x = w + Complex.I • (x : DirectIntegral μ K₂) := by dsimp [w]; abel
    rw [hSw, hTw, hxR]

/-! ### Heat Semigroup, Square Root, and Quadratic Form of Direct Integrals -/

/-- Universe-polymorphic identification `CFC.sqrt R(-1) = cfc Real.sqrt R(-1)` for `T ≥ 0`. -/
private lemma sqrtResolvent_eq_cfc_gen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (h0 : T.toPMap.IsSemiboundedBelow 0) :
    CFC.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) =
      cfc Real.sqrt (resolvent T.toPMap ((-1 : ℝ) : ℂ)) := by
  have hRsa : IsSelfAdjoint (resolvent T.toPMap ((-1 : ℝ) : ℂ)) :=
    resolvent_real_isSelfAdjoint T.isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  apply CFC.sqrt_unique (hb := cfc_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [← cfc_mul Real.sqrt Real.sqrt _ Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
  calc cfc (fun r => Real.sqrt r * Real.sqrt r) _
      = cfc id _ := cfc_congr fun r hr =>
          Real.mul_self_sqrt (spectrum_resolvent_neg_one_subset_Icc h0 hr).1
    _ = _ := cfc_id ℝ _

/-- The heat semigroup `e^{-t ∫^⊕ A(x) dμ}` equals the direct integral `∫^⊕ e^{-t A(x)} dμ`. -/
theorem expNegSemigroup_directIntegralOp (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A) {m : ℝ}
    (hm : ∀ x, (A x).toPMap.IsSemiboundedBelow m) (t : ℝ) :
    ∃ (hmeas : IsStronglyMeasurableFamily μ
        (fun x => expNegSemigroup (A x) (⟨m, hm x⟩ : (A x).toPMap.BddBelow) t))
      (C : ℝ) (hbdd : IsEssBoundedFamily μ
        (fun x => expNegSemigroup (A x) (⟨m, hm x⟩ : (A x).toPMap.BddBelow) t) C),
      expNegSemigroup (directIntegralOp μ A hA)
        (⟨m, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall hm)⟩ :
          (directIntegralOp μ A hA).toPMap.BddBelow) t =
        decomposableCLM μ hmeas hbdd := by
  by_cases ht : t ≤ 0
  · have hAx1 : ∀ x, expNegSemigroup (A x) (⟨m, hm x⟩ : (A x).toPMap.BddBelow) t = 1 :=
      fun x => by simp [expNegSemigroup, expNegSemigroupAt, ht]
    have hT1 : expNegSemigroup (directIntegralOp μ A hA)
        (⟨m, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall hm)⟩ :
          (directIntegralOp μ A hA).toPMap.BddBelow) t = 1 := by
      simp [expNegSemigroup, expNegSemigroupAt, ht]
    refine ⟨fun v => by simp_rw [hAx1]; exact aestronglyMeasurable_const, 1,
      ⟨zero_le_one, Eventually.of_forall fun x => by
        dsimp only
        rw [hAx1 x]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩, ?_⟩
    rw [hT1, ← decomposableCLM_one (μ := μ) (K := K)]
    exact decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun x => (hAx1 x).symm)
  · push Not at ht
    set a : ℝ := m - 1
    have ha : a < m := by dsimp [a]; linarith
    obtain ⟨hRa_m, hRa_b, hRa_eq⟩ :=
      resolvent_directIntegralOp_real A hA (Eventually.of_forall hm) ha
    have hRsa : ∀ᵐ x ∂μ, IsSelfAdjoint (resolvent (A x).toPMap (a : ℂ)) :=
      Eventually.of_forall fun x =>
        resolvent_real_isSelfAdjoint (A x).isSelfAdjoint
          (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint (hm x) ha).1
    have hcont : ContinuousOn (expNegFun a t) (Set.Icc (-(m - a)⁻¹) (m - a)⁻¹) := by
      have h0 : Continuous (expNegFun a t) := by
        rw [continuous_iff_continuousAt]
        intro r
        by_cases hr : 0 < r
        · have hev : expNegFun a t =ᶠ[nhds r] fun s => Real.exp (-t * (a + s⁻¹)) := by
            filter_upwards [eventually_gt_nhds hr] with s hs
            simp [expNegFun, not_le.mpr hs]
          exact (continuousAt_congr hev).mpr (by fun_prop (disch := exact hr.ne'))
        · by_cases hr0 : r < 0
          · have hev : expNegFun a t =ᶠ[nhds r] fun _ => (0 : ℝ) := by
              filter_upwards [eventually_lt_nhds hr0] with s hs
              simp [expNegFun, hs.le]
            exact (continuousAt_congr hev).mpr continuousAt_const
          · have hr_eq : r = 0 := le_antisymm (not_lt.mp hr) (not_lt.mp hr0)
            subst hr_eq
            rw [ContinuousAt, show expNegFun a t 0 = 0 by simp [expNegFun]]
            rw [Metric.tendsto_nhds]
            intro ε hε
            rw [Metric.eventually_nhds_iff]
            set δ : ℝ := (max (|a| + 1) (|Real.log ε| / t + |a| + 1))⁻¹
            have hδ : 0 < δ := by positivity
            refine ⟨δ, hδ, fun s hs => ?_⟩
            rw [Real.dist_eq, sub_zero]
            by_cases hs0 : s ≤ 0
            · simpa [expNegFun, hs0] using hε
            · push Not at hs0
              have hexp_s : expNegFun a t s = Real.exp (-t * (a + s⁻¹)) := by
                simp [expNegFun, not_le.mpr hs0]
              rw [hexp_s, abs_of_pos (Real.exp_pos _)]
              have hs_lt : s < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hs; exact hs
              have hinv : max (|a| + 1) (|Real.log ε| / t + |a| + 1) < s⁻¹ := by
                have := (inv_lt_inv₀ hδ hs0).mpr hs_lt
                rwa [inv_inv] at this
              have h2 : |Real.log ε| / t + |a| + 1 < s⁻¹ := (le_max_right _ _).trans_lt hinv
              have hle3 : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
              have hdiv3 : -Real.log ε / t ≤ |Real.log ε| / t :=
                div_le_div_of_nonneg_right hle3 ht.le
              have hle2 : -|a| ≤ a := neg_abs_le a
              have h5 : -Real.log ε / t < a + s⁻¹ := by linarith
              have h6 : -Real.log ε < (a + s⁻¹) * t := (div_lt_iff₀ ht).mp h5
              have h4 : -t * (a + s⁻¹) < Real.log ε := by linarith
              calc Real.exp (-t * (a + s⁻¹)) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr h4
                _ = ε := Real.exp_log hε
      exact h0.continuousOn
    obtain ⟨hcfc_m, C, hcfc_b, hcfc_eq⟩ := decomposableCLM_cfc hRa_m hRa_b hRsa hcont
    let hB_T : (directIntegralOp μ A hA).toPMap.BddBelow :=
      ⟨m, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall hm)⟩
    have hT_eq : expNegSemigroup (directIntegralOp μ A hA) hB_T t =
        cfc (expNegFun a t) (resolvent (directIntegralOp μ A hA).toPMap (a : ℂ)) := by
      rw [expNegSemigroup_eq_at hB_T (directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall hm)) ha t]
      simp only [expNegSemigroupAt, not_le.mpr ht, ↓reduceIte]
      exact (cfc_eq_of_algebra_eq (directIntegral_algebraReal_eq (μ := μ) (K := K))
        (expNegFun a t) (resolvent (directIntegralOp μ A hA).toPMap (a : ℂ))).symm
    have hAx_eq : ∀ x, expNegSemigroup (A x) (⟨m, hm x⟩ : (A x).toPMap.BddBelow) t =
        cfc (expNegFun a t) (resolvent (A x).toPMap (a : ℂ)) := fun x => by
      rw [expNegSemigroup_eq_at (⟨m, hm x⟩ : (A x).toPMap.BddBelow) (hm x) ha t]
      simp [expNegSemigroupAt, not_le.mpr ht]
    refine ⟨hcfc_m.congr_ae (Eventually.of_forall fun x => (hAx_eq x).symm), C,
      hcfc_b.congr_ae (Eventually.of_forall fun x => (hAx_eq x).symm), ?_⟩
    change expNegSemigroup (directIntegralOp μ A hA) hB_T t = _
    rw [hT_eq, hRa_eq, hcfc_eq]
    exact decomposableCLM_congr_ae _ _ _ _ (Eventually.of_forall fun x => (hAx_eq x).symm)

/-- Resolvent of `sqrtOp T h0` at `-1` expressed as `cfc` of `resolvent T (-1)`. -/
theorem resolvent_sqrtOp_neg_one_eq_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) :
    resolvent (sqrtOp T h0).toPMap ((-1 : ℝ) : ℂ) =
      cfc (fun r : ℝ => Real.sqrt (max 0 r) / (Real.sqrt (max 0 (1 - r)) + Real.sqrt (max 0 r)))
        (resolvent T.toPMap ((-1 : ℝ) : ℂ)) := by
  set R := resolvent T.toPMap ((-1 : ℝ) : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint T.isSelfAdjoint
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint h0 (by norm_num)).1
  have hspec : spectrum ℝ R ⊆ Set.Icc 0 1 := spectrum_resolvent_neg_one_subset_Icc h0
  have hden_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < Real.sqrt (1 - r) + Real.sqrt r := fun r ⟨hr0, hr1⟩ => by
    by_cases h : r = 0
    · subst h; norm_num
    · linarith [Real.sqrt_nonneg (1 - r), Real.sqrt_pos.mpr (lt_of_le_of_ne hr0 (Ne.symm h))]
  let g : ℝ → ℝ := fun r => Real.sqrt (max 0 r) / (Real.sqrt (max 0 (1 - r)) + Real.sqrt (max 0 r))
  set Q := cfc g R
  set S := CFC.sqrt R
  set B := cfc (fun r : ℝ => Real.sqrt (1 - r)) R
  have hS_cfc : S = cfc Real.sqrt R := sqrtResolvent_eq_cfc_gen T h0
  let hinv : ℝ → ℝ := fun r => (Real.sqrt (1 - r) + Real.sqrt r)⁻¹
  have hhinv_cont : ContinuousOn hinv (spectrum ℝ R) :=
    (Continuous.continuousOn (by fun_prop)).inv₀ fun r hr => (hden_pos r (hspec hr)).ne'
  have hQ_factor : Q = S * cfc hinv R := by
    rw [hS_cfc, ← cfc_mul Real.sqrt hinv R Real.continuous_sqrt.continuousOn hhinv_cont]
    refine cfc_congr fun r hr => ?_
    have ⟨hr0, hr1⟩ := hspec hr
    dsimp [g, hinv]
    rw [max_eq_right hr0, max_eq_right (by linarith : 0 ≤ 1 - r), div_eq_mul_inv]
  have hBS_inv : (B + S) * cfc hinv R = 1 := by
    rw [hS_cfc, ← cfc_add R _ _ (by fun_prop) Real.continuous_sqrt.continuousOn,
      ← cfc_mul _ _ R (by fun_prop) hhinv_cont]
    calc cfc (fun r => (Real.sqrt (1 - r) + Real.sqrt r) * hinv r) R
        = cfc (fun _ => (1 : ℝ)) R := cfc_congr fun r hr => mul_inv_cancel₀ (hden_pos r (hspec hr)).ne'
      _ = 1 := cfc_const_one ℝ R
  have hBS_inv' : cfc hinv R * (B + S) = 1 := by
    rw [hS_cfc, ← cfc_add R _ _ (by fun_prop) Real.continuous_sqrt.continuousOn,
      ← cfc_mul _ _ R hhinv_cont (by fun_prop)]
    calc cfc (fun r => hinv r * (Real.sqrt (1 - r) + Real.sqrt r)) R
        = cfc (fun _ => (1 : ℝ)) R := cfc_congr fun r hr => inv_mul_cancel₀ (hden_pos r (hspec hr)).ne'
      _ = 1 := cfc_const_one ℝ R
  refine resolvent_eq_of_spec (fun y => ?_) (fun x => ?_)
  · set u : H := cfc hinv R y
    have hQ_val : Q y = S u := by rw [hQ_factor]; rfl
    have hmem : Q y ∈ (sqrtOp T h0).toPMap.domain := ⟨u, hQ_val.symm⟩
    refine ⟨hmem, ?_⟩
    have hmk : (⟨Q y, hmem⟩ : (sqrtOp T h0).toPMap.domain) = ⟨S u, ⟨u, rfl⟩⟩ :=
      Subtype.ext hQ_val
    rw [hmk, sqrtOp_apply_sqrtResolvent, hQ_val]
    change B u - ((-1 : ℝ) : ℂ) • S u = y
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add]
    exact congrArg (fun L : H →L[ℂ] H => L y) hBS_inv
  · obtain ⟨u, hu⟩ := x.2
    have hmk : x = ⟨S u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    rw [hmk, sqrtOp_apply_sqrtResolvent]
    change Q (B u - ((-1 : ℝ) : ℂ) • S u) = S u
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add, hQ_factor]
    change S ((cfc hinv R * (B + S)) u) = S u
    rw [hBS_inv']
    simp

/-- The positive square root of a direct integral of nonnegative self-adjoint operators equals
the direct integral of the fiber square roots (`sqrtOp_directIntegralOp`). -/
theorem sqrtOp_directIntegralOp (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A)
    (h0 : ∀ x, (A x).toPMap.IsSemiboundedBelow 0) :
    ∃ hsqrt : IsMeasurableOperatorFamily μ (fun x => sqrtOp (A x) (h0 x)),
      sqrtOp (directIntegralOp μ A hA)
        (directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)) =
        directIntegralOp μ (fun x => sqrtOp (A x) (h0 x)) hsqrt := by
  set T := directIntegralOp μ A hA
  have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
    directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)
  obtain ⟨hR_m, hR_b, hR_eq⟩ :=
    resolvent_directIntegralOp_real A hA (Eventually.of_forall h0) (by norm_num : (-1 : ℝ) < 0)
  have hRsa : ∀ᵐ x ∂μ, IsSelfAdjoint (resolvent (A x).toPMap ((-1 : ℝ) : ℂ)) :=
    Eventually.of_forall fun x =>
      resolvent_real_isSelfAdjoint (A x).isSelfAdjoint
        (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint (h0 x) (by norm_num)).1
  have hden_pos : ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      0 < Real.sqrt (max 0 (1 - r)) + Real.sqrt (max 0 r) := fun r ⟨_, hr1⟩ => by
    by_cases hr0 : r ≤ 0
    · have : 1 ≤ 1 - r := by linarith
      have hpos : 0 < Real.sqrt (max 0 (1 - r)) :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_of_le_right this))
      linarith [Real.sqrt_nonneg (max 0 r)]
    · push Not at hr0
      have hpos : 0 < Real.sqrt (max 0 r) :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le hr0 (le_max_right _ _))
      linarith [Real.sqrt_nonneg (max 0 (1 - r))]
  let g : ℝ → ℝ := fun r => Real.sqrt (max 0 r) / (Real.sqrt (max 0 (1 - r)) + Real.sqrt (max 0 r))
  have hg_cont : ContinuousOn g (Set.Icc (-(0 - (-1 : ℝ))⁻¹) (0 - (-1 : ℝ))⁻¹) := by
    have hIcc : Set.Icc (-(0 - (-1 : ℝ))⁻¹) (0 - (-1 : ℝ))⁻¹ = Set.Icc (-1 : ℝ) 1 := by norm_num
    rw [hIcc]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => (hden_pos r hr).ne'
  obtain ⟨hg_m, _, _, _⟩ := decomposableCLM_cfc hR_m hR_b hRsa hg_cont
  have hsqrt_res_m : IsStronglyMeasurableFamily μ
      (fun x => resolvent (sqrtOp (A x) (h0 x)).toPMap ((-1 : ℝ) : ℂ)) :=
    hg_m.congr_ae (Eventually.of_forall fun x => (resolvent_sqrtOp_neg_one_eq_cfc (A x) (h0 x)).symm)
  have hsqrt_meas : IsMeasurableOperatorFamily μ (fun x => sqrtOp (A x) (h0 x)) :=
    isMeasurableOperatorFamily_of_resolvent_real
      (Eventually.of_forall fun x => sqrtOp_isSemiboundedBelow_zero (A x) (h0 x))
      (by norm_num : (-1 : ℝ) < 0) hsqrt_res_m
  refine ⟨hsqrt_meas, ?_⟩
  obtain ⟨hS_m, _, hS_b, hS_eq⟩ := decomposableCLM_cfc hR_m hR_b hRsa
    (g := Real.sqrt) Real.continuous_sqrt.continuousOn
  obtain ⟨hB_m, _, hB_b, hB_eq⟩ := decomposableCLM_cfc hR_m hR_b hRsa
    (g := fun r : ℝ => Real.sqrt (1 - r)) (by fun_prop)
  have hS_T_eq : CFC.sqrt (resolvent (directIntegralOp μ A hA).toPMap ((-1 : ℝ) : ℂ)) =
      decomposableCLM μ hS_m hS_b := by
    have h1 := sqrtResolvent_eq_cfc_gen (directIntegralOp μ A hA) hT0
    have h2 : decomposableCLM μ hS_m hS_b =
        cfc Real.sqrt (resolvent (directIntegralOp μ A hA).toPMap ((-1 : ℝ) : ℂ)) := by
      rw [hR_eq, hS_eq]
    have h3 := cfc_eq_of_algebra_eq (p := IsSelfAdjoint)
      (directIntegral_algebraReal_eq (μ := μ) (K := K))
      (cfc₁ := DirectIntegral.instIsometricCFCReal.toContinuousFunctionalCalculus)
      (cfc₂ := @IsSelfAdjoint.instContinuousFunctionalCalculus
        (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) _ _ _ _ _)
      Real.sqrt (resolvent (directIntegralOp μ A hA).toPMap ((-1 : ℝ) : ℂ))
    apply CFC.sqrt_unique (hb := by
      rw [h2]
      exact cfc_nonneg fun _ _ => Real.sqrt_nonneg _)
    rw [h2, h3, ← h1]
    exact CFC.sqrt_mul_sqrt_self _ (resolvent_real_nonneg (directIntegralOp μ A hA).isSelfAdjoint hT0 (by norm_num))
  apply SelfAdjointOperator.ext
  refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le (sqrtOp T hT0).isSelfAdjoint
    (directIntegralOp μ (fun x => sqrtOp (A x) (h0 x)) hsqrt_meas).isSelfAdjoint ⟨?_, ?_⟩
  · intro f ⟨w, hw⟩
    have hf_ae : (f : X → K) =ᵐ[μ] fun x => CFC.sqrt (resolvent (A x).toPMap ((-1 : ℝ) : ℂ)) (w x) := by
      have h1 : f = decomposableCLM μ hS_m hS_b w := by
        have hS_sq : decomposableCLM μ hS_m hS_b * decomposableCLM μ hS_m hS_b =
            resolvent (directIntegralOp μ A hA).toPMap ((-1 : ℝ) : ℂ) := by
          rw [← hS_T_eq]
          exact CFC.sqrt_mul_sqrt_self _
            (resolvent_real_nonneg (directIntegralOp μ A hA).isSelfAdjoint hT0 (by norm_num))
        have hS_nn : 0 ≤ decomposableCLM μ hS_m hS_b := by
          rw [← hS_T_eq]; exact CFC.sqrt_nonneg _
        have huniq := CFC.sqrt_unique hS_sq hS_nn
        exact hw.symm.trans (congrArg (fun L : DirectIntegral μ K →L[ℂ] DirectIntegral μ K => L w) huniq)
      filter_upwards [h1 ▸ decomposableCLM_coeFn hS_m hS_b w] with x hx
      rw [hx, sqrtResolvent_eq_cfc_gen (A x) (h0 x)]
    have hdom : ∀ᵐ x ∂μ, f x ∈ (sqrtOp (A x) (h0 x)).toPMap.domain :=
      hf_ae.mono fun x hx => ⟨w x, hx.symm⟩
    have hval_ae : (fun x => if h : f x ∈ (sqrtOp (A x) (h0 x)).toPMap.domain
        then (sqrtOp (A x) (h0 x)).toPMap ⟨f x, h⟩ else 0) =ᵐ[μ]
        (decomposableCLM μ hB_m hB_b w : X → K) := by
      filter_upwards [hf_ae, hdom, decomposableCLM_coeFn hB_m hB_b w] with x hfx hfd hBx
      simp only [hfd, ↓reduceDIte]
      have hmk : (⟨f x, hfd⟩ : (sqrtOp (A x) (h0 x)).toPMap.domain) =
          ⟨CFC.sqrt (resolvent (A x).toPMap ((-1 : ℝ) : ℂ)) (w x), ⟨w x, rfl⟩⟩ :=
        Subtype.ext hfx
      rw [hmk, sqrtOp_apply_sqrtResolvent, hBx]
    exact ⟨hdom, (Lp.memLp (decomposableCLM μ hB_m hB_b w)).ae_eq hval_ae.symm⟩
  · intro f g hfg
    obtain ⟨w, hw⟩ := f.2
    have hB_eq_cfc := cfc_eq_of_algebra_eq (p := IsSelfAdjoint)
      (directIntegral_algebraReal_eq (μ := μ) (K := K))
      (cfc₁ := DirectIntegral.instIsometricCFCReal.toContinuousFunctionalCalculus)
      (cfc₂ := @IsSelfAdjoint.instContinuousFunctionalCalculus
        (DirectIntegral μ K →L[ℂ] DirectIntegral μ K) _ _ _ _ _)
      (fun r : ℝ => Real.sqrt (1 - r)) (resolvent (directIntegralOp μ A hA).toPMap ((-1 : ℝ) : ℂ))
    have happly_f : (sqrtOp (directIntegralOp μ A hA) hT0).toPMap f =
        decomposableCLM μ hB_m hB_b w := by
      have h1 := sqrtOp_apply_sqrtResolvent (directIntegralOp μ A hA) hT0 w
      calc (sqrtOp (directIntegralOp μ A hA) hT0).toPMap f
          = _ := congrArg (sqrtOp (directIntegralOp μ A hA) hT0).toPMap (Subtype.ext hw.symm)
        _ = _ := h1
        _ = decomposableCLM μ hB_m hB_b w := by rw [← hB_eq_cfc, hR_eq, hB_eq]
    change (sqrtOp (directIntegralOp μ A hA) hT0).toPMap f = _
    rw [happly_f]
    apply Lp.ext
    have hf_ae : ((f : DirectIntegral μ K) : X → K) =ᵐ[μ]
        fun x => CFC.sqrt (resolvent (A x).toPMap ((-1 : ℝ) : ℂ)) (w x) := by
      have h1 : (f : DirectIntegral μ K) = decomposableCLM μ hS_m hS_b w := by
        have hS_sq : decomposableCLM μ hS_m hS_b * decomposableCLM μ hS_m hS_b =
            resolvent (directIntegralOp μ A hA).toPMap ((-1 : ℝ) : ℂ) := by
          rw [← hS_T_eq]
          exact CFC.sqrt_mul_sqrt_self _
            (resolvent_real_nonneg (directIntegralOp μ A hA).isSelfAdjoint hT0 (by norm_num))
        have hS_nn : 0 ≤ decomposableCLM μ hS_m hS_b := by
          rw [← hS_T_eq]; exact CFC.sqrt_nonneg _
        exact hw.symm.trans (congrArg (fun L : DirectIntegral μ K →L[ℂ] DirectIntegral μ K => L w)
          (CFC.sqrt_unique hS_sq hS_nn))
      filter_upwards [h1 ▸ decomposableCLM_coeFn hS_m hS_b w] with x hx
      rw [hx, sqrtResolvent_eq_cfc_gen (A x) (h0 x)]
    filter_upwards [decomposableCLM_coeFn hB_m hB_b w,
      directIntegralPMap_coeFn (fun x => sqrtOp (A x) (h0 x)) g, hf_ae, g.2.1]
      with x hBx hgx hfx hgd
    change (decomposableCLM μ hB_m hB_b w : DirectIntegral μ K) x =
      (directIntegralPMap μ (fun x => sqrtOp (A x) (h0 x)) g : DirectIntegral μ K) x
    rw [hBx, hgx]
    simp only [hgd, ↓reduceDIte]
    have hg_eq : (g : DirectIntegral μ K) = (f : DirectIntegral μ K) := hfg.symm
    have hgx_eq : (g : DirectIntegral μ K) x =
        CFC.sqrt (resolvent (A x).toPMap ((-1 : ℝ) : ℂ)) (w x) := by
      rw [hg_eq]; exact hfx
    have hmk' : (⟨(g : DirectIntegral μ K) x, hgd⟩ : (sqrtOp (A x) (h0 x)).toPMap.domain) =
        ⟨CFC.sqrt (resolvent (A x).toPMap ((-1 : ℝ) : ℂ)) (w x), ⟨w x, rfl⟩⟩ :=
      Subtype.ext hgx_eq
    rw [hmk', sqrtOp_apply_sqrtResolvent]

/-- Quadratic form evaluation for a direct integral of nonnegative self-adjoint operators:
for `f ∈ Q(∫^⊕ A(x) dμ)`, `f x ∈ Q(A x)` a.e. and
`q_{∫^⊕ A}(f) = ∫ x, q_{A x}(f x) ∂μ`. -/
theorem directIntegralOp_form_eval_eq_integral (A : X → SelfAdjointOperator K)
    (hA : IsMeasurableOperatorFamily μ A)
    (h0 : ∀ x, (A x).toPMap.IsSemiboundedBelow 0)
    (f : ((directIntegralOp μ A hA).form
      (⟨0, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)⟩ :
        (directIntegralOp μ A hA).toPMap.BddBelow)).domain) :
    (∀ᵐ x ∂μ, (f : DirectIntegral μ K) x ∈ ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain) ∧
    ((directIntegralOp μ A hA).form
      (⟨0, directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)⟩ :
        (directIntegralOp μ A hA).toPMap.BddBelow)).eval f =
      ∫ x, (if h : (f : DirectIntegral μ K) x ∈ ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain
        then ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).eval ⟨(f : DirectIntegral μ K) x, h⟩
        else 0) ∂μ := by
  set T := directIntegralOp μ A hA
  have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
    directIntegralOp_isSemiboundedBelow A hA (Eventually.of_forall h0)
  obtain ⟨hsqrt_meas, hsqrt_eq⟩ := sqrtOp_directIntegralOp A hA h0
  have hf_sqrt : (f : DirectIntegral μ K) ∈ (sqrtOp T hT0).toPMap.domain := by
    rw [sqrtOp_domain_eq_form_domain T hT0]; exact f.2
  have hf_di : (f : DirectIntegral μ K) ∈
      (directIntegralOp μ (fun x => sqrtOp (A x) (h0 x)) hsqrt_meas).toPMap.domain := by
    rwa [← hsqrt_eq]
  have hdom_ae : ∀ᵐ x ∂μ, (f : DirectIntegral μ K) x ∈
      ((A x).form (⟨0, h0 x⟩ : (A x).toPMap.BddBelow)).domain := by
    filter_upwards [hf_di.1] with x hx
    rwa [← sqrtOp_domain_eq_form_domain (A x) (h0 x)]
  refine ⟨hdom_ae, ?_⟩
  rw [← norm_sqrtOp_sq_eq_form_eval T hT0 ⟨(f : DirectIntegral μ K), hf_sqrt⟩]
  have happly_eq : (sqrtOp T hT0).toPMap ⟨(f : DirectIntegral μ K), hf_sqrt⟩ =
      (directIntegralOp μ (fun x => sqrtOp (A x) (h0 x)) hsqrt_meas).toPMap
        ⟨(f : DirectIntegral μ K), hf_di⟩ := by
    have hgen : ∀ (S₁ S₂ : SelfAdjointOperator (DirectIntegral μ K)) (heq : S₁ = S₂)
        (x : S₁.toPMap.domain) (y : S₂.toPMap.domain), (x : DirectIntegral μ K) = y →
        S₁.toPMap x = S₂.toPMap y := by
      rintro S₁ _ rfl x y hxy; congr 1; exact Subtype.ext hxy
    exact hgen _ _ hsqrt_eq _ _ rfl
  rw [happly_eq, DirectIntegral.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [directIntegralPMap_coeFn (fun x => sqrtOp (A x) (h0 x))
      ⟨(f : DirectIntegral μ K), hf_di⟩, hf_di.1, hdom_ae] with x hval hsd hfd
  change ‖(directIntegralPMap μ (fun x => sqrtOp (A x) (h0 x))
      ⟨(f : DirectIntegral μ K), hf_di⟩ : DirectIntegral μ K) x‖ ^ 2 = _
  rw [hval]
  simp only [hsd, hfd, ↓reduceDIte]
  exact norm_sqrtOp_sq_eq_form_eval (A x) (h0 x) ⟨(f : DirectIntegral μ K) x, hsd⟩

end DirectIntegralOp

/-! ### Spectral Bottom of Direct Integrals (`infSpectrum_directIntegral_eq_essInf`) -/

section SpectralBottom

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a positive bounded operator `0 ≤ R`, `∀ v, (⟪v, R v⟫).re ≤ c * ‖v‖²` (`c ≥ 0`) implies
`‖R‖ ≤ c`. -/
private theorem opNorm_le_of_nonneg_of_inner_re_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : 0 ≤ R) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ v : H, (⟪v, R v⟫_ℂ).re ≤ c * ‖v‖ ^ 2) :
    ‖R‖ ≤ c := by
  set S := CFC.sqrt R
  have hSsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg R)
  have hSnorm : ‖S‖ ≤ Real.sqrt c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun v => ?_
    have hsq : ‖S v‖ ^ 2 ≤ (Real.sqrt c * ‖v‖) ^ 2 := by
      have h1 : ‖S v‖ ^ 2 = (⟪v, R v⟫_ℂ).re := by
        have hself : (⟪S v, S v⟫_ℂ).re = ‖S v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S v)
        rw [← hself, ← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hSsa]
        exact congrArg (fun L : H →L[ℂ] H => (⟪v, L v⟫_ℂ).re) (CFC.sqrt_mul_sqrt_self R hR)
      rw [h1, mul_pow, Real.sq_sqrt hc]
      exact hle v
    nlinarith [norm_nonneg (S v), mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg v)]
  calc ‖R‖ = ‖S * S‖ := by rw [CFC.sqrt_mul_sqrt_self R hR]
    _ ≤ ‖S‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le S S
    _ ≤ Real.sqrt c * Real.sqrt c := mul_le_mul hSnorm hSnorm (norm_nonneg S) (Real.sqrt_nonneg c)
    _ = c := Real.mul_self_sqrt hc

/-- Lower bound: if `∀ᵐ x ∂μ, E ≤ infSpectrum (A x).toPMap`, then `E ≤ infSpectrum (∫^⊕ A dμ)`. -/
theorem infSpectrum_directIntegral_ge [SigmaFinite μ] [Nontrivial K] (hμ : μ ≠ 0)
    (A : X → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily μ A)
    {m E : ℝ} (hm : ∀ᵐ x ∂μ, (A x).toPMap.IsSemiboundedBelow m)
    (hE : ∀ᵐ x ∂μ, E ≤ infSpectrum (A x).toPMap) :
    E ≤ infSpectrum (directIntegralOp μ A hA).toPMap := by
  have : Nontrivial (DirectIntegral μ K) := DirectIntegral.nontrivial_of_sigmaFinite hμ
  have hT_E : (directIntegralOp μ A hA).toPMap.IsSemiboundedBelow E := by
    refine directIntegralOp_isSemiboundedBelow A hA ?_
    filter_upwards [hm, hE] with x hmx hEx
    exact (le_infSpectrum_iff (A x).isSelfAdjoint ⟨m, hmx⟩ E).mp hEx
  exact (le_infSpectrum_iff (directIntegralOp μ A hA).isSelfAdjoint ⟨E, hT_E⟩ E).mpr hT_E

/-- For any function `f : X → ℝ` on a nonzero measure space, `{a | ∀ᵐ x ∂μ, a ≤ f x}` is bounded
above (so `essInf f μ` satisfies `le_essInf` cleanly without extra hypotheses). -/
private theorem bddAbove_ae_le (hμ : μ ≠ 0) (f : X → ℝ) :
    BddAbove {a : ℝ | μ {x | f x < a} = 0} := by
  by_contra hnot
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, (n : ℝ) ≤ f x := fun n => by
    rw [bddAbove_def] at hnot
    push Not at hnot
    obtain ⟨a, ha, hna⟩ := hnot (n : ℝ)
    change μ {x | f x < a} = 0 at ha
    have hae : ∀ᵐ x ∂μ, a ≤ f x := by
      rw [ae_iff]; simpa only [not_le] using ha
    exact hae.mono fun x hx => hna.le.trans hx
  have hfalse : ∀ᵐ x ∂μ, False := (ae_all_iff.mpr hall).mono fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_gt (f x)
    exact not_le_of_gt hn (hx n)
  exact (ae_neBot.mpr hμ).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)

/-- **Exact Spectral Bottom Identity for Direct Integrals (`infSpectrum_directIntegral_eq_essInf`)**:
for a `σ`-finite nonzero measure `μ`, a separable nontrivial Hilbert space `K`, and a measurable
uniformly semibounded family `A : X → SelfAdjointOperator K`,
`infSpectrum (directIntegralOp μ A hA).toPMap = essInf (fun x => infSpectrum (A x).toPMap) μ`. -/
theorem infSpectrum_directIntegral_eq_essInf [SigmaFinite μ] [TopologicalSpace.SeparableSpace K]
    [Nontrivial K] (hμ : μ ≠ 0) (A : X → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily μ A)
    {m : ℝ} (hm : ∀ᵐ x ∂μ, (A x).toPMap.IsSemiboundedBelow m) :
    infSpectrum (directIntegralOp μ A hA).toPMap =
      essInf (fun x => infSpectrum (A x).toPMap) μ := by
  have : Nontrivial (DirectIntegral μ K) := DirectIntegral.nontrivial_of_sigmaFinite hμ
  set T := directIntegralOp μ A hA
  have hTm : T.toPMap.IsSemiboundedBelow m := directIntegralOp_isSemiboundedBelow A hA hm
  have hbdd_below_ae : IsBoundedUnder (· ≥ ·) (ae μ) (fun x => infSpectrum (A x).toPMap) :=
    ⟨m, hm.mono fun x hmx => (le_infSpectrum_iff (A x).isSelfAdjoint ⟨m, hmx⟩ m).mpr hmx⟩
  have hge : essInf (fun x => infSpectrum (A x).toPMap) μ ≤ infSpectrum T.toPMap :=
    infSpectrum_directIntegral_ge hμ A hA hm (ae_essInf_le hbdd_below_ae)
  have hle : infSpectrum T.toPMap ≤ essInf (fun x => infSpectrum (A x).toPMap) μ := by
    set E₀ := infSpectrum T.toPMap
    have hTE₀ : T.toPMap.IsSemiboundedBelow E₀ :=
      isSemiboundedBelow_infSpectrum T.isSelfAdjoint ⟨m, hTm⟩
    have hm_le_E₀ : m ≤ E₀ := (le_infSpectrum_iff T.isSelfAdjoint ⟨m, hTm⟩ m).mpr hTm
    set a : ℝ := m - 1
    have ha_m : a < m := by dsimp [a]; linarith
    have ha_E₀ : a < E₀ := lt_of_lt_of_le ha_m hm_le_E₀
    obtain ⟨hRa_m, hRa_b, hRa_eq⟩ := resolvent_directIntegralOp_real A hA hm ha_m
    set c : ℝ := (E₀ - a)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by linarith)
    have hRT_norm : ‖resolvent T.toPMap (a : ℂ)‖ ≤ c :=
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hTE₀ ha_E₀).2
    have hdiff_m : IsStronglyMeasurableFamily μ
        (fun x => c • (1 : K →L[ℂ] K) - resolvent (A x).toPMap (a : ℂ)) :=
      fun v => ((aestronglyMeasurable_const.const_smul c).sub (hRa_m v)).congr
        (Eventually.of_forall fun _ => rfl)
    have hdiff_b : IsEssBoundedFamily μ
        (fun x => c • (1 : K →L[ℂ] K) - resolvent (A x).toPMap (a : ℂ)) (|c| * 1 + (m - a)⁻¹) :=
      ⟨add_nonneg (mul_nonneg (abs_nonneg c) zero_le_one) hRa_b.1,
        hRa_b.2.mono fun x hx => by
          have h1 : ‖(1 : K →L[ℂ] K)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
          calc ‖c • (1 : K →L[ℂ] K) - resolvent (A x).toPMap (a : ℂ)‖
              ≤ ‖c • (1 : K →L[ℂ] K)‖ + ‖resolvent (A x).toPMap (a : ℂ)‖ := norm_sub_le _ _
            _ = |c| * ‖(1 : K →L[ℂ] K)‖ + ‖resolvent (A x).toPMap (a : ℂ)‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ |c| * 1 + (m - a)⁻¹ :=
                add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) hx⟩
    have hdiff_nn : 0 ≤ decomposableCLM μ hdiff_m hdiff_b := by
      have hdeq : decomposableCLM μ hdiff_m hdiff_b = c • 1 - resolvent T.toPMap (a : ℂ) := by
        ext1 f
        apply Lp.ext
        filter_upwards [decomposableCLM_coeFn hdiff_m hdiff_b f,
          Lp.coeFn_sub (c • f) (resolvent T.toPMap (a : ℂ) f),
          Lp.coeFn_smul c f, hRa_eq ▸ decomposableCLM_coeFn hRa_m hRa_b f] with x h1 h2 h3 h4
        change (decomposableCLM μ hdiff_m hdiff_b f) x = (c • f - resolvent T.toPMap (a : ℂ) f) x
        rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, h4]
        rfl
      rw [hdeq, ContinuousLinearMap.nonneg_iff_isPositive]
      have hRT_sa : IsSelfAdjoint (resolvent T.toPMap (a : ℂ)) :=
        resolvent_real_isSelfAdjoint T.isSelfAdjoint
          (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hTE₀ ha_E₀).1
      have hsub_sa : IsSelfAdjoint (c • (1 : DirectIntegral μ K →L[ℂ] DirectIntegral μ K) -
          resolvent T.toPMap (a : ℂ)) :=
        ((show IsSelfAdjoint c from star_trivial c).smul
          (IsSelfAdjoint.one (DirectIntegral μ K →L[ℂ] DirectIntegral μ K))).sub hRT_sa
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsub_sa, fun f => ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply, one_apply_eq_self,
        inner_sub_left]
      have hcf : c • f = (c : ℂ) • f := by
        rw [← smul_one_smul ℂ c f]; simp [Complex.real_smul]
      have hf_sq : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
      change 0 ≤ (⟪c • f, f⟫_ℂ - ⟪resolvent T.toPMap (a : ℂ) f, f⟫_ℂ).re
      rw [hcf, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hf_sq]
      have hle_re : (⟪resolvent T.toPMap (a : ℂ) f, f⟫_ℂ).re ≤ c * ‖f‖ ^ 2 := by
        calc (⟪resolvent T.toPMap (a : ℂ) f, f⟫_ℂ).re
            ≤ ‖⟪resolvent T.toPMap (a : ℂ) f, f⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖resolvent T.toPMap (a : ℂ) f‖ * ‖f‖ := norm_inner_le_norm _ _
          _ ≤ (‖resolvent T.toPMap (a : ℂ)‖ * ‖f‖) * ‖f‖ :=
              mul_le_mul_of_nonneg_right ((resolvent T.toPMap (a : ℂ)).le_opNorm f) (norm_nonneg f)
          _ ≤ (c * ‖f‖) * ‖f‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRT_norm (norm_nonneg f))
                (norm_nonneg f)
          _ = c * ‖f‖ ^ 2 := by ring
      linarith
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
    have hD_ae : ∀ᵐ x ∂μ, ∀ v ∈ D,
        (⟪v, resolvent (A x).toPMap (a : ℂ) v⟫_ℂ).re ≤ c * ‖v‖ ^ 2 := by
      refine (ae_ball_iff hD_count).mpr fun v _ => ?_
      filter_upwards [fiber_inner_nonneg_of_decomposableCLM_nonneg hdiff_m hdiff_b hdiff_nn v]
        with x hx
      have hv_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, ← Complex.coe_smul,
        inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hv_sq] at hx
      linarith
    have hE₀_ae : ∀ᵐ x ∂μ, E₀ ≤ infSpectrum (A x).toPMap := by
      filter_upwards [hm, hD_ae] with x hmx hxD
      have hRx_nn : 0 ≤ resolvent (A x).toPMap (a : ℂ) :=
        resolvent_real_nonneg (A x).isSelfAdjoint hmx ha_m
      have hall_v : ∀ v : K, (⟪v, resolvent (A x).toPMap (a : ℂ) v⟫_ℂ).re ≤ c * ‖v‖ ^ 2 := fun v => by
        have hcontL : Continuous fun w : K => (⟪w, resolvent (A x).toPMap (a : ℂ) w⟫_ℂ).re :=
          Complex.continuous_re.comp (continuous_id.inner (resolvent (A x).toPMap (a : ℂ)).continuous)
        have hcontR : Continuous fun w : K => c * ‖w‖ ^ 2 := by fun_prop
        have hclosed : IsClosed {w : K | (⟪w, resolvent (A x).toPMap (a : ℂ) w⟫_ℂ).re ≤ c * ‖w‖ ^ 2} :=
          isClosed_le hcontL hcontR
        exact (hD_dense.closure_eq ▸ hclosed.closure_subset_iff.mpr hxD) (Set.mem_univ v)
      have hRx_norm : ‖resolvent (A x).toPMap (a : ℂ)‖ ≤ c :=
        opNorm_le_of_nonneg_of_inner_re_le hRx_nn hc_pos.le hall_v
      have hRx_pos : 0 < ‖resolvent (A x).toPMap (a : ℂ)‖ :=
        resolvent_real_norm_pos (A x).isSelfAdjoint
          (mem_operatorResolventSet_of_lt_lowerBound (A x).isSelfAdjoint hmx ha_m).1
      have hinf_eq := (infSpectrum_eq_add_inv_norm_resolvent (A x).isSelfAdjoint hmx ha_m).1
      rw [hinf_eq]
      have hinv_le : c⁻¹ ≤ ‖resolvent (A x).toPMap (a : ℂ)‖⁻¹ :=
        (inv_le_inv₀ hc_pos hRx_pos).mpr hRx_norm
      have hc_inv : c⁻¹ = E₀ - a := inv_inv (E₀ - a)
      linarith
    rw [essInf_eq_sSup]
    refine le_csSup (bddAbove_ae_le hμ _) ?_
    change μ {x | infSpectrum (A x).toPMap < E₀} = 0
    have := hE₀_ae
    rw [ae_iff] at this
    simpa only [not_le] using this
  exact le_antisymm hle hge

/-- For an open-positive measure `μ`, `essInf f μ ≤ f x₀` at any continuity point `x₀` of `f`. -/
theorem essInf_le_of_continuousAt [TopologicalSpace X] [OpensMeasurableSpace X]
    [Measure.IsOpenPosMeasure μ] {f : X → ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (hbdd : IsBoundedUnder (· ≥ ·) (ae μ) f) :
    essInf f μ ≤ f x₀ := by
  by_contra hlt
  push Not at hlt
  have hmem : {x | f x < essInf f μ} ∈ nhds x₀ := hf.preimage_mem_nhds (Iio_mem_nhds hlt)
  obtain ⟨U, hUsub, hUopen, hx₀U⟩ := mem_nhds_iff.mp hmem
  have hUpos : 0 < μ U := hUopen.measure_pos μ ⟨x₀, hx₀U⟩
  have hzero : μ {x | f x < essInf f μ} = 0 := meas_lt_essInf hbdd
  have hUzero : μ U = 0 := measure_mono_null hUsub hzero
  exact hUpos.ne' hUzero

/-- Upper bound `infSpectrum (directIntegralOp μ A hA).toPMap ≤ infSpectrum (A x₀).toPMap`
at any point `x₀` where `x ↦ infSpectrum (A x).toPMap` is continuous (for open-positive `σ`-finite
measures, e.g. Lebesgue measure on `ℝ^d`). -/
theorem infSpectrum_directIntegral_le_of_continuousAt [TopologicalSpace X] [OpensMeasurableSpace X]
    [Measure.IsOpenPosMeasure μ] [SigmaFinite μ] [TopologicalSpace.SeparableSpace K] [Nontrivial K]
    (A : X → SelfAdjointOperator K) (hA : IsMeasurableOperatorFamily μ A)
    {m : ℝ} (hm : ∀ᵐ x ∂μ, (A x).toPMap.IsSemiboundedBelow m)
    {x₀ : X} (hcont : ContinuousAt (fun x => infSpectrum (A x).toPMap) x₀) :
    infSpectrum (directIntegralOp μ A hA).toPMap ≤ infSpectrum (A x₀).toPMap := by
  have hμ : μ ≠ 0 := by
    intro h0
    have hpos : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨x₀, Set.mem_univ x₀⟩
    rw [h0] at hpos
    simp at hpos
  rw [infSpectrum_directIntegral_eq_essInf hμ A hA hm]
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) (fun x => infSpectrum (A x).toPMap) :=
    ⟨m, hm.mono fun x hmx => (le_infSpectrum_iff (A x).isSelfAdjoint ⟨m, hmx⟩ m).mpr hmx⟩
  exact essInf_le_of_continuousAt hcont hbdd

end SpectralBottom

end PauliFierzUV.Foundations.Operators
