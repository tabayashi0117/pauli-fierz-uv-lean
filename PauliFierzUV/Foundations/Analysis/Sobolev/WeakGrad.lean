import PauliFierzUV.Foundations.Analysis.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Weak Gradients and First-Order Sobolev Spaces `H¹(Ω)`

Defines weak gradients (`HasWeakGradOn`, `InH1On`, `InH1D`, `InH1`, `weakGradOn`, `weakGradD`,
`weakGrad`) and the bundled Sobolev Hilbert spaces `H1Space Ω` and `H1Zero Ω` on subsets
`Ω ⊆ Vec d := EuclideanSpace ℝ (Fin d)`.

Main results:
- A.e. uniqueness of weak gradients on open sets via `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
- Agreement of weak gradients with classical Fréchet derivatives for `C¹` functions.
- Hilbert space structure and completeness of `H1Space Ω` via isometric embedding into
  `WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp (VecC d) 2 (volume.restrict Ω))`.
- Isometric zero-extension `H1Zero.extZero : H1Zero Ω →ₗᵢ[ℂ] H1Space Set.univ`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace PauliFierzUV.Foundations.Analysis

section WeakGradDefs

variable {d : ℕ}

/-- `g : Vec d → VecC d` is the weak gradient of `u : Vec d → ℂ` on `Ω` (in `L²(Ω)`). -/
def HasWeakGradOn (Ω : Set (Vec d)) (u : Vec d → ℂ) (g : Vec d → VecC d) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp g 2 (volume.restrict Ω) ∧
  ∀ (φ : Vec d → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin d,
      ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x =
        - ∫ x in Ω, (φ x : ℂ) * g x i

/-- Membership in `H¹(Ω; ℂ)`. -/
def InH1On (Ω : Set (Vec d)) (u : Vec d → ℂ) : Prop :=
  ∃ g, HasWeakGradOn Ω u g

/-- Membership in full-space `H¹(ℝ^d; ℂ)`. -/
def InH1D (d : ℕ) (u : Vec d → ℂ) : Prop :=
  InH1On (d := d) Set.univ u

/-- Membership in physical 3D full-space `H¹(ℝ³; ℂ)`. -/
def InH1 (φ : Vec3 → ℂ) : Prop :=
  InH1D 3 φ

/-- Chosen weak gradient on `Ω` (uniquely determined a.e. on open `Ω`; `0` if `¬ InH1On Ω u`). -/
noncomputable def weakGradOn (Ω : Set (Vec d)) (u : Vec d → ℂ) : Vec d → VecC d :=
  open Classical in
  if h : InH1On Ω u then h.choose else 0

/-- Chosen weak gradient on full space `ℝ^d`. -/
noncomputable def weakGradD (d : ℕ) (u : Vec d → ℂ) : Vec d → VecC d :=
  weakGradOn Set.univ u

/-- Chosen weak gradient on physical `ℝ³`. -/
noncomputable def weakGrad (φ : Vec3 → ℂ) : Vec3 → Vec3C :=
  weakGradD 3 φ

end WeakGradDefs

section WeakGradBasic

variable {d : ℕ} {Ω : Set (Vec d)} {u u₁ u₂ : Vec d → ℂ} {g g₁ g₂ : Vec d → VecC d}

lemma InH1On.hasWeakGradOn_weakGradOn (hu : InH1On Ω u) :
    HasWeakGradOn Ω u (weakGradOn Ω u) := by
  classical
  simpa [weakGradOn, hu] using hu.choose_spec

lemma InH1On.memLp (hu : InH1On Ω u) : MemLp u 2 (volume.restrict Ω) :=
  hu.hasWeakGradOn_weakGradOn.1

lemma InH1On.memLp_weakGradOn (hu : InH1On Ω u) :
    MemLp (weakGradOn Ω u) 2 (volume.restrict Ω) :=
  hu.hasWeakGradOn_weakGradOn.2.1

lemma InH1.memLp {φ : Vec3 → ℂ} (hφ : InH1 φ) : MemLp φ 2 volume := by
  simpa [Measure.restrict_univ] using InH1On.memLp hφ

lemma InH1.memLp_weakGrad {φ : Vec3 → ℂ} (hφ : InH1 φ) : MemLp (weakGrad φ) 2 volume := by
  simpa [weakGrad, weakGradD, Measure.restrict_univ] using InH1On.memLp_weakGradOn hφ

lemma HasWeakGradOn.inH1On (h : HasWeakGradOn Ω u g) : InH1On Ω u := ⟨g, h⟩

lemma HasWeakGradOn.congr_ae (h : HasWeakGradOn Ω u₁ g₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂) :
    HasWeakGradOn Ω u₂ g₂ := by
  refine ⟨h.1.ae_eq hu, h.2.1.ae_eq hg, fun φ hφ hc hsupp i => ?_⟩
  have hL : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u₂ x =
      ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u₁ x := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx]
  have hR : ∫ x in Ω, (φ x : ℂ) * g₂ x i = ∫ x in Ω, (φ x : ℂ) * g₁ x i := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [hL, hR]
  exact h.2.2 φ hφ hc hsupp i

lemma HasWeakGradOn.zero (Ω : Set (Vec d)) : HasWeakGradOn Ω (0 : Vec d → ℂ) 0 := by
  refine ⟨MemLp.zero, MemLp.zero, fun _ _ _ _ _ => ?_⟩
  simp

lemma hasWeakGradOn_coord_memLp (hg : MemLp g 2 (volume.restrict Ω)) (i : Fin d) :
    MemLp (fun x => g x i) 2 (volume.restrict Ω) :=
  hg.norm.mono' ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le (g x) i)

lemma integrable_contDiff_mul_memLp {v : Vec d → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
    {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => (ψ x : ℂ) * v x) (volume.restrict Ω) := by
  have hψ2 : MemLp (fun x => (ψ x : ℂ)) 2 (volume.restrict Ω) := by
    have hfull : MemLp (fun x => (ψ x : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp hψ).memLp_of_hasCompactSupport
        (hc.comp_left Complex.ofReal_zero)
    exact hfull.restrict Ω
  exact hψ2.integrable_mul hv

lemma HasWeakGradOn.add (h₁ : HasWeakGradOn Ω u₁ g₁) (h₂ : HasWeakGradOn Ω u₂ g₂) :
    HasWeakGradOn Ω (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ hc hsupp i => ?_⟩
  have hd_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hL1 := integrable_contDiff_mul_memLp h₁.1 hd_cont hd_cs
  have hL2 := integrable_contDiff_mul_memLp h₂.1 hd_cont hd_cs
  have hR1 := integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp h₁.2.1 i) hφ.continuous hc
  have hR2 := integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp h₂.2.1 i) hφ.continuous hc
  have hL : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (u₁ + u₂) x =
      (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u₁ x) +
      (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u₂ x) := by
    rw [← integral_add hL1 hL2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_add]
  have hR : ∫ x in Ω, (φ x : ℂ) * (g₁ + g₂) x i =
      (∫ x in Ω, (φ x : ℂ) * g₁ x i) + (∫ x in Ω, (φ x : ℂ) * g₂ x i) := by
    rw [← integral_add hR1 hR2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_add]
  rw [hL, hR, h₁.2.2 φ hφ hc hsupp i, h₂.2.2 φ hφ hc hsupp i]
  ring

lemma HasWeakGradOn.neg (h : HasWeakGradOn Ω u g) : HasWeakGradOn Ω (-u) (-g) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ hc hsupp i => ?_⟩
  simp only [Pi.neg_apply, PiLp.neg_apply, mul_neg, integral_neg]
  rw [h.2.2 φ hφ hc hsupp i]

lemma HasWeakGradOn.sub (h₁ : HasWeakGradOn Ω u₁ g₁) (h₂ : HasWeakGradOn Ω u₂ g₂) :
    HasWeakGradOn Ω (u₁ - u₂) (g₁ - g₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

lemma HasWeakGradOn.smul (c : ℂ) (h : HasWeakGradOn Ω u g) :
    HasWeakGradOn Ω (c • u) (c • g) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, fun φ hφ hc hsupp i => ?_⟩
  have hL : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (c • u) x =
      c * ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hR : ∫ x in Ω, (φ x : ℂ) * (c • g) x i =
      c * ∫ x in Ω, (φ x : ℂ) * g x i := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hL, hR, h.2.2 φ hφ hc hsupp i]
  ring

/-- Uniqueness of weak gradients almost everywhere on an open set `Ω`. -/
theorem HasWeakGradOn.unique_ae (hΩ : IsOpen Ω)
    (h₁ : HasWeakGradOn Ω u g₁) (h₂ : HasWeakGradOn Ω u g₂) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have hdiff : MemLp (g₁ - g₂) 2 (volume.restrict Ω) := h₁.2.1.sub h₂.2.1
  have hloc : LocallyIntegrableOn (g₁ - g₂) Ω volume := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    refine ⟨Metric.closedBall x (r / 2),
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
    have hsub : Metric.closedBall x (r / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    have hfin : volume (Metric.closedBall x (r / 2)) < ⊤ := measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) := ⟨by simpa⟩
    have hmem : MemLp (g₁ - g₂) 2 (volume.restrict (Metric.closedBall x (r / 2))) :=
      hdiff.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hint : Integrable (g₁ - g₂) (volume.restrict (Metric.closedBall x (r / 2))) :=
      hmem.integrable one_le_two
    exact hint
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → (g₁ - g₂) x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc hsupp => ?_
    have hset : ∫ x, φ x • (g₁ - g₂) x = ∫ x in Ω, φ x • (g₁ - g₂) x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (hsupp hmem))
      simp [h0]
    rw [hset]
    ext i
    have hint : Integrable (fun x => φ x • (g₁ - g₂) x) (volume.restrict Ω) := by
      have hφ2 : MemLp φ 2 (volume.restrict Ω) :=
        (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
      have hprod : Integrable (fun x => ‖φ x‖ * ‖(g₁ - g₂) x‖) (volume.restrict Ω) :=
        hφ2.norm.integrable_mul hdiff.norm
      refine hprod.mono' (hφ.continuous.aestronglyMeasurable.smul hdiff.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_smul]
    have hproj : (∫ x in Ω, φ x • (g₁ - g₂) x) i =
        ∫ x in Ω, (φ x : ℂ) * (g₁ x i - g₂ x i) := by
      have hcomp := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hint
      simpa [Complex.real_smul] using hcomp.symm
    rw [hproj]
    have hR1 := integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp h₁.2.1 i) hφ.continuous hc
    have hR2 := integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp h₂.2.1 i) hφ.continuous hc
    have hsub_int : ∫ x in Ω, (φ x : ℂ) * (g₁ x i - g₂ x i) =
        (∫ x in Ω, (φ x : ℂ) * g₁ x i) - (∫ x in Ω, (φ x : ℂ) * g₂ x i) := by
      rw [← integral_sub hR1 hR2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    rw [hsub_int]
    have heq1 := h₁.2.2 φ hφ hc hsupp i
    have heq2 := h₂.2.2 φ hφ hc hsupp i
    have : ∫ x in Ω, (φ x : ℂ) * g₁ x i = ∫ x in Ω, (φ x : ℂ) * g₂ x i :=
      neg_inj.mp (heq1.symm.trans heq2)
    simp [this]
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

lemma HasWeakGradOn.weakGradOn_ae_eq (hΩ : IsOpen Ω) (h : HasWeakGradOn Ω u g) :
    weakGradOn Ω u =ᵐ[volume.restrict Ω] g :=
  h.inH1On.hasWeakGradOn_weakGradOn.unique_ae hΩ h

lemma HasWeakGradOn.mono_open {Ω' : Set (Vec d)} (hsub : Ω' ⊆ Ω)
    (h : HasWeakGradOn Ω u g) : HasWeakGradOn Ω' u g := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    fun φ hφ hc hsupp i => ?_⟩
  have h1a : ∫ x in Ω', (fderiv ℝ φ x (stdBasis i) : ℂ) * u x =
      ∫ x, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp (tsupport_fderiv_subset ℝ hmem))
    simp [h0]
  have h1b : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x =
      ∫ x, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx (hsub (hsupp (tsupport_fderiv_subset ℝ hmem)))
    simp [h0]
  have h2a : ∫ x in Ω', (φ x : ℂ) * g x i = ∫ x, (φ x : ℂ) * g x i := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp hmem)
    simp [h0]
  have h2b : ∫ x in Ω, (φ x : ℂ) * g x i = ∫ x, (φ x : ℂ) * g x i := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx (hsub (hsupp hmem))
    simp [h0]
  rw [h1a, ← h1b, h2a, ← h2b]
  exact h.2.2 φ hφ hc (hsupp.trans hsub) i

/-- Classical `C¹` function on `ℝ^d` with `u` and `fderiv ℝ u` in `L²(Ω)` has weak gradient
equal to its classical coordinate gradient on `Ω`. -/
lemma HasWeakGradOn.of_contDiff {u : Vec d → ℂ} (hu : ContDiff ℝ 1 u)
    (huL2 : MemLp u 2 (volume.restrict Ω))
    (hduL2 : MemLp (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm
      (fun i => fderiv ℝ u x (stdBasis i))) 2 (volume.restrict Ω)) :
    HasWeakGradOn Ω u (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm
      (fun i => fderiv ℝ u x (stdBasis i))) := by
  refine ⟨huL2, hduL2, fun φ hφ hc hsupp i => ?_⟩
  let φC : Vec d → ℂ := fun x => (φ x : ℂ)
  have hφC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
  have hcφC : HasCompactSupport φC := hc.comp_left Complex.ofReal_zero
  have hderiv_φC : ∀ x, fderiv ℝ φC x (stdBasis i) = (fderiv ℝ φ x (stdBasis i) : ℂ) := by
    intro x
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt φC (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    rw [h2.fderiv]
    rfl
  have hdφ_cont : Continuous (fun x => fderiv ℝ φC x (stdBasis i)) :=
    (hφC.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φC x (stdBasis i)) :=
    (hcφC.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  have hdu_cont : Continuous (fun x => fderiv ℝ u x (stdBasis i)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLfull : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x =
      ∫ x, fderiv ℝ φC x (stdBasis i) * u x := by
    simp_rw [← hderiv_φC]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp (tsupport_fderiv_subset ℝ hmem))
    rw [hderiv_φC, h0]
    simp
  have hRfull : ∫ x in Ω, (φ x : ℂ) *
      ((WithLp.equiv 2 (Fin d → ℂ)).symm (fun j => fderiv ℝ u x (stdBasis j))) i =
      ∫ x, φC x * fderiv ℝ u x (stdBasis i) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp hmem)
    simp [h0]
  rw [hLfull, hRfull]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := φC) (g := u) (v := stdBasis i)
    ((hdφ_cont.mul hu.continuous).integrable_of_hasCompactSupport hdφ_cs.mul_right)
    ((hφC.continuous.mul hdu_cont).integrable_of_hasCompactSupport hcφC.mul_right)
    ((hφC.continuous.mul hu.continuous).integrable_of_hasCompactSupport hcφC.mul_right)
    (fun x _ => hφC.differentiable (by simp) x)
    (fun x _ => hu.differentiable (by simp) x)
  rw [hibp, neg_neg]

/-- Compactly supported `C¹` functions belong to `H¹(Ω)` with classical gradient. -/
lemma HasWeakGradOn.of_contDiff_hasCompactSupport {u : Vec d → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    HasWeakGradOn Ω u (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm
      (fun i => fderiv ℝ u x (stdBasis i))) := by
  refine HasWeakGradOn.of_contDiff hu
    ((hu.continuous.memLp_of_hasCompactSupport hc).restrict Ω) ?_
  have hcont : Continuous (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm
      (fun i => fderiv ℝ u x (stdBasis i))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp ?_
    exact continuous_pi fun i => (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm
      (fun i => fderiv ℝ u x (stdBasis i))) := by
    refine (hc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec d →L[ℝ] ℂ => (WithLp.equiv 2 (Fin d → ℂ)).symm (fun i => L (stdBasis i))) ?_
    ext i; simp
  exact (hcont.memLp_of_hasCompactSupport hcs).restrict Ω

lemma InH1.of_contDiff_hasCompactSupport {φ : Vec3 → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : InH1 φ :=
  (HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) hφ hc).inH1On

end WeakGradBasic

noncomputable section H1SpaceSection

variable {d : ℕ}

/-- Bundled Sobolev Hilbert space `H¹(Ω; ℂ)`. -/
structure H1Space (Ω : Set (Vec d)) where
  /-- Underlying `L²(Ω; ℂ)` element. -/
  toLp : Lp ℂ 2 (volume.restrict Ω)
  /-- Weak gradient in `L²(Ω; ℂ^d)`. -/
  grad : Lp (VecC d) 2 (volume.restrict Ω)
  /-- Weak derivative identity. -/
  hasWeakGrad : HasWeakGradOn Ω toLp grad

namespace H1Space

variable {Ω : Set (Vec d)}

/-- Isometric embedding of `H1Space Ω` into the Hilbert direct sum `L²(Ω; ℂ) ⊕₂ L²(Ω; ℂ^d)`. -/
def toProd (u : H1Space Ω) :
    WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp (VecC d) 2 (volume.restrict Ω)) :=
  WithLp.toLp 2 (u.toLp, u.grad)

lemma toProd_injective : Function.Injective (toProd (Ω := Ω)) := by
  rintro ⟨u₁, g₁, h₁⟩ ⟨u₂, g₂, h₂⟩ heq
  have hpair : (u₁, g₁) = (u₂, g₂) := by
    simpa [toProd] using congrArg WithLp.ofLp heq
  cases hpair
  rfl

@[ext]
lemma ext {u v : H1Space Ω} (h₁ : u.toLp = v.toLp) (h₂ : u.grad = v.grad) : u = v := by
  cases u; cases v; congr

lemma ext_toLp (hΩ : IsOpen Ω) {u v : H1Space Ω} (h : u.toLp = v.toLp) : u = v := by
  refine ext h ?_
  apply Lp.ext
  have hv : HasWeakGradOn Ω u.toLp v.grad := by
    rw [h]; exact v.hasWeakGrad
  exact u.hasWeakGrad.unique_ae hΩ hv

instance : Zero (H1Space Ω) where
  zero := {
    toLp := 0
    grad := 0
    hasWeakGrad := (HasWeakGradOn.zero Ω).congr_ae
      (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm
      (Lp.coeFn_zero (VecC d) 2 (volume.restrict Ω)).symm }

instance : Add (H1Space Ω) where
  add u v := {
    toLp := u.toLp + v.toLp
    grad := u.grad + v.grad
    hasWeakGrad := (u.hasWeakGrad.add v.hasWeakGrad).congr_ae
      (Lp.coeFn_add u.toLp v.toLp).symm
      (Lp.coeFn_add u.grad v.grad).symm }

instance : Neg (H1Space Ω) where
  neg u := {
    toLp := -u.toLp
    grad := -u.grad
    hasWeakGrad := u.hasWeakGrad.neg.congr_ae
      (Lp.coeFn_neg u.toLp).symm
      (Lp.coeFn_neg u.grad).symm }

instance : Sub (H1Space Ω) where
  sub u v := {
    toLp := u.toLp - v.toLp
    grad := u.grad - v.grad
    hasWeakGrad := (u.hasWeakGrad.sub v.hasWeakGrad).congr_ae
      (Lp.coeFn_sub u.toLp v.toLp).symm
      (Lp.coeFn_sub u.grad v.grad).symm }

instance {R : Type*} [SMul R ℂ] [SMul R (Lp ℂ 2 (volume.restrict Ω))]
    [SMul R (Lp (VecC d) 2 (volume.restrict Ω))]
    [IsScalarTower R ℂ (Lp ℂ 2 (volume.restrict Ω))]
    [IsScalarTower R ℂ (Lp (VecC d) 2 (volume.restrict Ω))] :
    SMul R (H1Space Ω) where
  smul c u := {
    toLp := c • u.toLp
    grad := c • u.grad
    hasWeakGrad := by
      have h1 : c • u.toLp = (c • (1 : ℂ)) • u.toLp := by rw [smul_assoc, one_smul]
      have h2 : c • u.grad = (c • (1 : ℂ)) • u.grad := by rw [smul_assoc, one_smul]
      rw [h1, h2]
      exact (u.hasWeakGrad.smul (c • (1 : ℂ))).congr_ae
        (Lp.coeFn_smul (c • (1 : ℂ)) u.toLp).symm
        (Lp.coeFn_smul (c • (1 : ℂ)) u.grad).symm }

@[simp] lemma toLp_zero : (0 : H1Space Ω).toLp = 0 := rfl
@[simp] lemma grad_zero : (0 : H1Space Ω).grad = 0 := rfl
@[simp] lemma toLp_add (u v : H1Space Ω) : (u + v).toLp = u.toLp + v.toLp := rfl
@[simp] lemma grad_add (u v : H1Space Ω) : (u + v).grad = u.grad + v.grad := rfl
@[simp] lemma toLp_neg (u : H1Space Ω) : (-u).toLp = -u.toLp := rfl
@[simp] lemma grad_neg (u : H1Space Ω) : (-u).grad = -u.grad := rfl
@[simp] lemma toLp_sub (u v : H1Space Ω) : (u - v).toLp = u.toLp - v.toLp := rfl
@[simp] lemma grad_sub (u v : H1Space Ω) : (u - v).grad = u.grad - v.grad := rfl
@[simp] lemma toLp_smul (c : ℂ) (u : H1Space Ω) : (c • u).toLp = c • u.toLp := rfl
@[simp] lemma grad_smul (c : ℂ) (u : H1Space Ω) : (c • u).grad = c • u.grad := rfl

@[simp] lemma toProd_zero : toProd (0 : H1Space Ω) = 0 := rfl
@[simp] lemma toProd_add (u v : H1Space Ω) : toProd (u + v) = toProd u + toProd v := rfl
@[simp] lemma toProd_neg (u : H1Space Ω) : toProd (-u) = -toProd u := rfl
@[simp] lemma toProd_sub (u v : H1Space Ω) : toProd (u - v) = toProd u - toProd v := rfl
@[simp] lemma toProd_smul (c : ℂ) (u : H1Space Ω) : toProd (c • u) = c • toProd u := rfl

instance : AddCommGroup (H1Space Ω) :=
  fast_instance% toProd_injective.addCommGroup toProd rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- `toProd` as an additive monoid homomorphism. -/
def toProdAddMonoidHom (Ω : Set (Vec d)) :
    H1Space Ω →+ WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp (VecC d) 2 (volume.restrict Ω)) where
  toFun := toProd
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ (H1Space Ω) :=
  fast_instance% toProd_injective.module ℂ (toProdAddMonoidHom Ω) fun _ _ => rfl

instance : IsScalarTower ℝ ℂ (H1Space Ω) where
  smul_assoc r c u := toProd_injective (by
    change (r • c) • toProd u = r • c • toProd u
    exact smul_assoc r c (toProd u))

/-- `toProd` as a `ℂ`-linear map. -/
def toProdLinearMap (Ω : Set (Vec d)) :
    H1Space Ω →ₗ[ℂ] WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp (VecC d) 2 (volume.restrict Ω)) where
  toFun := toProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : NormedAddCommGroup (H1Space Ω) :=
  fast_instance% NormedAddCommGroup.induced (H1Space Ω)
    (WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp (VecC d) 2 (volume.restrict Ω)))
    (toProdLinearMap Ω) toProd_injective

instance : InnerProductSpace ℂ (H1Space Ω) :=
  fast_instance% InnerProductSpace.induced (toProdLinearMap Ω)

instance : InnerProductSpace ℝ (H1Space Ω) :=
  InnerProductSpace.complexToReal

lemma norm_eq_toProd (u : H1Space Ω) : ‖u‖ = ‖toProd u‖ := rfl

lemma norm_sq_eq (u : H1Space Ω) : ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖u.grad‖ ^ 2 := by
  rw [norm_eq_toProd, toProd, WithLp.prod_norm_sq_eq_of_L2]
  rfl

lemma inner_eq (u v : H1Space Ω) :
    ⟪u, v⟫_ℂ = ⟪u.toLp, v.toLp⟫_ℂ + ⟪u.grad, v.grad⟫_ℂ := rfl

/-- Isometric embedding `H1Space Ω →ₗᵢ[ℂ] L²(Ω; ℂ) ⊕₂ L²(Ω; ℂ^d)`. -/
def toProdₗᵢ (Ω : Set (Vec d)) :
    H1Space Ω →ₗᵢ[ℂ] WithLp 2 (Lp ℂ 2 (volume.restrict Ω) × Lp (VecC d) 2 (volume.restrict Ω)) where
  toLinearMap := toProdLinearMap Ω
  norm_map' _ := rfl

/-- The weak-gradient graph is closed in `L²(Ω; ℂ) ⊕₂ L²(Ω; ℂ^d)`. -/
theorem isClosed_range_toProd (Ω : Set (Vec d)) :
    IsClosed (Set.range (toProd (Ω := Ω))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro s p hs hlim
  choose u hu using hs
  have hcont_ofLp : Continuous (WithLp.prodContinuousLinearEquiv 2 ℂ
      (Lp ℂ 2 (volume.restrict Ω)) (Lp (VecC d) 2 (volume.restrict Ω))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous
  have hlim_fst : Tendsto (fun n => (u n).toLp) atTop (𝓝 (WithLp.ofLp p).1) := by
    have h := (continuous_fst.comp hcont_ofLp).continuousAt.tendsto.comp hlim
    refine h.congr fun n => ?_
    simp [Function.comp_apply, ← hu n, toProd]
  have hlim_snd : Tendsto (fun n => (u n).grad) atTop (𝓝 (WithLp.ofLp p).2) := by
    have h := (continuous_snd.comp hcont_ofLp).continuousAt.tendsto.comp hlim
    refine h.congr fun n => ?_
    simp [Function.comp_apply, ← hu n, toProd]
  have hwg : HasWeakGradOn Ω (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by
    refine ⟨Lp.memLp _, Lp.memLp _, fun φ hφ hc hsupp i => ?_⟩
    let dφ : Vec d → ℂ := fun x => (fderiv ℝ φ x (stdBasis i) : ℂ)
    let φC : Vec d → ℂ := fun x => (φ x : ℂ)
    have hd_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
      (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
    have hdφ_mem : MemLp dφ 2 (volume.restrict Ω) :=
      ((Complex.continuous_ofReal.comp hd_cont).memLp_of_hasCompactSupport
        (hd_cs.comp_left Complex.ofReal_zero)).restrict Ω
    have hφ_vec_mem : MemLp (fun x => φC x • stdBasisC i) 2 (volume.restrict Ω) :=
      (((Complex.continuous_ofReal.comp hφ.continuous).smul
        continuous_const).memLp_of_hasCompactSupport
          (hc.comp_left (g := fun r : ℝ => (r : ℂ) • stdBasisC i) (by simp))).restrict Ω
    let dφ_lp : Lp ℂ 2 (volume.restrict Ω) := hdφ_mem.toLp _
    let φ_vec : Lp (VecC d) 2 (volume.restrict Ω) := hφ_vec_mem.toLp _
    have hL_eq : ∀ v : Lp ℂ 2 (volume.restrict Ω),
        ∫ x in Ω, dφ x * v x = ⟪dφ_lp, v⟫_ℂ := by
      intro v
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdφ_mem.coeFn_toLp] with x hx
      rw [hx]
      simp [dφ, RCLike.inner_apply, mul_comm]
    have hR_eq : ∀ w : Lp (VecC d) 2 (volume.restrict Ω),
        ∫ x in Ω, φC x * w x i = ⟪φ_vec, w⟫_ℂ := by
      intro w
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ_vec_mem.coeFn_toLp] with x hx
      rw [hx]
      simp [φC, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, stdBasisC_apply,
        apply_ite (starRingEnd ℂ), mul_comm]
    have hL_tend : Tendsto (fun n => ∫ x in Ω, dφ x * (u n).toLp x) atTop
        (𝓝 (∫ x in Ω, dφ x * (WithLp.ofLp p).1 x)) := by
      simp_rw [hL_eq]
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim_fst
    have hR_tend : Tendsto (fun n => - ∫ x in Ω, φC x * (u n).grad x i) atTop
        (𝓝 (- ∫ x in Ω, φC x * (WithLp.ofLp p).2 x i)) := by
      simp_rw [hR_eq]
      exact ((continuous_const.inner continuous_id).neg).continuousAt.tendsto.comp hlim_snd
    have heq_n : ∀ n, ∫ x in Ω, dφ x * (u n).toLp x =
        - ∫ x in Ω, φC x * (u n).grad x i :=
      fun n => (u n).hasWeakGrad.2.2 φ hφ hc hsupp i
    exact tendsto_nhds_unique (hL_tend.congr heq_n) hR_tend
  exact ⟨⟨(WithLp.ofLp p).1, (WithLp.ofLp p).2, hwg⟩, by cases p; rfl⟩

instance : CompleteSpace (H1Space Ω) := by
  have hcomp : IsComplete (Set.range (toProdₗᵢ Ω)) :=
    (isClosed_range_toProd Ω).isComplete
  rw [completeSpace_iff_isComplete_univ]
  rw [← isComplete_image_iff (toProdₗᵢ Ω).isometry.isUniformInducing]
  simpa using hcomp

/-- Construct an element of `H1Space Ω` from a function satisfying `HasWeakGradOn`. -/
def ofHasWeakGradOn {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn Ω u g) : H1Space Ω where
  toLp := h.1.toLp u
  grad := h.2.1.toLp g
  hasWeakGrad := h.congr_ae (h.1.coeFn_toLp).symm (h.2.1.coeFn_toLp).symm

/-- Construct an element of `H1Space Ω` from a compactly supported `C¹` function. -/
def ofContDiffCompactSupport {u : Vec d → ℂ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : H1Space Ω :=
  ofHasWeakGradOn (HasWeakGradOn.of_contDiff_hasCompactSupport hu hc)

end H1Space

/-- `H¹₀(Ω; ℂ)`: closure in `H1Space Ω` of compactly supported smooth functions in `Ω`. -/
def H1Zero (Ω : Set (Vec d)) : Submodule ℂ (H1Space Ω) :=
  (Submodule.span ℂ {u : H1Space Ω | ∃ φ : Vec d → ℂ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    (u.toLp : Vec d → ℂ) =ᵐ[volume.restrict Ω] φ}).topologicalClosure

private lemma memLp_indicator_univ {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω) (v : Lp F 2 (volume.restrict Ω)) :
    MemLp (Ω.indicator (v : Vec d → F)) 2 (volume.restrict (Set.univ : Set (Vec d))) := by
  rw [Measure.restrict_univ]
  exact (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp v)

/-- Isometric zero-extension of `L²(Ω; F)` into `L²(Set.univ; F)`. -/
def lpExtZero {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω) :
    Lp F 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp F 2 (volume.restrict (Set.univ : Set (Vec d))) where
  toFun v := (memLp_indicator_univ hΩ v).toLp (Ω.indicator v)
  map_add' v w := by
    apply Lp.ext
    have h1 := (memLp_indicator_univ hΩ (v + w)).coeFn_toLp
    have h2 := (memLp_indicator_univ hΩ v).coeFn_toLp
    have h3 := (memLp_indicator_univ hΩ w).coeFn_toLp
    have h4 := Lp.coeFn_add ((memLp_indicator_univ hΩ v).toLp _)
      ((memLp_indicator_univ hΩ w).toLp _)
    have h5 : ∀ᵐ x ∂(volume.restrict (Set.univ : Set (Vec d))),
        x ∈ Ω → ((v + w : Lp F 2 (volume.restrict Ω)) : Vec d → F) x = v x + w x := by
      rw [Measure.restrict_univ]
      exact (ae_restrict_iff' hΩ).mp (Lp.coeFn_add v w)
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx4, Pi.add_apply, hx2, hx3]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hx5 hx]
    · simp [Set.indicator_of_notMem hx]
  map_smul' c v := by
    apply Lp.ext
    have h1 := (memLp_indicator_univ hΩ (c • v)).coeFn_toLp
    have h2 := (memLp_indicator_univ hΩ v).coeFn_toLp
    have h3 := Lp.coeFn_smul c ((memLp_indicator_univ hΩ v).toLp _)
    have h4 : ∀ᵐ x ∂(volume.restrict (Set.univ : Set (Vec d))),
        x ∈ Ω → ((c • v : Lp F 2 (volume.restrict Ω)) : Vec d → F) x = c • v x := by
      rw [Measure.restrict_univ]
      exact (ae_restrict_iff' hΩ).mp (Lp.coeFn_smul c v)
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, RingHom.id_apply, hx3, Pi.smul_apply, hx2]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hx4 hx]
    · simp [Set.indicator_of_notMem hx]
  norm_map' v := by
    change ‖(memLp_indicator_univ hΩ v).toLp (Ω.indicator v)‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_indicator_univ hΩ v).coeFn_toLp, Measure.restrict_univ]
    exact eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet

lemma lpExtZero_coeFn {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω) (v : Lp F 2 (volume.restrict Ω)) :
    (lpExtZero hΩ v : Vec d → F) =ᵐ[volume.restrict (Set.univ : Set (Vec d))] Ω.indicator v :=
  (memLp_indicator_univ hΩ v).coeFn_toLp

/-- Predicate that an element of `H1Space Ω` extends by zero to `H¹(ℝ^d)`. -/
def ExtendsByZero (Ω : Set (Vec d)) (u : H1Space Ω) : Prop :=
  HasWeakGradOn Set.univ (Ω.indicator u.toLp) (Ω.indicator u.grad)

lemma extendsByZero_submodule {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω) :
    ∃ S : Submodule ℂ (H1Space Ω),
      (∀ u, u ∈ S ↔ ExtendsByZero Ω u) ∧ IsClosed (S : Set (H1Space Ω)) := by
  let extU := lpExtZero (F := ℂ) hΩ
  let extG := lpExtZero (F := VecC d) hΩ
  let f : H1Space Ω →ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (VecC d) 2 (volume.restrict (Set.univ : Set (Vec d)))) :=
    { toFun := fun u => WithLp.toLp 2 (extU u.toLp, extG u.grad)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective 2
        ext1 <;> simp [map_add]
      map_smul' := fun c u => by
        apply WithLp.ofLp_injective 2
        ext1 <;> simp [map_smul]
      norm_map' := fun u => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), H1Space.norm_sq_eq,
          WithLp.prod_norm_sq_eq_of_L2]
        simp }
  have hmem : ∀ u : H1Space Ω,
      ExtendsByZero Ω u ↔ f u ∈ Set.range (H1Space.toProd (Ω := (Set.univ : Set (Vec d)))) := by
    intro u
    constructor
    · intro h
      refine ⟨{
        toLp := extU u.toLp
        grad := extG u.grad
        hasWeakGrad := h.congr_ae (lpExtZero_coeFn hΩ u.toLp).symm
          (lpExtZero_coeFn hΩ u.grad).symm }, rfl⟩
    · rintro ⟨w, hw⟩
      have hfst : w.toLp = extU u.toLp := by
        simpa [H1Space.toProd, f] using congrArg (fun z => (WithLp.ofLp z).1) hw
      have hsnd : w.grad = extG u.grad := by
        simpa [H1Space.toProd, f] using congrArg (fun z => (WithLp.ofLp z).2) hw
      exact w.hasWeakGrad.congr_ae (by rw [hfst]; exact lpExtZero_coeFn hΩ u.toLp)
        (by rw [hsnd]; exact lpExtZero_coeFn hΩ u.grad)
  let S : Submodule ℂ (H1Space Ω) :=
    { carrier := {u | ExtendsByZero Ω u}
      add_mem' := fun {u v} hu hv => by
        refine (hu.add hv).congr_ae ?_ ?_
        · rw [Measure.restrict_univ]
          filter_upwards [(ae_restrict_iff' hΩ).mp (Lp.coeFn_add u.toLp v.toLp)] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [Pi.add_apply, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ,
              Set.indicator_of_mem hxΩ]
            exact (hx hxΩ).symm
          · simp [Set.indicator_of_notMem hxΩ]
        · rw [Measure.restrict_univ]
          filter_upwards [(ae_restrict_iff' hΩ).mp (Lp.coeFn_add u.grad v.grad)] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [Pi.add_apply, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ,
              Set.indicator_of_mem hxΩ]
            exact (hx hxΩ).symm
          · simp [Set.indicator_of_notMem hxΩ]
      zero_mem' := by
        refine (HasWeakGradOn.zero Set.univ).congr_ae ?_ ?_
        · rw [Measure.restrict_univ]
          filter_upwards [(ae_restrict_iff' hΩ).mp (Lp.coeFn_zero ℂ 2 (volume.restrict Ω))] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [Pi.zero_apply, Set.indicator_of_mem hxΩ]
            exact (hx hxΩ).symm
          · simp [Set.indicator_of_notMem hxΩ]
        · rw [Measure.restrict_univ]
          filter_upwards [(ae_restrict_iff' hΩ).mp (Lp.coeFn_zero (VecC d) 2 (volume.restrict Ω))] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [Pi.zero_apply, Set.indicator_of_mem hxΩ]
            exact (hx hxΩ).symm
          · simp [Set.indicator_of_notMem hxΩ]
      smul_mem' := fun c {u} hu => by
        refine (hu.smul c).congr_ae ?_ ?_
        · rw [Measure.restrict_univ]
          filter_upwards [(ae_restrict_iff' hΩ).mp (Lp.coeFn_smul c u.toLp)] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [Pi.smul_apply, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ]
            exact (hx hxΩ).symm
          · simp [Set.indicator_of_notMem hxΩ]
        · rw [Measure.restrict_univ]
          filter_upwards [(ae_restrict_iff' hΩ).mp (Lp.coeFn_smul c u.grad)] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [Pi.smul_apply, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ]
            exact (hx hxΩ).symm
          · simp [Set.indicator_of_notMem hxΩ] }
  refine ⟨S, fun _ => Iff.rfl, ?_⟩
  have hpre : (S : Set (H1Space Ω)) = f ⁻¹' Set.range (H1Space.toProd (Ω := (Set.univ : Set (Vec d)))) := by
    ext u; exact hmem u
  rw [hpre]
  exact (H1Space.isClosed_range_toProd Set.univ).preimage f.continuous

/-- Every element of `H1Zero Ω` (for open `Ω`) extends by zero to `H¹(ℝ^d)` preserving
weak gradient and `H¹` norm. -/
theorem H1Zero.extendsByZero {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : H1Space Ω} (hu : u ∈ H1Zero Ω) : ExtendsByZero Ω u := by
  obtain ⟨S, hS_iff, hS_closed⟩ := extendsByZero_submodule hΩ.measurableSet
  rw [← hS_iff]
  have hle : H1Zero Ω ≤ S := by
    refine Submodule.topologicalClosure_minimal _ ?_ hS_closed
    rw [Submodule.span_le]
    rintro v ⟨φ, hφ, hc, hsupp, hv⟩
    rw [SetLike.mem_coe, hS_iff]
    have hφ_wg := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
      (hφ.of_le (by simp)) hc
    have hφ_wgΩ := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Ω)
      (hφ.of_le (by simp)) hc
    have hgrad_ae : (v.grad : Vec d → VecC d) =ᵐ[volume.restrict Ω]
        (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm (fun i => fderiv ℝ φ x (stdBasis i))) :=
      (v.hasWeakGrad.congr_ae hv EventuallyEq.rfl).unique_ae hΩ hφ_wgΩ
    refine hφ_wg.congr_ae ?_ ?_
    · rw [Measure.restrict_univ]
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hv] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ, hx hxΩ]
      · rw [Set.indicator_of_notMem hxΩ]
        exact image_eq_zero_of_notMem_tsupport fun hm => hxΩ (hsupp hm)
    · rw [Measure.restrict_univ]
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hgrad_ae] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ, hx hxΩ]
      · rw [Set.indicator_of_notMem hxΩ]
        ext i
        have h0 : fderiv ℝ φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hxΩ (hsupp (tsupport_fderiv_subset ℝ hm))
        simp [h0]
  exact hle hu

/-- Isometric zero-extension `H1Zero Ω →ₗᵢ[ℂ] H1Space Set.univ` for open `Ω`. -/
def H1Zero.extZero {Ω : Set (Vec d)} (hΩ : IsOpen Ω) :
    H1Zero Ω →ₗᵢ[ℂ] H1Space (Set.univ : Set (Vec d)) where
  toFun u :=
    { toLp := lpExtZero hΩ.measurableSet u.1.toLp
      grad := lpExtZero hΩ.measurableSet u.1.grad
      hasWeakGrad := (H1Zero.extendsByZero hΩ u.2).congr_ae
        (lpExtZero_coeFn hΩ.measurableSet u.1.toLp).symm
        (lpExtZero_coeFn hΩ.measurableSet u.1.grad).symm }
  map_add' u v := by
    apply H1Space.ext <;> exact map_add (lpExtZero hΩ.measurableSet) _ _
  map_smul' c u := by
    apply H1Space.ext <;> exact map_smul (lpExtZero hΩ.measurableSet) c _
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), H1Space.norm_sq_eq]
    change ‖lpExtZero hΩ.measurableSet u.1.toLp‖ ^ 2 +
      ‖lpExtZero hΩ.measurableSet u.1.grad‖ ^ 2 = ‖u.1‖ ^ 2
    rw [H1Space.norm_sq_eq, (lpExtZero hΩ.measurableSet).norm_map,
      (lpExtZero hΩ.measurableSet).norm_map]

end H1SpaceSection

end PauliFierzUV.Foundations.Analysis
