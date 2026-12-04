import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Gaussian.FiniteSchrodinger
import PauliFierzUV.Foundations.Gaussian.LatticePF
import PauliFierzUV.PaperI.ConfigBO
import PauliFierzUV.PaperI.FieldEnergy
import PauliFierzUV.PaperI.PeriodizationField
import PauliFierzUV.PaperI.PeriodizationQSpace

/-!
# Paper I, Section 6.5 & Section 8.2 Bridge: Torus Schrödinger-to-Q-Space Block BO Lower Bound

Paper I is arXiv:2610.34122. This module transfers the finite-mode Schrödinger-representation
Block Born–Oppenheimer lower bound (`ConfigBO.paperI_corollary_6_10_blockBO` on `C¹_c(ℝ^{3 L³})`)
to the Q-space second-quantized form `dΓ(ω_L)` on `TorusPhotonSpace L`:

1. **Coherent-state Schrödinger form identity and compactly supported cutoff limit**:
   for any positive-definite real symmetric `ω : Matrix (Fin d) (Fin d) ℝ`, explicit complex
   Gaussian coherent states `cohNd hω c` represent `finiteSchrodingerEquiv ω hω (wickExp c)` a.e.,
   and multiplying finite linear combinations of coherent states by the smooth product cutoff
   `cohCutNd hω R` gives `C¹_c` test functions whose harmonic-oscillator quadratic form converges
   as `R → ∞` to `q_{dΓ(ω)}`.
2. **Continuity, quadratic bound, and core extension to `Q(dΓ(ω))`**:
   `electronGroundEnergy` is continuous and quadratically bounded in `q`, so FormSpace continuity
   together with `SecondQuant.dGamma_hasCore_expVec` extends Corollary 6.10 from the coherent-state
   span to all of `Lp ℂ 2 (qMeasure (Fin (3 * L ^ 3)))`.
3. **Transverse torus subspace and isometric intertwining `V_emb`**:
   the transverse ball-mode subspace `TorusTransverse L ⊆ TorusPhotonSpace L` embeds isometrically
   into `EuclideanSpace ℂ (Fin (3 * L ^ 3))` via the adjoint cubic DFT, intertwining real
   conjugation, mode frequencies (`|κ_k|`), and the classical magnetic field vectors.
4. **Two-step transfer to `TorusPhotonSpace L` (`torusQSpace_blockBO_scalar_lower`)**:
   basis invariance (`wisChangeBasis_lintegral_ofReal_eq`), vacuum pullback (`dGammaQExt_pullback_le`),
   and longitudinal slicing (`dGammaQExt_blockLeft`) yield the scalar Q-space Block BO lower bound
   directly on `(TorusPhotonSpace L, torusConj L, torusFreqOp L)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Matrix MatrixOrder

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### Shared Definitions: Block BO Constant and Magnetic Dirichlet Ground-State Energy -/

/-- Exact Block Born–Oppenheimer lower-bound constant from Paper I, Corollary 6.10. -/
def blockBOLowerConst (m s ν : ℕ) (lam e η N_b : ℝ) : ℝ :=
  let n_e : ℝ := ((m * s : ℕ) : ℝ)
  let β : ℝ := π / 6 * e * √lam
  let κ_s : ℝ := √(1 - η) * max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ))
  min (1 - 1 / (ν : ℝ) ^ 2) κ_s * pfFinfH1 3 lam β -
    (3 * √3 * π / 2 + 30) * n_e ^ 3 -
    (π ^ 2 / 2) * ((ν : ℝ) ^ 2 * e ^ 2 * n_e ^ 3 * (s : ℝ) ^ 3 / N_b)

/-- Magnetic Dirichlet electron ground-state energy on `U` for an arbitrary classical vector
potential `A : Vec3 → Vec3`: `inf_{ψ ∈ H¹_0(U), ‖ψ‖ = 1} (λ / 2) ∫_U |(∇ + i e A) ψ|²`. -/
def magDirichletGroundEnergy (U : Set Vec3) (lam e : ℝ) (A : Vec3 → Vec3) : ℝ :=
  ⨅ ψ : ElectronState U,
    (lam / 2) * ∫ x in U, magGradSq (fun y => e • A y) ψ.val ψ.grad x

lemma magDirichletGroundEnergy_nonneg {U : Set Vec3} {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ)
    (A : Vec3 → Vec3) : 0 ≤ magDirichletGroundEnergy U lam e A :=
  Real.iInf_nonneg fun _ =>
    mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
      magGradSq_nonneg _ _ _ _))

lemma magDirichletGroundEnergy_torusPhysField_eq (U : Set Vec3) (lam e : ℝ) (L : ℕ) (τ : Vec3)
    (q : EuclideanSpace ℝ (SincIdx L)) :
    magDirichletGroundEnergy U lam e (torusPhysFieldVecReal L τ q.ofLp) =
      electronGroundEnergy U lam e L τ q := rfl

lemma magDirichletGroundEnergy_congr_on {U : Set Vec3} (hU : MeasurableSet U) (lam e : ℝ)
    {A B : Vec3 → Vec3} (hAB : ∀ x ∈ U, A x = B x) :
    magDirichletGroundEnergy U lam e A = magDirichletGroundEnergy U lam e B := by
  unfold magDirichletGroundEnergy
  refine iInf_congr fun ψ => ?_
  congr 1
  refine setIntegral_congr_fun hU fun x hx => ?_
  unfold magGradSq
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [hAB x hx]

/-! ### Section 1: 1D & Multi-Dimensional Coherent-State Schrödinger Form Identity -/

section CoherentSchrodinger

/-- Smooth 1D radial bump `cohBump R t := eta0 ((t² - R²) / R²)`, equal to `1` on `[-R, R]`
and supported in `[-2 R, 2 R]` for `R > 0`. -/
def cohBump (R t : ℝ) : ℝ :=
  eta0 ((t ^ 2 - R ^ 2) / R ^ 2)

lemma contDiff_cohBump (R : ℝ) : ContDiff ℝ 1 (cohBump R) :=
  (contDiff_eta0.of_le (by simp)).comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const (R ^ 2))

lemma cohBump_nonneg (R t : ℝ) : 0 ≤ cohBump R t :=
  eta0_nonneg _

lemma cohBump_le_one (R t : ℝ) : cohBump R t ≤ 1 :=
  eta0_le_one _

lemma cohBump_eq_one_of_abs_le {R t : ℝ} (ht : |t| ≤ R) :
    cohBump R t = 1 := by
  apply eta0_of_nonpos
  have hsq : t ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsq) (sq_nonneg R)

lemma cohBump_eq_zero_of_two_mul_le_abs {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ |t|) :
    cohBump R t = 0 := by
  apply eta0_of_one_le
  rw [one_le_div (sq_pos_of_pos hR)]
  have hsq : (2 * R) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (by positivity) ht 2
  nlinarith [sq_pos_of_pos hR]

lemma hasDerivAt_cohBump (R t : ℝ) :
    HasDerivAt (cohBump R)
      (-(π / 2) * deriv Real.smoothTransition ((t ^ 2 - R ^ 2) / R ^ 2) *
        eta1 ((t ^ 2 - R ^ 2) / R ^ 2) * (2 * t / R ^ 2)) t := by
  have hinner : HasDerivAt (fun s : ℝ => (s ^ 2 - R ^ 2) / R ^ 2) (2 * t / R ^ 2) t := by
    have h1 := ((hasDerivAt_pow 2 t).sub_const (R ^ 2)).div_const (R ^ 2)
    convert h1 using 1; ring
  exact (hasDerivAt_eta0 ((t ^ 2 - R ^ 2) / R ^ 2)).comp t hinner

lemma abs_deriv_cohBump_le {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |deriv (cohBump R) t| ≤ 64 * π / R := by
  rw [(hasDerivAt_cohBump R t).deriv]
  set y : ℝ := (t ^ 2 - R ^ 2) / R ^ 2
  by_cases hbig : 1 ≤ y
  · rw [deriv_smoothTransition_eq_zero_of_one_le hbig]
    simp only [mul_zero, zero_mul, abs_zero]
    positivity
  · push Not at hbig
    have ht_le : |t| ≤ 2 * R := by
      have hsq : t ^ 2 < 2 * R ^ 2 := by
        have h1 := (div_lt_one (sq_pos_of_pos hR)).1 hbig
        linarith
      have hsq4 : |t| ^ 2 ≤ (2 * R) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_pos_of_pos hR]
      nlinarith [abs_nonneg t]
    have hds : |deriv Real.smoothTransition y| ≤ 32 := abs_deriv_smoothTransition_le y
    have he1 : |eta1 y| ≤ 1 := by
      rw [abs_of_nonneg (eta1_nonneg y)]; exact eta1_le_one y
    have h2t : |2 * t / R ^ 2| ≤ 4 / R := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hR)]
      have hRne : R ≠ 0 := hR.ne'
      calc 2 * |t| / R ^ 2 ≤ 2 * (2 * R) / R ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
        _ = 4 / R := by field_simp [hRne]; ring
    have hpi : 0 < π := pi_pos
    calc |-(π / 2) * deriv Real.smoothTransition y * eta1 y * (2 * t / R ^ 2)|
        = (π / 2) * |deriv Real.smoothTransition y| * |eta1 y| * |2 * t / R ^ 2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
      _ ≤ (π / 2) * 32 * 1 * (4 / R) := by
          have h1 : (π / 2) * |deriv Real.smoothTransition y| ≤ (π / 2) * 32 :=
            mul_le_mul_of_nonneg_left hds (by positivity)
          have h2 : (π / 2) * |deriv Real.smoothTransition y| * |eta1 y| ≤ (π / 2) * 32 * 1 :=
            mul_le_mul h1 he1 (abs_nonneg _) (by positivity)
          exact mul_le_mul h2 h2t (abs_nonneg _) (by positivity)
      _ = 64 * π / R := by ring

lemma tendsto_cohBump_atTop (t : ℝ) :
    Tendsto (fun n : ℕ => cohBump ((n : ℝ) + 1) t) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  exact (cohBump_eq_one_of_abs_le (by linarith)).symm

lemma tendsto_deriv_cohBump_atTop (t : ℝ) :
    Tendsto (fun n : ℕ => deriv (cohBump ((n : ℝ) + 1)) t) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => abs_deriv_cohBump_le (by positivity) t) ?_
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv, mul_zero] using hinv.const_mul (64 * π)

/-- Explicit 1D coherent-state Schrödinger wavefunction for frequency `λ > 0` and parameter `c : ℂ`:
`g_{λ, c}(t) = (λ / π)^{1/4} exp(-½ λ t² + √(2 λ) c t - ½ c²)`. -/
def coh1D (lam : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
    Complex.exp (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
      ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c * (t : ℂ) - c ^ 2 / 2)

/-- Exact first derivative `g'_{λ, c}(t) = (-λ t + √(2 λ) c) g_{λ, c}(t)` of `coh1D`. -/
def coh1D' (lam : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  (-((lam : ℂ) * (t : ℂ)) + ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c) * coh1D lam c t

lemma hasDerivAt_coh1D (lam : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (coh1D lam c) (coh1D' lam c t) t := by
  have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have hpow : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pow 2 t)
    simpa [Function.comp_def, Complex.ofReal_pow] using h
  have hexp_arg : HasDerivAt
      (fun s : ℝ => -((lam / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
        ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c * (s : ℂ) - c ^ 2 / 2)
      (-((lam : ℂ) * (t : ℂ)) + ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c) t := by
    have h1 := ((hpow.const_mul (-((lam / 2 : ℝ) : ℂ))).add
      (hofR.const_mul (((Real.sqrt (2 * lam) : ℝ) : ℂ) * c))).sub_const (c ^ 2 / 2)
    exact h1.congr_deriv (by push_cast; ring)
  have hcexp := hexp_arg.cexp
  have hmul := hcexp.const_mul ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ)
  exact hmul.congr_deriv (by unfold coh1D' coh1D; ring)

lemma contDiff_coh1D (lam : ℝ) (c : ℂ) : ContDiff ℝ 1 (coh1D lam c) := by
  unfold coh1D
  have hofR : ContDiff ℝ 1 (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    (((contDiff_const.mul (hofR.pow 2)).add (contDiff_const.mul hofR)).sub contDiff_const))

lemma norm_coh1D_eq {lam : ℝ} (hlam : 0 < lam) (c : ℂ) (t : ℝ) :
    ‖coh1D lam c t‖ =
      (Real.sqrt (Real.sqrt (lam / π)) * Real.exp ((c.re ^ 2 + c.im ^ 2) / 2)) *
        Real.exp (-(lam / 2) * (t - Real.sqrt (2 / lam) * c.re) ^ 2) := by
  unfold coh1D
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
    mul_assoc (Real.sqrt (Real.sqrt (lam / π))), ← Real.exp_add]
  congr 2
  have hre : (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
      ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c * (t : ℂ) - c ^ 2 / 2).re =
      -(lam / 2) * t ^ 2 + Real.sqrt (2 * lam) * c.re * t - (c.re ^ 2 - c.im ^ 2) / 2 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, sq,
      Complex.mul_im]
    ring
  rw [hre]
  have hsq1 : Real.sqrt (2 / lam) ^ 2 = 2 / lam := Real.sq_sqrt (by positivity)
  have hsq2 : lam * Real.sqrt (2 / lam) = Real.sqrt (2 * lam) := by
    have hl : lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam.le).symm
    calc lam * Real.sqrt (2 / lam)
        = Real.sqrt (lam ^ 2) * Real.sqrt (2 / lam) := by rw [← hl]
      _ = Real.sqrt (lam ^ 2 * (2 / lam)) := (Real.sqrt_mul (sq_nonneg lam) _).symm
      _ = Real.sqrt (2 * lam) := by congr 1; field_simp [hlam.ne']
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hcomb : (c.re ^ 2 + c.im ^ 2) / 2 + -(lam / 2) * (t - Real.sqrt (2 / lam) * c.re) ^ 2 =
      -(lam / 2) * t ^ 2 + (lam * Real.sqrt (2 / lam)) * c.re * t +
      (c.re ^ 2 + c.im ^ 2) / 2 - (lam / 2) * (Real.sqrt (2 / lam) ^ 2) * c.re ^ 2 := by ring
  rw [hcomb, hsq1, hsq2]
  field_simp [hlam_ne]
  ring

private lemma integrable_pow_mul_exp_neg_shift {a : ℝ} (ha : 0 < a) (s : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - s) ^ 2)) volume := by
  have hshift : Integrable (fun u : ℝ => |u + s| ^ k * Real.exp (-a * u ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ => Real.exp (-a * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq ha
    have hk : Integrable (fun u : ℝ => |u| ^ k * Real.exp (-a * u ^ 2)) volume := by
      have h := (integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
      refine h.congr (ae_of_all _ fun u => ?_)
      dsimp only
      rw [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hdom : Integrable (fun u : ℝ =>
        (2 : ℝ) ^ k * (|u| ^ k * Real.exp (-a * u ^ 2)) +
        ((2 : ℝ) ^ k * |s| ^ k) * Real.exp (-a * u ^ 2)) volume :=
      (hk.const_mul _).add (h0.const_mul _)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _))]
    have hpow : |u + s| ^ k ≤ (2 : ℝ) ^ k * (|u| ^ k + |s| ^ k) := by
      have h1 : |u + s| ≤ 2 * max |u| |s| := by
        have := abs_add_le u s
        linarith [le_max_left |u| |s|, le_max_right |u| |s|]
      have h2 : (max |u| |s|) ^ k ≤ |u| ^ k + |s| ^ k := by
        rcases le_total |u| |s| with hle | hle
        · rw [max_eq_right hle]; linarith [pow_nonneg (abs_nonneg u) k]
        · rw [max_eq_left hle]; linarith [pow_nonneg (abs_nonneg s) k]
      calc |u + s| ^ k ≤ (2 * max |u| |s|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
        _ = 2 ^ k * (max |u| |s|) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (|u| ^ k + |s| ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hexp := Real.exp_nonneg (-a * u ^ 2)
    have hmul := mul_le_mul_of_nonneg_right hpow hexp
    linarith
  simpa [sub_add_cancel] using hshift.comp_sub_right s

lemma integrable_pow_mul_norm_coh1D_mul {lam : ℝ} (hlam : 0 < lam) (c₁ c₂ : ℂ) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * (‖coh1D lam c₁ t‖ * ‖coh1D lam c₂ t‖)) volume := by
  -- Use `‖coh1D c₁ t‖ * ‖coh1D c₂ t‖ ≤ ½ (‖coh1D c₁ t‖² + ‖coh1D c₂ t‖²)`!
  have hsq : ∀ c : ℂ, Integrable (fun t : ℝ => |t| ^ k * ‖coh1D lam c t‖ ^ 2) volume := fun c => by
    set C := (Real.sqrt (Real.sqrt (lam / π)) * Real.exp ((c.re ^ 2 + c.im ^ 2) / 2)) ^ 2
    have heq : (fun t : ℝ => |t| ^ k * ‖coh1D lam c t‖ ^ 2) =
        fun t => C * (|t| ^ k * Real.exp (-lam * (t - Real.sqrt (2 / lam) * c.re) ^ 2)) := by
      ext t
      rw [norm_coh1D_eq hlam, mul_pow, ← Real.exp_nat_mul]
      dsimp only [C]
      have harg : (2 : ℕ) * (-(lam / 2) * (t - Real.sqrt (2 / lam) * c.re) ^ 2) =
          -lam * (t - Real.sqrt (2 / lam) * c.re) ^ 2 := by push_cast; ring
      rw [harg]; ring
    rw [heq]
    exact (integrable_pow_mul_exp_neg_shift hlam (Real.sqrt (2 / lam) * c.re) k).const_mul C
  refine ((hsq c₁).add (hsq c₂)).mono' (by
    have hc1 := (contDiff_coh1D lam c₁).continuous
    have hc2 := (contDiff_coh1D lam c₂).continuous
    fun_prop) (ae_of_all _ fun t => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
  have hab : ‖coh1D lam c₁ t‖ * ‖coh1D lam c₂ t‖ ≤ ‖coh1D lam c₁ t‖ ^ 2 + ‖coh1D lam c₂ t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖coh1D lam c₁ t‖ - ‖coh1D lam c₂ t‖),
      norm_nonneg (coh1D lam c₁ t), norm_nonneg (coh1D lam c₂ t)]
  have hmul := mul_le_mul_of_nonneg_left hab (pow_nonneg (abs_nonneg t) k)
  linarith

/-- Exact 1D coherent-state inner product: `∫ conj(g_{λ, c₁}(t)) g_{λ, c₂}(t) dt = exp(conj c₁ * c₂)`. -/
lemma integral_conj_coh1D_mul {lam : ℝ} (hlam : 0 < lam) (c₁ c₂ : ℂ) :
    ∫ t : ℝ, conj (coh1D lam c₁ t) * coh1D lam c₂ t = Complex.exp (conj c₁ * c₂) := by
  have h_std : ∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) *
      (conj (wickExp1DFun c₁ x) * wickExp1DFun c₂ x) = Complex.exp (conj c₁ * c₂) := by
    have hin : ⟪wickExp1D c₁, wickExp1D c₂⟫_ℂ = Complex.exp (conj c₁ * c₂) := inner_wickExp1D c₁ c₂
    rw [L2.inner_def] at hin
    have hcongr : ∫ x : ℝ, ⟪(wickExp1D c₁ : ℝ → ℂ) x, (wickExp1D c₂ : ℝ → ℂ) x⟫_ℂ ∂stdGauss1D =
        ∫ x : ℝ, conj (wickExp1DFun c₁ x) * wickExp1DFun c₂ x ∂stdGauss1D := by
      refine integral_congr_ae ?_
      filter_upwards [wickExp1D_coeFn c₁, wickExp1D_coeFn c₂] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hcongr, integral_stdGauss1D_eq_integral_pdf] at hin
    simpa only [Complex.real_smul] using hin
  have hsc := Measure.integral_comp_mul_left
    (g := fun x : ℝ => (gaussianPDFReal 0 1 x : ℂ) * (conj (wickExp1DFun c₁ x) * wickExp1DFun c₂ x))
    (Real.sqrt (2 * lam))
  have hc_pos : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.2 (by positivity)
  rw [Complex.real_smul, abs_of_pos (inv_pos.2 hc_pos), h_std] at hsc
  have hpt : ∀ t : ℝ,
      conj (coh1D lam c₁ t) * coh1D lam c₂ t =
        ((Real.sqrt (2 * lam) : ℝ) : ℂ) *
          ((gaussianPDFReal 0 1 (Real.sqrt (2 * lam) * t) : ℂ) *
            (conj (wickExp1DFun c₁ (Real.sqrt (2 * lam) * t)) *
              wickExp1DFun c₂ (Real.sqrt (2 * lam) * t))) := by
    intro t
    unfold coh1D wickExp1DFun
    rw [stdGauss1D_pdf, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
    have hcoef : ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
        ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) =
        ((Real.sqrt (2 * lam) : ℝ) : ℂ) * (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.sqrt_div hlam.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hsqp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
      field_simp [hsq2, hsqp]
    have hexp_eq :
        Complex.exp (conj (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
            ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₁ * (t : ℂ) - c₁ ^ 2 / 2)) *
          Complex.exp (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
            ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₂ * (t : ℂ) - c₂ ^ 2 / 2) =
        ((Real.exp (-((Real.sqrt (2 * lam) * t) ^ 2 / 2)) : ℝ) : ℂ) *
          (Complex.exp (conj (c₁ * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) - c₁ ^ 2 / 2)) *
            Complex.exp (c₂ * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) - c₂ ^ 2 / 2)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_div₀, map_ofNat,
        Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hsq : ((Real.sqrt (2 * lam) : ℝ) : ℂ) ^ 2 = (2 * lam : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
      linear_combination (t : ℂ) ^ 2 / 2 * hsq
    calc ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
            Complex.exp (conj (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
              ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₁ * (t : ℂ) - c₁ ^ 2 / 2)) *
          (((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
            Complex.exp (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
              ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₂ * (t : ℂ) - c₂ ^ 2 / 2))
        = (((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
            ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ)) *
          (Complex.exp (conj (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
              ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₁ * (t : ℂ) - c₁ ^ 2 / 2)) *
            Complex.exp (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
              ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₂ * (t : ℂ) - c₂ ^ 2 / 2)) := by ring
      _ = (((Real.sqrt (2 * lam) : ℝ) : ℂ) * (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ)) *
          (((Real.exp (-((Real.sqrt (2 * lam) * t) ^ 2 / 2)) : ℝ) : ℂ) *
            (Complex.exp (conj (c₁ * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) - c₁ ^ 2 / 2)) *
              Complex.exp (c₂ * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) - c₂ ^ 2 / 2))) := by
            rw [hcoef, hexp_eq]
      _ = _ := by push_cast; ring
  simp_rw [hpt, integral_const_mul, hsc]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
    Complex.ofReal_one, one_mul]

/-- 1D FTC Gaussian identity: `∫ (x² - a x - 1) exp(a x - x²/2) dx = 0` for every `a : ℂ`. -/
lemma integral_quad_sub_one_mul_cexp_eq_zero (a : ℂ) :
    ∫ x : ℝ, (((x : ℂ) ^ 2 - a * (x : ℂ) - 1) * Complex.exp (a * (x : ℂ) - (x : ℂ) ^ 2 / 2)) = 0 := by
  let F : ℝ → ℂ := fun x => -(x : ℂ) * Complex.exp (a * (x : ℂ) - (x : ℂ) ^ 2 / 2)
  have hderiv : ∀ x : ℝ,
      HasDerivAt F ((((x : ℂ) ^ 2 - a * (x : ℂ) - 1) *
        Complex.exp (a * (x : ℂ) - (x : ℂ) ^ 2 / 2))) x := fun x => by
    have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have hneg : HasDerivAt (fun s : ℝ => -(s : ℂ)) (-1 : ℂ) x := hofR.neg
    have harg : HasDerivAt (fun s : ℝ => a * (s : ℂ) - (s : ℂ) ^ 2 / 2) (a - (x : ℂ)) x := by
      have h1 := (hofR.const_mul a).sub ((hofR.pow 2).div_const 2)
      convert h1 using 1; ring
    have hmul := hneg.mul harg.cexp
    convert hmul using 1; ring
  have hnorm_F : ∀ x : ℝ,
      ‖F x‖ = Real.exp (a.re ^ 2 / 2) * (|x| * Real.exp (-((x - a.re) ^ 2 / 2))) := fun x => by
    dsimp only [F]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      mul_left_comm, ← Real.exp_add]
    congr 2
    have hre : (a * (x : ℂ) - (x : ℂ) ^ 2 / 2).re = a.re * x - x ^ 2 / 2 := by
      simp [Complex.mul_re, sq]
    rw [hre]; ring
  have hlim_pos : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm_F]
    have hbound : ∀ᶠ x : ℝ in atTop,
        Real.exp (a.re ^ 2 / 2) * (|x| * Real.exp (-((x - a.re) ^ 2 / 2))) ≤
          Real.exp (a.re ^ 2 / 2) * ((x + |a.re|) * (2 / (x - a.re) ^ 2)) := by
      filter_upwards [eventually_gt_atTop (max 0 (a.re + 1))] with x hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxa : 0 < x - a.re := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
      have hexp : Real.exp (-((x - a.re) ^ 2 / 2)) ≤ 2 / (x - a.re) ^ 2 := by
        have h1 : (x - a.re) ^ 2 / 2 ≤ Real.exp ((x - a.re) ^ 2 / 2) := by
          have := Real.add_one_le_exp ((x - a.re) ^ 2 / 2)
          linarith
        rw [Real.exp_neg, ← one_div]
        have hpos : 0 < (x - a.re) ^ 2 / 2 := by positivity
        have hinv := one_div_le_one_div_of_le hpos h1
        convert hinv using 1
        field_simp [hxa.ne']
      rw [abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith [abs_nonneg a.re]) hexp (Real.exp_nonneg _) (by linarith [abs_nonneg a.re]))
        (Real.exp_nonneg _)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound ?_
    have hrhs : Tendsto (fun x : ℝ => (x + |a.re|) * (2 / (x - a.re) ^ 2)) atTop (𝓝 0) := by
      have hrew : ∀ᶠ x : ℝ in atTop,
          (x + |a.re|) * (2 / (x - a.re) ^ 2) =
            2 * ((1 + (a.re + |a.re|) / (x - a.re)) / (x - a.re)) := by
        filter_upwards [eventually_gt_atTop (a.re + 1)] with x hx
        have hne : x - a.re ≠ 0 := by linarith
        field_simp [hne]; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have hsub : Tendsto (fun x : ℝ => x - a.re) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun x : ℝ => (x - a.re)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsub
      have hnum : Tendsto (fun x : ℝ => 1 + (a.re + |a.re|) / (x - a.re)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv, mul_zero] using
          tendsto_const_nhds.add (hinv.const_mul (a.re + |a.re|))
      simpa [div_eq_mul_inv, mul_zero] using (hnum.mul hinv).const_mul 2
    simpa [mul_zero] using hrhs.const_mul (Real.exp (a.re ^ 2 / 2))
  have hlim_neg : Tendsto F atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm_F]
    have hbound : ∀ᶠ x : ℝ in atBot,
        Real.exp (a.re ^ 2 / 2) * (|x| * Real.exp (-((x - a.re) ^ 2 / 2))) ≤
          Real.exp (a.re ^ 2 / 2) * ((-x + |a.re|) * (2 / (a.re - x) ^ 2)) := by
      filter_upwards [eventually_lt_atBot (min 0 (a.re - 1))] with x hx
      have hx0 : x < 0 := lt_of_lt_of_le hx (min_le_left _ _)
      have hax : 0 < a.re - x := by linarith [lt_of_lt_of_le hx (min_le_right _ _)]
      have hexp : Real.exp (-((x - a.re) ^ 2 / 2)) ≤ 2 / (a.re - x) ^ 2 := by
        have hsq_eq : (x - a.re) ^ 2 = (a.re - x) ^ 2 := by ring
        rw [hsq_eq]
        have h1 : (a.re - x) ^ 2 / 2 ≤ Real.exp ((a.re - x) ^ 2 / 2) := by
          have := Real.add_one_le_exp ((a.re - x) ^ 2 / 2); linarith
        rw [Real.exp_neg, ← one_div]
        have hinv := one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hax) two_pos) h1
        convert hinv using 1
        field_simp [hax.ne']
      rw [abs_of_neg hx0]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith [abs_nonneg a.re]) hexp (Real.exp_nonneg _) (by linarith [abs_nonneg a.re]))
        (Real.exp_nonneg _)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound ?_
    have hrhs : Tendsto (fun x : ℝ => (-x + |a.re|) * (2 / (a.re - x) ^ 2)) atBot (𝓝 0) := by
      have hrew : ∀ᶠ x : ℝ in atBot,
          (-x + |a.re|) * (2 / (a.re - x) ^ 2) =
            2 * ((1 + (|a.re| - a.re) / (a.re - x)) / (a.re - x)) := by
        filter_upwards [eventually_lt_atBot (a.re - 1)] with x hx
        have hne : a.re - x ≠ 0 := by linarith
        field_simp [hne]; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have hsub : Tendsto (fun x : ℝ => a.re - x) atBot atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_left atBot a.re tendsto_neg_atBot_atTop
      have hinv : Tendsto (fun x : ℝ => (a.re - x)⁻¹) atBot (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsub
      have hnum : Tendsto (fun x : ℝ => 1 + (|a.re| - a.re) / (a.re - x)) atBot (𝓝 1) := by
        simpa [div_eq_mul_inv, mul_zero] using
          tendsto_const_nhds.add (hinv.const_mul (|a.re| - a.re))
      simpa [div_eq_mul_inv, mul_zero] using (hnum.mul hinv).const_mul 2
    simpa [mul_zero] using hrhs.const_mul (Real.exp (a.re ^ 2 / 2))
  have hint : Integrable (fun x : ℝ =>
      (((x : ℂ) ^ 2 - a * (x : ℂ) - 1) * Complex.exp (a * (x : ℂ) - (x : ℂ) ^ 2 / 2))) volume := by
    have h0 := integrable_pow_mul_exp_neg_shift (a := (1 / 2 : ℝ)) (by norm_num) a.re 0
    have h1 := integrable_pow_mul_exp_neg_shift (a := (1 / 2 : ℝ)) (by norm_num) a.re 1
    have h2 := integrable_pow_mul_exp_neg_shift (a := (1 / 2 : ℝ)) (by norm_num) a.re 2
    have hdom : Integrable (fun x : ℝ =>
        Real.exp (a.re ^ 2 / 2) *
          ((|x| ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x - a.re) ^ 2)) +
            ‖a‖ * (|x| ^ 1 * Real.exp (-(1 / 2 : ℝ) * (x - a.re) ^ 2)) +
            (|x| ^ 0 * Real.exp (-(1 / 2 : ℝ) * (x - a.re) ^ 2)))) volume :=
      ((h2.add (h1.const_mul ‖a‖)).add h0).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (a * (x : ℂ) - (x : ℂ) ^ 2 / 2).re = a.re ^ 2 / 2 + -(1 / 2 : ℝ) * (x - a.re) ^ 2 := by
      simp [Complex.mul_re, sq]; ring
    rw [hre, Real.exp_add]
    have hpoly : ‖(x : ℂ) ^ 2 - a * (x : ℂ) - 1‖ ≤ |x| ^ 2 + ‖a‖ * |x| + 1 := by
      have htr1 := norm_sub_le ((x : ℂ) ^ 2 - a * (x : ℂ)) 1
      have htr2 := norm_sub_le ((x : ℂ) ^ 2) (a * (x : ℂ))
      simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at htr1 htr2 ⊢
      linarith
    have hexp1 := Real.exp_nonneg (a.re ^ 2 / 2)
    have hexp2 := Real.exp_nonneg (-(1 / 2 : ℝ) * (x - a.re) ^ 2)
    have hmul := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hexp1 hexp2)
    simp only [pow_one, pow_zero, one_mul]
    linarith
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint hlim_neg hlim_pos
  simpa using hftc

/-- Exact 1D harmonic-oscillator sesquilinear form on coherent states:
`½ ∫ (conj(g'_{c₁}) g'_{c₂} + (λ² t² - λ) conj(g_{c₁}) g_{c₂}) dt = λ conj(c₁) c₂ exp(conj c₁ * c₂)`. -/
lemma integral_coh1D_oscForm {lam : ℝ} (hlam : 0 < lam) (c₁ c₂ : ℂ) :
    ∫ t : ℝ, (1 / 2 : ℂ) *
        (conj (coh1D' lam c₁ t) * coh1D' lam c₂ t +
          (((lam ^ 2 * t ^ 2 - lam : ℝ) : ℂ) * (conj (coh1D lam c₁ t) * coh1D lam c₂ t))) =
      (lam : ℂ) * conj c₁ * c₂ * Complex.exp (conj c₁ * c₂) := by
  set a : ℂ := conj c₁ + c₂
  have hpt : ∀ t : ℝ,
      (1 / 2 : ℂ) * (conj (coh1D' lam c₁ t) * coh1D' lam c₂ t +
          (((lam ^ 2 * t ^ 2 - lam : ℝ) : ℂ) * (conj (coh1D lam c₁ t) * coh1D lam c₂ t))) =
        ((lam / 2 : ℂ) * ((Real.sqrt (2 * lam) * t : ℂ) ^ 2 - a * (Real.sqrt (2 * lam) * t : ℂ) - 1) *
          (conj (coh1D lam c₁ t) * coh1D lam c₂ t)) +
        ((lam : ℂ) * conj c₁ * c₂) * (conj (coh1D lam c₁ t) * coh1D lam c₂ t) := by
    intro t
    unfold coh1D'
    simp only [map_mul, map_add, map_neg, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (2 * lam) : ℝ) : ℂ) ^ 2 = (2 * lam : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    dsimp only [a]
    push_cast
    linear_combination
      (t : ℂ) ^ 2 * (lam / 2 : ℂ) * (conj (coh1D lam c₁ t) * coh1D lam c₂ t) * (-hsq) +
      conj c₁ * c₂ * (conj (coh1D lam c₁ t) * coh1D lam c₂ t) * hsq / 2
  -- Rewrite the first term using `x = √(2λ) t` and vanish via `integral_quad_sub_one_mul_cexp_eq_zero`!
  have h1_zero :
      ∫ t : ℝ, (lam / 2 : ℂ) *
          ((Real.sqrt (2 * lam) * t : ℂ) ^ 2 - a * (Real.sqrt (2 * lam) * t : ℂ) - 1) *
          (conj (coh1D lam c₁ t) * coh1D lam c₂ t) = 0 := by
    have hprod_eq : ∀ t : ℝ,
        conj (coh1D lam c₁ t) * coh1D lam c₂ t =
          (((Real.sqrt (lam / π) : ℝ) : ℂ) * Complex.exp (-(conj c₁ ^ 2 + c₂ ^ 2) / 2)) *
            Complex.exp (a * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) -
              ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) ^ 2 / 2) := by
      intro t
      unfold coh1D
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hcoef : ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
          ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) = ((Real.sqrt (lam / π) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      have hsq : ((Real.sqrt (2 * lam) : ℝ) : ℂ) ^ 2 = (2 * lam : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
      calc ((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
              Complex.exp (conj (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
                ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₁ * (t : ℂ) - c₁ ^ 2 / 2)) *
            (((Real.sqrt (Real.sqrt (lam / π)) : ℝ) : ℂ) *
              Complex.exp (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
                ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₂ * (t : ℂ) - c₂ ^ 2 / 2))
          = ((Real.sqrt (lam / π) : ℝ) : ℂ) *
            Complex.exp (conj (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
                ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₁ * (t : ℂ) - c₁ ^ 2 / 2) +
              (-((lam / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
                ((Real.sqrt (2 * lam) : ℝ) : ℂ) * c₂ * (t : ℂ) - c₂ ^ 2 / 2)) := by
              rw [Complex.exp_add, ← hcoef]; ring
        _ = (((Real.sqrt (lam / π) : ℝ) : ℂ) * Complex.exp (-(conj c₁ ^ 2 + c₂ ^ 2) / 2)) *
            Complex.exp (a * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) -
              ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) ^ 2 / 2) := by
              rw [mul_assoc ((Real.sqrt (lam / π) : ℝ) : ℂ), ← Complex.exp_add]
              congr 2
              simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_div₀, map_ofNat,
                Complex.conj_ofReal, Complex.ofReal_mul, a]
              push_cast
              linear_combination (t : ℂ) ^ 2 / 2 * hsq
    set K : ℂ := (lam / 2 : ℂ) * (((Real.sqrt (lam / π) : ℝ) : ℂ) * Complex.exp (-(conj c₁ ^ 2 + c₂ ^ 2) / 2))
    have hrew : (fun t : ℝ => (lam / 2 : ℂ) *
          ((Real.sqrt (2 * lam) * t : ℂ) ^ 2 - a * (Real.sqrt (2 * lam) * t : ℂ) - 1) *
          (conj (coh1D lam c₁ t) * coh1D lam c₂ t)) =
        fun t => K * ((((Real.sqrt (2 * lam) * t : ℝ) : ℂ) ^ 2 -
            a * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) - 1) *
          Complex.exp (a * ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) -
            ((Real.sqrt (2 * lam) * t : ℝ) : ℂ) ^ 2 / 2)) := by
      ext t; rw [hprod_eq t]; dsimp only [K]; push_cast; ring
    rw [hrew, integral_const_mul, Measure.integral_comp_mul_left
      (g := fun x : ℝ => (((x : ℂ) ^ 2 - a * (x : ℂ) - 1) *
        Complex.exp (a * (x : ℂ) - (x : ℂ) ^ 2 / 2))) (Real.sqrt (2 * lam)),
      integral_quad_sub_one_mul_cexp_eq_zero a, smul_zero, mul_zero]
  have hint1 : Integrable (fun t : ℝ => (lam / 2 : ℂ) *
      ((Real.sqrt (2 * lam) * t : ℂ) ^ 2 - a * (Real.sqrt (2 * lam) * t : ℂ) - 1) *
      (conj (coh1D lam c₁ t) * coh1D lam c₂ t)) volume := by
    have h0 := integrable_pow_mul_norm_coh1D_mul hlam c₁ c₂ 0
    have h1 := integrable_pow_mul_norm_coh1D_mul hlam c₁ c₂ 1
    have h2 := integrable_pow_mul_norm_coh1D_mul hlam c₁ c₂ 2
    have hdom : Integrable (fun t : ℝ =>
        (lam / 2) *
          ((2 * lam) * (|t| ^ 2 * (‖coh1D lam c₁ t‖ * ‖coh1D lam c₂ t‖)) +
            (‖a‖ * Real.sqrt (2 * lam)) * (|t| ^ 1 * (‖coh1D lam c₁ t‖ * ‖coh1D lam c₂ t‖)) +
            (|t| ^ 0 * (‖coh1D lam c₁ t‖ * ‖coh1D lam c₂ t‖)))) volume :=
      (((h2.const_mul _).add (h1.const_mul _)).add h0).const_mul _
    refine hdom.mono' (by
      have hc1 := (contDiff_coh1D lam c₁).continuous
      have hc2 := (contDiff_coh1D lam c₂).continuous
      fun_prop) (ae_of_all _ fun t => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    have hlam2 : ‖(lam / 2 : ℂ)‖ = lam / 2 := by
      rw [show (lam / 2 : ℂ) = ((lam / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hlam2]
    have hpoly : ‖(Real.sqrt (2 * lam) * t : ℂ) ^ 2 - a * (Real.sqrt (2 * lam) * t : ℂ) - 1‖ ≤
        2 * lam * |t| ^ 2 + ‖a‖ * Real.sqrt (2 * lam) * |t| + 1 := by
      have htr1 := norm_sub_le ((Real.sqrt (2 * lam) * t : ℂ) ^ 2 - a * (Real.sqrt (2 * lam) * t : ℂ)) 1
      have htr2 := norm_sub_le ((Real.sqrt (2 * lam) * t : ℂ) ^ 2) (a * (Real.sqrt (2 * lam) * t : ℂ))
      have hnr : ‖(Real.sqrt (2 * lam) * t : ℂ)‖ = Real.sqrt (2 * lam) * |t| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      have hnr2 : ‖(Real.sqrt (2 * lam) * t : ℂ) ^ 2‖ = 2 * lam * |t| ^ 2 := by
        rw [norm_pow, hnr, mul_pow, Real.sq_sqrt (by positivity)]
      rw [norm_one] at htr1
      rw [norm_mul, hnr, hnr2] at htr2
      linarith
    have hnn := mul_nonneg (norm_nonneg (coh1D lam c₁ t)) (norm_nonneg (coh1D lam c₂ t))
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hnn) (by positivity : 0 ≤ lam / 2)
    simp only [pow_one, pow_zero, one_mul]
    linarith
  have hint2 : Integrable (fun t : ℝ =>
      ((lam : ℂ) * conj c₁ * c₂) * (conj (coh1D lam c₁ t) * coh1D lam c₂ t)) volume := by
    have h0 := integrable_pow_mul_norm_coh1D_mul hlam c₁ c₂ 0
    refine (h0.const_mul ‖(lam : ℂ) * conj c₁ * c₂‖).mono' (by
      have hc1 := (contDiff_coh1D lam c₁).continuous
      have hc2 := (contDiff_coh1D lam c₂).continuous
      fun_prop) (ae_of_all _ fun t => ?_)
    simp
  simp_rw [hpt]
  rw [integral_add hint1 hint2, h1_zero, zero_add, integral_const_mul,
    integral_conj_coh1D_mul hlam c₁ c₂]

/-- Real-valued orthonormal basis invariance of `∑ i, ‖L (e i)‖²` for `L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ`. -/
lemma sum_norm_sq_clm_eq_onb {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    ∑ i : Fin d, ‖L (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 =
      ∑ a : Fin d, ‖L (b a)‖ ^ 2 := by
  let Lre : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := Complex.reCLM.comp L
  let Lim : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := Complex.imCLM.comp L
  let r₁ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm Lre
  let r₂ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm Lim
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖L v‖ ^ 2 = ‖⟪r₁, v⟫_ℝ‖ ^ 2 + ‖⟪r₂, v⟫_ℝ‖ ^ 2 := fun v => by
    have h1 : ⟪r₁, v⟫_ℝ = (L v).re := by
      change (InnerProductSpace.toDual ℝ _ r₁) v = _; simp [r₁, Lre]
    have h2 : ⟪r₂, v⟫_ℝ = (L v).im := by
      change (InnerProductSpace.toDual ℝ _ r₂) v = _; simp [r₂, Lim]
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, sq, sq]
  have hsum_onb : ∀ (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (r : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ‖⟪r, e a⟫_ℝ‖ ^ 2 = ‖r‖ ^ 2 := fun e r => by
    have hparseval := e.sum_sq_norm_inner_right r
    refine (Finset.sum_congr rfl fun a _ => ?_).trans hparseval
    rw [real_inner_comm]
  simp_rw [hnorm, Finset.sum_add_distrib,
    hsum_onb (EuclideanSpace.basisFun (Fin d) ℝ), hsum_onb b]

/-- Multi-dimensional coherent-state wavefunction in eigen-coordinates of `ω.PosDef`:
`cohNd hω c q := ∏ i, coh1D (λ_i) (c i) (eigMeasurableEquiv hω q i)`. -/
def cohNd {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (c : Fin d → ℂ)
    (q : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ i : Fin d, coh1D (hω.1.eigenvalues i) (c i) (eigMeasurableEquiv hω q i)

/-- Smooth compactly supported product cutoff in eigen-coordinates of `ω.PosDef`. -/
def cohCutNd {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (R : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, cohBump R (eigMeasurableEquiv hω q i)

lemma contDiff_eigMeasurableEquiv_coord {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (i : Fin d) : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin d) => eigMeasurableEquiv hω q i) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) => eigMeasurableEquiv hω q i) =
      fun q => (innerSL ℝ (hω.1.eigenvectorBasis i)) q := by
    ext q; exact eigMeasurableEquiv_apply hω q i
  rw [heq]
  exact (innerSL ℝ (hω.1.eigenvectorBasis i)).contDiff

private lemma contDiff_finsetProd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing F] [NormedAlgebra ℝ F] {α : Type*} (s : Finset α) (f : α → E → F)
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) : ContDiff ℝ 1 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : F)))
  | insert a s ha ih =>
    have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_cohNd {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (c : Fin d → ℂ) :
    ContDiff ℝ 1 (cohNd hω c) :=
  contDiff_finsetProd Finset.univ _ fun i _ =>
    (contDiff_coh1D (hω.1.eigenvalues i) (c i)).comp (contDiff_eigMeasurableEquiv_coord hω i)

lemma contDiff_cohCutNd {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (R : ℝ) :
    ContDiff ℝ 1 (cohCutNd hω R) :=
  contDiff_finsetProd Finset.univ _ fun i _ =>
    (contDiff_cohBump R).comp (contDiff_eigMeasurableEquiv_coord hω i)

lemma hasCompactSupport_cohCutNd {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    {R : ℝ} (hR : 0 < R) : HasCompactSupport (cohCutNd hω R) := by
  -- Supported inside the closed ball of radius `2 * √d * R`!
  have hsub : Function.support (cohCutNd hω R) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (d : ℝ) * (2 * R)) := by
    intro q hq
    rw [Function.mem_support] at hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin d, |eigMeasurableEquiv hω q i| ≤ 2 * R := fun i => by
      by_contra hlt
      push Not at hlt
      apply hq
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (cohBump_eq_zero_of_two_mul_le_abs hR hlt.le)
    have hnorm_sq : ‖q‖ ^ 2 = ∑ i : Fin d, (eigMeasurableEquiv hω q i) ^ 2 := by
      have hparseval := hω.1.eigenvectorBasis.sum_sq_norm_inner_right q
      rw [← hparseval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eigMeasurableEquiv_apply hω q i, Real.norm_eq_abs, sq_abs]
    have hsq_le : ‖q‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * (2 * R)) ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, (eigMeasurableEquiv hω q i) ^ 2
          ≤ ∑ _i : Fin d, (2 * R) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (d : ℝ) * (2 * R) ^ 2 := by simp
    nlinarith [norm_nonneg q, mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (by positivity : 0 ≤ 2 * R)]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) _).of_isClosed_subset
    isClosed_closure (closure_minimal hsub Metric.isClosed_closedBall)

lemma cohNd_ae_eq_finiteSchrodingerEquiv {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (c : Fin d → ℂ) :
    (finiteSchrodingerEquiv ω hω (wickExp (ofFinsuppLp (Finsupp.equivFunOnFinite.symm c))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] cohNd hω c := by
  let cf : Fin d →₀ ℂ := Finsupp.equivFunOnFinite.symm c
  have hcf : ∀ i : Fin d, cf i = c i := fun i => rfl
  have hwick : (wickExp (ofFinsuppLp cf) : (Fin d → ℝ) → ℂ) =ᵐ[qMeasure (Fin d)]
      fun x => ∏ i : Fin d, wickExp1DFun (c i) (x i) := by
    rw [wickExp_ofFinsuppLp]
    filter_upwards [wickExpFin_coeFn cf] with x hx
    rw [hx, wickExpFinFun_eq_prod_of_subset (Finset.subset_univ _)]
    exact Finset.prod_congr rfl fun i _ => by rw [hcf i]
  let sc : Fin d → ℝ := fun i => Real.sqrt (2 * hω.1.eigenvalues i)
  have hsc : ∀ i, 0 < sc i := fun i => Real.sqrt_pos.2 (by linarith [hω.eigenvalues_pos i])
  have hqmp : QuasiMeasurePreserving (Matrix.toLin' (Matrix.diagonal sc))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ)) := by
    have hdet : (Matrix.diagonal sc).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ => hsc i).ne'
    refine ⟨(LinearMap.continuous_on_pi _).measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hae_diag : (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos
        (wickExp (ofFinsuppLp cf)) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      fun y => ∏ i : Fin d, coh1D (hω.1.eigenvalues i) (c i) (y i) := by
    have hcomp := hqmp.ae (hwick.filter_mono (volume_absolutelyContinuous_qMeasure_fin d).ae_le)
    filter_upwards [diagSchrodingerEquiv_coeFn hω.eigenvalues_pos (wickExp (ofFinsuppLp cf)), hcomp]
      with y h1 h2
    have hlin : (fun i => Real.sqrt (2 * hω.1.eigenvalues i) * y i) =
        Matrix.toLin' (Matrix.diagonal sc) y := by
      ext i; simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, sc]
    rw [h1, diagSchrodingerFun, hlin, h2, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold coh1D wickExp1DFun
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, sc, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hmp := measurePreserving_eigMeasurableEquiv hω
  filter_upwards [compMeasurePreservingEquiv_coeFn (eigMeasurableEquiv hω) hmp
      (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos (wickExp (ofFinsuppLp cf))),
    hmp.quasiMeasurePreserving.ae hae_diag] with q h1 h2
  change (compMeasurePreservingEquiv (eigMeasurableEquiv hω) hmp
      (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos (wickExp (ofFinsuppLp cf))) :
        EuclideanSpace ℝ (Fin d) → ℂ) q = _
  rw [h1, Function.comp_apply, h2]
  rfl

/-- Coordinate `a` of `eigMeasurableEquiv hω (q + t • b_eig a)` shifts by `t` while other coordinates
stay fixed. -/
lemma eigMeasurableEquiv_add_smul_eig {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (q : EuclideanSpace ℝ (Fin d)) (a : Fin d) (t : ℝ) :
    eigMeasurableEquiv hω (q + t • hω.1.eigenvectorBasis a) =
      Function.update (eigMeasurableEquiv hω q) a (eigMeasurableEquiv hω q a + t) := by
  ext j
  rw [eigMeasurableEquiv_apply hω, inner_add_right, inner_smul_right,
    ← eigMeasurableEquiv_apply hω]
  by_cases hja : j = a
  · subst hja
    rw [Function.update_self, real_inner_self_eq_norm_sq, hω.1.eigenvectorBasis.orthonormal.1 j]
    ring
  · rw [Function.update_of_ne hja, orthonormal_iff_ite.1 hω.1.eigenvectorBasis.orthonormal j a,
      ite_eq_right hja, mul_zero, add_zero]

/-- Directional derivative along `b_eig a` of a cutoff coherent state `cohCutNd R * cohNd c`. -/
lemma fderiv_cohCutNd_mul_cohNd_apply_eig {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (R : ℝ) (c : Fin d → ℂ) (q : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    fderiv ℝ (fun p => (cohCutNd hω R p : ℂ) * cohNd hω c p) q (hω.1.eigenvectorBasis a) =
      (∏ j ∈ Finset.univ.erase a,
        ((cohBump R (eigMeasurableEquiv hω q j) : ℂ) *
          coh1D (hω.1.eigenvalues j) (c j) (eigMeasurableEquiv hω q j))) *
      ((((deriv (cohBump R) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) *
          coh1D (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a)) +
        ((cohBump R (eigMeasurableEquiv hω q a) : ℂ) *
          coh1D' (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a))) := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun p => (cohCutNd hω R p : ℂ) * cohNd hω c p
  have hf_diff : DifferentiableAt ℝ f q :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_cohCutNd hω R)).mul
      (contDiff_cohNd hω c)).differentiable one_ne_zero q
  have h1 : HasDerivAt (fun t : ℝ => f (q + t • hω.1.eigenvectorBasis a))
      (fderiv ℝ f q (hω.1.eigenvectorBasis a)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => q + t • hω.1.eigenvectorBasis a)
        (hω.1.eigenvectorBasis a) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (hω.1.eigenvectorBasis a)).const_add q
    have hf0 : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • hω.1.eigenvectorBasis a) := by
      simpa [zero_smul, add_zero] using hf_diff.hasFDerivAt
    exact hf0.comp_hasDerivAt (0 : ℝ) hline
  let C : ℂ := ∏ j ∈ Finset.univ.erase a,
    ((cohBump R (eigMeasurableEquiv hω q j) : ℂ) *
      coh1D (hω.1.eigenvalues j) (c j) (eigMeasurableEquiv hω q j))
  have hline_eq : (fun t : ℝ => f (q + t • hω.1.eigenvectorBasis a)) =
      fun t => C * (((cohBump R (eigMeasurableEquiv hω q a + t) : ℝ) : ℂ) *
        coh1D (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a + t)) := by
    ext t
    dsimp only [f, cohCutNd, cohNd, C]
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      eigMeasurableEquiv_add_smul_eig hω q a t, Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : HasDerivAt (fun t : ℝ => f (q + t • hω.1.eigenvectorBasis a))
      (C * ((((deriv (cohBump R) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) *
          coh1D (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a)) +
        ((cohBump R (eigMeasurableEquiv hω q a) : ℂ) *
          coh1D' (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a)))) (0 : ℝ) := by
    rw [hline_eq]
    have hshift : HasDerivAt (fun t : ℝ => eigMeasurableEquiv hω q a + t) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (eigMeasurableEquiv hω q a)
    have hbd_at : HasDerivAt (cohBump R) (deriv (cohBump R) (eigMeasurableEquiv hω q a))
        (eigMeasurableEquiv hω q a) :=
      ((contDiff_cohBump R).differentiable one_ne_zero _).hasDerivAt
    have hbd0 : HasDerivAt (cohBump R) (deriv (cohBump R) (eigMeasurableEquiv hω q a))
        (eigMeasurableEquiv hω q a + (0 : ℝ)) := by
      simpa [add_zero] using hbd_at
    have hbR : HasDerivAt (fun t : ℝ => cohBump R (eigMeasurableEquiv hω q a + t))
        (deriv (cohBump R) (eigMeasurableEquiv hω q a)) (0 : ℝ) := by
      have h := hbd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hshift
      simpa [Function.comp_def] using h
    have hbC : HasDerivAt (fun t : ℝ => ((cohBump R (eigMeasurableEquiv hω q a + t) : ℝ) : ℂ))
        ((deriv (cohBump R) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) (0 : ℝ) := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hbR
      simpa [Function.comp_def] using h
    have hg0 : HasDerivAt (coh1D (hω.1.eigenvalues a) (c a))
        (coh1D' (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a))
        (eigMeasurableEquiv hω q a + (0 : ℝ)) := by
      simpa [add_zero] using hasDerivAt_coh1D (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a)
    have hg : HasDerivAt (fun t : ℝ => coh1D (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a + t))
        (coh1D' (hω.1.eigenvalues a) (c a) (eigMeasurableEquiv hω q a)) (0 : ℝ) := by
      have h := hg0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hshift
      simpa [Function.comp_def] using h
    have hprod := (hbC.mul hg).const_mul C
    simpa [add_zero] using hprod
  exact h1.unique h2

/-- Multi-dimensional `quadForm (ω * ω) q = ∑ a, (λ_a)² (eigMeasurableEquiv hω q a)²`. -/
lemma eig_quad_sq_eq_quadForm {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (q : EuclideanSpace ℝ (Fin d)) :
    quadForm (ω * ω) q = ∑ a : Fin d, (hω.1.eigenvalues a) ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 := by
  let b := hω.1.eigenvectorBasis
  have hq : q = ∑ a : Fin d, (eigMeasurableEquiv hω q a) • b a := by
    dsimp only [b]; simp_rw [eigMeasurableEquiv_apply hω]; exact (hω.1.eigenvectorBasis.sum_repr' q).symm
  have hω2_eig : ∀ a : Fin d, (ω * ω) *ᵥ (b a).ofLp = (hω.1.eigenvalues a ^ 2) • (b a).ofLp := fun a => by
    rw [← Matrix.mulVec_mulVec, hω.1.mulVec_eigenvectorBasis a, Matrix.mulVec_smul,
      hω.1.mulVec_eigenvectorBasis a, smul_smul, sq]
  have hω2q : (ω * ω) *ᵥ q.ofLp =
      (∑ a : Fin d, (hω.1.eigenvalues a ^ 2 * eigMeasurableEquiv hω q a) • b a).ofLp := by
    conv_lhs => rw [hq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hω2_eig a, smul_smul, mul_comm]
  unfold quadForm
  rw [hω2q, show dotProduct q.ofLp (∑ a : Fin d,
      (hω.1.eigenvalues a ^ 2 * eigMeasurableEquiv hω q a) • b a).ofLp =
      ⟪q, ∑ a : Fin d, (hω.1.eigenvalues a ^ 2 * eigMeasurableEquiv hω q a) • b a⟫_ℝ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_right, real_inner_comm, ← eigMeasurableEquiv_apply hω q a]
  ring

/-- Trace of a real symmetric matrix equals the sum of its eigenvalues. -/
lemma realSymm_trace_eq_sum_eigenvalues {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.IsHermitian) :
    ω.trace = ∑ a : Fin d, hω.eigenvalues a := by
  simpa using hω.trace_eq_sum_eigenvalues

/-- Helper: lift real eigenbasis `hω.1.eigenvectorBasis` of `ω` to a `coordConj`-real `HilbertBasis`
of `EuclideanSpace ℂ (Fin d)`. -/
def eigHilbertBasis {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) :
    HilbertBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun a : Fin d => WithLp.toLp 2 (fun i : Fin d => ((hω.1.eigenvectorBasis a).ofLp i : ℂ)))
    (by
      rw [orthonormal_iff_ite]
      intro a b
      rw [PiLp.inner_apply]
      have hre := orthonormal_iff_ite.1 hω.1.eigenvectorBasis.orthonormal a b
      rw [PiLp.inner_apply] at hre
      have hsum : ∑ i : Fin d, ⟪(((hω.1.eigenvectorBasis a).ofLp i : ℝ) : ℂ),
          (((hω.1.eigenvectorBasis b).ofLp i : ℝ) : ℂ)⟫_ℂ =
          ((∑ i : Fin d, ⟪(hω.1.eigenvectorBasis a).ofLp i, (hω.1.eigenvectorBasis b).ofLp i⟫_ℝ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [RCLike.inner_apply]
      rw [hsum, hre]
      split_ifs <;> simp)
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_orthogonal] at hx
      ext i
      have hre_orth : ∀ a : Fin d,
          ⟪hω.1.eigenvectorBasis a, WithLp.toLp 2 (fun j => (x.ofLp j).re)⟫_ℝ = 0 := fun a => by
        have h := congrArg Complex.re (hx _ (Submodule.subset_span ⟨a, rfl⟩))
        rw [PiLp.inner_apply, Complex.re_sum] at h
        rw [PiLp.inner_apply]
        simpa [RCLike.inner_apply] using h
      have him_orth : ∀ a : Fin d,
          ⟪hω.1.eigenvectorBasis a, WithLp.toLp 2 (fun j => (x.ofLp j).im)⟫_ℝ = 0 := fun a => by
        have h := congrArg Complex.im (hx _ (Submodule.subset_span ⟨a, rfl⟩))
        rw [PiLp.inner_apply, Complex.im_sum] at h
        rw [PiLp.inner_apply]
        simpa [RCLike.inner_apply] using h
      have hre0 : WithLp.toLp 2 (fun j => (x.ofLp j).re) = (0 : EuclideanSpace ℝ (Fin d)) := by
        rw [← hω.1.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (fun j => (x.ofLp j).re))]
        exact Finset.sum_eq_zero fun a _ => by simp [hre_orth a]
      have him0 : WithLp.toLp 2 (fun j => (x.ofLp j).im) = (0 : EuclideanSpace ℝ (Fin d)) := by
        rw [← hω.1.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (fun j => (x.ofLp j).im))]
        exact Finset.sum_eq_zero fun a _ => by simp [him_orth a]
      apply Complex.ext
      · exact congrFun (congrArg WithLp.ofLp hre0) i
      · exact congrFun (congrArg WithLp.ofLp him0) i)

lemma eigHilbertBasis_apply {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (a i : Fin d) :
    (eigHilbertBasis hω a).ofLp i = ((hω.1.eigenvectorBasis a).ofLp i : ℂ) := by
  simp [eigHilbertBasis]

lemma eigHilbertBasis_isReal {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (a : Fin d) :
    (coordConj d).toEquiv (eigHilbertBasis hω a) = eigHilbertBasis hω a := by
  ext i
  rw [coordConj_apply, eigHilbertBasis_apply, Complex.conj_ofReal]

lemma realMatCLM_eigHilbertBasis {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) (a : Fin d) :
    realMatCLM ω (eigHilbertBasis hω a) = (hω.1.eigenvalues a : ℂ) • eigHilbertBasis hω a := by
  ext i
  rw [realMatCLM_apply, PiLp.smul_apply, smul_eq_mul, eigHilbertBasis_apply]
  have heig := congrFun (hω.1.mulVec_eigenvectorBasis a) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  calc ∑ j : Fin d, (ω i j : ℂ) * (eigHilbertBasis hω a).ofLp j
      = ∑ j : Fin d, ((ω i j * (hω.1.eigenvectorBasis a).ofLp j : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun j _ => by rw [eigHilbertBasis_apply, Complex.ofReal_mul]
    _ = ((∑ j : Fin d, ω i j * (hω.1.eigenvectorBasis a).ofLp j : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
    _ = ((hω.1.eigenvalues a * (hω.1.eigenvectorBasis a).ofLp i : ℝ) : ℂ) := by rw [heig]
    _ = (hω.1.eigenvalues a : ℂ) * ((hω.1.eigenvectorBasis a).ofLp i : ℂ) := Complex.ofReal_mul _ _

/-- Cutoff limit of the multi-dimensional harmonic-oscillator sesquilinear form on a pair of
coherent states `(c₁, c₂)`: converges as `n → ∞` (`R = n + 1`) to
`(∑ a, λ_a conj(c₁ a) c₂ a) * exp(∑ j, conj(c₁ j) c₂ j)`. -/
lemma tendsto_oscSesq_cohCut_pair {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (c₁ c₂ : Fin d → ℂ) :
    let F : ℕ → (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ := fun n c q =>
      (cohCutNd hω ((n : ℝ) + 1) q : ℂ) * cohNd hω c q
    Tendsto (fun n : ℕ =>
      (1 / 2 : ℂ) * ((∑ a : Fin d,
          ∫ q : EuclideanSpace ℝ (Fin d),
            conj (fderiv ℝ (F n c₁) q (hω.1.eigenvectorBasis a)) *
              fderiv ℝ (F n c₂) q (hω.1.eigenvectorBasis a)) +
        ∫ q : EuclideanSpace ℝ (Fin d),
          ((quadForm (ω * ω) q : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q)) -
      (1 / 2 : ℂ) * ((ω.trace : ℝ) : ℂ) *
        ∫ q : EuclideanSpace ℝ (Fin d), conj (F n c₁ q) * F n c₂ q)
      atTop
      (𝓝 ((∑ a : Fin d, (hω.1.eigenvalues a : ℂ) * conj (c₁ a) * c₂ a) *
        Complex.exp (∑ j : Fin d, conj (c₁ j) * c₂ j))) := by
  intro F
  let lam := hω.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hω.eigenvalues_pos
  have hmp := measurePreserving_eigMeasurableEquiv hω
  -- Step 1: 1D cutoff integral limits for each coordinate `j : Fin d`.
  have h1D_in : ∀ j : Fin d,
      Tendsto (fun n : ℕ =>
        ∫ t : ℝ, ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam j) (c₁ j) t) *
          (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam j) (c₂ j) t))
        atTop (𝓝 (Complex.exp (conj (c₁ j) * c₂ j))) := fun j => by
    rw [← integral_conj_coh1D_mul (hlam j) (c₁ j) (c₂ j)]
    refine tendsto_integral_of_dominated_convergence
      (fun t => |t| ^ 0 * (‖coh1D (lam j) (c₁ j) t‖ * ‖coh1D (lam j) (c₂ j) t‖))
      (fun n => by
        have hb := (contDiff_cohBump ((n : ℝ) + 1)).continuous
        have hc1 := (contDiff_coh1D (lam j) (c₁ j)).continuous
        have hc2 := (contDiff_coh1D (lam j) (c₂ j)).continuous
        fun_prop)
      (integrable_pow_mul_norm_coh1D_mul (hlam j) (c₁ j) (c₂ j) 0)
      (fun n => ae_of_all _ fun t => by
        rw [pow_zero, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg (cohBump_nonneg _ _)]
        have hle1 := cohBump_le_one ((n : ℝ) + 1) t
        have hnn := cohBump_nonneg ((n : ℝ) + 1) t
        have h1 : cohBump ((n : ℝ) + 1) t * ‖coh1D (lam j) (c₁ j) t‖ ≤ ‖coh1D (lam j) (c₁ j) t‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hle1
        have h2 : cohBump ((n : ℝ) + 1) t * ‖coh1D (lam j) (c₂ j) t‖ ≤ ‖coh1D (lam j) (c₂ j) t‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hle1
        exact mul_le_mul h1 h2 (mul_nonneg hnn (norm_nonneg _)) (norm_nonneg _))
      (ae_of_all _ fun t => by
        have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cohBump_atTop t)
        simpa [Complex.ofReal_one, one_mul] using
          (hb.mul tendsto_const_nhds).mul (hb.mul tendsto_const_nhds))
  have h1D_osc : ∀ a : Fin d,
      Tendsto (fun n : ℕ =>
        ∫ t : ℝ, (1 / 2 : ℂ) *
          (conj (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t) *
            (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₂ a) t) +
            ((lam a ^ 2 * t ^ 2 - lam a : ℝ) : ℂ) *
              (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam a) (c₁ a) t) *
                (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t))))
        atTop (𝓝 ((lam a : ℂ) * conj (c₁ a) * c₂ a * Complex.exp (conj (c₁ a) * c₂ a))) := fun a => by
    rw [← integral_coh1D_oscForm (hlam a) (c₁ a) (c₂ a)]
    set K₁ : ℝ := 64 * π + Real.sqrt (2 * lam a) * ‖c₁ a‖
    set K₂ : ℝ := 64 * π + Real.sqrt (2 * lam a) * ‖c₂ a‖
    have hlama : 0 < lam a := hlam a
    have hK₁ : 0 ≤ K₁ := by positivity
    have hK₂ : 0 ≤ K₂ := by positivity
    let dom : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) *
        ((2 * lam a ^ 2) * (|t| ^ 2 * (‖coh1D (lam a) (c₁ a) t‖ * ‖coh1D (lam a) (c₂ a) t‖)) +
         (lam a * (K₁ + K₂)) * (|t| ^ 1 * (‖coh1D (lam a) (c₁ a) t‖ * ‖coh1D (lam a) (c₂ a) t‖)) +
         (K₁ * K₂ + lam a) * (|t| ^ 0 * (‖coh1D (lam a) (c₁ a) t‖ * ‖coh1D (lam a) (c₂ a) t‖)))
    have hdom_int : Integrable dom volume :=
      ((((integrable_pow_mul_norm_coh1D_mul (hlam a) (c₁ a) (c₂ a) 2).const_mul _).add
        ((integrable_pow_mul_norm_coh1D_mul (hlam a) (c₁ a) (c₂ a) 1).const_mul _)).add
        ((integrable_pow_mul_norm_coh1D_mul (hlam a) (c₁ a) (c₂ a) 0).const_mul _)).const_mul _
    refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro n
      have hbd_cont : Continuous (deriv (cohBump ((n : ℝ) + 1))) :=
        (contDiff_cohBump ((n : ℝ) + 1)).continuous_deriv le_rfl
      have hb := (contDiff_cohBump ((n : ℝ) + 1)).continuous
      have hc1 := (contDiff_coh1D (lam a) (c₁ a)).continuous
      have hc2 := (contDiff_coh1D (lam a) (c₂ a)).continuous
      have hc1' : Continuous (coh1D' (lam a) (c₁ a)) := by unfold coh1D'; fun_prop
      have hc2' : Continuous (coh1D' (lam a) (c₂ a)) := by unfold coh1D'; fun_prop
      fun_prop
    · intro n
      refine ae_of_all _ fun t => ?_
      have hderiv_bd : |deriv (cohBump ((n : ℝ) + 1)) t| ≤ 64 * π := by
        have h1 := abs_deriv_cohBump_le (R := (n : ℝ) + 1) (by positivity) t
        have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact h1.trans (div_le_self (by positivity) hR1)
      have hb_bd : ‖((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (cohBump_nonneg _ _)]; exact cohBump_le_one _ _
      have hfac : ∀ (c : ℂ) (K : ℝ), K = 64 * π + Real.sqrt (2 * lam a) * ‖c‖ →
          ‖((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) c t +
            ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) c t‖ ≤
          (lam a * |t| + K) * ‖coh1D (lam a) c t‖ := fun c K hK => by
        unfold coh1D'
        have htr := norm_add_le
          (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) c t)
          (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) *
            ((-((lam a : ℂ) * (t : ℂ)) + ((Real.sqrt (2 * lam a) : ℝ) : ℂ) * c) * coh1D (lam a) c t))
        have h1 : ‖((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) c t‖ ≤
            (64 * π) * ‖coh1D (lam a) c t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hderiv_bd (norm_nonneg _)
        have h2 : ‖((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) *
              ((-((lam a : ℂ) * (t : ℂ)) + ((Real.sqrt (2 * lam a) : ℝ) : ℂ) * c) * coh1D (lam a) c t)‖ ≤
            (lam a * |t| + Real.sqrt (2 * lam a) * ‖c‖) * ‖coh1D (lam a) c t‖ := by
          rw [norm_mul, norm_mul]
          have hlin : ‖-((lam a : ℂ) * (t : ℂ)) + ((Real.sqrt (2 * lam a) : ℝ) : ℂ) * c‖ ≤
              lam a * |t| + Real.sqrt (2 * lam a) * ‖c‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (hlam a).le, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          calc ‖((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ)‖ *
                (‖-((lam a : ℂ) * (t : ℂ)) + ((Real.sqrt (2 * lam a) : ℝ) : ℂ) * c‖ * ‖coh1D (lam a) c t‖)
              ≤ 1 * ((lam a * |t| + Real.sqrt (2 * lam a) * ‖c‖) * ‖coh1D (lam a) c t‖) :=
                mul_le_mul hb_bd (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
            _ = _ := one_mul _
        rw [hK]; linarith
      have hf1 := hfac (c₁ a) K₁ rfl
      have hf2 := hfac (c₂ a) K₂ rfl
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (norm_add_le _ _).trans ?_
      have hterm1 : ‖conj (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t) *
            (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₂ a) t)‖ ≤
          (lam a * |t| + K₁) * (lam a * |t| + K₂) * (‖coh1D (lam a) (c₁ a) t‖ * ‖coh1D (lam a) (c₂ a) t‖) := by
        rw [norm_mul, Complex.norm_conj]
        calc _ ≤ ((lam a * |t| + K₁) * ‖coh1D (lam a) (c₁ a) t‖) *
              ((lam a * |t| + K₂) * ‖coh1D (lam a) (c₂ a) t‖) :=
            mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hterm2 : ‖((lam a ^ 2 * t ^ 2 - lam a : ℝ) : ℂ) *
            (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam a) (c₁ a) t) *
              (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t))‖ ≤
          (lam a ^ 2 * |t| ^ 2 + lam a) * (‖coh1D (lam a) (c₁ a) t‖ * ‖coh1D (lam a) (c₂ a) t‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_mul,
          Complex.norm_conj]
        have hpot : |lam a ^ 2 * t ^ 2 - lam a| ≤ lam a ^ 2 * |t| ^ 2 + lam a := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_pos (hlam a), sq_abs]
        have hbprod : ‖((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ)‖ * ‖coh1D (lam a) (c₁ a) t‖ *
            (‖((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ)‖ * ‖coh1D (lam a) (c₂ a) t‖) ≤
            ‖coh1D (lam a) (c₁ a) t‖ * ‖coh1D (lam a) (c₂ a) t‖ :=
          mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hb_bd)
            (mul_le_of_le_one_left (norm_nonneg _) hb_bd) (by positivity) (norm_nonneg _)
        exact mul_le_mul hpot hbprod (by positivity) (by positivity)
      simp only [pow_one, pow_zero, one_mul]
      linarith
    · refine ae_of_all _ fun t => ?_
      have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cohBump_atTop t)
      have hdb := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_deriv_cohBump_atTop t)
      have h1 : Tendsto (fun n : ℕ =>
          ((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
            ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t)
          atTop (𝓝 (coh1D' (lam a) (c₁ a) t)) := by
        simpa [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add] using
          (hdb.mul tendsto_const_nhds).add (hb.mul tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ =>
          ((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t +
            ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₂ a) t)
          atTop (𝓝 (coh1D' (lam a) (c₂ a) t)) := by
        simpa [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add] using
          (hdb.mul tendsto_const_nhds).add (hb.mul tendsto_const_nhds)
      have h3 : Tendsto (fun n : ℕ =>
          ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam a) (c₁ a) t) *
            (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t))
          atTop (𝓝 (conj (coh1D (lam a) (c₁ a) t) * coh1D (lam a) (c₂ a) t)) := by
        simpa [Complex.ofReal_one, one_mul] using
          (hb.mul tendsto_const_nhds).mul (hb.mul tendsto_const_nhds)
      exact tendsto_const_nhds.mul (((Complex.continuous_conj.continuousAt.tendsto.comp h1).mul h2).add
        (tendsto_const_nhds.mul h3))
  -- Step 2: Factor each `n`-th d-dimensional integral as a finite product of 1D integrals!
  have hterm_eq : ∀ n : ℕ,
      (1 / 2 : ℂ) * ((∑ a : Fin d,
          ∫ q : EuclideanSpace ℝ (Fin d),
            conj (fderiv ℝ (F n c₁) q (hω.1.eigenvectorBasis a)) *
              fderiv ℝ (F n c₂) q (hω.1.eigenvectorBasis a)) +
        ∫ q : EuclideanSpace ℝ (Fin d),
          ((quadForm (ω * ω) q : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q)) -
      (1 / 2 : ℂ) * ((ω.trace : ℝ) : ℂ) *
        ∫ q : EuclideanSpace ℝ (Fin d), conj (F n c₁ q) * F n c₂ q =
      ∑ a : Fin d,
        (∫ t : ℝ, (1 / 2 : ℂ) *
          (conj (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t) *
            (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₂ a) t) +
            ((lam a ^ 2 * t ^ 2 - lam a : ℝ) : ℂ) *
              (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam a) (c₁ a) t) *
                (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t)))) *
        ∏ j ∈ Finset.univ.erase a,
          ∫ t : ℝ, ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam j) (c₁ j) t) *
            (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam j) (c₂ j) t) := fun n => by
    let p_in : Fin d → ℝ → ℂ := fun j t =>
      ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam j) (c₁ j) t) *
        (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam j) (c₂ j) t)
    let p_kin : Fin d → ℝ → ℂ := fun a t =>
      conj (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
          ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t) *
        (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t +
          ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₂ a) t)
    have hprod_in : ∫ q : EuclideanSpace ℝ (Fin d), conj (F n c₁ q) * F n c₂ q =
        ∏ j : Fin d, ∫ t : ℝ, p_in j t := by
      have h1 : ∀ q : EuclideanSpace ℝ (Fin d),
          conj (F n c₁ q) * F n c₂ q = ∏ j : Fin d, p_in j (eigMeasurableEquiv hω q j) := fun q => by
        dsimp only [F, cohCutNd, cohNd, p_in]
        rw [map_mul, Complex.conj_ofReal, Complex.ofReal_prod, map_prod,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [hmp.integral_comp' (f := eigMeasurableEquiv hω) (g := fun y : Fin d → ℝ => ∏ j : Fin d, p_in j (y j)),
        integral_fin_nat_prod_volume_eq_prod]
    have hprod_kin : ∀ a : Fin d,
        ∫ q : EuclideanSpace ℝ (Fin d),
          conj (fderiv ℝ (F n c₁) q (hω.1.eigenvectorBasis a)) *
            fderiv ℝ (F n c₂) q (hω.1.eigenvectorBasis a) =
        (∫ t : ℝ, p_kin a t) * ∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t := fun a => by
      let g : Fin d → ℝ → ℂ := fun j t => if j = a then p_kin a t else p_in j t
      have h1 : ∀ q : EuclideanSpace ℝ (Fin d),
          conj (fderiv ℝ (F n c₁) q (hω.1.eigenvectorBasis a)) *
            fderiv ℝ (F n c₂) q (hω.1.eigenvectorBasis a) =
          ∏ j : Fin d, g j (eigMeasurableEquiv hω q j) := fun q => by
        let P₁ : ℂ := ∏ j ∈ Finset.univ.erase a,
          ((cohBump ((n : ℝ) + 1) (eigMeasurableEquiv hω q j) : ℂ) *
            coh1D (lam j) (c₁ j) (eigMeasurableEquiv hω q j))
        let P₂ : ℂ := ∏ j ∈ Finset.univ.erase a,
          ((cohBump ((n : ℝ) + 1) (eigMeasurableEquiv hω q j) : ℂ) *
            coh1D (lam j) (c₂ j) (eigMeasurableEquiv hω q j))
        let D₁ : ℂ := ((deriv (cohBump ((n : ℝ) + 1)) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) *
            coh1D (lam a) (c₁ a) (eigMeasurableEquiv hω q a) +
          ((cohBump ((n : ℝ) + 1) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) *
            coh1D' (lam a) (c₁ a) (eigMeasurableEquiv hω q a)
        let D₂ : ℂ := ((deriv (cohBump ((n : ℝ) + 1)) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) *
            coh1D (lam a) (c₂ a) (eigMeasurableEquiv hω q a) +
          ((cohBump ((n : ℝ) + 1) (eigMeasurableEquiv hω q a) : ℝ) : ℂ) *
            coh1D' (lam a) (c₂ a) (eigMeasurableEquiv hω q a)
        have hf1 : fderiv ℝ (F n c₁) q (hω.1.eigenvectorBasis a) = P₁ * D₁ :=
          fderiv_cohCutNd_mul_cohNd_apply_eig hω ((n : ℝ) + 1) c₁ q a
        have hf2 : fderiv ℝ (F n c₂) q (hω.1.eigenvectorBasis a) = P₂ * D₂ :=
          fderiv_cohCutNd_mul_cohNd_apply_eig hω ((n : ℝ) + 1) c₂ q a
        have hP : conj P₁ * P₂ = ∏ j ∈ Finset.univ.erase a, g j (eigMeasurableEquiv hω q j) := by
          dsimp only [P₁, P₂]
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          dsimp only [g, p_in]
          rw [ite_eq_right (Finset.ne_of_mem_erase hj), map_mul, Complex.conj_ofReal]
        have hD : conj D₁ * D₂ = g a (eigMeasurableEquiv hω q a) := by
          simp [g, p_kin, D₁, D₂]
        rw [hf1, hf2, map_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ← hD, ← hP]
        ring
      simp_rw [h1]
      rw [hmp.integral_comp' (f := eigMeasurableEquiv hω) (g := fun y : Fin d → ℝ => ∏ j : Fin d, g j (y j)),
        integral_fin_nat_prod_volume_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · simp [g]
      · refine Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
    have hprod_quad :
        ∫ q : EuclideanSpace ℝ (Fin d),
          ((quadForm (ω * ω) q : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q) =
        ∑ a : Fin d, (∫ t : ℝ, ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) *
          ∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t := by
      have hterm_q : ∀ a : Fin d,
          ∫ q : EuclideanSpace ℝ (Fin d),
            ((lam a ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q) =
          (∫ t : ℝ, ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) *
            ∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t := fun a => by
        let g : Fin d → ℝ → ℂ := fun j t => if j = a then ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t else p_in j t
        have h1 : ∀ q : EuclideanSpace ℝ (Fin d),
            ((lam a ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q) =
            ∏ j : Fin d, g j (eigMeasurableEquiv hω q j) := fun q => by
          have hin_q : conj (F n c₁ q) * F n c₂ q = ∏ j : Fin d, p_in j (eigMeasurableEquiv hω q j) := by
            dsimp only [F, cohCutNd, cohNd, p_in]
            rw [map_mul, Complex.conj_ofReal, Complex.ofReal_prod, map_prod,
              ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          rw [hin_q, ← Finset.mul_prod_erase Finset.univ (fun j => p_in j (eigMeasurableEquiv hω q j)) (Finset.mem_univ a),
            ← Finset.mul_prod_erase Finset.univ (fun j => g j (eigMeasurableEquiv hω q j)) (Finset.mem_univ a),
            ← mul_assoc]
          congr 1
          · simp [g]
          · refine Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
        simp_rw [h1]
        rw [hmp.integral_comp' (f := eigMeasurableEquiv hω) (g := fun y : Fin d → ℝ => ∏ j : Fin d, g j (y j)),
          integral_fin_nat_prod_volume_eq_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        congr 1
        · simp [g]
        · refine Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
      have hterm_int : ∀ a : Fin d,
          Integrable (fun q : EuclideanSpace ℝ (Fin d) =>
            ((lam a ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q)) volume := fun a => by
        have hcs : HasCompactSupport (fun q : EuclideanSpace ℝ (Fin d) =>
            ((lam a ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q)) :=
          ((hasCompactSupport_cohCutNd hω (by positivity : (0 : ℝ) < (n : ℝ) + 1)).comp_left
            Complex.ofReal_zero).mul_right.comp_left (map_zero _) |>.mul_right |>.mul_left
        have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) =>
            ((lam a ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q)) := by
          have hc_cut := (contDiff_cohCutNd hω ((n : ℝ) + 1)).continuous
          have hc1 := (contDiff_cohNd hω c₁).continuous
          have hc2 := (contDiff_cohNd hω c₂).continuous
          have heig := (contDiff_eigMeasurableEquiv_coord hω a).continuous
          dsimp only [F]; fun_prop
        exact hcont.integrable_of_hasCompactSupport hcs
      have hexp : (fun q : EuclideanSpace ℝ (Fin d) =>
          ((quadForm (ω * ω) q : ℝ) : ℂ) * (conj (F n c₁ q) * F n c₂ q)) =
          fun q => ∑ a : Fin d, ((lam a ^ 2 * (eigMeasurableEquiv hω q a) ^ 2 : ℝ) : ℂ) *
            (conj (F n c₁ q) * F n c₂ q) := by
        ext q
        rw [eig_quad_sq_eq_quadForm hω q, Complex.ofReal_sum, Finset.sum_mul]
      rw [hexp, integral_finsetSum _ fun a _ => hterm_int a]
      exact Finset.sum_congr rfl fun a _ => hterm_q a
    have htr : ((ω.trace : ℝ) : ℂ) = ∑ a : Fin d, (lam a : ℂ) := by
      rw [realSymm_trace_eq_sum_eigenvalues hω.1, Complex.ofReal_sum]
    -- Combine kinetic, quadratic, and trace sums per coordinate `a : Fin d`.
    rw [hprod_quad, hprod_in, htr]
    simp_rw [hprod_kin]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpull_in : ∏ j : Fin d, ∫ t : ℝ, p_in j t =
        (∫ t : ℝ, p_in a t) * ∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
    rw [hpull_in]
    have h1d_int_kin : Integrable (p_kin a) volume := by
      have hcs : HasCompactSupport (p_kin a) := by
        have hcut_cs : HasCompactSupport (cohBump ((n : ℝ) + 1)) := by
          refine (isCompact_Icc (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1))).of_isClosed_subset
            isClosed_closure (closure_minimal (fun t ht => ?_) isClosed_Icc)
          rw [Function.mem_support] at ht
          have hle : |t| ≤ 2 * ((n : ℝ) + 1) := by
            by_contra h; push Not at h
            exact ht (cohBump_eq_zero_of_two_mul_le_abs (by positivity) h.le)
          exact abs_le.1 hle
        have h1 : HasCompactSupport (fun t =>
            ((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t) :=
          ((hcut_cs.deriv.comp_left Complex.ofReal_zero).mul_right).add
            ((hcut_cs.comp_left Complex.ofReal_zero).mul_right)
        exact (h1.comp_left (map_zero _)).mul_right
      have hcont : Continuous (p_kin a) := by
        have hb := (contDiff_cohBump ((n : ℝ) + 1)).continuous
        have hdb := (contDiff_cohBump ((n : ℝ) + 1)).continuous_deriv le_rfl
        have hc1 := (contDiff_coh1D (lam a) (c₁ a)).continuous
        have hc2 := (contDiff_coh1D (lam a) (c₂ a)).continuous
        have hc1' : Continuous (coh1D' (lam a) (c₁ a)) := by unfold coh1D'; fun_prop
        have hc2' : Continuous (coh1D' (lam a) (c₂ a)) := by unfold coh1D'; fun_prop
        dsimp only [p_kin]; fun_prop
      exact hcont.integrable_of_hasCompactSupport hcs
    have h1d_int_in : Integrable (p_in a) volume := by
      have hcs : HasCompactSupport (p_in a) := by
        have hcut_cs : HasCompactSupport (cohBump ((n : ℝ) + 1)) := by
          refine (isCompact_Icc (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1))).of_isClosed_subset
            isClosed_closure (closure_minimal (fun t ht => ?_) isClosed_Icc)
          rw [Function.mem_support] at ht
          have hle : |t| ≤ 2 * ((n : ℝ) + 1) := by
            by_contra h; push Not at h
            exact ht (cohBump_eq_zero_of_two_mul_le_abs (by positivity) h.le)
          exact abs_le.1 hle
        exact ((hcut_cs.comp_left Complex.ofReal_zero).mul_right).mul_right
      have hcont : Continuous (p_in a) := by
        have hb := (contDiff_cohBump ((n : ℝ) + 1)).continuous
        have hc1 := (contDiff_coh1D (lam a) (c₁ a)).continuous
        have hc2 := (contDiff_coh1D (lam a) (c₂ a)).continuous
        dsimp only [p_in]; fun_prop
      exact hcont.integrable_of_hasCompactSupport hcs
    have h1d_int_q : Integrable (fun t : ℝ => ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) volume := by
      have hcs : HasCompactSupport (fun t : ℝ => ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) := by
        have hcut_cs : HasCompactSupport (cohBump ((n : ℝ) + 1)) := by
          refine (isCompact_Icc (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1))).of_isClosed_subset
            isClosed_closure (closure_minimal (fun t ht => ?_) isClosed_Icc)
          rw [Function.mem_support] at ht
          have hle : |t| ≤ 2 * ((n : ℝ) + 1) := by
            by_contra h; push Not at h
            exact ht (cohBump_eq_zero_of_two_mul_le_abs (by positivity) h.le)
          exact abs_le.1 hle
        exact (((hcut_cs.comp_left Complex.ofReal_zero).mul_right).mul_right).mul_left
      have hcont : Continuous (fun t : ℝ => ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) := by
        have hb := (contDiff_cohBump ((n : ℝ) + 1)).continuous
        have hc1 := (contDiff_coh1D (lam a) (c₁ a)).continuous
        have hc2 := (contDiff_coh1D (lam a) (c₂ a)).continuous
        dsimp only [p_in]; fun_prop
      exact hcont.integrable_of_hasCompactSupport hcs
    have hcomb_1d :
        (1 / 2 : ℂ) * ((∫ t : ℝ, p_kin a t) + ∫ t : ℝ, ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) -
          (1 / 2 : ℂ) * (lam a : ℂ) * (∫ t : ℝ, p_in a t) =
        ∫ t : ℝ, (1 / 2 : ℂ) * (p_kin a t + ((lam a ^ 2 * t ^ 2 - lam a : ℝ) : ℂ) * p_in a t) := by
      have hint_a : Integrable (fun t : ℝ =>
          (1 / 2 : ℂ) * (p_kin a t + ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t)) volume :=
        (h1d_int_kin.add h1d_int_q).const_mul (1 / 2 : ℂ)
      rw [← integral_add h1d_int_kin h1d_int_q, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub hint_a (h1d_int_in.const_mul _)]
      congr 1; ext t; push_cast; ring
    calc (1 / 2 : ℂ) *
            ((∫ t : ℝ, p_kin a t) * (∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t) +
              (∫ t : ℝ, ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) *
                (∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t)) -
          (1 / 2 : ℂ) * (lam a : ℂ) *
            ((∫ t : ℝ, p_in a t) * (∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t))
        = ((1 / 2 : ℂ) * ((∫ t : ℝ, p_kin a t) + ∫ t : ℝ, ((lam a ^ 2 * t ^ 2 : ℝ) : ℂ) * p_in a t) -
            (1 / 2 : ℂ) * (lam a : ℂ) * (∫ t : ℝ, p_in a t)) *
          (∏ j ∈ Finset.univ.erase a, ∫ t : ℝ, p_in j t) := by ring
      _ = _ := by rw [hcomb_1d]
  simp_rw [hterm_eq]
  -- Pass `n → ∞` term by term!
  have hlim_sum : Tendsto (fun n : ℕ =>
      ∑ a : Fin d,
        (∫ t : ℝ, (1 / 2 : ℂ) *
          (conj (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₁ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₁ a) t) *
            (((deriv (cohBump ((n : ℝ) + 1)) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t +
              ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D' (lam a) (c₂ a) t) +
            ((lam a ^ 2 * t ^ 2 - lam a : ℝ) : ℂ) *
              (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam a) (c₁ a) t) *
                (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam a) (c₂ a) t)))) *
        ∏ j ∈ Finset.univ.erase a,
          ∫ t : ℝ, ((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * conj (coh1D (lam j) (c₁ j) t) *
            (((cohBump ((n : ℝ) + 1) t : ℝ) : ℂ) * coh1D (lam j) (c₂ j) t))
      atTop
      (𝓝 (∑ a : Fin d, ((lam a : ℂ) * conj (c₁ a) * c₂ a * Complex.exp (conj (c₁ a) * c₂ a)) *
        ∏ j ∈ Finset.univ.erase a, Complex.exp (conj (c₁ j) * c₂ j))) :=
    tendsto_finsetSum _ fun a _ => (h1D_osc a).mul (tendsto_finsetProd _ fun j _ => h1D_in j)
  convert hlim_sum using 2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, Complex.exp_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  dsimp only [lam]; ring

end CoherentSchrodinger

/-! ### Section 2: Continuity & Quadratic Bound of `electronGroundEnergy` and Core Extension -/

section CoreExtension

/-- Uniform linear spatial bound `‖B_q(x)‖ ≤ M_B ‖q‖` for `torusPhysFieldVecReal`. -/
lemma torusPhysFieldVecReal_linear_bound (L : ℕ) (τ : Vec3) :
    ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ (q : EuclideanSpace ℝ (SincIdx L)) (x : Vec3),
      ‖torusPhysFieldVecReal L τ q.ofLp x‖ ≤ M_B * ‖q‖ := by
  classical
  have hsingle : ∀ p : SincIdx L, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : Vec3, ‖torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x‖ ≤ M :=
    fun p => norm_torusPhysFieldVecReal_le L τ (Pi.single p (1 : ℝ))
  choose M hM0 hM using hsingle
  refine ⟨∑ p : SincIdx L, M p, Finset.sum_nonneg fun p _ => hM0 p, fun q x => ?_⟩
  have hsum_vec : torusPhysFieldVecReal L τ q.ofLp x =
      ∑ p : SincIdx L, q.ofLp p • torusPhysFieldVecReal L τ (Pi.single p (1 : ℝ)) x := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hlin := torusPhysFieldVecReal_linear L τ q.ofLp x i
    simpa [PiLp.smul_apply, smul_eq_mul] using hlin
  rw [hsum_vec, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm (M p)]
  exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q p)
    (hM p x) (norm_nonneg _) (norm_nonneg _)

/-- Quadratic upper bound `0 ≤ electronGroundEnergy U lam e L τ q ≤ A + B ‖q‖²` on any nonempty
open `U ⊆ ℝ³`. -/
lemma electronGroundEnergy_quad_bound {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ q : EuclideanSpace ℝ (SincIdx L),
      electronGroundEnergy U lam e L τ q ≤ A + B * ‖q‖ ^ 2 := by
  obtain ⟨ψ₀⟩ := electronState_nonempty hU_open hU_ne
  obtain ⟨M_B, hMB0, hMB⟩ := torusPhysFieldVecReal_linear_bound L τ
  have hwg1 : MemLp ψ₀.val 2 volume := by
    simpa only [Measure.restrict_univ] using ψ₀.hasWeakGrad.1
  have hwg2 : MemLp ψ₀.grad 2 volume := by
    simpa only [Measure.restrict_univ] using ψ₀.hasWeakGrad.2.1
  have hgrad_int : IntegrableOn (fun x : Vec3 => ‖ψ₀.grad x‖ ^ 2) U volume :=
    hwg2.norm.integrable_sq.mono_measure Measure.restrict_le_self
  have hval_int : IntegrableOn (fun x : Vec3 => ‖ψ₀.val x‖ ^ 2) U volume :=
    hwg1.norm.integrable_sq.mono_measure Measure.restrict_le_self
  refine ⟨lam * ∫ x in U, ‖ψ₀.grad x‖ ^ 2, lam * e ^ 2 * M_B ^ 2,
    mul_nonneg hlam (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)),
    by positivity, fun q => ?_⟩
  have hbdd : BddBelow (Set.range (electronEnergy U lam e L τ q)) :=
    ⟨0, by rintro _ ⟨ψ, rfl⟩; exact electronEnergy_nonneg hlam e L τ q ψ⟩
  refine (ciInf_le hbdd ψ₀).trans ?_
  unfold electronEnergy
  have hpt : ∀ x : Vec3,
      magGradSq (fun y => e • torusPhysFieldVecReal L τ q.ofLp y) ψ₀.val ψ₀.grad x ≤
        2 * ‖ψ₀.grad x‖ ^ 2 + 2 * (e * (M_B * ‖q‖)) ^ 2 * ‖ψ₀.val x‖ ^ 2 := fun x => by
    unfold magGradSq
    have hi : ∀ i : Fin 3,
        ‖ψ₀.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q.ofLp x) i : ℝ) : ℂ) * ψ₀.val x‖ ^ 2 ≤
          2 * ‖ψ₀.grad x i‖ ^ 2 + 2 * ((e • torusPhysFieldVecReal L τ q.ofLp x) i) ^ 2 * ‖ψ₀.val x‖ ^ 2 := fun i => by
      set a := ψ₀.grad x i
      set b := Complex.I * (((e • torusPhysFieldVecReal L τ q.ofLp x) i : ℝ) : ℂ) * ψ₀.val x
      have htri := norm_add_le a b
      have hnb : ‖b‖ ^ 2 = ((e • torusPhysFieldVecReal L τ q.ofLp x) i) ^ 2 * ‖ψ₀.val x‖ ^ 2 := by
        simp only [b, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]
    calc ∑ i : Fin 3,
            ‖ψ₀.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q.ofLp x) i : ℝ) : ℂ) * ψ₀.val x‖ ^ 2
        ≤ ∑ i : Fin 3,
            (2 * ‖ψ₀.grad x i‖ ^ 2 + 2 * ((e • torusPhysFieldVecReal L τ q.ofLp x) i) ^ 2 * ‖ψ₀.val x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = 2 * ‖ψ₀.grad x‖ ^ 2 + 2 * ‖e • torusPhysFieldVecReal L τ q.ofLp x‖ ^ 2 * ‖ψ₀.val x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← norm_sq_vecC, ← Finset.sum_mul,
            ← Finset.mul_sum, ← norm_sq_vec]
      _ ≤ 2 * ‖ψ₀.grad x‖ ^ 2 + 2 * (e * (M_B * ‖q‖)) ^ 2 * ‖ψ₀.val x‖ ^ 2 := by
          have hnb : ‖e • torusPhysFieldVecReal L τ q.ofLp x‖ ^ 2 ≤ (e * (M_B * ‖q‖)) ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hMB q x) 2) (sq_nonneg e)
          nlinarith [sq_nonneg ‖ψ₀.val x‖]
  have hint_lhs := electronState_integrable_magGradSq hU_open.measurableSet lam e L τ q.ofLp ψ₀
  have hint_rhs : Integrable (fun x : Vec3 =>
      2 * ‖ψ₀.grad x‖ ^ 2 + 2 * (e * (M_B * ‖q‖)) ^ 2 * ‖ψ₀.val x‖ ^ 2) (volume.restrict U) :=
    (hgrad_int.const_mul 2).add (hval_int.const_mul _)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (hgrad_int.const_mul 2) (hval_int.const_mul _),
    integral_const_mul, integral_const_mul, ψ₀.norm_sq_eq_one, mul_one] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ lam / 2)
  linarith [hmul]

/-- Perturbation inequality `(W+)` for `electronGroundEnergy`:
`W_U(q₂) ≤ (1 + δ) W_U(q₁) + (lam / 2) (1 + δ⁻¹) e² M_B² ‖q₂ - q₁‖²` for every `0 < δ ≤ 1`. -/
lemma electronGroundEnergy_perturb_le {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3)
    {M_B : ℝ} (_hMB0 : 0 ≤ M_B)
    (hMB : ∀ (q : EuclideanSpace ℝ (SincIdx L)) (x : Vec3),
      ‖torusPhysFieldVecReal L τ q.ofLp x‖ ≤ M_B * ‖q‖)
    {δ : ℝ} (hδ : 0 < δ) (q₁ q₂ : EuclideanSpace ℝ (SincIdx L)) :
    electronGroundEnergy U lam e L τ q₂ ≤
      (1 + δ) * electronGroundEnergy U lam e L τ q₁ +
        (lam / 2) * (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2 := by
  have _ : Nonempty (ElectronState U) := electronState_nonempty hU_open hU_ne
  have hbdd₁ : BddBelow (Set.range (electronEnergy U lam e L τ q₁)) :=
    ⟨0, by rintro _ ⟨ψ, rfl⟩; exact electronEnergy_nonneg hlam e L τ q₁ ψ⟩
  have hbdd₂ : BddBelow (Set.range (electronEnergy U lam e L τ q₂)) :=
    ⟨0, by rintro _ ⟨ψ, rfl⟩; exact electronEnergy_nonneg hlam e L τ q₂ ψ⟩
  -- For each `ψ`, show `electronEnergy q₂ ψ ≤ (1 + δ) electronEnergy q₁ ψ + C`.
  have hψ_le : ∀ ψ : ElectronState U,
      electronEnergy U lam e L τ q₂ ψ ≤
        (1 + δ) * electronEnergy U lam e L τ q₁ ψ +
          (lam / 2) * (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2 := fun ψ => by
    have hdiff_B : ∀ x : Vec3,
        torusPhysFieldVecReal L τ q₂.ofLp x - torusPhysFieldVecReal L τ q₁.ofLp x =
          torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x := fun x => by
      ext i
      simp only [PiLp.sub_apply]
      rw [torusPhysFieldVecReal_linear L τ q₂.ofLp x i,
        torusPhysFieldVecReal_linear L τ q₁.ofLp x i,
        torusPhysFieldVecReal_linear L τ (q₂ - q₁).ofLp x i,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      change q₂.ofLp p * _ - q₁.ofLp p * _ = (q₂.ofLp p - q₁.ofLp p) * _
      ring
    have hpt : ∀ x : Vec3,
        magGradSq (fun y => e • torusPhysFieldVecReal L τ q₂.ofLp y) ψ.val ψ.grad x ≤
          (1 + δ) * magGradSq (fun y => e • torusPhysFieldVecReal L τ q₁.ofLp y) ψ.val ψ.grad x +
            (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2 * ‖ψ.val x‖ ^ 2 := fun x => by
      unfold magGradSq
      have hi : ∀ i : Fin 3,
          ‖ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₂.ofLp x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 ≤
            (1 + δ) * ‖ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₁.ofLp x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 +
            (1 + δ⁻¹) * (e * (torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x i)) ^ 2 * ‖ψ.val x‖ ^ 2 := fun i => by
        set a := ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₁.ofLp x) i : ℝ) : ℂ) * ψ.val x
        set b := Complex.I * ((e * (torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x i) : ℝ) : ℂ) * ψ.val x
        have hab : ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₂.ofLp x) i : ℝ) : ℂ) * ψ.val x =
            a + b := by
          dsimp only [a, b]
          have hdi := congrArg (fun v : Vec3 => v i) (hdiff_B x)
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hdi ⊢
          rw [← hdi]; push_cast; ring
        rw [hab]
        have htri := norm_add_le a b
        have hnb : ‖b‖ ^ 2 = (e * (torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x i)) ^ 2 * ‖ψ.val x‖ ^ 2 := by
          simp only [b, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]
        have hcs : 2 * ‖a‖ * ‖b‖ ≤ δ * ‖a‖ ^ 2 + δ⁻¹ * ‖b‖ ^ 2 := by
          have hsq := sq_nonneg (Real.sqrt δ * ‖a‖ - (Real.sqrt δ)⁻¹ * ‖b‖)
          have h1 : (Real.sqrt δ * ‖a‖ - (Real.sqrt δ)⁻¹ * ‖b‖) ^ 2 =
              δ * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + δ⁻¹ * ‖b‖ ^ 2 := by
            have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
            have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
            have hinv : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 := mul_inv_cancel₀ hne
            calc (Real.sqrt δ * ‖a‖ - (Real.sqrt δ)⁻¹ * ‖b‖) ^ 2
                = Real.sqrt δ ^ 2 * ‖a‖ ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (‖a‖ * ‖b‖) +
                    ((Real.sqrt δ)⁻¹) ^ 2 * ‖b‖ ^ 2 := by ring
              _ = δ * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + δ⁻¹ * ‖b‖ ^ 2 := by rw [inv_pow, hsqd, hinv]; ring
          linarith
        have hsq_add : ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
          nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]
        rw [hnb] at hsq_add
        linarith
      calc ∑ i : Fin 3,
              ‖ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₂.ofLp x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2
          ≤ ∑ i : Fin 3,
              ((1 + δ) * ‖ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₁.ofLp x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 +
                (1 + δ⁻¹) * (e * (torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x i)) ^ 2 * ‖ψ.val x‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hi i
        _ = (1 + δ) * (∑ i : Fin 3,
                ‖ψ.grad x i + Complex.I * (((e • torusPhysFieldVecReal L τ q₁.ofLp x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2) +
              (1 + δ⁻¹) * e ^ 2 * ‖torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x‖ ^ 2 * ‖ψ.val x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, norm_sq_vec]
            congr 1; rw [Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := by
            have hnb : ‖torusPhysFieldVecReal L τ (q₂ - q₁).ofLp x‖ ^ 2 ≤ (M_B * ‖q₂ - q₁‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hMB (q₂ - q₁) x) 2
            have hfac : 0 ≤ (1 + δ⁻¹) * e ^ 2 * ‖ψ.val x‖ ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hnb hfac
            linarith
    have hwg1 : MemLp ψ.val 2 volume := by
      simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    have hval_int : IntegrableOn (fun x : Vec3 => ‖ψ.val x‖ ^ 2) U volume :=
      hwg1.norm.integrable_sq.mono_measure Measure.restrict_le_self
    have hint1 := electronState_integrable_magGradSq hU_open.measurableSet lam e L τ q₁.ofLp ψ
    have hint2 := electronState_integrable_magGradSq hU_open.measurableSet lam e L τ q₂.ofLp ψ
    have hint_rhs : Integrable (fun x : Vec3 =>
        (1 + δ) * magGradSq (fun y => e • torusPhysFieldVecReal L τ q₁.ofLp y) ψ.val ψ.grad x +
          (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2 * ‖ψ.val x‖ ^ 2) (volume.restrict U) :=
      (hint1.const_mul (1 + δ)).add (hval_int.const_mul ((1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2))
    have hint_le := integral_mono hint2 hint_rhs hpt
    rw [integral_add (hint1.const_mul _) (hval_int.const_mul _),
      integral_const_mul, integral_const_mul, ψ.norm_sq_eq_one, mul_one] at hint_le
    unfold electronEnergy
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ lam / 2)
    linarith
  have h1 : (1 + δ)⁻¹ * (electronGroundEnergy U lam e L τ q₂ -
      (lam / 2) * (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2) ≤
      electronGroundEnergy U lam e L τ q₁ := by
    refine le_ciInf fun ψ => ?_
    have hle : electronGroundEnergy U lam e L τ q₂ ≤
        (1 + δ) * electronEnergy U lam e L τ q₁ ψ +
          (lam / 2) * (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 * ‖q₂ - q₁‖ ^ 2 :=
      (ciInf_le hbdd₂ ψ).trans (hψ_le ψ)
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  rw [inv_mul_le_iff₀ (by linarith)] at h1
  linarith

/-- Continuity of `q ↦ electronGroundEnergy U lam e L τ q` on `EuclideanSpace ℝ (SincIdx L)`. -/
lemma continuous_electronGroundEnergy {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) (L : ℕ) (τ : Vec3) :
    Continuous (electronGroundEnergy U lam e L τ) := by
  obtain ⟨M_B, hMB0, hMB⟩ := torusPhysFieldVecReal_linear_bound L τ
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  set C₁ : ℝ := (lam / 2) * e ^ 2 * M_B ^ 2
  have hC₁ : 0 ≤ C₁ := by positivity
  set M₀ : ℝ := 2 * electronGroundEnergy U lam e L τ q₀ + 2 * C₁
  have hM₀ : 0 ≤ M₀ := by
    have := electronGroundEnergy_nonneg (U := U) hlam e L τ q₀
    dsimp only [M₀]; linarith
  set δ : ℝ := min 1 (ε / (4 * (M₀ + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδM : δ * M₀ < ε / 2 := by
    have hle : δ ≤ ε / (4 * (M₀ + 1)) := min_le_right _ _
    have hpos : 0 < 4 * (M₀ + 1) := by positivity
    calc δ * M₀ ≤ (ε / (4 * (M₀ + 1))) * M₀ := mul_le_mul_of_nonneg_right hle hM₀
      _ < (ε / (4 * (M₀ + 1))) * (2 * (M₀ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']; ring
  set K : ℝ := C₁ * (1 + δ⁻¹) + 1
  have hK : 0 < K := by positivity
  set r : ℝ := min 1 (Real.sqrt (ε / (2 * K)))
  have hr : 0 < r := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  refine ⟨r, hr, fun q hq => ?_⟩
  rw [dist_eq_norm] at hq
  have hq1 : ‖q - q₀‖ ≤ 1 := hq.le.trans (min_le_left _ _)
  have hq_sq : ‖q - q₀‖ ^ 2 < ε / (2 * K) := by
    have hlt : ‖q - q₀‖ < Real.sqrt (ε / (2 * K)) := hq.trans_le (min_le_right _ _)
    calc ‖q - q₀‖ ^ 2 < Real.sqrt (ε / (2 * K)) ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      _ = ε / (2 * K) := Real.sq_sqrt (by positivity)
  have hK_bd : C₁ * (1 + δ⁻¹) * ‖q - q₀‖ ^ 2 < ε / 2 := by
    have hle : C₁ * (1 + δ⁻¹) ≤ K := by dsimp only [K]; linarith
    calc C₁ * (1 + δ⁻¹) * ‖q - q₀‖ ^ 2 ≤ K * ‖q - q₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hq_sq hK
      _ = ε / 2 := by field_simp [hK.ne']
  have hW_q_le_M₀ : electronGroundEnergy U lam e L τ q ≤ M₀ := by
    have h1 := electronGroundEnergy_perturb_le hU_open hU_ne hlam e L τ hMB0 hMB one_pos q₀ q
    have hsq1 : ‖q - q₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (q - q₀)]
    have hC_le : (lam / 2) * (1 + (1 : ℝ)⁻¹) * e ^ 2 * M_B ^ 2 * ‖q - q₀‖ ^ 2 ≤ 2 * C₁ := by
      have : (lam / 2) * (1 + (1 : ℝ)⁻¹) * e ^ 2 * M_B ^ 2 = 2 * C₁ := by dsimp only [C₁]; ring
      rw [this]; nlinarith
    dsimp only [M₀]; linarith
  have hW_q0_le_M₀ : electronGroundEnergy U lam e L τ q₀ ≤ M₀ := by
    have := electronGroundEnergy_nonneg (U := U) hlam e L τ q₀
    dsimp only [M₀]; linarith
  have hup := electronGroundEnergy_perturb_le hU_open hU_ne hlam e L τ hMB0 hMB hδ q₀ q
  have hlo := electronGroundEnergy_perturb_le hU_open hU_ne hlam e L τ hMB0 hMB hδ q q₀
  rw [norm_sub_rev] at hlo
  have hC_eq : (lam / 2) * (1 + δ⁻¹) * e ^ 2 * M_B ^ 2 = C₁ * (1 + δ⁻¹) := by dsimp only [C₁]; ring
  rw [hC_eq] at hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : δ * electronGroundEnergy U lam e L τ q ≤ δ * M₀ :=
      mul_le_mul_of_nonneg_left hW_q_le_M₀ hδ.le
    linarith
  · have h1 : δ * electronGroundEnergy U lam e L τ q₀ ≤ δ * M₀ :=
      mul_le_mul_of_nonneg_left hW_q0_le_M₀ hδ.le
    linarith

/-- Deterministic Gaussian-to-Euclidean coordinate map
`x ↦ ∑ a, ((√(2 λ_a))⁻¹ x_a) • b_eig a` intertwining `qMeasure (Fin d)` with `volume` under
`finiteSchrodingerEquiv ω hω`. -/
def gaussToEuclid {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (x : QSpace (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ a : Fin d, ((Real.sqrt (2 * hω.1.eigenvalues a))⁻¹ * x a) • hω.1.eigenvectorBasis a

lemma eigMeasurableEquiv_gaussToEuclid {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (x : QSpace (Fin d)) (a : Fin d) :
    eigMeasurableEquiv hω (gaussToEuclid hω x) a =
      (Real.sqrt (2 * hω.1.eigenvalues a))⁻¹ * x a := by
  rw [eigMeasurableEquiv_apply hω, gaussToEuclid, inner_sum]
  rw [Finset.sum_eq_single a]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, hω.1.eigenvectorBasis.orthonormal.1 a]; ring
  · intro b _ hba
    rw [inner_smul_right, orthonormal_iff_ite.1 hω.1.eigenvectorBasis.orthonormal a b,
      ite_eq_right (Ne.symm hba), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma norm_sq_gaussToEuclid {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (x : QSpace (Fin d)) :
    ‖gaussToEuclid hω x‖ ^ 2 = ∑ a : Fin d, (2 * hω.1.eigenvalues a)⁻¹ * (x a) ^ 2 := by
  have hparseval := hω.1.eigenvectorBasis.sum_sq_norm_inner_right (gaussToEuclid hω x)
  rw [← hparseval]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← eigMeasurableEquiv_apply hω, eigMeasurableEquiv_gaussToEuclid hω x a, Real.norm_eq_abs,
    sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by linarith [hω.eigenvalues_pos a])]

lemma measurable_gaussToEuclid {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) :
    Measurable (gaussToEuclid hω) := by
  unfold gaussToEuclid
  refine Finset.measurable_sum Finset.univ fun a _ => ?_
  exact (measurable_const.mul (measurable_pi_apply a)).smul measurable_const

/-- Exact `lintegral` pull-back identity for `finiteSchrodingerEquiv ω hω`:
`∫⁻ q, G q * |finiteSchrodingerEquiv ω hω φ q|² dq = ∫⁻ x, G (gaussToEuclid hω x) * |φ x|² dγ`. -/
theorem finiteSchrodingerEquiv_lintegral_eq {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    {G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hG : Measurable G)
    (φ : Lp ℂ 2 (qMeasure (Fin d))) :
    ∫⁻ q : EuclideanSpace ℝ (Fin d),
        G q * ENNReal.ofReal (‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2)
        ∂volume =
      ∫⁻ x : QSpace (Fin d),
        G (gaussToEuclid hω x) * ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2)
        ∂qMeasure (Fin d) := by
  let lam := hω.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hω.eigenvalues_pos
  have hmp := measurePreserving_eigMeasurableEquiv hω
  -- Step 1: Move from `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ` via `eigMeasurableEquiv hω`.
  have hstep1 :
      ∫⁻ q : EuclideanSpace ℝ (Fin d),
          G q * ENNReal.ofReal (‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2)
          ∂volume =
        ∫⁻ y : Fin d → ℝ,
          G ((eigMeasurableEquiv hω).symm y) *
            ENNReal.ofReal (‖(diagSchrodingerEquiv lam hlam φ : (Fin d → ℝ) → ℂ) y‖ ^ 2)
          ∂volume := by
    have hae := compMeasurePreservingEquiv_coeFn (eigMeasurableEquiv hω) hmp
      (diagSchrodingerEquiv lam hlam φ)
    have hcongr : ∫⁻ q : EuclideanSpace ℝ (Fin d),
        G q * ENNReal.ofReal (‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2)
        ∂volume =
      ∫⁻ q : EuclideanSpace ℝ (Fin d),
        G ((eigMeasurableEquiv hω).symm (eigMeasurableEquiv hω q)) *
          ENNReal.ofReal (‖(diagSchrodingerEquiv lam hlam φ : (Fin d → ℝ) → ℂ)
            (eigMeasurableEquiv hω q)‖ ^ 2) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with q hq
      change G q * ENNReal.ofReal (‖(compMeasurePreservingEquiv (eigMeasurableEquiv hω) hmp
        (diagSchrodingerEquiv lam hlam φ) : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2) = _
      rw [hq, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [hcongr]
    exact hmp.lintegral_comp_emb (eigMeasurableEquiv hω).measurableEmbedding
      (fun y => G ((eigMeasurableEquiv hω).symm y) *
        ENNReal.ofReal (‖(diagSchrodingerEquiv lam hlam φ : (Fin d → ℝ) → ℂ) y‖ ^ 2))
  rw [hstep1]
  -- Step 2: Change variables `x_a = √(2 λ_a) y_a` between `volume` and `qMeasure (Fin d)`.
  let c : Fin d → ℝ := fun a => Real.sqrt (2 * lam a)
  have hc : ∀ a, 0 < c a := fun a => Real.sqrt_pos.2 (by linarith [hlam a])
  let S : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (Matrix.diagonal c)
  have hS_apply : ∀ y a, S y a = c a * y a := fun y a => by
    simp [S, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hS_meas : Measurable S := (LinearMap.continuous_on_pi S).measurable
  have hS_map : Measure.map S (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal ((∏ a : Fin d, c a)⁻¹) • (volume : Measure (Fin d → ℝ)) := by
    have hdet : (Matrix.diagonal c).det = ∏ a : Fin d, c a := Matrix.det_diagonal
    have hpos : 0 < ∏ a : Fin d, c a := Finset.prod_pos fun a _ => hc a
    have hne : (Matrix.diagonal c).det ≠ 0 := by rw [hdet]; exact hpos.ne'
    rw [show S = Matrix.toLin' (Matrix.diagonal c) from rfl,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hne, hdet, abs_of_pos (inv_pos.2 hpos)]
  have hgauss_S : ∀ y : Fin d → ℝ, gaussToEuclid hω (S y) = (eigMeasurableEquiv hω).symm y := fun y => by
    apply (eigMeasurableEquiv hω).injective
    ext a
    rw [eigMeasurableEquiv_gaussToEuclid hω, MeasurableEquiv.apply_symm_apply, hS_apply]
    dsimp only [c, lam]
    rw [← mul_assoc, inv_mul_cancel₀ (hc a).ne', one_mul]
  let w : (Fin d → ℝ) → ℝ := fun x =>
    ∏ a : Fin d, Real.sqrt (lam a / π) * Real.exp (-((x a) ^ 2 / 2))
  have hw_meas : Measurable w :=
    Finset.measurable_prod Finset.univ fun a _ =>
      measurable_const.mul (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply a).pow_const 2).div_const 2).neg)
  have hpt : ∀ y : Fin d → ℝ,
      G ((eigMeasurableEquiv hω).symm y) * ENNReal.ofReal (‖diagSchrodingerFun lam φ y‖ ^ 2) =
        G (gaussToEuclid hω (S y)) * ENNReal.ofReal (w (S y)) *
          ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) (S y)‖ ^ 2) := fun y => by
    rw [hgauss_S y, mul_assoc]
    congr 1
    have hfun : (fun a => Real.sqrt (2 * lam a) * y a) = S y := by
      ext a; exact (hS_apply y a).symm
    rw [diagSchrodingerFun, hfun, norm_mul, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [Complex.norm_real, Real.norm_of_nonneg
      (Finset.prod_nonneg fun a _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)),
      ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul, hS_apply]
    congr 2
    rw [mul_pow, Real.sq_sqrt (by linarith [hlam a])]
    push_cast; ring
  have hcongr_diag :
      ∫⁻ y : Fin d → ℝ,
        G ((eigMeasurableEquiv hω).symm y) *
          ENNReal.ofReal (‖(diagSchrodingerEquiv lam hlam φ : (Fin d → ℝ) → ℂ) y‖ ^ 2) ∂volume =
      ∫⁻ y : Fin d → ℝ,
        G (gaussToEuclid hω (S y)) * ENNReal.ofReal (w (S y)) *
          ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) (S y)‖ ^ 2) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [diagSchrodingerEquiv_coeFn hlam φ] with y hy
    rw [hy, hpt y]
  rw [hcongr_diag]
  have hφ_vol : AEMeasurable (fun x : Fin d → ℝ => ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2))
      (volume : Measure (Fin d → ℝ)) :=
    ((Lp.aestronglyMeasurable φ).mono_ac (volume_absolutelyContinuous_qMeasure_fin d)).norm.pow 2
      |>.aemeasurable.ennreal_ofReal
  have hf_meas : AEMeasurable (fun x : Fin d → ℝ =>
      G (gaussToEuclid hω x) * ENNReal.ofReal (w x) *
        ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2))
      (Measure.map S (volume : Measure (Fin d → ℝ))) := by
    rw [hS_map]
    exact (((hG.comp (measurable_gaussToEuclid hω)).aemeasurable.mul
      hw_meas.ennreal_ofReal.aemeasurable).mul hφ_vol).mono_ac
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  have hwd := lintegral_withDensity_eq_lintegral_mul₀
    (μ := (volume : Measure (Fin d → ℝ)))
    (f := fun x : Fin d → ℝ => ENNReal.ofReal (stdGaussProdPDFReal d x))
    (g := fun x : Fin d → ℝ =>
      G (gaussToEuclid hω x) * ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2))
    (measurable_stdGaussProdPDFReal d).ennreal_ofReal.aemeasurable
    ((hG.comp (measurable_gaussToEuclid hω)).aemeasurable.mul hφ_vol)
  rw [← lintegral_map' hf_meas hS_meas.aemeasurable, hS_map, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (∫⁻ x : QSpace (Fin d), G (gaussToEuclid hω x) *
          ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2) ∂qMeasure (Fin d)) =
        ∫⁻ x : Fin d → ℝ, G (gaussToEuclid hω x) *
          ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2)
          ∂(volume.withDensity fun x => ENNReal.ofReal (stdGaussProdPDFReal d x)) from
      congrArg (lintegral · _) (qMeasure_fin_eq_withDensity_volume d),
    hwd]
  refine lintegral_congr fun x => ?_
  have hdens : ENNReal.ofReal ((∏ a : Fin d, c a)⁻¹) * ENNReal.ofReal (w x) =
      ENNReal.ofReal (stdGaussProdPDFReal d x) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Finset.prod_nonneg fun a _ => (hc a).le))]
    congr 1
    rw [stdGaussProdPDFReal, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [stdGauss1D_pdf]
    have hlam_a := hlam a
    have h1 : (c a)⁻¹ * Real.sqrt (lam a / π) = (Real.sqrt (2 * π))⁻¹ := by
      dsimp only [c]
      rw [Real.sqrt_div hlam_a.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq1 : Real.sqrt (lam a) ≠ 0 := (Real.sqrt_pos.2 hlam_a).ne'
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hsqp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
      field_simp [hsq1, hsq2, hsqp]
    calc (c a)⁻¹ * (Real.sqrt (lam a / π) * Real.exp (-((x a) ^ 2 / 2)))
        = ((c a)⁻¹ * Real.sqrt (lam a / π)) * Real.exp (-((x a) ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (-((x a) ^ 2 / 2)) := by rw [h1]
  change ENNReal.ofReal ((∏ a : Fin d, c a)⁻¹) *
      (G (gaussToEuclid hω x) * ENNReal.ofReal (w x) *
        ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2)) =
    ENNReal.ofReal (stdGaussProdPDFReal d x) *
      (G (gaussToEuclid hω x) * ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2))
  rw [← hdens]; ring

/-- Full-mode real symmetric frequency matrix `ω = reindexSincMat L (freqSinc L halfVec)` on
`Fin (3 * L ^ 3)`. -/
def fullFreqMat (L : ℕ) : Matrix (Fin (3 * L ^ 3)) (Fin (3 * L ^ 3)) ℝ :=
  reindexSincMat L (freqSinc L halfVec)

lemma fullFreqMat_posDef {L : ℕ} (hL : Odd L) : (fullFreqMat L).PosDef :=
  reindexSincMat_posDef (freqSinc_posDef hL halfVec)

/-- Full-mode bounded self-adjoint frequency CLM `realMatCLM (fullFreqMat L)` on
`EuclideanSpace ℂ (Fin (3 * L ^ 3))`. -/
def fullFreqCLM (L : ℕ) :
    EuclideanSpace ℂ (Fin (3 * L ^ 3)) →L[ℂ] EuclideanSpace ℂ (Fin (3 * L ^ 3)) :=
  realMatCLM (fullFreqMat L)

lemma fullFreqCLM_isSelfAdjoint {L : ℕ} (hL : Odd L) : IsSelfAdjoint (fullFreqCLM L) :=
  realMatCLM_isSelfAdjoint (fullFreqMat_posDef hL).1

/-- Full-mode self-adjoint frequency operator `SelfAdjointOperator.ofCLM (fullFreqCLM L)` on
`EuclideanSpace ℂ (Fin (3 * L ^ 3))`. -/
def fullFreqOp (L : ℕ) (hL : Odd L) :
    SelfAdjointOperator (EuclideanSpace ℂ (Fin (3 * L ^ 3))) :=
  SelfAdjointOperator.ofCLM (fullFreqCLM L) (fullFreqCLM_isSelfAdjoint hL)

lemma fullFreqOp_isSemiboundedBelow_zero (L : ℕ) (hL : Odd L) :
    (fullFreqOp L hL).toPMap.IsSemiboundedBelow 0 :=
  ⟨(fullFreqOp L hL).isSymmetric, fun x => by
    rw [zero_mul]
    exact realMatCLM_inner_nonneg (fullFreqMat_posDef hL).posSemidef x.1⟩

private lemma selfAdjoint_form_eval_nonneg' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hB : T.toPMap.BddBelow) (x : (T.form hB).domain) :
    0 ≤ (T.form hB).eval x := by
  let q := T.form hB
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hcore := T.form_hasFormCore_domain hB
  have hcl := ((SemiboundedForm.hasFormCore_iff_of_shift hγ).1 hcore).2
  have hdom_nonneg : {y : SemiboundedForm.FormSpace q γ hγ | y.val.1 ∈ T.toPMap.domain} ⊆
      {y : SemiboundedForm.FormSpace q γ hγ | 0 ≤ q.eval y.val} := by
    intro y hy
    change 0 ≤ q.eval y.val
    have hev := T.form_eval_domain hB ⟨y.val.1, hy⟩
    have hsub : (⟨y.val.1, (T.form_hasFormCore_domain hB).le_domain hy⟩ : q.domain) = y.val := Subtype.ext rfl
    rw [hsub] at hev
    rw [hev]
    have h0 := hT0.2 ⟨y.val.1, hy⟩
    simpa using h0
  have hcont : Continuous (fun y : SemiboundedForm.FormSpace q γ hγ => q.eval y.val) := by
    have h1 : (fun y : SemiboundedForm.FormSpace q γ hγ => q.eval y.val) =
        fun y => ‖y‖ ^ 2 - γ * ‖(SemiboundedForm.FormSpace.toHilbert q γ hγ) y‖ ^ 2 := funext fun y => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.toHilbert_apply]; ring
    rw [h1]
    exact (continuous_norm.pow 2).sub
      (continuous_const.mul ((SemiboundedForm.FormSpace.toHilbert q γ hγ).continuous.norm.pow 2))
  have hclosed : IsClosed {y : SemiboundedForm.FormSpace q γ hγ | 0 ≤ q.eval y.val} :=
    isClosed_le continuous_const hcont
  exact closure_minimal hdom_nonneg hclosed (hcl ⟨x⟩)

/-- Helper: finite-dimensional `HilbertBasis (Fin d)` expansion `v = ∑ j, ⟪b j, v⟫ • b j`. -/
private lemma hilbertBasis_fin_sum_repr {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis (Fin d) ℂ H) (v : H) :
    v = ∑ j : Fin d, ⟪b j, v⟫_ℂ • b j := by
  have h := (b.hasSum_repr v).tsum_eq
  rw [tsum_fintype] at h
  simpa only [HilbertBasis.repr_apply_apply] using h.symm

/-- Helper 1 for `schrodinger_form_lower_of_smoothCompact_lower`: quadratic potential bound
`0 ≤ W(p) ≤ A + B ‖p‖²` implies `∫⁻ W(p) |(U_S(W_J u))(p)|² ≤ C_W (q(u) + ‖u‖²)` uniformly on
`Q(dΓ(ω))`. -/
private lemma schrodinger_quad_form_bound
    {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_nn : ∀ p, 0 ≤ W p) (hW_cont : Continuous W)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hW_quad : ∀ p, W p ≤ A + B * ‖p‖ ^ 2) :
    let T : SelfAdjointOperator (EuclideanSpace ℂ (Fin d)) :=
      SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
    let hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
    let q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ u : q.domain,
      ∫⁻ p : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (W p *
            ‖(finiteSchrodingerEquiv ω hω
              (wisEquiv (coordConj d) (eigHilbertBasis hω) (eigHilbertBasis_isReal hω) u.1) :
              EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (C_W * (q.eval u + ‖u.1‖ ^ 2)) := by
  intro T hT0 q
  let b := eigHilbertBasis hω
  have hb : ∀ a, (coordConj d).toEquiv (b a) = b a := eigHilbertBasis_isReal hω
  have hcoord_bd : ∀ (a : Fin d) (f : Lp ℂ 2 (qMeasure (Fin d))),
      ∫⁻ x : QSpace (Fin d), ENNReal.ofReal ((x a) ^ 2 * ‖(f : QSpace (Fin d) → ℂ) x‖ ^ 2)
          ∂qMeasure (Fin d) ≤
        ENNReal.ofReal (4 * (hω.1.eigenvalues a)⁻¹) *
          dGammaQExt (coordConj d) b hb T hT0 f +
        ENNReal.ofReal (2 * ‖f‖ ^ 2) := fun a f => by
    have hqf : qField b (b a) = coordLp a := by
      rw [qField, b.repr_self a, gaussField_single]
    have hC : ∀ v : T.toPMap.domain,
        ‖⟪b a, (v : EuclideanSpace ℂ (Fin d))⟫_ℂ‖ ^ 2 ≤
          (Real.sqrt ((hω.1.eigenvalues a)⁻¹)) ^ 2 *
            (⟪(v : EuclideanSpace ℂ (Fin d)), T.toPMap v⟫_ℂ).re := fun v => by
      rw [Real.sq_sqrt (inv_nonneg.2 (hω.eigenvalues_pos a).le)]
      have hTv : (⟪(v : EuclideanSpace ℂ (Fin d)), T.toPMap v⟫_ℂ).re =
          ∑ j : Fin d, hω.1.eigenvalues j * ‖⟪b j, (v : EuclideanSpace ℂ (Fin d))⟫_ℂ‖ ^ 2 := by
        have hv_exp := hilbertBasis_fin_sum_repr b v.1
        have hT_exp : T.toPMap v =
            ∑ j : Fin d, ((hω.1.eigenvalues j : ℂ) * ⟪b j, v.1⟫_ℂ) • b j := by
          change realMatCLM ω v.1 = _
          conv_lhs => rw [hv_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, realMatCLM_eigHilbertBasis hω j, smul_smul, mul_comm]
        rw [hT_exp, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right]
        have hprod : ((hω.1.eigenvalues j : ℂ) * ⟪b j, v.1⟫_ℂ) * ⟪v.1, b j⟫_ℂ =
            ((hω.1.eigenvalues j * ‖⟪b j, v.1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [show ⟪v.1, b j⟫_ℂ = conj ⟪b j, v.1⟫_ℂ from (inner_conj_symm _ _).symm,
            mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
        rw [hprod, Complex.ofReal_re]
      rw [hTv]
      have hle_sum : hω.1.eigenvalues a * ‖⟪b a, v.1⟫_ℂ‖ ^ 2 ≤
          ∑ j : Fin d, hω.1.eigenvalues j * ‖⟪b j, v.1⟫_ℂ‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => hω.1.eigenvalues j * ‖⟪b j, v.1⟫_ℂ‖ ^ 2)
          (fun j _ => mul_nonneg (hω.eigenvalues_pos j).le (sq_nonneg _))
          (Finset.mem_univ a)
      rw [inv_mul_eq_div, le_div_iff₀' (hω.eigenvalues_pos a)]
      exact hle_sum
    have hbound := lintegral_qField_sq_mul_norm_sq_le_real (K := ℂ) (coordConj d) b hb T hT0
      (hb a) hC f
    rw [dGammaTensorForm_complex, b.orthonormal.1 a, one_pow, mul_one,
      Real.sq_sqrt (inv_nonneg.2 (hω.eigenvalues_pos a).le)] at hbound
    refine (le_of_eq ?_).trans hbound
    refine lintegral_congr_ae ?_
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 (qMeasure (Fin d)) =>
      (g : QSpace (Fin d) → ℂ)) hqf), coordLp_coeFn a] with x h1 h2
    rw [h1, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set S_eig : ℝ := ∑ a : Fin d, (2 * hω.1.eigenvalues a)⁻¹ * (4 * (hω.1.eigenvalues a)⁻¹)
  set S_norm : ℝ := ∑ a : Fin d, (2 * hω.1.eigenvalues a)⁻¹ * 2
  set C_W : ℝ := max (B * S_eig) (A + B * S_norm)
  have hSeig_nn : 0 ≤ S_eig := Finset.sum_nonneg fun a _ => by
    have := hω.eigenvalues_pos a; positivity
  have hSnorm_nn : 0 ≤ S_norm := Finset.sum_nonneg fun a _ => by
    have := hω.eigenvalues_pos a; positivity
  have hCW0 : 0 ≤ C_W := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C_W, hCW0, fun u => ?_⟩
  let fu := wisEquiv (coordConj d) b hb u.1
  have hfu_symm : (wisEquiv (coordConj d) b hb).symm fu = u.1 :=
    (wisEquiv (coordConj d) b hb).symm_apply_apply u.1
  have hfu_norm : ‖fu‖ = ‖u.1‖ := (wisEquiv (coordConj d) b hb).norm_map u.1
  have hdG_u : dGammaQExt (coordConj d) b hb T hT0 fu = ENNReal.ofReal (q.eval u) := by
    unfold dGammaQExt
    have hm : (wisEquiv (coordConj d) b hb).symm fu ∈ q.domain := hfu_symm ▸ u.2
    rw [dite_eq_left hm]
    congr 1; exact congrArg q.eval (Subtype.ext hfu_symm)
  have hq_nn : 0 ≤ q.eval u :=
    selfAdjoint_form_eval_nonneg' (dGamma T) (dGamma_isSemiboundedBelow_zero T hT0)
      (dGamma_bddBelow_of_nonneg T hT0) u
  have hpull : ∫⁻ p : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (W p * ‖(finiteSchrodingerEquiv ω hω fu : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2)
        ∂volume =
      ∫⁻ x : QSpace (Fin d),
        ENNReal.ofReal (W (gaussToEuclid hω x)) *
          ENNReal.ofReal (‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2) ∂qMeasure (Fin d) := by
    have h1 : (fun p : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (W p * ‖(finiteSchrodingerEquiv ω hω fu : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2)) =
        fun p => ENNReal.ofReal (W p) *
          ENNReal.ofReal (‖(finiteSchrodingerEquiv ω hω fu : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) :=
      funext fun p => ENNReal.ofReal_mul (hW_nn p)
    rw [h1]
    exact finiteSchrodingerEquiv_lintegral_eq hω (hW_cont.measurable.ennreal_ofReal) fu
  change ∫⁻ p : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (W p * ‖(finiteSchrodingerEquiv ω hω fu : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2)
      ∂volume ≤ _
  rw [hpull]
  have hmono : ∫⁻ x : QSpace (Fin d),
        ENNReal.ofReal (W (gaussToEuclid hω x)) * ENNReal.ofReal (‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)
        ∂qMeasure (Fin d) ≤
      ENNReal.ofReal A * ENNReal.ofReal (‖fu‖ ^ 2) +
      ENNReal.ofReal B * ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
        ∫⁻ x : QSpace (Fin d), ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)
          ∂qMeasure (Fin d) := by
    have hpt : ∀ x : QSpace (Fin d),
        ENNReal.ofReal (W (gaussToEuclid hω x)) * ENNReal.ofReal (‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2) ≤
          ENNReal.ofReal A * ENNReal.ofReal (‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2) +
          ENNReal.ofReal B * ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
            ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2) := fun x => by
      have h1 := ENNReal.ofReal_le_ofReal (hW_quad (gaussToEuclid hω x))
      rw [norm_sq_gaussToEuclid hω x,
        ENNReal.ofReal_add hA0 (mul_nonneg hB0 (Finset.sum_nonneg fun a _ =>
          mul_nonneg (inv_nonneg.2 (by linarith [hω.eigenvalues_pos a])) (sq_nonneg _))),
        ENNReal.ofReal_mul hB0,
        ENNReal.ofReal_sum_of_nonneg fun a _ =>
          mul_nonneg (inv_nonneg.2 (by linarith [hω.eigenvalues_pos a])) (sq_nonneg _)] at h1
      refine (mul_le_mul_of_nonneg_right h1 zero_le).trans_eq ?_
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (by linarith [hω.eigenvalues_pos a])), mul_assoc,
        ENNReal.ofReal_mul (sq_nonneg _)]
    refine (lintegral_mono hpt).trans ?_
    have hmeas_sum : ∀ a : Fin d, AEMeasurable (fun x : QSpace (Fin d) =>
        ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
          ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)) (qMeasure (Fin d)) := fun a =>
      aemeasurable_const.mul
        ((((measurable_pi_apply a).pow_const 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable fu).norm.pow 2)).aemeasurable.ennreal_ofReal)
    have hmeas_left : AEMeasurable (fun x : QSpace (Fin d) =>
        ENNReal.ofReal A * ENNReal.ofReal (‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)) (qMeasure (Fin d)) :=
      aemeasurable_const.mul (((Lp.aestronglyMeasurable fu).norm.pow 2).aemeasurable.ennreal_ofReal)
    have hadd_eq := lintegral_add_left' (μ := qMeasure (Fin d)) hmeas_left
      (fun x => ENNReal.ofReal B * ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
        ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2))
    refine (le_of_eq hadd_eq).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lp_ofReal_norm_sq_eq_lintegral fu,
      lintegral_finsetSum' _ fun a _ => hmeas_sum a]
    congr 2
    refine Finset.sum_congr rfl fun a _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine hmono.trans ?_
  have hsum_bd : ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
        ∫⁻ x : QSpace (Fin d), ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)
          ∂qMeasure (Fin d) ≤
      ENNReal.ofReal (S_eig * q.eval u + S_norm * ‖u.1‖ ^ 2) := by
    calc ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
          ∫⁻ x : QSpace (Fin d), ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)
            ∂qMeasure (Fin d)
        ≤ ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
            (ENNReal.ofReal (4 * (hω.1.eigenvalues a)⁻¹) * ENNReal.ofReal (q.eval u) +
              ENNReal.ofReal (2 * ‖u.1‖ ^ 2)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (by simpa [hdG_u, hfu_norm] using hcoord_bd a fu) zero_le
      _ = ENNReal.ofReal (S_eig * q.eval u + S_norm * ‖u.1‖ ^ 2) := by
          have hterm : ∀ a : Fin d,
              ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
                (ENNReal.ofReal (4 * (hω.1.eigenvalues a)⁻¹) * ENNReal.ofReal (q.eval u) +
                  ENNReal.ofReal (2 * ‖u.1‖ ^ 2)) =
              ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹ * (4 * (hω.1.eigenvalues a)⁻¹) * q.eval u) +
              ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹ * 2 * ‖u.1‖ ^ 2) := fun a => by
            have hlam_a := hω.eigenvalues_pos a
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by
                have := hω.eigenvalues_pos a; positivity),
            ← ENNReal.ofReal_sum_of_nonneg (fun a _ => by
                have := hω.eigenvalues_pos a; positivity),
            ← Finset.sum_mul, ← Finset.sum_mul,
            ← ENNReal.ofReal_add (mul_nonneg hSeig_nn hq_nn) (mul_nonneg hSnorm_nn (sq_nonneg _))]
  calc ENNReal.ofReal A * ENNReal.ofReal (‖fu‖ ^ 2) +
        ENNReal.ofReal B * ∑ a : Fin d, ENNReal.ofReal ((2 * hω.1.eigenvalues a)⁻¹) *
          ∫⁻ x : QSpace (Fin d), ENNReal.ofReal ((x a) ^ 2 * ‖(fu : QSpace (Fin d) → ℂ) x‖ ^ 2)
            ∂qMeasure (Fin d)
      ≤ ENNReal.ofReal A * ENNReal.ofReal (‖u.1‖ ^ 2) +
          ENNReal.ofReal B * ENNReal.ofReal (S_eig * q.eval u + S_norm * ‖u.1‖ ^ 2) := by
        rw [hfu_norm]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_bd zero_le)
    _ = ENNReal.ofReal (B * S_eig * q.eval u + (A + B * S_norm) * ‖u.1‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hB0,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hB0 (by positivity))]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C_W * (q.eval u + ‖u.1‖ ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hq_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Helper 2 for `schrodinger_form_lower_of_smoothCompact_lower`: for a finite linear combination
`v = ∑ k, α k • expVec (u k)` in Fock space, the oscillator Schrödinger quadratic form of the
smoothly cut off coherent superposition `Ψ_n(p) = cohCutNd hω (n + 1) p * ∑ k, α k * cohNd hω (c k) p`
converges as `n → ∞` to `((dGamma T).form _).eval v`. -/
private lemma schrodinger_oscForm_expSpan_tendsto
    {d N : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (α : Fin N → ℂ) (u : Fin N → EuclideanSpace ℂ (Fin d)) :
    let T : SelfAdjointOperator (EuclideanSpace ℂ (Fin d)) :=
      SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
    let hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
    let q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
    let b := eigHilbertBasis hω
    let c : Fin N → Fin d → ℂ := fun k a => ⟪b a, u k⟫_ℂ
    let Ψn : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n p =>
      (cohCutNd hω ((n : ℝ) + 1) p : ℂ) * ∑ k : Fin N, α k * cohNd hω (c k) p
    ∀ (hv : (∑ k : Fin N, α k • expVec (u k)) ∈ q.domain),
      Tendsto (fun n : ℕ =>
        (1 / 2 : ℝ) * ((∑ i : Fin d, ∫ p, ‖fderiv ℝ (Ψn n) p (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂volume) +
          ∫ p, quadForm (ω * ω) p * ‖Ψn n p‖ ^ 2 ∂volume) -
          (1 / 2 : ℝ) * ω.trace * ∫ p, ‖Ψn n p‖ ^ 2 ∂volume)
        atTop (𝓝 (q.eval ⟨∑ k : Fin N, α k • expVec (u k), hv⟩)) := by
  intro T hT0 q b c Ψn hv
  let Fk : ℕ → Fin N → EuclideanSpace ℝ (Fin d) → ℂ := fun n k p =>
    (cohCutNd hω ((n : ℝ) + 1) p : ℂ) * cohNd hω (c k) p
  have hΨn_cd : ∀ n, ContDiff ℝ 1 (Ψn n) := fun n =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_cohCutNd hω ((n : ℝ) + 1))).mul
      (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_cohNd hω (c k)))
  have hΨn_cs : ∀ n, HasCompactSupport (Ψn n) := fun n =>
    ((hasCompactSupport_cohCutNd hω (by positivity : (0 : ℝ) < (n : ℝ) + 1)).comp_left
      Complex.ofReal_zero).mul_right
  have hΨn_eq_sum : ∀ n, Ψn n = fun p => ∑ k : Fin N, α k * Fk n k p := fun n => by
    ext p; dsimp only [Ψn, Fk]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hHf_expand : ∀ n : ℕ,
      (1 / 2 : ℝ) * ((∑ i : Fin d, ∫ p, ‖fderiv ℝ (Ψn n) p (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂volume) +
        ∫ p, quadForm (ω * ω) p * ‖Ψn n p‖ ^ 2 ∂volume) -
        (1 / 2 : ℝ) * ω.trace * ∫ p, ‖Ψn n p‖ ^ 2 ∂volume =
      (∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
        ((1 / 2 : ℂ) * ((∑ a : Fin d,
            ∫ p : EuclideanSpace ℝ (Fin d),
              conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
                fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a)) +
          ∫ p : EuclideanSpace ℝ (Fin d),
            ((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p)) -
        (1 / 2 : ℂ) * ((ω.trace : ℝ) : ℂ) *
          ∫ p : EuclideanSpace ℝ (Fin d), conj (Fk n k p) * Fk n l p)).re := fun n => by
    have hkin_onb : ∑ i : Fin d,
          ∫ p, ‖fderiv ℝ (Ψn n) p (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂volume =
        ∑ a : Fin d,
          ∫ p, ‖fderiv ℝ (Ψn n) p (hω.1.eigenvectorBasis a)‖ ^ 2 ∂volume := by
      have hint_f : ∀ v : EuclideanSpace ℝ (Fin d),
          Integrable (fun p => ‖fderiv ℝ (Ψn n) p v‖ ^ 2) volume := fun v => by
        have hcont : Continuous (fun p => ‖fderiv ℝ (Ψn n) p v‖ ^ 2) :=
          (((hΨn_cd n).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
        have hcs : HasCompactSupport (fun p => ‖fderiv ℝ (Ψn n) p v‖ ^ 2) :=
          (((hΨn_cs n).fderiv (𝕜 := ℝ)).comp_left (g := fun L : _ →L[ℝ] ℂ => L v) (by simp)).comp_left
            (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
        exact hcont.integrable_of_hasCompactSupport hcs
      rw [← integral_finsetSum _ fun i _ => hint_f _,
        ← integral_finsetSum _ fun a _ => hint_f _]
      refine integral_congr_ae (ae_of_all _ fun p => sum_norm_sq_clm_eq_onb (fderiv ℝ (Ψn n) p) hω.1.eigenvectorBasis)
    rw [hkin_onb]
    have hFk_cd : ∀ k, ContDiff ℝ 1 (Fk n k) := fun k =>
      (Complex.ofRealCLM.contDiff.comp (contDiff_cohCutNd hω ((n : ℝ) + 1))).mul
        (contDiff_cohNd hω (c k))
    have hFk_cs : ∀ k, HasCompactSupport (Fk n k) := fun k =>
      ((hasCompactSupport_cohCutNd hω (by positivity : (0 : ℝ) < (n : ℝ) + 1)).comp_left
        Complex.ofReal_zero).mul_right
    have hFk_diff : ∀ k p, DifferentiableAt ℝ (Fk n k) p := fun k p =>
      (hFk_cd k).differentiable one_ne_zero p
    have hfderiv_sum : ∀ (p : EuclideanSpace ℝ (Fin d)) (a : Fin d),
        fderiv ℝ (Ψn n) p (hω.1.eigenvectorBasis a) =
          ∑ k : Fin N, α k * fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a) := fun p a => by
      rw [hΨn_eq_sum n]
      have hfd : HasFDerivAt (fun q => ∑ k : Fin N, α k * Fk n k q)
          (∑ k : Fin N, α k • fderiv ℝ (Fk n k) p) p := by
        have hterm : ∀ k : Fin N, HasFDerivAt (fun q => α k * Fk n k q)
            (α k • fderiv ℝ (Fk n k) p) p := fun k => by
          have h := (hasFDerivAt_const (α k) p).fun_mul (hFk_diff k p).hasFDerivAt
          have hzero : α k • fderiv ℝ (Fk n k) p +
              Fk n k p • (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) =
              α k • fderiv ℝ (Fk n k) p := by ext v; simp
          rw [hzero] at h
          exact h
        simpa using HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
      rw [hfd.fderiv, _root_.sum_apply]
      refine Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul]
    have hpair_kin_int : ∀ a k l,
        Integrable (fun p => conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
          fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a)) volume := fun a k l => by
      have hcont : Continuous (fun p => conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
          fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a)) :=
        (Complex.continuous_conj.comp (((hFk_cd k).continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
          (((hFk_cd l).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hcs : HasCompactSupport (fun p => conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
          fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a)) :=
        ((((hFk_cs k).fderiv (𝕜 := ℝ)).comp_left (g := fun L : _ →L[ℝ] ℂ => L _) (by simp)).comp_left
          (map_zero _)).mul_right
      exact hcont.integrable_of_hasCompactSupport hcs
    have hpair_quad_int : ∀ k l,
        Integrable (fun p => ((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p)) volume := fun k l => by
      have hcont_q : Continuous (fun p : EuclideanSpace ℝ (Fin d) => quadForm (ω * ω) p) := by
        have : (fun p : EuclideanSpace ℝ (Fin d) => quadForm (ω * ω) p) =
            fun p => ∑ a : Fin d, (hω.1.eigenvalues a) ^ 2 * (eigMeasurableEquiv hω p a) ^ 2 :=
          funext (eig_quad_sq_eq_quadForm hω)
        rw [this]
        exact continuous_finsetSum _ fun a _ =>
          continuous_const.mul ((contDiff_eigMeasurableEquiv_coord hω a).continuous.pow 2)
      have hcont : Continuous (fun p => ((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p)) :=
        (Complex.continuous_ofReal.comp hcont_q).mul
          ((Complex.continuous_conj.comp (hFk_cd k).continuous).mul (hFk_cd l).continuous)
      have hcs : HasCompactSupport (fun p => ((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p)) :=
        (((hFk_cs k).comp_left (map_zero _)).mul_right).mul_left
      exact hcont.integrable_of_hasCompactSupport hcs
    have hpair_in_int : ∀ k l,
        Integrable (fun p => conj (Fk n k p) * Fk n l p) volume := fun k l =>
      ((Complex.continuous_conj.comp (hFk_cd k).continuous).mul (hFk_cd l).continuous).integrable_of_hasCompactSupport
        (((hFk_cs k).comp_left (map_zero _)).mul_right)
    have hkin_eq : ∑ a : Fin d, ∫ p, ‖fderiv ℝ (Ψn n) p (hω.1.eigenvectorBasis a)‖ ^ 2 ∂volume =
        (∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
          ∑ a : Fin d, ∫ p, conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
            fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a) ∂volume).re := by
      have h1 : ∀ a : Fin d,
          ((∫ p, ‖fderiv ℝ (Ψn n) p (hω.1.eigenvectorBasis a)‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
            ∫ p, conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
              fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a) ∂volume := fun a => by
        rw [← integral_complex_ofReal]
        have hexp : (fun p => ((‖fderiv ℝ (Ψn n) p (hω.1.eigenvectorBasis a)‖ ^ 2 : ℝ) : ℂ)) =
            fun p => ∑ k : Fin N, ∑ l : Fin N, (conj (α k) * α l) *
              (conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
                fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a)) := by
          ext p
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, hfderiv_sum p a,
            map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        rw [hexp, integral_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun l _ => (hpair_kin_int a k l).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => (hpair_kin_int a k l).const_mul _]
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      have h2 := congrArg Complex.re (show ((∑ a : Fin d,
          ∫ p, ‖fderiv ℝ (Ψn n) p (hω.1.eigenvectorBasis a)‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
            ∑ a : Fin d, ∫ p, conj (fderiv ℝ (Fk n k) p (hω.1.eigenvectorBasis a)) *
              fderiv ℝ (Fk n l) p (hω.1.eigenvectorBasis a) ∂volume by
        rw [Complex.ofReal_sum]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum])
      simpa only [Complex.ofReal_re] using h2
    have hquad_eq : ∫ p, quadForm (ω * ω) p * ‖Ψn n p‖ ^ 2 ∂volume =
        (∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
          ∫ p, ((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p) ∂volume).re := by
      have h1 : ((∫ p, quadForm (ω * ω) p * ‖Ψn n p‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
            ∫ p, ((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p) ∂volume := by
        rw [← integral_complex_ofReal]
        have hexp : (fun p => ((quadForm (ω * ω) p * ‖Ψn n p‖ ^ 2 : ℝ) : ℂ)) =
            fun p => ∑ k : Fin N, ∑ l : Fin N, (conj (α k) * α l) *
              (((quadForm (ω * ω) p : ℝ) : ℂ) * (conj (Fk n k p) * Fk n l p)) := by
          ext p
          rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm (Ψn n p),
            hΨn_eq_sum n, map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        rw [hexp, integral_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun l _ => (hpair_quad_int k l).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => (hpair_quad_int k l).const_mul _]
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      simpa only [Complex.ofReal_re] using congrArg Complex.re h1
    have hin_eq : ∫ p, ‖Ψn n p‖ ^ 2 ∂volume =
        (∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
          ∫ p, conj (Fk n k p) * Fk n l p ∂volume).re := by
      have h1 : ((∫ p, ‖Ψn n p‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
            ∫ p, conj (Fk n k p) * Fk n l p ∂volume := by
        rw [← integral_complex_ofReal]
        have hexp : (fun p => ((‖Ψn n p‖ ^ 2 : ℝ) : ℂ)) =
            fun p => ∑ k : Fin N, ∑ l : Fin N, (conj (α k) * α l) *
              (conj (Fk n k p) * Fk n l p) := by
          ext p
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm (Ψn n p),
            hΨn_eq_sum n, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        rw [hexp, integral_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun l _ => (hpair_in_int k l).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => (hpair_in_int k l).const_mul _]
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      simpa only [Complex.ofReal_re] using congrArg Complex.re h1
    have hre_comb : ∀ z₁ z₂ z₃ : ℂ,
        (1 / 2 : ℝ) * (z₁.re + z₂.re) - (1 / 2 : ℝ) * ω.trace * z₃.re =
          ((1 / 2 : ℂ) * (z₁ + z₂) - (1 / 2 : ℂ) * (ω.trace : ℂ) * z₃).re := fun z₁ z₂ z₃ => by
      simp
    rw [hkin_eq, hquad_eq, hin_eq, hre_comb]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hHf_expand]
  have hq_eval_eq : q.eval ⟨∑ k : Fin N, α k • expVec (u k), hv⟩ =
      (∑ k : Fin N, ∑ l : Fin N, conj (α k) * α l *
        ((∑ a : Fin d, (hω.1.eigenvalues a : ℂ) * conj (c k a) * c l a) *
          Complex.exp (∑ j : Fin d, conj (c k j) * c l j))).re := by
    have hdom_k : ∀ k : Fin N, expVec (u k) ∈ (dGamma T).toPMap.domain := fun k =>
      expVec_mem_dGamma T ⟨u k, Submodule.mem_top⟩
    have hdom_x : (∑ k : Fin N, α k • expVec (u k)) ∈ (dGamma T).toPMap.domain :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hdom_k k)
    have hev_dom : q.eval ⟨∑ k : Fin N, α k • expVec (u k), hv⟩ =
        (⟪∑ k : Fin N, α k • expVec (u k),
          (dGamma T).toPMap ⟨∑ k : Fin N, α k • expVec (u k), hdom_x⟩⟫_ℂ).re := by
      have h1 := (dGamma T).form_eval_domain (dGamma_bddBelow_of_nonneg T hT0)
        ⟨∑ k : Fin N, α k • expVec (u k), hdom_x⟩
      exact (congrArg q.eval (Subtype.ext rfl)).trans h1
    rw [hev_dom]
    congr 1
    have hTx : (dGamma T).toPMap ⟨∑ k : Fin N, α k • expVec (u k), hdom_x⟩ =
        ∑ k : Fin N, α k • (dGamma T).toPMap ⟨expVec (u k), hdom_k k⟩ := by
      have hsub : (⟨∑ k : Fin N, α k • expVec (u k), hdom_x⟩ : (dGamma T).toPMap.domain) =
          ∑ k : Fin N, α k • ⟨expVec (u k), hdom_k k⟩ := by
        apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; rfl
      rw [hsub]
      change (dGamma T).toPMap.toFun (∑ k : Fin N, α k • ⟨expVec (u k), hdom_k k⟩) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => map_smul (dGamma T).toPMap.toFun (α k) _
    rw [hTx, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_left, inner_smul_right,
      inner_expVec_dGamma_ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)]
    have hinner_u : ⟪u k, u l⟫_ℂ = ∑ j : Fin d, conj (c k j) * c l j := by
      have hl_exp := hilbertBasis_fin_sum_repr b (u l)
      conv_lhs => rw [hl_exp]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, show ⟪u k, b j⟫_ℂ = conj ⟪b j, u k⟫_ℂ from (inner_conj_symm _ _).symm]
      dsimp only [c]; ring
    have hinner_Tu : ⟪u k, realMatCLM ω (u l)⟫_ℂ =
        ∑ a : Fin d, (hω.1.eigenvalues a : ℂ) * conj (c k a) * c l a := by
      have hl_exp := hilbertBasis_fin_sum_repr b (u l)
      conv_lhs => rw [hl_exp]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, realMatCLM_eigHilbertBasis hω a, smul_smul, inner_smul_right,
        show ⟪u k, b a⟫_ℂ = conj ⟪b a, u k⟫_ℂ from (inner_conj_symm _ _).symm]
      dsimp only [c]; ring
    rw [hinner_u, hinner_Tu]; ring
  rw [hq_eval_eq]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      tendsto_const_nhds.mul (tendsto_oscSesq_cohCut_pair hω (c k) (c l)))

/-- Generic extension of a Schrödinger-space `C¹_c` lower bound for a finite-mode oscillator
`H_f(ω) + W(q)` with quadratic potential bound `0 ≤ W(q) ≤ A + B ‖q‖²` to all
`φ : Lp ℂ 2 (qMeasure (Fin d))` via coherent-state cutoffs and `dGamma_hasCore_expVec`. -/
theorem schrodinger_form_lower_of_smoothCompact_lower
    {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_nn : ∀ p, 0 ≤ W p) (hW_cont : Continuous W)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hW_quad : ∀ p, W p ≤ A + B * ‖p‖ ^ 2)
    {E0 : ℝ}
    (hcore_low : ∀ Ψ : EuclideanSpace ℝ (Fin d) → ℂ,
      ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → Integrable (fun p => W p * ‖Ψ p‖ ^ 2) volume →
      E0 * ∫ p, ‖Ψ p‖ ^ 2 ∂volume ≤
        ((1 / 2 : ℝ) * ((∑ i : Fin d, ∫ p, ‖fderiv ℝ Ψ p (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂volume) +
          ∫ p, quadForm (ω * ω) p * ‖Ψ p‖ ^ 2 ∂volume) -
          (1 / 2 : ℝ) * ω.trace * ∫ p, ‖Ψ p‖ ^ 2 ∂volume) +
        ∫ p, W p * ‖Ψ p‖ ^ 2 ∂volume)
    (φ : Lp ℂ 2 (qMeasure (Fin d))) :
    let T : SelfAdjointOperator (EuclideanSpace ℂ (Fin d)) :=
      SelfAdjointOperator.ofCLM (realMatCLM ω) (realMatCLM_isSelfAdjoint hω.1)
    have hT0 : T.toPMap.IsSemiboundedBelow 0 :=
      ⟨T.isSymmetric, fun x => by rw [zero_mul]; exact realMatCLM_inner_nonneg hω.posSemidef x.1⟩
    ENNReal.ofReal E0 * ENNReal.ofReal (‖φ‖ ^ 2) ≤
      dGammaQExt (coordConj d) (eigHilbertBasis hω) (eigHilbertBasis_isReal hω) T hT0 φ +
        ∫⁻ x : QSpace (Fin d),
          ENNReal.ofReal (W (gaussToEuclid hω x) * ‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2)
          ∂qMeasure (Fin d) := by
  intro T hT0
  let b := eigHilbertBasis hω
  have hb : ∀ a, (coordConj d).toEquiv (b a) = b a := eigHilbertBasis_isReal hω
  let q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  by_cases hφ_mem : (wisEquiv (coordConj d) b hb).symm φ ∈ q.domain
  · set w : q.domain := ⟨(wisEquiv (coordConj d) b hb).symm φ, hφ_mem⟩
    have hγ : q.IsCoerciveShift 1 := fun x => by
      have hnn := selfAdjoint_form_eval_nonneg' (dGamma T) (dGamma_isSemiboundedBelow_zero T hT0)
        (dGamma_bddBelow_of_nonneg T hT0) x
      linarith
    obtain ⟨C_W, hCW0, hW_form_bound⟩ := schrodinger_quad_form_bound hω hW_nn hW_cont hA0 hB0 hW_quad
    -- Step 2: Bounded linear operator `TW : FormSpace q 1 hγ →L[ℂ] Lp ℂ 2 volume` for `√W · U_S(u)`.
    have hTW_mem : ∀ u : q.domain,
        MemLp (fun p : EuclideanSpace ℝ (Fin d) =>
          ((Real.sqrt (W p) : ℝ) : ℂ) *
            (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb u.1) :
              EuclideanSpace ℝ (Fin d) → ℂ) p) 2 volume := fun u => by
      refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
      · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hW_cont)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)
      · refine ⟨(((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hW_cont)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _)).norm.pow 2), ?_⟩
        rw [HasFiniteIntegral]
        have heq : ∀ p : EuclideanSpace ℝ (Fin d),
            ‖‖((Real.sqrt (W p) : ℝ) : ℂ) *
                (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb u.1) :
                  EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2‖ₑ =
              ENNReal.ofReal (W p *
                ‖(finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb u.1) :
                  EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) := fun p => by
          rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hW_nn p)]
        simp_rw [heq]
        exact (hW_form_bound u).trans_lt ENNReal.ofReal_lt_top
    let TW_lin : SemiboundedForm.FormSpace q 1 hγ →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      { toFun := fun x => (hTW_mem x.val).toLp _
        map_add' := fun x y => by
          apply Lp.ext
          have hadd_f : finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb (x + y).val.1) =
              finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) +
                finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb y.val.1) := by
            change finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb (x.val.1 + y.val.1)) = _
            rw [map_add, map_add]
          filter_upwards [(hTW_mem (x + y).val).coeFn_toLp, Lp.coeFn_add ((hTW_mem x.val).toLp _) ((hTW_mem y.val).toLp _),
            (hTW_mem x.val).coeFn_toLp, (hTW_mem y.val).coeFn_toLp,
            Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 volume => (f : EuclideanSpace ℝ (Fin d) → ℂ)) hadd_f),
            Lp.coeFn_add (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1))
              (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb y.val.1))] with p h1 h2 h3 h4 h5 h6
          rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, Pi.add_apply, mul_add]
        map_smul' := fun c x => by
          apply Lp.ext
          simp only [RingHom.id_apply]
          have hsm_f : finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb (c • x).val.1) =
              c • finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) := by
            change finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb (c • x.val.1)) = _
            rw [map_smul, map_smul]
          filter_upwards [(hTW_mem (c • x).val).coeFn_toLp, Lp.coeFn_smul c ((hTW_mem x.val).toLp _),
            (hTW_mem x.val).coeFn_toLp,
            Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 volume => (f : EuclideanSpace ℝ (Fin d) → ℂ)) hsm_f),
            Lp.coeFn_smul c (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1))] with p h1 h2 h3 h4 h5
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, Pi.smul_apply, smul_eq_mul]; ring }
    have hTW_norm_sq : ∀ x : SemiboundedForm.FormSpace q 1 hγ,
        ‖TW_lin x‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin d),
          W p * ‖(finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) :
            EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2 ∂volume := fun x => by
      rw [qSpace_lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(hTW_mem x.val).coeFn_toLp] with p hp
      change ‖((hTW_mem x.val).toLp _ : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2 = _
      rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hW_nn p)]
    have hTW_int : ∀ x : SemiboundedForm.FormSpace q 1 hγ,
        Integrable (fun p : EuclideanSpace ℝ (Fin d) =>
          W p * ‖(finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) :
            EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) volume := fun x => by
      have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (TW_lin x))).1 (Lp.memLp (TW_lin x))
      refine h.congr ?_
      filter_upwards [(hTW_mem x.val).coeFn_toLp] with p hp
      change ‖((hTW_mem x.val).toLp _ : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2 = _
      rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hW_nn p)]
    let TW : SemiboundedForm.FormSpace q 1 hγ →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      TW_lin.mkContinuous (Real.sqrt C_W) fun x => by
        have hsq : ‖TW_lin x‖ ^ 2 ≤ (Real.sqrt C_W * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hCW0]
          have h1 := hW_form_bound x.val
          have h2 : ENNReal.ofReal (‖TW_lin x‖ ^ 2) =
              ∫⁻ p, ENNReal.ofReal (W p * ‖(finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) :
                EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) ∂volume := by
            rw [hTW_norm_sq x, ofReal_integral_eq_lintegral_ofReal (hTW_int x)
              (Eventually.of_forall fun p => mul_nonneg (hW_nn p) (sq_nonneg _))]
          rw [← h2] at h1
          have hnorm_eq : q.eval x.val + ‖x.val.1‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
          rw [hnorm_eq] at h1
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCW0 (sq_nonneg _))).1 h1
        nlinarith [norm_nonneg (TW_lin x), mul_nonneg (Real.sqrt_nonneg C_W) (norm_nonneg x)]
    -- Step 3: Prove `E0 * ‖x.val.1‖² ≤ q.eval x.val + ‖TW x‖²` on `D_exp := span { expVec u }`!
    let D_exp : Submodule ℂ (FockSpace (EuclideanSpace ℂ (Fin d))) :=
      Submodule.span ℂ {ψ : FockSpace (EuclideanSpace ℂ (Fin d)) |
        ∃ h : T.toPMap.domain, ψ = expVec (h : EuclideanSpace ℂ (Fin d))}
    have hcore : q.HasFormCore D_exp :=
      hasFormCore_of_hasCore (dGamma T) (dGamma_bddBelow_of_nonneg T hT0) (dGamma_hasCore_expVec T)
    have hcore_bound : ∀ x : SemiboundedForm.FormSpace q 1 hγ, x.val.1 ∈ D_exp →
        E0 * ‖x.val.1‖ ^ 2 ≤ q.eval x.val + ‖TW x‖ ^ 2 := by
      intro x hxD
      rw [Submodule.mem_span_set] at hxD
      obtain ⟨f, hf_supp, hf_sum⟩ := hxD
      classical
      let N := f.support.card
      let eN : Fin N ≃ f.support := (Fintype.equivFinOfCardEq (Fintype.card_coe f.support)).symm
      have hex : ∀ k : Fin N, ∃ u : EuclideanSpace ℂ (Fin d), (eN k).1 = expVec u := fun k => by
        obtain ⟨h, hh⟩ := hf_supp (eN k).2
        exact ⟨h.1, hh⟩
      let u : Fin N → EuclideanSpace ℂ (Fin d) := fun k => (hex k).choose
      have hu_eq : ∀ k : Fin N, (eN k).1 = expVec (u k) := fun k => (hex k).choose_spec
      let α : Fin N → ℂ := fun k => f (eN k).1
      have hx_eq : x.val.1 = ∑ k : Fin N, α k • expVec (u k) := by
        rw [← hf_sum, Finsupp.sum, ← Finset.sum_coe_sort f.support]
        exact (Fintype.sum_equiv eN _ _ fun k => by simp [α, hu_eq k]).symm
      let c : Fin N → Fin d → ℂ := fun k a => ⟪b a, u k⟫_ℂ
      let Ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p => ∑ k : Fin N, α k * cohNd hω (c k) p
      have hΨ_ae : (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] Ψ := by
        have hmap : finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1) =
            ∑ k : Fin N, α k • finiteSchrodingerEquiv ω hω
              (wickExp (ofFinsuppLp (Finsupp.equivFunOnFinite.symm (c k)))) := by
          rw [hx_eq, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hrepr : b.repr (u k) = ofFinsuppLp (Finsupp.equivFunOnFinite.symm (c k)) := by
            ext a
            rw [HilbertBasis.repr_apply_apply, ofFinsuppLp_apply]
            rfl
          rw [map_smul, map_smul, wisEquiv_expVec, hrepr]
        rw [hmap]
        have hsum_ae : ∀ (s : Finset (Fin N)),
            ((∑ k ∈ s, α k • finiteSchrodingerEquiv ω hω
                (wickExp (ofFinsuppLp (Finsupp.equivFunOnFinite.symm (c k)))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
              fun p => ∑ k ∈ s, α k * cohNd hω (c k) p := fun s => by
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact (Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).mono fun _ h => h
          | insert k s hk ih =>
            simp only [Finset.sum_insert hk]
            let fk : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
              finiteSchrodingerEquiv ω hω (wickExp (ofFinsuppLp (Finsupp.equivFunOnFinite.symm (c k))))
            let fs : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
              ∑ j ∈ s, α j • finiteSchrodingerEquiv ω hω
                (wickExp (ofFinsuppLp (Finsupp.equivFunOnFinite.symm (c j))))
            filter_upwards [Lp.coeFn_add (α k • fk) fs, Lp.coeFn_smul (α k) fk,
              cohNd_ae_eq_finiteSchrodingerEquiv hω (c k), ih] with p h1 h2 h3 h4
            change ((α k • fk + fs : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) p = _
            rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
        exact hsum_ae Finset.univ
      let Ψn : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n p =>
        (cohCutNd hω ((n : ℝ) + 1) p : ℂ) * Ψ p
      have hΨn_cd : ∀ n, ContDiff ℝ 1 (Ψn n) := fun n =>
        (Complex.ofRealCLM.contDiff.comp (contDiff_cohCutNd hω ((n : ℝ) + 1))).mul
          (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_cohNd hω (c k)))
      have hΨn_cs : ∀ n, HasCompactSupport (Ψn n) := fun n =>
        ((hasCompactSupport_cohCutNd hω (by positivity : (0 : ℝ) < (n : ℝ) + 1)).comp_left
          Complex.ofReal_zero).mul_right
      have hΨn_Wint : ∀ n, Integrable (fun p => W p * ‖Ψn n p‖ ^ 2) volume := fun n => by
        refine (hW_cont.mul ((hΨn_cd n).continuous.norm.pow 2)).integrable_of_hasCompactSupport ?_
        exact HasCompactSupport.of_support_subset_isCompact (hΨn_cs n) fun p hp =>
          subset_tsupport (Ψn n) (by
            rw [Function.mem_support] at hp ⊢
            intro h0; exact hp (by simp [h0]))
      have hBO_n : ∀ n : ℕ,
          E0 * ∫ p, ‖Ψn n p‖ ^ 2 ∂volume ≤
            ((1 / 2 : ℝ) * ((∑ i : Fin d, ∫ p, ‖fderiv ℝ (Ψn n) p (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ∂volume) +
              ∫ p, quadForm (ω * ω) p * ‖Ψn n p‖ ^ 2 ∂volume) -
              (1 / 2 : ℝ) * ω.trace * ∫ p, ‖Ψn n p‖ ^ 2 ∂volume) +
            ∫ p, W p * ‖Ψn n p‖ ^ 2 ∂volume := fun n =>
        hcore_low (Ψn n) (hΨn_cd n) (hΨn_cs n) (hΨn_Wint n)
      -- Limit 1: `∫ ‖Ψn n‖² → ‖x.val.1‖²` by DCT.
      have hΨ_norm_int : Integrable (fun p => ‖Ψ p‖ ^ 2) volume := by
        have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
          (finiteSchrodingerEquiv ω hω (wisEquiv (coordConj d) b hb x.val.1)))).1 (Lp.memLp _)
        exact h1.congr (hΨ_ae.mono fun p hp => by dsimp only; rw [hp])
      have hlim_norm : Tendsto (fun n => ∫ p, ‖Ψn n p‖ ^ 2 ∂volume) atTop (𝓝 (‖x.val.1‖ ^ 2)) := by
        have hnorm_eq : ‖x.val.1‖ ^ 2 = ∫ p, ‖Ψ p‖ ^ 2 ∂volume := by
          rw [← (wisEquiv (coordConj d) b hb).norm_map x.val.1,
            ← (finiteSchrodingerEquiv ω hω).norm_map, qSpace_lp_norm_sq_eq_integral]
          exact integral_congr_ae (hΨ_ae.mono fun p hp => by dsimp only; rw [hp])
        rw [hnorm_eq]
        refine tendsto_integral_of_dominated_convergence (fun p => ‖Ψ p‖ ^ 2)
          (fun n => ((hΨn_cd n).continuous.norm.pow 2).aestronglyMeasurable)
          hΨ_norm_int
          (fun n => ae_of_all _ fun p => by
            dsimp only [Ψn]
            have hcut0 : 0 ≤ cohCutNd hω ((n : ℝ) + 1) p :=
              Finset.prod_nonneg fun i _ => cohBump_nonneg _ _
            have hcut1 : cohCutNd hω ((n : ℝ) + 1) p ≤ 1 := by
              unfold cohCutNd
              have hprod : ∀ s : Finset (Fin d),
                  (∏ i ∈ s, cohBump ((n : ℝ) + 1) (eigMeasurableEquiv hω p i)) ≤ 1 := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert i s hi ih =>
                  rw [Finset.prod_insert hi]
                  exact (mul_le_mul (cohBump_le_one _ _) ih
                    (Finset.prod_nonneg fun _ _ => cohBump_nonneg _ _) zero_le_one).trans_eq (mul_one 1)
              exact hprod Finset.univ
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg hcut0]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hcut0 hcut1))
          (ae_of_all _ fun p => by
            have hcut_lim : Tendsto (fun n : ℕ => cohCutNd hω ((n : ℝ) + 1) p) atTop (𝓝 1) := by
              unfold cohCutNd
              simpa using tendsto_finsetProd (Finset.univ : Finset (Fin d))
                fun i _ => tendsto_cohBump_atTop (eigMeasurableEquiv hω p i)
            have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hcut_lim).mul
              (tendsto_const_nhds (x := Ψ p))).norm.pow 2
            simpa [Ψn, Complex.ofReal_one, one_mul] using h1)
      -- Limit 2: `∫ W * ‖Ψn n‖² → ‖TW x‖²` by DCT.
      have hΨ_W_int : Integrable (fun p => W p * ‖Ψ p‖ ^ 2) volume :=
        (hTW_int x).congr (hΨ_ae.mono fun p hp => by dsimp only; rw [hp])
      have hlim_W : Tendsto (fun n => ∫ p, W p * ‖Ψn n p‖ ^ 2 ∂volume) atTop (𝓝 (‖TW x‖ ^ 2)) := by
        have hW_eq : ‖TW x‖ ^ 2 = ∫ p, W p * ‖Ψ p‖ ^ 2 ∂volume :=
          (hTW_norm_sq x).trans (integral_congr_ae (hΨ_ae.mono fun p hp => by dsimp only; rw [hp]))
        rw [hW_eq]
        refine tendsto_integral_of_dominated_convergence (fun p => W p * ‖Ψ p‖ ^ 2)
          (fun n => (hW_cont.mul ((hΨn_cd n).continuous.norm.pow 2)).aestronglyMeasurable)
          hΨ_W_int
          (fun n => ae_of_all _ fun p => by
            dsimp only [Ψn]
            have hcut0 : 0 ≤ cohCutNd hω ((n : ℝ) + 1) p :=
              Finset.prod_nonneg fun i _ => cohBump_nonneg _ _
            have hcut1 : cohCutNd hω ((n : ℝ) + 1) p ≤ 1 := by
              unfold cohCutNd
              have hprod : ∀ s : Finset (Fin d),
                  (∏ i ∈ s, cohBump ((n : ℝ) + 1) (eigMeasurableEquiv hω p i)) ≤ 1 := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert i s hi ih =>
                  rw [Finset.prod_insert hi]
                  exact (mul_le_mul (cohBump_le_one _ _) ih
                    (Finset.prod_nonneg fun _ _ => cohBump_nonneg _ _) zero_le_one).trans_eq (mul_one 1)
              exact hprod Finset.univ
            rw [Real.norm_of_nonneg (mul_nonneg (hW_nn p) (sq_nonneg _)), norm_mul, mul_pow,
              Complex.norm_real, Real.norm_of_nonneg hcut0]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hcut0 hcut1)) (hW_nn p))
          (ae_of_all _ fun p => by
            have hcut_lim : Tendsto (fun n : ℕ => cohCutNd hω ((n : ℝ) + 1) p) atTop (𝓝 1) := by
              unfold cohCutNd
              simpa using tendsto_finsetProd (Finset.univ : Finset (Fin d))
                fun i _ => tendsto_cohBump_atTop (eigMeasurableEquiv hω p i)
            have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hcut_lim).mul
              (tendsto_const_nhds (x := Ψ p))).norm.pow 2
            simpa [Ψn, Complex.ofReal_one, one_mul] using tendsto_const_nhds.mul h1)
      -- Limit 3: `oscForm (Ψn n) → q.eval x.val` via `schrodinger_oscForm_expSpan_tendsto`!
      have hv_mem : (∑ k : Fin N, α k • expVec (u k)) ∈ q.domain := hx_eq ▸ x.val.2
      have hlim_Hf := schrodinger_oscForm_expSpan_tendsto hω α u hv_mem
      have hq_same : q.eval ⟨∑ k : Fin N, α k • expVec (u k), hv_mem⟩ = q.eval x.val :=
        congrArg q.eval (Subtype.ext hx_eq.symm)
      rw [hq_same] at hlim_Hf
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlim_norm) (hlim_Hf.add hlim_W)
        (Eventually.of_forall hBO_n)
    -- Step 4: Extend from `D_exp` to `⟨w⟩ : FormSpace q 1 hγ` by FormSpace continuity!
    have hcl : (⟨w⟩ : SemiboundedForm.FormSpace q 1 hγ) ∈
        closure {y : SemiboundedForm.FormSpace q 1 hγ | y.val.1 ∈ D_exp} :=
      ((SemiboundedForm.hasFormCore_iff_of_shift hγ).1 hcore).2 ⟨w⟩
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨un, hun_mem, hun_tend⟩ := hcl
    have hH_tend : Tendsto (fun n => (un n).val.1) atTop (𝓝 w.1) :=
      ((SemiboundedForm.FormSpace.toHilbert q 1 hγ).continuous.tendsto ⟨w⟩).comp hun_tend
    have hLHS_tend : Tendsto (fun n => E0 * ‖(un n).val.1‖ ^ 2) atTop (𝓝 (E0 * ‖w.1‖ ^ 2)) :=
      tendsto_const_nhds.mul (hH_tend.norm.pow 2)
    have hq_tend : Tendsto (fun n => q.eval (un n).val) atTop (𝓝 (q.eval w)) := by
      have hev : ∀ y : SemiboundedForm.FormSpace q 1 hγ, q.eval y.val = ‖y‖ ^ 2 - ‖y.val.1‖ ^ 2 := fun y => by
        have := SemiboundedForm.FormSpace.norm_sq_eq y; linarith
      simp_rw [hev]
      exact (hun_tend.norm.pow 2).sub (hH_tend.norm.pow 2)
    have hTW_tend : Tendsto (fun n => ‖TW (un n)‖ ^ 2) atTop (𝓝 (‖TW ⟨w⟩‖ ^ 2)) :=
      ((TW.continuous.tendsto ⟨w⟩).comp hun_tend).norm.pow 2
    have hreal_bound : E0 * ‖w.1‖ ^ 2 ≤ q.eval w + ‖TW ⟨w⟩‖ ^ 2 :=
      le_of_tendsto_of_tendsto hLHS_tend (hq_tend.add hTW_tend)
        (Eventually.of_forall fun n => hcore_bound (un n) (hun_mem n))
    have hq_nn : 0 ≤ q.eval w :=
      selfAdjoint_form_eval_nonneg' (dGamma T) (dGamma_isSemiboundedBelow_zero T hT0)
        (dGamma_bddBelow_of_nonneg T hT0) w
    have hw_norm : ‖w.1‖ = ‖φ‖ := (wisEquiv (coordConj d) b hb).symm.norm_map φ
    have hφ_symm : wisEquiv (coordConj d) b hb w.1 = φ :=
      (wisEquiv (coordConj d) b hb).apply_symm_apply φ
    have hTW_eq_lintegral :
        ENNReal.ofReal (‖TW ⟨w⟩‖ ^ 2) =
          ∫⁻ x : QSpace (Fin d),
            ENNReal.ofReal (W (gaussToEuclid hω x) * ‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2)
            ∂qMeasure (Fin d) := by
      have h1 : ‖TW ⟨w⟩‖ ^ 2 = ∫ p, W p * ‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2 ∂volume := by
        change ‖TW_lin ⟨w⟩‖ ^ 2 = _
        rw [hTW_norm_sq ⟨w⟩, hφ_symm]
      have hint_w : Integrable (fun p => W p * ‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) volume := by
        simpa only [hφ_symm] using hTW_int ⟨w⟩
      rw [h1, ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun p => mul_nonneg (hW_nn p) (sq_nonneg _))]
      have hsplit1 : (fun p => ENNReal.ofReal (W p * ‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2)) =
          fun p => ENNReal.ofReal (W p) * ENNReal.ofReal (‖(finiteSchrodingerEquiv ω hω φ : EuclideanSpace ℝ (Fin d) → ℂ) p‖ ^ 2) :=
        funext fun p => ENNReal.ofReal_mul (hW_nn p)
      have hsplit2 : (fun x : QSpace (Fin d) =>
          ENNReal.ofReal (W (gaussToEuclid hω x)) * ENNReal.ofReal (‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2)) =
          fun x => ENNReal.ofReal (W (gaussToEuclid hω x) * ‖(φ : QSpace (Fin d) → ℂ) x‖ ^ 2) :=
        funext fun x => (ENNReal.ofReal_mul (hW_nn _)).symm
      rw [hsplit1, finiteSchrodingerEquiv_lintegral_eq hω (hW_cont.measurable.ennreal_ofReal) φ, hsplit2]
    have hdG_eq : dGammaQExt (coordConj d) b hb T hT0 φ = ENNReal.ofReal (q.eval w) := by
      unfold dGammaQExt; rw [dite_eq_left hφ_mem]
    rw [hdG_eq, ← hTW_eq_lintegral, ← ENNReal.ofReal_add hq_nn (sq_nonneg _)]
    by_cases hE_nn : 0 ≤ E0
    · rw [← ENNReal.ofReal_mul hE_nn, ← hw_norm]
      exact ENNReal.ofReal_le_ofReal hreal_bound
    · push Not at hE_nn
      rw [ENNReal.ofReal_of_nonpos hE_nn.le, zero_mul]
      exact zero_le
  · unfold dGammaQExt
    rw [dite_eq_right hφ_mem, top_add]
    exact le_top

/-- **Full-space Q-space Block BO lower bound** on `EuclideanSpace ℂ (Fin (3 * L ^ 3))` in the
real eigenbasis `eigHilbertBasis (fullFreqMat_posDef hL)`: specializes
`schrodinger_form_lower_of_smoothCompact_lower` to `paperI_corollary_6_10_blockBO`. -/
theorem fullSpace_blockBO_lower
    {L m s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hLG : gramThresholdL s ≤ L) (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ)
    {lam e η N_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (hNb : 0 < N_b)
    (hF : NeumannLowerBoundCond L s ν η e (N_b / ((ν : ℝ) ^ 2 * e ^ 2))
      (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec)
    (φ : Lp ℂ 2 (qMeasure (Fin (3 * L ^ 3)))) :
    let hω := fullFreqMat_posDef hL
    ENNReal.ofReal (blockBOLowerConst m s ν lam e η N_b) * ENNReal.ofReal (‖φ‖ ^ 2) ≤
      dGammaQExt (coordConj (3 * L ^ 3)) (eigHilbertBasis hω) (eigHilbertBasis_isReal hω)
        (fullFreqOp L hL) (fullFreqOp_isSemiboundedBelow_zero L hL) φ +
        ∫⁻ x : QSpace (Fin (3 * L ^ 3)),
          ENNReal.ofReal (electronGroundEnergy (blockBox n₀ 0 m s) lam e L halfVec
            ((sincVecEquiv L).symm (gaussToEuclid hω x)) *
            ‖(φ : QSpace (Fin (3 * L ^ 3)) → ℂ) x‖ ^ 2) ∂qMeasure (Fin (3 * L ^ 3)) := by
  intro hω
  set U := blockBox n₀ 0 m s
  have hU_open : IsOpen U := isOpen_blockBox n₀ 0 m s
  have hms_pos : (0 : ℝ) < ((m * s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos hm (by omega : 0 < s))
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 fun i : Fin 3 => (n₀ i : ℝ) + ((m * s : ℕ) : ℝ) / 2, fun i => ?_⟩
    change (n₀ i : ℝ) + (0 : Vec3) i < (n₀ i : ℝ) + ((m * s : ℕ) : ℝ) / 2 ∧
      (n₀ i : ℝ) + ((m * s : ℕ) : ℝ) / 2 < (n₀ i : ℝ) + (0 : Vec3) i + ((m * s : ℕ) : ℝ)
    simp only [PiLp.zero_apply, add_zero]
    exact ⟨by linarith, by linarith⟩
  let W : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℝ := fun p =>
    electronGroundEnergy U lam e L halfVec ((sincVecEquiv L).symm p)
  have hW_nn : ∀ p, 0 ≤ W p := fun p => electronGroundEnergy_nonneg (U := U) hlam.le e L halfVec _
  have hW_cont : Continuous W :=
    (continuous_electronGroundEnergy hU_open hU_ne hlam.le e L halfVec).comp
      (sincVecEquiv L).symm.continuous
  obtain ⟨A, B, hA0, hB0, hAB⟩ := electronGroundEnergy_quad_bound hU_open hU_ne hlam.le e L halfVec
  have hW_quad : ∀ p : EuclideanSpace ℝ (Fin (3 * L ^ 3)), W p ≤ A + B * ‖p‖ ^ 2 := fun p => by
    have h1 := hAB ((sincVecEquiv L).symm p)
    rwa [(sincVecEquiv L).symm.norm_map] at h1
  have hω2_eq : reindexSincMat L (freqSqSinc L halfVec) = fullFreqMat L * fullFreqMat L := by
    rw [fullFreqMat, ← freqSinc_mul_self hL halfVec, reindexSincMat_mul]
  have hsqrt_eq : CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) = fullFreqMat L := by
    rw [fullFreqMat, cfc_sqrt_reindexSincMat (freqSqSinc_posDef hL halfVec).posSemidef,
      cfc_sqrt_freqSqSinc hL halfVec]
  exact schrodinger_form_lower_of_smoothCompact_lower hω hW_nn hW_cont hA0 hB0 hW_quad
    (fun Ψ hcd hcs hint => by
      have hbo := paperI_corollary_6_10_blockBO hL hL4 hm hs hnbL hLG hν n₀ hlam he hη0 hη1 hNb hF
        hcd hcs hint
      unfold torusHfForm at hbo
      rw [hsqrt_eq, hω2_eq] at hbo
      exact hbo)
    φ

end CoreExtension

/-! ### Section 3: Transverse Torus Subspace and Isometric Intertwining `V_emb` -/

section TransverseEmbedding

lemma Pperp_eq_transverseProjMat (k : Vec3) (j i : Fin 3) :
    Pperp k j i = transverseProjMat k j i := by
  unfold Pperp transverseProjMat
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]

/-- Transverse subspace `TorusTransverse L ⊆ TorusPhotonSpace L` consisting of torus ball-mode
vectors `v` satisfying `P_⊥(κ_k) v_k = v_k` at every mode `k ∈ torusBallModes L`. -/
def TorusTransverse (L : ℕ) : Submodule ℂ (TorusPhotonSpace L) where
  carrier := { v : TorusPhotonSpace L |
    ∀ (k : torusBallModes L) (j : Fin 3),
      (∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) * v (k, a)) =
        v (k, j) }
  add_mem' := fun {u v} hu hv k j => by
    change (∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) *
      (u (k, a) + v (k, a))) = u (k, j) + v (k, j)
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hu k j, hv k j]
  zero_mem' := fun k j => by simp
  smul_mem' := fun c {v} hv k j => by
    change (∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) *
      (c * v (k, a))) = c * v (k, j)
    have h1 : ∀ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) * (c * v (k, a)) =
        c * (((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) * v (k, a)) := fun a => by ring
    simp_rw [h1, ← Finset.mul_sum, hv k j]

lemma torusFieldVec_mem_torusTransverse (L : ℕ) (x : Vec3) (i : Fin 3) :
    torusFieldVec L x i ∈ TorusTransverse L := by
  intro k j
  simp only [torusFieldVec_apply, derivTorusCoeff, torusWavevec_eq_torusLatticeWaveVec,
    Pperp_eq_transverseProjMat]
  set c : ℂ :=
    (((√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusLatticeWaveVec L k.1‖))⁻¹ : ℝ) : ℂ) *
      kPow 0 (torusLatticeWaveVec L k.1) *
      Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ))
  have hterm : ∀ a : Fin 3,
      ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) *
        (c * (transverseProjMat (torusLatticeWaveVec L k.1) a i : ℂ)) =
      c * (((transverseProjMat (torusLatticeWaveVec L k.1) j a *
        transverseProjMat (torusLatticeWaveVec L k.1) a i : ℝ) : ℂ)) := fun a => by
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hmul : ∑ a : Fin 3, transverseProjMat (torusLatticeWaveVec L k.1) j a *
      transverseProjMat (torusLatticeWaveVec L k.1) a i =
      transverseProjMat (torusLatticeWaveVec L k.1) j i := by
    have h := congrFun (congrFun (transverseProjMat_mul_self (torusLatticeWaveVec L k.1)) j) i
    simpa [Matrix.mul_apply] using h
  rw [hmul]

lemma torusPlaneWaveVec_mem_torusTransverse (L : ℕ) (x : Vec3) (i : Fin 3) :
    torusPlaneWaveVec L x i ∈ TorusTransverse L := by
  intro k j
  simp only [torusPlaneWaveVec_apply, torusWavevec_eq_torusLatticeWaveVec,
    Pperp_eq_transverseProjMat]
  set c : ℂ :=
    (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ))
  have hterm : ∀ a : Fin 3,
      ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) *
        (c * (transverseProjMat (torusLatticeWaveVec L k.1) a i : ℂ)) =
      c * (((transverseProjMat (torusLatticeWaveVec L k.1) j a *
        transverseProjMat (torusLatticeWaveVec L k.1) a i : ℝ) : ℂ)) := fun a => by
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hmul : ∑ a : Fin 3, transverseProjMat (torusLatticeWaveVec L k.1) j a *
      transverseProjMat (torusLatticeWaveVec L k.1) a i =
      transverseProjMat (torusLatticeWaveVec L k.1) j i := by
    have h := congrFun (congrFun (transverseProjMat_mul_self (torusLatticeWaveVec L k.1)) j) i
    simpa [Matrix.mul_apply] using h
  rw [hmul]

lemma torusConj_mem_torusTransverse {L : ℕ} {v : TorusPhotonSpace L}
    (hv : v ∈ TorusTransverse L) :
    (torusConj L).toEquiv v ∈ TorusTransverse L := by
  intro k j
  have h := congrArg (starRingEnd ℂ) (hv (negTorusBallMode k) j)
  simp only [map_sum, map_mul, Complex.conj_ofReal, negTorusBallMode_val,
    torusLatticeWaveVec_neg, transverseProjMat_neg] at h
  exact h

lemma torusConj_mem_torusTransverse_orth {L : ℕ} {w : TorusPhotonSpace L}
    (hw : w ∈ (TorusTransverse L)ᗮ) :
    (torusConj L).toEquiv w ∈ (TorusTransverse L)ᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro v hv
  have hJv : (torusConj L).toEquiv v ∈ TorusTransverse L := torusConj_mem_torusTransverse hv
  have h1 : ⟪v, (torusConj L).toEquiv w⟫_ℂ = ⟪(torusConj L).toEquiv ((torusConj L).toEquiv v),
      (torusConj L).toEquiv w⟫_ℂ := by rw [(torusConj L).involutive]
  rw [h1, (torusConj L).inner_map_map, ← inner_conj_symm, hw _ hJv, map_zero]

instance {L : ℕ} : InnerProductSpace ℂ (TorusTransverse L) :=
  Submodule.innerProductSpace (TorusTransverse L)

instance {L : ℕ} : CompleteSpace (TorusTransverse L) :=
  FiniteDimensional.complete ℂ _

instance {L : ℕ} : CompleteSpace (TorusTransverse L)ᗮ :=
  (Submodule.isClosed_orthogonal (TorusTransverse L)).completeSpace_coe

/-- Real-structure conjugation restricted to `TorusTransverse L`. -/
def torusTransConj (L : ℕ) : Conjugation (TorusTransverse L) where
  toEquiv :=
    { toFun := fun v => ⟨(torusConj L).toEquiv v.1, torusConj_mem_torusTransverse v.2⟩
      invFun := fun v => ⟨(torusConj L).toEquiv v.1, torusConj_mem_torusTransverse v.2⟩
      left_inv := fun v => Subtype.ext ((torusConj L).involutive v.1)
      right_inv := fun v => Subtype.ext ((torusConj L).involutive v.1)
      map_add' := fun u v => Subtype.ext (map_add (torusConj L).toEquiv u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smulₛₗ (torusConj L).toEquiv c v.1)
      norm_map' := fun v => (torusConj L).toEquiv.norm_map v.1 }
  involutive := fun v => Subtype.ext ((torusConj L).involutive v.1)

/-- Real-structure conjugation restricted to `(TorusTransverse L)ᗮ`. -/
def torusLongConj (L : ℕ) : Conjugation (TorusTransverse L)ᗮ where
  toEquiv :=
    { toFun := fun v => ⟨(torusConj L).toEquiv v.1, torusConj_mem_torusTransverse_orth v.2⟩
      invFun := fun v => ⟨(torusConj L).toEquiv v.1, torusConj_mem_torusTransverse_orth v.2⟩
      left_inv := fun v => Subtype.ext ((torusConj L).involutive v.1)
      right_inv := fun v => Subtype.ext ((torusConj L).involutive v.1)
      map_add' := fun u v => Subtype.ext (map_add (torusConj L).toEquiv u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smulₛₗ (torusConj L).toEquiv c v.1)
      norm_map' := fun v => (torusConj L).toEquiv.norm_map v.1 }
  involutive := fun v => Subtype.ext ((torusConj L).involutive v.1)

/-- Orthogonal splitting `TorusTransverse L ⊕⊥ (TorusTransverse L)ᗮ ≃ₗᵢ[ℂ] TorusPhotonSpace L`. -/
def torusTransSplitEquiv (L : ℕ) :
    WithLp 2 (TorusTransverse L × (TorusTransverse L)ᗮ) ≃ₗᵢ[ℂ] TorusPhotonSpace L :=
  submoduleOrthSplitEquiv (TorusTransverse L)

lemma torusFreqCLM_mem_torusTransverse {L : ℕ} {v : TorusPhotonSpace L}
    (hv : v ∈ TorusTransverse L) :
    torusFreqCLM L v ∈ TorusTransverse L := by
  intro k j
  simp only [torusFreqCLM_apply]
  have hterm : ∀ a : Fin 3,
      ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) *
        ((‖torusWavevec L k.1‖ : ℂ) * v (k, a)) =
      (‖torusWavevec L k.1‖ : ℂ) *
        (((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) * v (k, a)) := fun a => by ring
  simp_rw [hterm, ← Finset.mul_sum, hv k j]

/-- Restriction of `torusFreqCLM L` to the invariant subspace `TorusTransverse L`. -/
def torusFreqTransCLM (L : ℕ) : TorusTransverse L →L[ℂ] TorusTransverse L :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨torusFreqCLM L v.1, torusFreqCLM_mem_torusTransverse v.2⟩
      map_add' := fun u v => Subtype.ext (map_add (torusFreqCLM L) u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul (torusFreqCLM L) c v.1) }
    ‖torusFreqCLM L‖
    fun v => (torusFreqCLM L).le_opNorm v.1

lemma torusFreqTransCLM_coe (L : ℕ) (v : TorusTransverse L) :
    (torusFreqTransCLM L v : TorusPhotonSpace L) = torusFreqCLM L v.1 := rfl

lemma torusFreqTransCLM_isSelfAdjoint (L : ℕ) : IsSelfAdjoint (torusFreqTransCLM L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (torusFreqCLM_isSelfAdjoint L)) u.1 v.1

lemma torusFreqTransCLM_inner_nonneg (L : ℕ) (v : TorusTransverse L) :
    0 ≤ (⟪v, torusFreqTransCLM L v⟫_ℂ).re :=
  torusFreqCLM_inner_nonneg L v.1

/-- Self-adjoint operator `torusFreqTransOp L := ofCLM (torusFreqTransCLM L)` on `TorusTransverse L`. -/
def torusFreqTransOp (L : ℕ) : SelfAdjointOperator (TorusTransverse L) :=
  SelfAdjointOperator.ofCLM (torusFreqTransCLM L) (torusFreqTransCLM_isSelfAdjoint L)

lemma torusFreqTransOp_isSemiboundedBelow_zero (L : ℕ) :
    (torusFreqTransOp L).toPMap.IsSemiboundedBelow 0 :=
  ⟨(torusFreqTransOp L).isSymmetric, fun x => by
    rw [zero_mul]; exact torusFreqTransCLM_inner_nonneg L x.1⟩

/-- Block-left frequency CLM `torusFreqTransCLM L ⊕ 0` on `TorusPhotonSpace L`. -/
def torusFreqTransBlock0CLM (L : ℕ) : TorusPhotonSpace L →L[ℂ] TorusPhotonSpace L :=
  (torusFreqCLM L).comp ((TorusTransverse L).subtypeL.comp (TorusTransverse L).orthogonalProjectionOnto)

lemma torusFreqTransBlock0CLM_split (L : ℕ) (x₁ : TorusTransverse L) (x₂ : (TorusTransverse L)ᗮ) :
    torusFreqTransBlock0CLM L (torusTransSplitEquiv L (WithLp.toLp 2 (x₁, x₂))) =
      torusTransSplitEquiv L (WithLp.toLp 2 (torusFreqTransCLM L x₁, 0)) := by
  change torusFreqCLM L ((TorusTransverse L).orthogonalProjectionOnto (x₁.1 + x₂.1) : TorusPhotonSpace L) =
    torusFreqCLM L x₁.1 + 0
  rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := TorusTransverse L)).2 x₂.2,
    add_zero, add_zero]

lemma torusFreqTransBlock0CLM_isSelfAdjoint (L : ℕ) : IsSelfAdjoint (torusFreqTransBlock0CLM L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  set u₁ := (TorusTransverse L).orthogonalProjectionOnto u
  set u₂ := (TorusTransverse L)ᗮ.orthogonalProjectionOnto u
  set v₁ := (TorusTransverse L).orthogonalProjectionOnto v
  set v₂ := (TorusTransverse L)ᗮ.orthogonalProjectionOnto v
  have hu : u = u₁.1 + u₂.1 := by
    simp only [u₁, u₂, Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
      Submodule.starProjection_apply, add_sub_cancel]
  have hv : v = v₁.1 + v₂.1 := by
    simp only [v₁, v₂, Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
      Submodule.starProjection_apply, add_sub_cancel]
  have h1 : torusFreqTransBlock0CLM L u = torusFreqCLM L u₁.1 := rfl
  have h2 : torusFreqTransBlock0CLM L v = torusFreqCLM L v₁.1 := rfl
  change ⟪torusFreqTransBlock0CLM L u, v⟫_ℂ = ⟪u, torusFreqTransBlock0CLM L v⟫_ℂ
  rw [h1, h2]
  conv_lhs => rw [hv]
  conv_rhs => rw [hu]
  rw [inner_add_right, inner_add_left]
  have ho1 : ⟪torusFreqCLM L u₁.1, v₂.1⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 v₂.2 _ (torusFreqCLM_mem_torusTransverse u₁.2)
  have ho2 : ⟪u₂.1, torusFreqCLM L v₁.1⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal _ _).1 u₂.2 _ (torusFreqCLM_mem_torusTransverse v₁.2), map_zero]
  rw [ho1, ho2, add_zero, add_zero]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (torusFreqCLM_isSelfAdjoint L)) u₁.1 v₁.1

lemma torusFreqTransBlock0CLM_inner_le (L : ℕ) (v : TorusPhotonSpace L) :
    0 ≤ (⟪v, torusFreqTransBlock0CLM L v⟫_ℂ).re ∧
      (⟪v, torusFreqTransBlock0CLM L v⟫_ℂ).re ≤ (⟪v, torusFreqCLM L v⟫_ℂ).re := by
  set v₁ := (TorusTransverse L).orthogonalProjectionOnto v
  set v₂ := (TorusTransverse L)ᗮ.orthogonalProjectionOnto v
  have hv : v = v₁.1 + v₂.1 := by
    simp only [v₁, v₂, Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
      Submodule.starProjection_apply, add_sub_cancel]
  have ho1 : ⟪v₂.1, torusFreqCLM L v₁.1⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal _ _).1 v₂.2 _ (torusFreqCLM_mem_torusTransverse v₁.2), map_zero]
  have ho2 : ⟪v₁.1, torusFreqCLM L v₂.1⟫_ℂ = 0 := by
    have hsym : ⟪torusFreqCLM L v₁.1, v₂.1⟫_ℂ = ⟪v₁.1, torusFreqCLM L v₂.1⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (torusFreqCLM_isSelfAdjoint L)) v₁.1 v₂.1
    rw [← hsym]
    exact (Submodule.mem_orthogonal _ _).1 v₂.2 _ (torusFreqCLM_mem_torusTransverse v₁.2)
  have hblk : ⟪v, torusFreqTransBlock0CLM L v⟫_ℂ = ⟪v₁.1, torusFreqCLM L v₁.1⟫_ℂ := by
    change ⟪v, torusFreqCLM L v₁.1⟫_ℂ = _
    conv_lhs => rw [hv]
    rw [inner_add_left, ho1, add_zero]
  have hfull : ⟪v, torusFreqCLM L v⟫_ℂ = ⟪v₁.1, torusFreqCLM L v₁.1⟫_ℂ + ⟪v₂.1, torusFreqCLM L v₂.1⟫_ℂ := by
    conv_lhs => rw [hv]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, ho1, ho2, add_zero, zero_add]
  rw [hblk, hfull, Complex.add_re]
  exact ⟨torusFreqCLM_inner_nonneg L v₁.1,
    le_add_of_nonneg_right (torusFreqCLM_inner_nonneg L v₂.1)⟩

/-- Zero-extension of `v : TorusPhotonSpace L` from `torusBallModes L` to `CubicModeIdx L`. -/
def extBall {L : ℕ} (v : TorusPhotonSpace L) : CubicModeIdx L → ℂ :=
  fun p => if hp : p.1.1 ∈ torusBallModes L then v (⟨p.1.1, hp⟩, p.2) else 0

lemma extBall_add {L : ℕ} (u v : TorusPhotonSpace L) :
    extBall (u + v) = extBall u + extBall v := by
  ext p; unfold extBall; by_cases hp : p.1.1 ∈ torusBallModes L <;> simp [hp]

lemma extBall_smul {L : ℕ} (c : ℂ) (v : TorusPhotonSpace L) :
    extBall (c • v) = c • extBall v := by
  ext p; unfold extBall; by_cases hp : p.1.1 ∈ torusBallModes L <;> simp [hp]

lemma extBall_norm_sq {L : ℕ} (hL : Odd L) (v : TorusPhotonSpace L) :
    ∑ p : CubicModeIdx L, ‖extBall v p‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsub := torusBallModes_subset_cubicModes hL
  rw [← Finset.sum_subset (s₁ := (torusBallModes L).attach.image fun k =>
      (⟨k.1, hsub k.2⟩ : cubicModes L)) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · change ∑ k ∈ (torusBallModes L).attach,
          ∑ a : Fin 3, ‖extBall v (⟨k.1, hsub k.2⟩, a)‖ ^ 2 =
        ∑ k ∈ (Finset.univ : Finset (torusBallModes L)), ∑ a : Fin 3, ‖v (k, a)‖ ^ 2
      rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      simp [extBall, k.2]
    · intro k₁ _ k₂ _ h
      dsimp only at h
      exact Subtype.ext (Subtype.mk.inj h)
  · intro k _ hk
    have hnot : k.1 ∉ torusBallModes L := by
      intro hmem
      apply hk
      exact Finset.mem_image.2 ⟨⟨k.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    exact Finset.sum_eq_zero fun a _ => by simp [extBall, hnot]

/-- Underlying function of `V_emb hL`: applies `(torusFieldDFT L halfVec)ᴴ` to `extBall v`
and reindexes via `sincIdxEquiv L`. -/
def V_embFun {L : ℕ} (v : TorusPhotonSpace L) : EuclideanSpace ℂ (Fin (3 * L ^ 3)) :=
  WithLp.toLp 2 fun i => ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v) ((sincIdxEquiv L).symm i)

lemma V_embFun_norm {L : ℕ} (hL : Odd L) (v : TorusPhotonSpace L) :
    ‖V_embFun v‖ = ‖v‖ := by
  have hsq : ‖V_embFun v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin (3 * L ^ 3), ‖(V_embFun v) i‖ ^ 2 =
        ∑ m : SincIdx L, ‖((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v) m‖ ^ 2 :=
      (sincIdxEquiv L).symm.sum_comp fun m => ‖((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v) m‖ ^ 2
    rw [h1]
    have h2 : ∀ {ι : Type} [Fintype ι] (z : ι → ℂ),
        ∑ m : ι, ‖z m‖ ^ 2 = (star z ⬝ᵥ z).re := fun z => by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [h2 ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v), Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      torusFieldDFT_mul_conjTranspose hL halfVec, Matrix.vecMul_one,
      ← h2 (extBall v), extBall_norm_sq hL v]
  nlinarith [norm_nonneg (V_embFun v), norm_nonneg v]

/-- Isometric embedding `V_emb hL : TorusTransverse L →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (3 * L ^ 3))`
intertwining real conjugation, frequencies, and the classical torus magnetic field vectors. -/
def V_emb {L : ℕ} (hL : Odd L) :
    TorusTransverse L →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (3 * L ^ 3)) where
  toFun v := V_embFun v.1
  map_add' u v := by
    ext i
    change ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall (u.1 + v.1)) ((sincIdxEquiv L).symm i) =
      ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall u.1) ((sincIdxEquiv L).symm i) +
      ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v.1) ((sincIdxEquiv L).symm i)
    rw [extBall_add, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c v := by
    ext i
    change ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall (c • v.1)) ((sincIdxEquiv L).symm i) =
      c * ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v.1) ((sincIdxEquiv L).symm i)
    rw [extBall_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  norm_map' v := V_embFun_norm hL v.1

lemma V_emb_apply {L : ℕ} (hL : Odd L) (v : TorusTransverse L) (i : Fin (3 * L ^ 3)) :
    V_emb hL v i = ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v.1) ((sincIdxEquiv L).symm i) := rfl

lemma V_emb_conj {L : ℕ} (hL : Odd L) (v : TorusTransverse L) :
    (coordConj (3 * L ^ 3)).toEquiv (V_emb hL v) = V_emb hL ((torusTransConj L).toEquiv v) := by
  ext i
  change starRingEnd ℂ (((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v.1) ((sincIdxEquiv L).symm i)) =
    ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall ((torusConj L).toEquiv v.1)) ((sincIdxEquiv L).symm i)
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
    RCLike.star_def, starRingEnd_self_apply]
  let e : CubicModeIdx L ≃ CubicModeIdx L :=
    { toFun := fun p => (negCubicMode p.1, p.2)
      invFun := fun p => (negCubicMode p.1, p.2)
      left_inv := fun p => Prod.ext (negCubicMode_involutive p.1) rfl
      right_inv := fun p => Prod.ext (negCubicMode_involutive p.1) rfl }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hU : torusFieldDFT L halfVec p ((sincIdxEquiv L).symm i) =
      starRingEnd ℂ (torusFieldDFT L halfVec (e p) ((sincIdxEquiv L).symm i)) := by
    have h := star_torusFieldDFT L halfVec (e p) ((sincIdxEquiv L).symm i)
    have he : (negCubicMode (e p).1, (e p).2) = p := Prod.ext (negCubicMode_involutive p.1) rfl
    rw [he] at h
    exact h.symm
  rw [hU]
  congr 1
  unfold extBall
  have hiff : (-p.1.1) ∈ torusBallModes L ↔ p.1.1 ∈ torusBallModes L :=
    ⟨fun h => by simpa using neg_mem_torusBallModes h, neg_mem_torusBallModes⟩
  by_cases hp : p.1.1 ∈ torusBallModes L
  · have hnp : (e p).1.1 ∈ torusBallModes L := hiff.2 hp
    simp only [hp, hnp, ↓reduceDIte]
    change starRingEnd ℂ (v.1 (⟨p.1.1, hp⟩, p.2)) =
      starRingEnd ℂ (v.1 (negTorusBallMode ⟨(e p).1.1, hnp⟩, (e p).2))
    congr 1
    apply congrArg (v.1 : TorusModeIdx L → ℂ)
    apply Prod.ext
    · apply Subtype.ext; change p.1.1 = -(-p.1.1); simp
    · rfl
  · have hnp : (e p).1.1 ∉ torusBallModes L := mt hiff.1 hp
    simp [hp, hnp]

lemma V_emb_freq {L : ℕ} (hL : Odd L) (v : TorusTransverse L) :
    fullFreqCLM L (V_emb hL v) = V_emb hL (torusFreqTransCLM L v) := by
  have hmode : freqMode L *ᵥ extBall v.1 = extBall (torusFreqCLM L v.1) := by
    ext ⟨k, j⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · by_cases hk : k.1 ∈ torusBallModes L
      · simp only [freqMode, ↓reduceIte, hk, extBall, ↓reduceDIte, torusFreqCLM_apply,
          torusWavevec_eq_torusLatticeWaveVec]
        have htrans := v.2 ⟨k.1, hk⟩ j
        have hterm : ∀ a : Fin 3,
            ((‖torusLatticeWaveVec L k.1‖ * transverseProjMat (torusLatticeWaveVec L k.1) j a +
              π * ((1 : Matrix (Fin 3) (Fin 3) ℝ) j a -
                transverseProjMat (torusLatticeWaveVec L k.1) j a) : ℝ) : ℂ) * v.1 (⟨k.1, hk⟩, a) =
            (‖torusLatticeWaveVec L k.1‖ : ℂ) *
              (((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) * v.1 (⟨k.1, hk⟩, a)) +
            (π : ℂ) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) j a * v.1 (⟨k.1, hk⟩, a) -
              ((transverseProjMat (torusLatticeWaveVec L k.1) j a : ℝ) : ℂ) * v.1 (⟨k.1, hk⟩, a)) := fun a => by
          push_cast; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hId : ∑ a : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) j a : ℂ) * v.1 (⟨k.1, hk⟩, a) =
            v.1 (⟨k.1, hk⟩, j) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hId, htrans, sub_self, mul_zero, add_zero]
      · simp [freqMode, extBall, hk]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun a _ => by simp [freqMode, Ne.symm hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  ext i
  rw [fullFreqCLM, realMatCLM_apply, V_emb_apply]
  have h1 : ∑ j : Fin (3 * L ^ 3), ((fullFreqMat L i j : ℝ) : ℂ) * V_emb hL v j =
      (ofRealMatrix (freqSinc L halfVec) *ᵥ ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v.1))
        ((sincIdxEquiv L).symm i) := by
    rw [Matrix.mulVec, dotProduct]
    exact (sincIdxEquiv L).symm.sum_comp fun m =>
      ((freqSinc L halfVec ((sincIdxEquiv L).symm i) m : ℝ) : ℂ) *
        ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall v.1) m
  rw [h1, ofRealMatrix_freqSinc, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc (freqMode L), torusFieldDFT_mul_conjTranspose hL halfVec,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, hmode]
  rfl

/-- Exact intertwining between `torusPhysFieldVecReal` evaluated at the Gaussian field coordinate
`gaussToEuclid hω x` and the `eigHilbertBasis hω` inner products with `V_emb hL (torusFieldVec L z i)`.
Proved without matrix square roots by single-mode frequency eigenvector orthogonality. -/
lemma V_emb_fieldVec_inner_gaussToEuclid {L : ℕ} (hL : Odd L)
    (x : QSpace (Fin (3 * L ^ 3))) (z : Vec3) (i : Fin 3) :
    let hω := fullFreqMat_posDef hL
    torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm (gaussToEuclid hω x)).ofLp z i =
      ∑ a : Fin (3 * L ^ 3),
        x a * (⟪eigHilbertBasis hω a,
          V_emb hL ⟨torusFieldVec L z i, torusFieldVec_mem_torusTransverse L z i⟩⟫_ℂ).re := by
  intro hω
  have hLpos : 1 ≤ L := by rcases hL with ⟨k, rfl⟩; omega
  set qR : EuclideanSpace ℝ (Fin (3 * L ^ 3)) := gaussToEuclid hω x
  set qC : EuclideanSpace ℂ (Fin (3 * L ^ 3)) := WithLp.toLp 2 fun j => (qR j : ℂ)
  -- Step A: `torusPhysFieldVecReal ... z i = (⟪qC, V_emb hL ⟨torusPlaneWaveVec L z i, _⟩⟫_ℂ).re`.
  have hA : torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm qR).ofLp z i =
      (⟪qC, V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩⟫_ℂ).re := by
    have hre : torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm qR).ofLp z i =
        (starRingEnd ℂ (torusPhysField L halfVec ((sincVecEquiv L).symm qR).ofLp z i)).re := by
      rw [Complex.conj_re]; rfl
    rw [hre]
    congr 1
    unfold torusPhysField
    rw [map_sum]
    rw [PiLp.inner_apply]
    have hidx : ∑ j : Fin (3 * L ^ 3),
          ⟪qC j, V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩ j⟫_ℂ =
        ∑ m : SincIdx L, (((sincVecEquiv L).symm qR).ofLp m : ℂ) *
          ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall (torusPlaneWaveVec L z i)) m := by
      have hreidx := (sincIdxEquiv L).symm.sum_comp fun m =>
        (((sincVecEquiv L).symm qR).ofLp m : ℂ) *
          ((torusFieldDFT L halfVec)ᴴ *ᵥ extBall (torusPlaneWaveVec L z i)) m
      rw [← hreidx]
      refine Finset.sum_congr rfl fun j _ => ?_
      change V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩ j *
          starRingEnd ℂ (qR j : ℂ) =
        (((sincVecEquiv L).symm qR).ofLp ((sincIdxEquiv L).symm j) : ℂ) *
          V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩ j
      rw [sincVecEquiv_symm_apply, Equiv.apply_symm_apply, Complex.conj_ofReal]
      exact mul_comm _ _
    rw [hidx]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 ∈ torusBallModes L
    · simp only [hk, ↓reduceIte, map_mul, map_sum, Complex.conj_ofReal,
        sincToModeVec, Matrix.mulVec, dotProduct, extBall, ↓reduceDIte]
      have hpw : ∀ a : Fin 3,
          starRingEnd ℂ (torusPlaneWave L k.1 z) *
            ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) =
          torusPlaneWaveVec L z i (⟨k.1, hk⟩, a) := fun a => by
        rw [torusPlaneWaveVec_apply, torusWavevec_eq_torusLatticeWaveVec,
          Pperp_eq_transverseProjMat, transverseProjMat_symm, torusPlaneWave]
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
          neg_mul, neg_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, hpw a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by simp only [RCLike.star_def]; ring
    · simp only [hk, ↓reduceIte, map_zero, extBall, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  -- Step B: Single-mode eigenvector trick:
  -- `(√(2 λ_a))⁻¹ * ⟪b_eigC a, V_emb (torusPlaneWaveVec L z i)⟫ = ⟪b_eigC a, V_emb (torusFieldVec L z i)⟫`.
  have hB : ∀ a : Fin (3 * L ^ 3),
      (((Real.sqrt (2 * hω.1.eigenvalues a))⁻¹ : ℝ) : ℂ) *
        ⟪eigHilbertBasis hω a,
          V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩⟫_ℂ =
      ⟪eigHilbertBasis hω a,
        V_emb hL ⟨torusFieldVec L z i, torusFieldVec_mem_torusTransverse L z i⟩⟫_ℂ := fun a => by
    -- Single-mode transverse block `pwBlock k` supported at mode `k : torusBallModes L`.
    let pwBlock : torusBallModes L → TorusTransverse L := fun k =>
      ⟨WithLp.toLp 2 fun p : TorusModeIdx L =>
          if p.1 = k then torusPlaneWaveVec L z i p else 0,
        fun k' j => by
          by_cases hkk : k' = k
          · subst hkk
            simpa only [↓reduceIte] using torusPlaneWaveVec_mem_torusTransverse L z i k' j
          · simp [hkk]⟩
    have hpw_sum : (⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩ :
        TorusTransverse L) = ∑ k : torusBallModes L, pwBlock k := by
      apply Subtype.ext; ext ⟨k, j⟩
      rw [AddSubmonoidClass.coe_finsetSum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [pwBlock]
      · intro k' _ hk'; simp [pwBlock, Ne.symm hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hfv_sum : (⟨torusFieldVec L z i, torusFieldVec_mem_torusTransverse L z i⟩ :
        TorusTransverse L) =
        ∑ k : torusBallModes L,
          (((Real.sqrt (2 * ‖torusWavevec L k.1‖))⁻¹ : ℝ) : ℂ) • pwBlock k := by
      apply Subtype.ext; ext ⟨k, j⟩
      rw [AddSubmonoidClass.coe_finsetSum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul, pwBlock, ↓reduceIte,
          torusFieldVec_apply, derivTorusCoeff, torusPlaneWaveVec_apply]
        have hk0 : kPow 0 (torusWavevec L k.1) = 1 := by simp [kPow]
        have hLpow : (Real.sqrt ((L : ℝ) ^ 3))⁻¹ = (L : ℝ) ^ (-(3 : ℝ) / 2) := by
          have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L : ℝ) 3, ← Real.rpow_mul hLr.le,
            ← Real.rpow_neg hLr.le]
          congr 1; norm_num
        rw [hk0, hLpow]; push_cast; ring
      · intro k' _ hk'; simp [pwBlock, Ne.symm hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hpw_eig : ∀ k : torusBallModes L,
        torusFreqTransCLM L (pwBlock k) = (‖torusWavevec L k.1‖ : ℂ) • pwBlock k := fun k => by
      apply Subtype.ext; ext ⟨k', j⟩
      change (‖torusWavevec L k'.1‖ : ℂ) * (if k' = k then torusPlaneWaveVec L z i (k', j) else 0) =
        (‖torusWavevec L k.1‖ : ℂ) * (if k' = k then torusPlaneWaveVec L z i (k', j) else 0)
      by_cases hkk : k' = k
      · subst hkk; rfl
      · simp [hkk]
    have hmode_eq : ∀ k : torusBallModes L,
        (((Real.sqrt (2 * hω.1.eigenvalues a))⁻¹ : ℝ) : ℂ) *
          ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ =
        (((Real.sqrt (2 * ‖torusWavevec L k.1‖))⁻¹ : ℝ) : ℂ) *
          ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ := fun k => by
      by_cases hlam : hω.1.eigenvalues a = ‖torusWavevec L k.1‖
      · rw [hlam]
      · have horth : ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ = 0 := by
          have h1 : (hω.1.eigenvalues a : ℂ) * ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ =
              (‖torusWavevec L k.1‖ : ℂ) * ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ := by
            calc (hω.1.eigenvalues a : ℂ) * ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ
                = ⟪(hω.1.eigenvalues a : ℂ) • eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ := by
                    rw [inner_smul_left, Complex.conj_ofReal]
              _ = ⟪fullFreqCLM L (eigHilbertBasis hω a), V_emb hL (pwBlock k)⟫_ℂ := by
                    rw [fullFreqCLM, realMatCLM_eigHilbertBasis hω a]
              _ = ⟪eigHilbertBasis hω a, fullFreqCLM L (V_emb hL (pwBlock k))⟫_ℂ :=
                    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
                      (fullFreqCLM_isSelfAdjoint hL)) _ _
              _ = ⟪eigHilbertBasis hω a, V_emb hL (torusFreqTransCLM L (pwBlock k))⟫_ℂ := by
                    rw [V_emb_freq hL]
              _ = (‖torusWavevec L k.1‖ : ℂ) * ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ := by
                    rw [hpw_eig k, map_smul, inner_smul_right]
          have hdiff : ((hω.1.eigenvalues a - ‖torusWavevec L k.1‖ : ℝ) : ℂ) *
              ⟪eigHilbertBasis hω a, V_emb hL (pwBlock k)⟫_ℂ = 0 := by
            push_cast; linear_combination h1
          have hne : ((hω.1.eigenvalues a - ‖torusWavevec L k.1‖ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hlam)
          exact (mul_eq_zero.1 hdiff).resolve_left hne
        rw [horth, mul_zero, mul_zero]
    rw [hpw_sum, hfv_sum, map_sum, map_sum, inner_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, hmode_eq k]
  -- Step C: Expand `qC = ∑ a, ((√(2 λ_a))⁻¹ * x a) • eigHilbertBasis hω a` and apply `hA` + `hB`!
  have hqC_exp : qC = ∑ a : Fin (3 * L ^ 3),
      (((Real.sqrt (2 * hω.1.eigenvalues a))⁻¹ * x a : ℝ) : ℂ) • eigHilbertBasis hω a := by
    ext j
    change ((∑ a : Fin (3 * L ^ 3),
      ((Real.sqrt (2 * hω.1.eigenvalues a))⁻¹ * x a) • hω.1.eigenvectorBasis a :
      EuclideanSpace ℝ (Fin (3 * L ^ 3))) j : ℂ) = _
    rw [WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [eigHilbertBasis, PiLp.smul_apply, Complex.ofReal_mul]
  rw [hA, hqC_exp, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul, mul_assoc,
    show (((x a : ℝ) : ℂ) * ⟪eigHilbertBasis hω a,
        V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩⟫_ℂ) =
      ⟪eigHilbertBasis hω a,
        V_emb hL ⟨torusPlaneWaveVec L z i, torusPlaneWaveVec_mem_torusTransverse L z i⟩⟫_ℂ *
      ((x a : ℝ) : ℂ) from mul_comm _ _,
    ← mul_assoc, hB a, mul_comm, Complex.re_ofReal_mul]

/-- Orthogonal splitting `TorusTransverse L ⊕⊥ (range (V_emb hL))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (3 * L ^ 3))`. -/
def fullSplitEquiv {L : ℕ} (hL : Odd L) :
    WithLp 2 (TorusTransverse L × (LinearMap.range (V_emb hL).toLinearMap)ᗮ) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (3 * L ^ 3)) :=
  let R := LinearMap.range (V_emb hL).toLinearMap
  let eR : TorusTransverse L ≃ₗᵢ[ℂ] R := (V_emb hL).equivRange
  { toFun := fun p => V_emb hL p.ofLp.1 + p.ofLp.2.1
    invFun := fun w => WithLp.toLp 2 (eR.symm (R.orthogonalProjectionOnto w), Rᗮ.orthogonalProjectionOnto w)
    left_inv := fun p => by
      apply (WithLp.equiv 2 _).injective
      ext1
      · change eR.symm (R.orthogonalProjectionOnto (V_emb hL p.ofLp.1 + p.ofLp.2.1)) = p.ofLp.1
        have hm1 : V_emb hL p.ofLp.1 ∈ R := ⟨p.ofLp.1, rfl⟩
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨V_emb hL p.ofLp.1, hm1⟩ : R),
          (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := R)).2 p.ofLp.2.2, add_zero]
        exact eR.symm_apply_apply p.ofLp.1
      · change Rᗮ.orthogonalProjectionOnto (V_emb hL p.ofLp.1 + p.ofLp.2.1) = p.ofLp.2
        have hm1 : V_emb hL p.ofLp.1 ∈ Rᗮᗮ := Submodule.le_orthogonal_orthogonal R ⟨p.ofLp.1, rfl⟩
        rw [map_add, (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Rᗮ)).2 hm1,
          zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    right_inv := fun w => by
      change V_emb hL (eR.symm (R.orthogonalProjectionOnto w)) + (Rᗮ.orthogonalProjectionOnto w : _) = w
      have h1 : V_emb hL (eR.symm (R.orthogonalProjectionOnto w)) = (R.orthogonalProjectionOnto w : _) :=
        congrArg Subtype.val (eR.apply_symm_apply (R.orthogonalProjectionOnto w))
      rw [h1]
      simp only [Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
        Submodule.starProjection_apply, add_sub_cancel]
    map_add' := fun p q => by
      change V_emb hL (p.ofLp.1 + q.ofLp.1) + (p.ofLp.2.1 + q.ofLp.2.1) =
        (V_emb hL p.ofLp.1 + p.ofLp.2.1) + (V_emb hL q.ofLp.1 + q.ofLp.2.1)
      rw [map_add]; abel
    map_smul' := fun c p => by
      change V_emb hL (c • p.ofLp.1) + c • p.ofLp.2.1 = c • (V_emb hL p.ofLp.1 + p.ofLp.2.1)
      rw [map_smul, smul_add]
    norm_map' := fun p => by
      have horth : ⟪V_emb hL p.ofLp.1, p.ofLp.2.1⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).1 p.ofLp.2.2 _ ⟨p.ofLp.1, rfl⟩
      have hsq : ‖V_emb hL p.ofLp.1 + p.ofLp.2.1‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
          (V_emb hL).norm_map, WithLp.prod_norm_sq_eq_of_L2]
        rfl
      change ‖V_emb hL p.ofLp.1 + p.ofLp.2.1‖ = ‖p‖
      nlinarith [norm_nonneg (V_emb hL p.ofLp.1 + p.ofLp.2.1), norm_nonneg p] }

lemma coordConj_mem_V_emb_range_orth {L : ℕ} (hL : Odd L)
    {w : EuclideanSpace ℂ (Fin (3 * L ^ 3))}
    (hw : w ∈ (LinearMap.range (V_emb hL).toLinearMap)ᗮ) :
    (coordConj (3 * L ^ 3)).toEquiv w ∈ (LinearMap.range (V_emb hL).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  rintro _ ⟨v, rfl⟩
  change ⟪V_emb hL v, (coordConj (3 * L ^ 3)).toEquiv w⟫_ℂ = 0
  have h1 : ⟪V_emb hL v, (coordConj (3 * L ^ 3)).toEquiv w⟫_ℂ =
      ⟪(coordConj (3 * L ^ 3)).toEquiv ((coordConj (3 * L ^ 3)).toEquiv (V_emb hL v)),
        (coordConj (3 * L ^ 3)).toEquiv w⟫_ℂ := by
    rw [(coordConj (3 * L ^ 3)).involutive]
  have hmem : V_emb hL ((torusTransConj L).toEquiv v) ∈ LinearMap.range (V_emb hL).toLinearMap :=
    ⟨(torusTransConj L).toEquiv v, rfl⟩
  rw [h1, (coordConj (3 * L ^ 3)).inner_map_map, ← inner_conj_symm, V_emb_conj hL,
    hw _ hmem, map_zero]

/-- Real-structure conjugation restricted to `(range (V_emb hL))ᗮ`. -/
def fullOrthConj {L : ℕ} (hL : Odd L) :
    Conjugation (LinearMap.range (V_emb hL).toLinearMap)ᗮ where
  toEquiv :=
    { toFun := fun w => ⟨(coordConj (3 * L ^ 3)).toEquiv w.1, coordConj_mem_V_emb_range_orth hL w.2⟩
      invFun := fun w => ⟨(coordConj (3 * L ^ 3)).toEquiv w.1, coordConj_mem_V_emb_range_orth hL w.2⟩
      left_inv := fun w => Subtype.ext ((coordConj (3 * L ^ 3)).involutive w.1)
      right_inv := fun w => Subtype.ext ((coordConj (3 * L ^ 3)).involutive w.1)
      map_add' := fun u v => Subtype.ext (map_add (coordConj (3 * L ^ 3)).toEquiv u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smulₛₗ (coordConj (3 * L ^ 3)).toEquiv c v.1)
      norm_map' := fun v => (coordConj (3 * L ^ 3)).toEquiv.norm_map v.1 }
  involutive := fun w => Subtype.ext ((coordConj (3 * L ^ 3)).involutive w.1)

end TransverseEmbedding

/-! ### Section 4: Two-Step Q-Space Transfer to `TorusPhotonSpace L` -/

section TorusTransfer

/-- Combine two Hilbert bases `b₁` of `H₁` and `b₂` of `H₂` into a Hilbert basis of `ℌ` via an
orthogonal splitting `E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ`. -/
private def bridgeSplitHilbertBasis {H₁ H₂ ℌ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ) :
    HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ := by
  classical
  exact HilbertBasis.mk
    (v := fun x : ι₁ ⊕ ι₂ => match x with
      | Sum.inl i => E (WithLp.toLp 2 (b₁ i, 0))
      | Sum.inr j => E (WithLp.toLp 2 (0, b₂ j)))
    (by
      rw [orthonormal_iff_ite]
      intro x y
      cases x with
      | inl i =>
        cases y with
        | inl i' =>
          rw [E.inner_map_map]
          simp [WithLp.prod_inner_apply, (orthonormal_iff_ite.1 b₁.orthonormal) i i']
        | inr j' =>
          rw [E.inner_map_map]; simp [WithLp.prod_inner_apply]
      | inr j =>
        cases y with
        | inl i' =>
          rw [E.inner_map_map]; simp [WithLp.prod_inner_apply]
        | inr j' =>
          rw [E.inner_map_map]
          simp [WithLp.prod_inner_apply, (orthonormal_iff_ite.1 b₂.orthonormal) j j'])
    (by
      intro v _
      set p := E.symm v
      have hv_eq : v = E (WithLp.toLp 2 (p.ofLp.1, 0)) + E (WithLp.toLp 2 (0, p.ofLp.2)) := by
        rw [← map_add]
        have hp : WithLp.toLp 2 (p.ofLp.1, (0 : H₂)) + WithLp.toLp 2 ((0 : H₁), p.ofLp.2) = p := by
          apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp
        rw [hp, E.apply_symm_apply]
      rw [hv_eq]
      refine Submodule.add_mem _ ?_ ?_
      · let L₁ : H₁ →L[ℂ] ℌ :=
          E.toLinearIsometry.toContinuousLinearMap.comp
            (LinearMap.mkContinuous
              ({ toFun := fun x₁ => WithLp.toLp 2 (x₁, (0 : H₂))
                 map_add' := fun a c => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext rfl (add_zero (0 : H₂)).symm
                 map_smul' := fun c a => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext rfl (by simp) } : H₁ →ₗ[ℂ] WithLp 2 (H₁ × H₂))
              1 fun x₁ => by
                rw [one_mul]
                have hsq : ‖WithLp.toLp 2 (x₁, (0 : H₂))‖ ^ 2 = ‖x₁‖ ^ 2 := by
                  rw [WithLp.prod_norm_sq_eq_of_L2]; simp
                change ‖WithLp.toLp 2 (x₁, (0 : H₂))‖ ≤ ‖x₁‖
                nlinarith [norm_nonneg (WithLp.toLp 2 (x₁, (0 : H₂))), norm_nonneg x₁])
        have hmem1 : p.ofLp.1 ∈ (Submodule.span ℂ (Set.range b₁)).topologicalClosure := by
          rw [b₁.dense_span]; trivial
        have hsub1 : L₁ '' (Submodule.span ℂ (Set.range b₁) : Set H₁) ⊆
            (Submodule.span ℂ (Set.range fun x : ι₁ ⊕ ι₂ => match x with
              | Sum.inl i => E (WithLp.toLp 2 (b₁ i, 0))
              | Sum.inr j => E (WithLp.toLp 2 (0, b₂ j))) : Set ℌ) := by
          rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro a c _ _ ha hc; rw [map_add]; exact Submodule.add_mem _ ha hc
          · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
        exact closure_mono hsub1 (image_closure_subset_closure_image L₁.continuous ⟨p.ofLp.1, hmem1, rfl⟩)
      · let L₂ : H₂ →L[ℂ] ℌ :=
          E.toLinearIsometry.toContinuousLinearMap.comp
            (LinearMap.mkContinuous
              ({ toFun := fun x₂ => WithLp.toLp 2 ((0 : H₁), x₂)
                 map_add' := fun a c => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext (add_zero (0 : H₁)).symm rfl
                 map_smul' := fun c a => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext (by simp) rfl } : H₂ →ₗ[ℂ] WithLp 2 (H₁ × H₂))
              1 fun x₂ => by
                rw [one_mul]
                have hsq : ‖WithLp.toLp 2 ((0 : H₁), x₂)‖ ^ 2 = ‖x₂‖ ^ 2 := by
                  rw [WithLp.prod_norm_sq_eq_of_L2]; simp
                change ‖WithLp.toLp 2 ((0 : H₁), x₂)‖ ≤ ‖x₂‖
                nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : H₁), x₂)), norm_nonneg x₂])
        have hmem2 : p.ofLp.2 ∈ (Submodule.span ℂ (Set.range b₂)).topologicalClosure := by
          rw [b₂.dense_span]; trivial
        have hsub2 : L₂ '' (Submodule.span ℂ (Set.range b₂) : Set H₂) ⊆
            (Submodule.span ℂ (Set.range fun x : ι₁ ⊕ ι₂ => match x with
              | Sum.inl i => E (WithLp.toLp 2 (b₁ i, 0))
              | Sum.inr j => E (WithLp.toLp 2 (0, b₂ j))) : Set ℌ) := by
          rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro a c _ _ ha hc; rw [map_add]; exact Submodule.add_mem _ ha hc
          · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
        exact closure_mono hsub2 (image_closure_subset_closure_image L₂.continuous ⟨p.ofLp.2, hmem2, rfl⟩))

private lemma qField_fin_re_ae_eq_sum {ℌ ι : Type*} [Fintype ι]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {h : ℌ} (hh : J.IsReal h) :
    (fun q : QSpace ι => ((qField b h : QSpace ι → ℂ) q).re) =ᵐ[qMeasure ι]
      fun q => ∑ a : ι, q a * (⟪b a, h⟫_ℂ).re := by
  classical
  have hcoord_real : ∀ a : ι, ((⟪b a, h⟫_ℂ).re : ℂ) = ⟪b a, h⟫_ℂ := fun a => by
    have hconj : starRingEnd ℂ ⟪b a, h⟫_ℂ = ⟪b a, h⟫_ℂ := by
      calc starRingEnd ℂ ⟪b a, h⟫_ℂ = ⟪h, b a⟫_ℂ := inner_conj_symm _ _
        _ = ⟪J.toEquiv (b a), J.toEquiv h⟫_ℂ := (J.inner_map_map (b a) h).symm
        _ = ⟪b a, h⟫_ℂ := by rw [hb a, hh]
    exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
  have hrepr : b.repr h = ∑ a : ι, ⟪b a, h⟫_ℂ • lp.single (E := fun _ : ι => ℂ) 2 a (1 : ℂ) := by
    ext a
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      HilbertBasis.repr_apply_apply]
  have hqf : qField b h = ∑ a : ι, ⟪b a, h⟫_ℂ • coordLp (ι := ι) a := by
    rw [qField, hrepr, map_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [map_smul, gaussField_single]
  have hsum_ae : ∀ s : Finset ι,
      ((∑ a ∈ s, ⟪b a, h⟫_ℂ • coordLp (ι := ι) a : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => ∑ a ∈ s, ⟪b a, h⟫_ℂ * (q a : ℂ) := fun s => by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℂ 2 (qMeasure ι)).mono fun _ h0 => h0
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (⟪b a, h⟫_ℂ • coordLp (ι := ι) a)
          (∑ j ∈ s, ⟪b j, h⟫_ℂ • coordLp (ι := ι) j),
        Lp.coeFn_smul ⟪b a, h⟫_ℂ (coordLp (ι := ι) a), coordLp_coeFn a, ih]
        with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 (qMeasure ι) =>
    (f : QSpace ι → ℂ)) hqf), hsum_ae Finset.univ] with q h1 h2
  rw [h1, h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [← hcoord_real a]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma tendstoInMeasure_const_of_ae_eq {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [PseudoEMetricSpace B] {F G : Ω → B} (h : F =ᵐ[μ] G) :
    TendstoInMeasure μ (fun _ : ℕ => F) atTop G := by
  intro ε hε
  have hzero : μ {x | ε ≤ edist (F x) (G x)} = 0 := by
    refine measure_mono_null (fun x hx => ?_) h
    intro heq
    simp only [Set.mem_ofPred_eq] at hx
    rw [heq, edist_self] at hx
    exact not_le.2 hε hx
  simp [hzero]

/-- Continuous-function view of `torusPhysFieldVecReal L τ q` on `closedCenteredCube n_e`. -/
def torusPhysFieldCont (L : ℕ) (n_e : ℝ) (τ : Vec3) (q : SincIdx L → ℝ) : FieldContSpace n_e :=
  ⟨fun x => torusPhysFieldVecReal L τ q x.1, by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    change Continuous fun x : closedCenteredCube n_e => (torusPhysField L τ q x.1 i).re
    refine Complex.continuous_re.comp ?_
    unfold torusPhysField
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    by_cases hk : k.1 ∈ torusBallModes L
    · simp only [hk, ↓reduceIte]
      refine (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_subtype_val))))).mul continuous_const
    · simp only [hk, ↓reduceIte]; exact continuous_const⟩

/-- Continuous-function view of `torusClassicalFieldVec L b q` on `closedCenteredCube n_e`. -/
def torusClassicalFieldCont (L : ℕ) (n_e : ℝ) {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (q : QSpace ι) : FieldContSpace n_e :=
  ⟨fun x => torusClassicalFieldVec L b q x.1, by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    change Continuous fun x : closedCenteredCube n_e =>
      ∑ a : ι, q a * (⟪b a, torusFieldVec L x.1 i⟫_ℂ).re
    refine continuous_finsetSum Finset.univ fun a _ => continuous_const.mul ?_
    refine Complex.continuous_re.comp ?_
    have hinner : (fun x : closedCenteredCube n_e => ⟪b a, torusFieldVec L x.1 i⟫_ℂ) =
        fun x => ∑ p : TorusModeIdx L, starRingEnd ℂ (b a p) * derivTorusCoeff L 0 x.1 p.1.1 i p.2 := by
      ext x; rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => by simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    refine continuous_finsetSum Finset.univ fun p _ => continuous_const.mul ?_
    unfold derivTorusCoeff
    exact ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_subtype_val))))).mul continuous_const)⟩

/-- Continuous basis-field vector `x ↦ (⟪v, torusFieldVec L x i⟫.re)_{i : Fin 3}` on
`closedCenteredCube n_e`. -/
def torusBasisFieldCont (L : ℕ) (n_e : ℝ) (v : TorusPhotonSpace L) : FieldContSpace n_e :=
  ⟨fun x => WithLp.toLp 2 fun i : Fin 3 => (⟪v, torusFieldVec L x.1 i⟫_ℂ).re, by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    change Continuous fun x : closedCenteredCube n_e => (⟪v, torusFieldVec L x.1 i⟫_ℂ).re
    refine Complex.continuous_re.comp ?_
    have hinner : (fun x : closedCenteredCube n_e => ⟪v, torusFieldVec L x.1 i⟫_ℂ) =
        fun x => ∑ p : TorusModeIdx L, starRingEnd ℂ (v p) * derivTorusCoeff L 0 x.1 p.1.1 i p.2 := by
      ext x; rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => by simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    refine continuous_finsetSum Finset.univ fun p _ => continuous_const.mul ?_
    unfold derivTorusCoeff
    exact ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_subtype_val))))).mul continuous_const)⟩

lemma continuous_torusPhysFieldCont (L : ℕ) (n_e : ℝ) (τ : Vec3) :
    Continuous (fun q : EuclideanSpace ℝ (SincIdx L) => torusPhysFieldCont L n_e τ q.ofLp) := by
  obtain ⟨M_B, hMB0, hMB⟩ := torusPhysFieldVecReal_linear_bound L τ
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  refine ⟨ε / (M_B + 1), by positivity, fun q hq => ?_⟩
  rw [dist_eq_norm] at hq ⊢
  have hle : ‖torusPhysFieldCont L n_e τ q.ofLp - torusPhysFieldCont L n_e τ q₀.ofLp‖ ≤
      M_B * ‖q - q₀‖ := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hMB0 (norm_nonneg _))]
    intro x
    change ‖torusPhysFieldVecReal L τ q.ofLp x.1 - torusPhysFieldVecReal L τ q₀.ofLp x.1‖ ≤ _
    have hsub : torusPhysFieldVecReal L τ q.ofLp x.1 - torusPhysFieldVecReal L τ q₀.ofLp x.1 =
        torusPhysFieldVecReal L τ (q - q₀).ofLp x.1 := by
      ext i
      simp only [PiLp.sub_apply]
      rw [torusPhysFieldVecReal_linear L τ q.ofLp x.1 i,
        torusPhysFieldVecReal_linear L τ q₀.ofLp x.1 i,
        torusPhysFieldVecReal_linear L τ (q - q₀).ofLp x.1 i,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
    rw [hsub]
    exact hMB (q - q₀) x.1
  calc ‖torusPhysFieldCont L n_e τ q.ofLp - torusPhysFieldCont L n_e τ q₀.ofLp‖
      ≤ M_B * ‖q - q₀‖ := hle
    _ ≤ (M_B + 1) * ‖q - q₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (M_B + 1) * (ε / (M_B + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma eval_sum_smul_fieldCont {α : Type*} [Fintype α] {n_e : ℝ}
    (c : α → ℝ) (w : α → FieldContSpace n_e) (z : closedCenteredCube n_e) (i : Fin 3) :
    ((∑ k : α, c k • w k) z) i = ∑ k : α, c k * (w k z) i := by
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
    ContinuousMap.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

private lemma re_inner_V_emb_fieldVec_eq_sum {L r₁ : ℕ} (hL : Odd L)
    (b_tr : HilbertBasis (Fin r₁) ℂ (TorusTransverse L))
    (hb_tr : ∀ k, (torusTransConj L).toEquiv (b_tr k) = b_tr k)
    (u : EuclideanSpace ℂ (Fin (3 * L ^ 3))) (z : Vec3) (i : Fin 3) :
    ∑ k : Fin r₁, (⟪u, V_emb hL (b_tr k)⟫_ℂ).re * (⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re =
      (⟪u, V_emb hL ⟨torusFieldVec L z i, torusFieldVec_mem_torusTransverse L z i⟩⟫_ℂ).re := by
  let fv : TorusTransverse L := ⟨torusFieldVec L z i, torusFieldVec_mem_torusTransverse L z i⟩
  have hfv_exp : fv = ∑ k : Fin r₁, ((⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re : ℂ) • b_tr k := by
    have h1 := hilbertBasis_fin_sum_repr b_tr fv
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbk : (torusConj L).toEquiv (b_tr k).1 = (b_tr k).1 := congrArg Subtype.val (hb_tr k)
    have hc : starRingEnd ℂ ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ = ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ := by
      calc starRingEnd ℂ ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ
          = ⟪torusFieldVec L z i, (b_tr k).1⟫_ℂ := inner_conj_symm _ _
        _ = ⟪(torusConj L).toEquiv (b_tr k).1, (torusConj L).toEquiv (torusFieldVec L z i)⟫_ℂ :=
            ((torusConj L).inner_map_map _ _).symm
        _ = ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ := by
            rw [hbk, torusFieldVec_isReal L z i]
    have hcr : ((⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re : ℂ) = ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ :=
      Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hc])
    change ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ • b_tr k = _
    exact congrArg (· • b_tr k) hcr.symm
  have hV : V_emb hL fv = ∑ k : Fin r₁,
      ((⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re : ℂ) • V_emb hL (b_tr k) := by
    conv_lhs => rw [hfv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul (V_emb hL) _ _
  change _ = (⟪u, V_emb hL fv⟫_ℂ).re
  rw [hV, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, Complex.re_ofReal_mul, mul_comm]

private lemma re_inner_torus_fieldVec_eq_sum {L r₁ : ℕ}
    (b_tr : HilbertBasis (Fin r₁) ℂ (TorusTransverse L))
    (hb_tr : ∀ k, (torusTransConj L).toEquiv (b_tr k) = b_tr k)
    (u : TorusPhotonSpace L) (z : Vec3) (i : Fin 3) :
    ∑ k : Fin r₁, (⟪u, (b_tr k).1⟫_ℂ).re * (⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re =
      (⟪u, torusFieldVec L z i⟫_ℂ).re := by
  let fv : TorusTransverse L := ⟨torusFieldVec L z i, torusFieldVec_mem_torusTransverse L z i⟩
  have hfv_exp : torusFieldVec L z i =
      ∑ k : Fin r₁, ((⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re : ℂ) • (b_tr k).1 := by
    have h1 := congrArg Subtype.val (hilbertBasis_fin_sum_repr b_tr fv)
    change torusFieldVec L z i = (∑ k : Fin r₁, ⟪b_tr k, fv⟫_ℂ • b_tr k : TorusTransverse L).1 at h1
    conv_lhs => rw [h1, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbk : (torusConj L).toEquiv (b_tr k).1 = (b_tr k).1 := congrArg Subtype.val (hb_tr k)
    have hc : starRingEnd ℂ ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ = ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ := by
      calc starRingEnd ℂ ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ
          = ⟪torusFieldVec L z i, (b_tr k).1⟫_ℂ := inner_conj_symm _ _
        _ = ⟪(torusConj L).toEquiv (b_tr k).1, (torusConj L).toEquiv (torusFieldVec L z i)⟫_ℂ :=
            ((torusConj L).inner_map_map _ _).symm
        _ = ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ := by
            rw [hbk, torusFieldVec_isReal L z i]
    have hcr : ((⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ).re : ℂ) = ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ :=
      Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hc])
    change ⟪(b_tr k).1, torusFieldVec L z i⟫_ℂ • (b_tr k).1 = _
    exact congrArg (· • (b_tr k).1) hcr.symm
  conv_rhs => rw [hfv_exp]
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, Complex.re_ofReal_mul, mul_comm]

/-- Step 1+2 of the Q-space transfer: from full-space `C¹_c` Schrödinger lower bound to
`TorusTransverse L` in any finite `(torusTransConj L)`-real basis `b_tr`. -/
private lemma torusQSpace_transverse_lower
    {L r₁ : ℕ} (hL : Odd L) {n_e : ℝ}
    {W : FieldContSpace n_e → ℝ} (hW_nn : ∀ a, 0 ≤ W a) (hW_cont : Continuous W)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hW_quad : ∀ q : EuclideanSpace ℝ (SincIdx L),
      W (torusPhysFieldCont L n_e halfVec q.ofLp) ≤ A + B * ‖q‖ ^ 2)
    {E0 : ℝ}
    (hschr : ∀ Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ,
      ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
      Integrable (fun p => W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp) *
        ‖Ψ p‖ ^ 2) volume →
      E0 * ∫ p, ‖Ψ p‖ ^ 2 ∂volume ≤
        torusHfForm L halfVec volume Ψ +
        ∫ p, W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp) *
          ‖Ψ p‖ ^ 2 ∂volume)
    (b_tr : HilbertBasis (Fin r₁) ℂ (TorusTransverse L))
    (hb_tr : ∀ k, (torusTransConj L).toEquiv (b_tr k) = b_tr k)
    (φ₁ : Lp ℂ 2 (qMeasure (Fin r₁))) :
    ENNReal.ofReal E0 * ENNReal.ofReal (‖φ₁‖ ^ 2) ≤
      dGammaQExt (torusTransConj L) b_tr hb_tr
        (torusFreqTransOp L) (torusFreqTransOp_isSemiboundedBelow_zero L) φ₁ +
      ∫⁻ q₁ : QSpace (Fin r₁),
        ENNReal.ofReal (W (∑ k : Fin r₁, q₁ k • torusBasisFieldCont L n_e (b_tr k).1) *
          ‖(φ₁ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2) ∂qMeasure (Fin r₁) := by
  classical
  have hω := fullFreqMat_posDef hL
  let b_eig := eigHilbertBasis hω
  have hb_eig : ∀ a, (coordConj (3 * L ^ 3)).toEquiv (b_eig a) = b_eig a := eigHilbertBasis_isReal hω
  let W_euc : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℝ := fun p =>
    W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp)
  have hWeuc_nn : ∀ p, 0 ≤ W_euc p := fun p => hW_nn _
  have hWeuc_cont : Continuous W_euc :=
    hW_cont.comp ((continuous_torusPhysFieldCont L n_e halfVec).comp (sincVecEquiv L).symm.continuous)
  have hWeuc_quad : ∀ p, W_euc p ≤ A + B * ‖p‖ ^ 2 := fun p => by
    have h1 := hW_quad ((sincVecEquiv L).symm p)
    rwa [(sincVecEquiv L).symm.norm_map] at h1
  have hω2_eq : reindexSincMat L (freqSqSinc L halfVec) = fullFreqMat L * fullFreqMat L := by
    rw [fullFreqMat, ← freqSinc_mul_self hL halfVec, reindexSincMat_mul]
  have hsqrt_eq : CFC.sqrt (reindexSincMat L (freqSqSinc L halfVec)) = fullFreqMat L := by
    rw [fullFreqMat, cfc_sqrt_reindexSincMat (freqSqSinc_posDef hL halfVec).posSemidef,
      cfc_sqrt_freqSqSinc hL halfVec]
  have hfull_eig : ∀ f : Lp ℂ 2 (qMeasure (Fin (3 * L ^ 3))),
      ENNReal.ofReal E0 * ENNReal.ofReal (‖f‖ ^ 2) ≤
        dGammaQExt (coordConj (3 * L ^ 3)) b_eig hb_eig
          (fullFreqOp L hL) (fullFreqOp_isSemiboundedBelow_zero L hL) f +
        ∫⁻ x : QSpace (Fin (3 * L ^ 3)),
          ENNReal.ofReal (W (torusPhysFieldCont L n_e halfVec
            ((sincVecEquiv L).symm (gaussToEuclid hω x)).ofLp) *
            ‖(f : QSpace (Fin (3 * L ^ 3)) → ℂ) x‖ ^ 2) ∂qMeasure (Fin (3 * L ^ 3)) := fun f =>
    schrodinger_form_lower_of_smoothCompact_lower hω hWeuc_nn hWeuc_cont hA0 hB0 hWeuc_quad
      (fun Ψ hcd hcs hint => by
        have h := hschr Ψ hcd hcs hint
        unfold torusHfForm at h
        rw [hsqrt_eq, hω2_eq] at h
        exact h)
      f
  obtain ⟨r₂, b_orth, hb_orth⟩ := Foundations.Gaussian.exists_real_hilbertBasis (fullOrthConj hL)
  let b_full_split : HilbertBasis (Fin r₁ ⊕ Fin r₂) ℂ (EuclideanSpace ℂ (Fin (3 * L ^ 3))) :=
    bridgeSplitHilbertBasis b_tr b_orth (fullSplitEquiv hL)
  have hb_full_inl : ∀ k : Fin r₁,
      b_full_split (Sum.inl k) = fullSplitEquiv hL (WithLp.toLp 2 (b_tr k, 0)) := fun k => by
    simp [b_full_split, bridgeSplitHilbertBasis]
  have hb_full_inr : ∀ j : Fin r₂,
      b_full_split (Sum.inr j) = fullSplitEquiv hL (WithLp.toLp 2 (0, b_orth j)) := fun j => by
    simp [b_full_split, bridgeSplitHilbertBasis]
  have hb_full_real : ∀ x : Fin r₁ ⊕ Fin r₂,
      (coordConj (3 * L ^ 3)).toEquiv (b_full_split x) = b_full_split x := fun x => by
    cases x with
    | inl k =>
      rw [hb_full_inl k]
      change (coordConj (3 * L ^ 3)).toEquiv (V_emb hL (b_tr k) + 0) = V_emb hL (b_tr k) + 0
      rw [add_zero, V_emb_conj hL, hb_tr k]
    | inr j =>
      rw [hb_full_inr j]
      change (coordConj (3 * L ^ 3)).toEquiv (V_emb hL 0 + (b_orth j).1) = V_emb hL 0 + (b_orth j).1
      rw [map_zero, zero_add]
      exact congrArg Subtype.val (hb_orth j)
  let w_tr : Fin r₁ → FieldContSpace n_e := fun k => torusBasisFieldCont L n_e (b_tr k).1
  let h_full : Fin r₁ → EuclideanSpace ℂ (Fin (3 * L ^ 3)) := fun k => V_emb hL (b_tr k)
  have hh_full_real : ∀ k : Fin r₁, (coordConj (3 * L ^ 3)).IsReal (h_full k) := fun k => by
    change (coordConj (3 * L ^ 3)).toEquiv (V_emb hL (b_tr k)) = V_emb hL (b_tr k)
    rw [V_emb_conj hL, hb_tr k]
  let X_tr : QSpace (Fin r₁) → FieldContSpace n_e := fun q₁ => ∑ k : Fin r₁, q₁ k • w_tr k
  have hX1_ae : (fun x : QSpace (Fin (3 * L ^ 3)) =>
        ∑ k : Fin r₁, ((qField b_eig (h_full k) : QSpace (Fin (3 * L ^ 3)) → ℂ) x).re • w_tr k)
      =ᵐ[qMeasure (Fin (3 * L ^ 3))]
      fun x => torusPhysFieldCont L n_e halfVec
        ((sincVecEquiv L).symm (gaussToEuclid hω x)).ofLp := by
    have hall : ∀ᵐ x ∂qMeasure (Fin (3 * L ^ 3)), ∀ k : Fin r₁,
        ((qField b_eig (h_full k) : QSpace (Fin (3 * L ^ 3)) → ℂ) x).re =
          ∑ a : Fin (3 * L ^ 3), x a * (⟪b_eig a, h_full k⟫_ℂ).re :=
      ae_all_iff.2 fun k => qField_fin_re_ae_eq_sum (coordConj (3 * L ^ 3)) b_eig hb_eig (hh_full_real k)
    filter_upwards [hall] with x hx
    ext z i
    rw [eval_sum_smul_fieldCont]
    change (∑ k : Fin r₁, ((qField b_eig (h_full k) : QSpace (Fin (3 * L ^ 3)) → ℂ) x).re *
        (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re) =
      torusPhysFieldVecReal L halfVec ((sincVecEquiv L).symm (gaussToEuclid hω x)).ofLp z.1 i
    simp_rw [hx]
    rw [V_emb_fieldVec_inner_gaussToEuclid hL x z.1 i]
    have hcomm : ∑ k : Fin r₁, (∑ a : Fin (3 * L ^ 3), x a * (⟪b_eig a, h_full k⟫_ℂ).re) *
          (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re =
        ∑ a : Fin (3 * L ^ 3), x a *
          ∑ k : Fin r₁, (⟪b_eig a, h_full k⟫_ℂ).re * (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcomm]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact re_inner_V_emb_fieldVec_eq_sum hL b_tr hb_tr (b_eig a) z.1 i
  have hX2_ae : (fun q' : QSpace (Fin r₁ ⊕ Fin r₂) =>
        ∑ k : Fin r₁, ((qField b_full_split (h_full k) : QSpace (Fin r₁ ⊕ Fin r₂) → ℂ) q').re • w_tr k)
      =ᵐ[qMeasure (Fin r₁ ⊕ Fin r₂)]
      fun q' => X_tr (fun k => q' (Sum.inl k)) := by
    have hall : ∀ᵐ q' ∂qMeasure (Fin r₁ ⊕ Fin r₂), ∀ k : Fin r₁,
        ((qField b_full_split (h_full k) : QSpace (Fin r₁ ⊕ Fin r₂) → ℂ) q').re = q' (Sum.inl k) := by
      refine ae_all_iff.2 fun k => ?_
      have hqf : qField b_full_split (h_full k) = coordLp (Sum.inl k) := by
        have heq : h_full k = b_full_split (Sum.inl k) := by
          rw [hb_full_inl k]; change V_emb hL (b_tr k) = V_emb hL (b_tr k) + 0; rw [add_zero]
        rw [heq, qField, b_full_split.repr_self, gaussField_single]
      filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 (qMeasure (Fin r₁ ⊕ Fin r₂)) =>
        (f : QSpace (Fin r₁ ⊕ Fin r₂) → ℂ)) hqf), coordLp_coeFn (Sum.inl k)] with q' h1 h2
      rw [h1, h2, Complex.ofReal_re]
    filter_upwards [hall] with q' hq'
    dsimp only [X_tr]
    exact Finset.sum_congr rfl fun k _ => by rw [hq' k]
  let g : Lp ℂ 2 (qMeasure (Fin r₁ ⊕ Fin r₂)) := qPullback (ι₂ := Fin r₂) φ₁
  let Vchg := wisChangeBasis (coordConj (3 * L ^ 3)) b_eig hb_eig b_full_split hb_full_real
  let f : Lp ℂ 2 (qMeasure (Fin (3 * L ^ 3))) := Vchg.symm g
  have hVf : Vchg f = g := Vchg.apply_symm_apply g
  have hnorm : ‖f‖ = ‖φ₁‖ := by
    rw [← norm_qPullback (ι₂ := Fin r₂) φ₁]; change ‖f‖ = ‖g‖; rw [← hVf, Vchg.norm_map]
  have hdG_chg : dGammaQExt (coordConj (3 * L ^ 3)) b_full_split hb_full_real
        (fullFreqOp L hL) (fullFreqOp_isSemiboundedBelow_zero L hL) g =
      dGammaQExt (coordConj (3 * L ^ 3)) b_eig hb_eig
        (fullFreqOp L hL) (fullFreqOp_isSemiboundedBelow_zero L hL) f := by
    rw [← hVf]
    exact dGammaQExt_wisChangeBasis (coordConj (3 * L ^ 3)) b_eig hb_eig b_full_split hb_full_real
      (fullFreqOp L hL) (fullFreqOp_isSemiboundedBelow_zero L hL) f
  have hW_chg : ∫⁻ x : QSpace (Fin (3 * L ^ 3)),
        ENNReal.ofReal (W (torusPhysFieldCont L n_e halfVec
          ((sincVecEquiv L).symm (gaussToEuclid hω x)).ofLp) *
          ‖(f : QSpace (Fin (3 * L ^ 3)) → ℂ) x‖ ^ 2) ∂qMeasure (Fin (3 * L ^ 3)) =
      ∫⁻ q' : QSpace (Fin r₁ ⊕ Fin r₂),
        ENNReal.ofReal (W (X_tr (fun k => q' (Sum.inl k))) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r₂) → ℂ) q'‖ ^ 2) ∂qMeasure (Fin r₁ ⊕ Fin r₂) := by
    rw [← hVf]
    exact wisChangeBasis_lintegral_ofReal_eq (coordConj (3 * L ^ 3))
      b_eig hb_eig b_full_split hb_full_real
      (fun x => torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm (gaussToEuclid hω x)).ofLp)
      (fun q' => X_tr (fun k => q' (Sum.inl k)))
      (fun _ => r₁) (fun _ => h_full) (fun _ => hh_full_real) (fun _ => w_tr)
      (tendstoInMeasure_const_of_ae_eq hX1_ae)
      (tendstoInMeasure_const_of_ae_eq hX2_ae)
      f hW_cont hW_nn
  have hdG_le : dGammaQExt (coordConj (3 * L ^ 3)) b_full_split hb_full_real
        (fullFreqOp L hL) (fullFreqOp_isSemiboundedBelow_zero L hL) g ≤
      dGammaQExt (torusTransConj L) b_tr hb_tr
        (torusFreqTransOp L) (torusFreqTransOp_isSemiboundedBelow_zero L) φ₁ :=
    dGammaQExt_pullback_le (torusTransConj L) b_tr hb_tr (fullOrthConj hL) b_orth hb_orth
      (coordConj (3 * L ^ 3)) b_full_split hb_full_real (fullSplitEquiv hL)
      hb_full_inl hb_full_inr
      (torusFreqTransCLM L) (torusFreqTransCLM_isSelfAdjoint L)
      (torusFreqTransOp_isSemiboundedBelow_zero L)
      (fullFreqCLM L) (fullFreqCLM_isSelfAdjoint hL)
      (fullFreqOp_isSemiboundedBelow_zero L hL)
      (fun x₁ y₁ => by
        change ⟪x₁, torusFreqTransCLM L y₁⟫_ℂ =
          ⟪V_emb hL x₁ + 0, fullFreqCLM L (V_emb hL y₁ + 0)⟫_ℂ
        rw [add_zero, add_zero, V_emb_freq hL]
        exact ((V_emb hL).inner_map_map x₁ (torusFreqTransCLM L y₁)).symm)
      φ₁
  have hW_pull : ∫⁻ q' : QSpace (Fin r₁ ⊕ Fin r₂),
        ENNReal.ofReal (W (X_tr (fun k => q' (Sum.inl k))) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r₂) → ℂ) q'‖ ^ 2)
          ∂qMeasure (Fin r₁ ⊕ Fin r₂) =
      ∫⁻ q₁ : QSpace (Fin r₁),
        ENNReal.ofReal (W (X_tr q₁) * ‖(φ₁ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2) ∂qMeasure (Fin r₁) := by
    have hmp := measurePreserving_qSpaceSumEquiv (Fin r₁) (Fin r₂)
    have hae : (fun q' : QSpace (Fin r₁ ⊕ Fin r₂) =>
          ENNReal.ofReal (W (X_tr (fun k => q' (Sum.inl k))) *
            ‖(g : QSpace (Fin r₁ ⊕ Fin r₂) → ℂ) q'‖ ^ 2)) =ᵐ[qMeasure (Fin r₁ ⊕ Fin r₂)]
        fun q' => ENNReal.ofReal (W (X_tr (qSpaceSumEquiv (Fin r₁) (Fin r₂) q').1) *
          ‖(φ₁ : QSpace (Fin r₁) → ℂ) (qSpaceSumEquiv (Fin r₁) (Fin r₂) q').1‖ ^ 2) := by
      filter_upwards [qPullback_coeFn (ι₂ := Fin r₂) φ₁] with q' hq'
      rw [hq']; rfl
    rw [lintegral_congr_ae hae,
      hmp.lintegral_comp_emb (qSpaceSumEquiv (Fin r₁) (Fin r₂)).measurableEmbedding
        (fun p : QSpace (Fin r₁) × QSpace (Fin r₂) =>
          ENNReal.ofReal (W (X_tr p.1) * ‖(φ₁ : QSpace (Fin r₁) → ℂ) p.1‖ ^ 2))]
    have hXtr_cont : Continuous X_tr :=
      continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).smul continuous_const
    have hmeas : AEMeasurable (fun p : QSpace (Fin r₁) × QSpace (Fin r₂) =>
        ENNReal.ofReal (W (X_tr p.1) * ‖(φ₁ : QSpace (Fin r₁) → ℂ) p.1‖ ^ 2))
        ((qMeasure (Fin r₁)).prod (qMeasure (Fin r₂))) :=
      (((hW_cont.comp hXtr_cont).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable φ₁).norm.pow 2)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).aemeasurable.ennreal_ofReal
    rw [lintegral_prod _ hmeas]
    simp [lintegral_const, measure_univ]
  have h0 := hfull_eig f
  rw [hnorm, ← hdG_chg, hW_chg, hW_pull] at h0
  exact h0.trans (add_le_add hdG_le le_rfl)

/-- Step 3 of the Q-space transfer: lift from `TorusTransverse L` to `TorusPhotonSpace L` in
the adapted split basis `b_torus_split = bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L)`. -/
private lemma torusQSpace_torusSplit_lower
    {L r₁ r_long : ℕ} {n_e : ℝ}
    {W : FieldContSpace n_e → ℝ} (hW_cont : Continuous W) {E0 : ℝ}
    (b_tr : HilbertBasis (Fin r₁) ℂ (TorusTransverse L))
    (hb_tr : ∀ k, (torusTransConj L).toEquiv (b_tr k) = b_tr k)
    (b_long : HilbertBasis (Fin r_long) ℂ (TorusTransverse L)ᗮ)
    (hb_long : ∀ j, (torusLongConj L).toEquiv (b_long j) = b_long j)
    (htrans_bound : ∀ φ₁ : Lp ℂ 2 (qMeasure (Fin r₁)),
      ENNReal.ofReal E0 * ENNReal.ofReal (‖φ₁‖ ^ 2) ≤
        dGammaQExt (torusTransConj L) b_tr hb_tr
          (torusFreqTransOp L) (torusFreqTransOp_isSemiboundedBelow_zero L) φ₁ +
        ∫⁻ q₁ : QSpace (Fin r₁),
          ENNReal.ofReal (W (∑ k : Fin r₁, q₁ k • torusBasisFieldCont L n_e (b_tr k).1) *
            ‖(φ₁ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2) ∂qMeasure (Fin r₁))
    (hb_tor_real : ∀ x : Fin r₁ ⊕ Fin r_long,
      (torusConj L).toEquiv (bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L) x) =
        bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L) x)
    (g : Lp ℂ 2 (qMeasure (Fin r₁ ⊕ Fin r_long))) :
    ENNReal.ofReal E0 * ENNReal.ofReal (‖g‖ ^ 2) ≤
      dGammaQExt (torusConj L)
        (bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L)) hb_tor_real
        (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) g +
      ∫⁻ q : QSpace (Fin r₁ ⊕ Fin r_long),
        ENNReal.ofReal (W (torusClassicalFieldCont L n_e
          (bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L)) q) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) q‖ ^ 2) ∂qMeasure (Fin r₁ ⊕ Fin r_long) := by
  let b_torus_split := bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L)
  have hb_tor_inl : ∀ k : Fin r₁,
      b_torus_split (Sum.inl k) = torusTransSplitEquiv L (WithLp.toLp 2 (b_tr k, 0)) := fun k => by
    simp [b_torus_split, bridgeSplitHilbertBasis]
  have hb_tor_inr : ∀ j : Fin r_long,
      b_torus_split (Sum.inr j) = torusTransSplitEquiv L (WithLp.toLp 2 (0, b_long j)) := fun j => by
    simp [b_torus_split, bridgeSplitHilbertBasis]
  let X_tr : QSpace (Fin r₁) → FieldContSpace n_e :=
    fun q₁ => ∑ k : Fin r₁, q₁ k • torusBasisFieldCont L n_e (b_tr k).1
  have htor_split_field : ∀ q : QSpace (Fin r₁ ⊕ Fin r_long),
      torusClassicalFieldCont L n_e b_torus_split q = X_tr (fun k => q (Sum.inl k)) := fun q => by
    ext z i
    dsimp only [X_tr]
    rw [eval_sum_smul_fieldCont]
    change ∑ x : Fin r₁ ⊕ Fin r_long, q x * (⟪b_torus_split x, torusFieldVec L z.1 i⟫_ℂ).re =
      ∑ k : Fin r₁, q (Sum.inl k) * (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re
    rw [Fintype.sum_sum_type]
    have hr0 : ∑ j : Fin r_long, q (Sum.inr j) *
        (⟪b_torus_split (Sum.inr j), torusFieldVec L z.1 i⟫_ℂ).re = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hb_tor_inr j]
      have horth : ⟪(0 : TorusPhotonSpace L) + (b_long j).1, torusFieldVec L z.1 i⟫_ℂ = 0 := by
        rw [zero_add, ← inner_conj_symm,
          (Submodule.mem_orthogonal _ _).1 (b_long j).2 _ (torusFieldVec_mem_torusTransverse L z.1 i),
          map_zero]
      change q (Sum.inr j) * (⟪(0 : TorusPhotonSpace L) + (b_long j).1, torusFieldVec L z.1 i⟫_ℂ).re = 0
      rw [horth, Complex.zero_re, mul_zero]
    rw [hr0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb_tor_inl k]
    change q (Sum.inl k) * (⟪(b_tr k).1 + 0, torusFieldVec L z.1 i⟫_ℂ).re = _
    rw [add_zero]
  have hslice := fun q₂ : QSpace (Fin r_long) => htrans_bound (qSlice g q₂)
  have hint_le := lintegral_mono (μ := qMeasure (Fin r_long)) hslice
  have hLHS : ∫⁻ q₂ : QSpace (Fin r_long),
        ENNReal.ofReal E0 * ENNReal.ofReal (‖qSlice g q₂‖ ^ 2) ∂qMeasure (Fin r_long) =
      ENNReal.ofReal E0 * ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_norm_sq_qSlice]
  have hXtr_cont : Continuous X_tr :=
    continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).smul continuous_const
  have hF_meas : AEMeasurable (fun p : QSpace (Fin r₁) × QSpace (Fin r_long) =>
      ENNReal.ofReal (W (X_tr p.1) *
        ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) ((qSpaceSumEquiv (Fin r₁) (Fin r_long)).symm p)‖ ^ 2))
      ((qMeasure (Fin r₁)).prod (qMeasure (Fin r_long))) := by
    have hmp := measurePreserving_qSpaceSumEquiv (Fin r₁) (Fin r_long)
    have hmp_symm := hmp.symm
    have hg_m := (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving
    have hW_m := (hW_cont.comp hXtr_cont).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := qMeasure (Fin r₁)) (ν := qMeasure (Fin r_long)))
    exact (hW_m.mul (hg_m.norm.pow 2)).aemeasurable.ennreal_ofReal
  have hW_slice_ae : (fun q₂ : QSpace (Fin r_long) =>
        ∫⁻ q₁ : QSpace (Fin r₁),
          ENNReal.ofReal (W (X_tr q₁) * ‖(qSlice g q₂ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2)
          ∂qMeasure (Fin r₁))
      =ᵐ[qMeasure (Fin r_long)]
      fun q₂ => ∫⁻ q₁ : QSpace (Fin r₁),
        ENNReal.ofReal (W (X_tr q₁) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) ((qSpaceSumEquiv (Fin r₁) (Fin r_long)).symm (q₁, q₂))‖ ^ 2)
        ∂qMeasure (Fin r₁) := by
    filter_upwards [qSlice_coeFn_ae g] with q₂ hq₂
    refine lintegral_congr_ae ?_
    filter_upwards [hq₂] with q₁ hq₁
    rw [hq₁]; rfl
  have hW_slice_meas : AEMeasurable (fun q₂ : QSpace (Fin r_long) =>
      ∫⁻ q₁ : QSpace (Fin r₁),
        ENNReal.ofReal (W (X_tr q₁) * ‖(qSlice g q₂ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2)
        ∂qMeasure (Fin r₁)) (qMeasure (Fin r_long)) :=
    (hF_meas.lintegral_prod_left').congr hW_slice_ae.symm
  have hW_fub : ∫⁻ q₂ : QSpace (Fin r_long),
        ∫⁻ q₁ : QSpace (Fin r₁),
          ENNReal.ofReal (W (X_tr q₁) * ‖(qSlice g q₂ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2)
          ∂qMeasure (Fin r₁) ∂qMeasure (Fin r_long) =
      ∫⁻ q : QSpace (Fin r₁ ⊕ Fin r_long),
        ENNReal.ofReal (W (torusClassicalFieldCont L n_e b_torus_split q) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) q‖ ^ 2) ∂qMeasure (Fin r₁ ⊕ Fin r_long) := by
    rw [lintegral_congr_ae hW_slice_ae, ← lintegral_prod_symm _ hF_meas]
    have hmp := measurePreserving_qSpaceSumEquiv (Fin r₁) (Fin r_long)
    rw [← hmp.lintegral_comp_emb (qSpaceSumEquiv (Fin r₁) (Fin r_long)).measurableEmbedding
      (fun p : QSpace (Fin r₁) × QSpace (Fin r_long) =>
        ENNReal.ofReal (W (X_tr p.1) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) ((qSpaceSumEquiv (Fin r₁) (Fin r_long)).symm p)‖ ^ 2))]
    refine lintegral_congr fun q => ?_
    rw [MeasurableEquiv.symm_apply_apply, htor_split_field q]; rfl
  let T_blk0 : SelfAdjointOperator (TorusPhotonSpace L) :=
    SelfAdjointOperator.ofCLM (torusFreqTransBlock0CLM L) (torusFreqTransBlock0CLM_isSelfAdjoint L)
  have hTblk0 : T_blk0.toPMap.IsSemiboundedBelow 0 :=
    ⟨T_blk0.isSymmetric, fun x => by
      rw [zero_mul]; exact (torusFreqTransBlock0CLM_inner_le L x.1).1⟩
  have hdG_blk : ∫⁻ q₂ : QSpace (Fin r_long),
        dGammaQExt (torusTransConj L) b_tr hb_tr
          (torusFreqTransOp L) (torusFreqTransOp_isSemiboundedBelow_zero L) (qSlice g q₂)
        ∂qMeasure (Fin r_long) ≤
      dGammaQExt (torusConj L) b_torus_split hb_tor_real
        (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) g := by
    have h1 := dGammaQExt_blockLeft (torusTransConj L) b_tr hb_tr (torusLongConj L) b_long hb_long
      (torusConj L) b_torus_split hb_tor_real (torusTransSplitEquiv L)
      hb_tor_inl hb_tor_inr
      (torusFreqTransCLM L) (torusFreqTransCLM_isSelfAdjoint L)
      (torusFreqTransOp_isSemiboundedBelow_zero L)
      (torusFreqTransBlock0CLM L) (torusFreqTransBlock0CLM_isSelfAdjoint L) hTblk0
      (torusFreqTransBlock0CLM_split L) g
    have h2 := dGammaQExt_mono (torusConj L) b_torus_split hb_tor_real
      hTblk0 (torusFreqOp_isSemiboundedBelow_zero L)
      (fun x _ => Submodule.mem_top)
      (fun x => (torusFreqTransBlock0CLM_inner_le L x.1).2) g
    exact h1.trans h2
  calc ENNReal.ofReal E0 * ENNReal.ofReal (‖g‖ ^ 2)
      = ∫⁻ q₂ : QSpace (Fin r_long),
          ENNReal.ofReal E0 * ENNReal.ofReal (‖qSlice g q₂‖ ^ 2) ∂qMeasure (Fin r_long) := hLHS.symm
    _ ≤ ∫⁻ q₂ : QSpace (Fin r_long),
          (dGammaQExt (torusTransConj L) b_tr hb_tr
            (torusFreqTransOp L) (torusFreqTransOp_isSemiboundedBelow_zero L) (qSlice g q₂) +
          ∫⁻ q₁ : QSpace (Fin r₁),
            ENNReal.ofReal (W (X_tr q₁) * ‖(qSlice g q₂ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2)
            ∂qMeasure (Fin r₁)) ∂qMeasure (Fin r_long) := hint_le
    _ = (∫⁻ q₂ : QSpace (Fin r_long),
          dGammaQExt (torusTransConj L) b_tr hb_tr
            (torusFreqTransOp L) (torusFreqTransOp_isSemiboundedBelow_zero L) (qSlice g q₂)
          ∂qMeasure (Fin r_long)) +
        ∫⁻ q₂ : QSpace (Fin r_long),
          ∫⁻ q₁ : QSpace (Fin r₁),
            ENNReal.ofReal (W (X_tr q₁) * ‖(qSlice g q₂ : QSpace (Fin r₁) → ℂ) q₁‖ ^ 2)
            ∂qMeasure (Fin r₁) ∂qMeasure (Fin r_long) :=
        lintegral_add_right' _ hW_slice_meas
    _ ≤ dGammaQExt (torusConj L) b_torus_split hb_tor_real
          (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) g +
        ∫⁻ q : QSpace (Fin r₁ ⊕ Fin r_long),
          ENNReal.ofReal (W (torusClassicalFieldCont L n_e b_torus_split q) *
            ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) q‖ ^ 2) ∂qMeasure (Fin r₁ ⊕ Fin r_long) := by
        rw [hW_fub]; exact add_le_add hdG_blk le_rfl

/-- **Generic scalar Q-space Schrödinger-to-torus transfer**: for ANY odd `L`, box size `n_e > 0`,
continuous nonnegative potential `W : FieldContSpace n_e → ℝ` with quadratic bound in sinc
coordinates `q`, and real lower bound `E0` holding on all `C¹_c(ℝ^{3 L³})` for
`torusHfForm L halfVec volume + W ∘ torusPhysFieldCont`, the exact same lower bound `E0` holds on
`Lp ℂ 2 (qMeasure ι)` for `dΓ(torusFreqOp L) + W ∘ torusClassicalFieldCont` in ANY finite
`(torusConj L)`-real Hilbert basis `b : HilbertBasis ι ℂ (TorusPhotonSpace L)`. -/
theorem torusQSpace_lower_of_schrodinger_lower
    {L : ℕ} (hL : Odd L) {n_e : ℝ}
    {W : FieldContSpace n_e → ℝ} (hW_nn : ∀ a, 0 ≤ W a) (hW_cont : Continuous W)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hW_quad : ∀ q : EuclideanSpace ℝ (SincIdx L),
      W (torusPhysFieldCont L n_e halfVec q.ofLp) ≤ A + B * ‖q‖ ^ 2)
    {E0 : ℝ}
    (hschr : ∀ Ψ : EuclideanSpace ℝ (Fin (3 * L ^ 3)) → ℂ,
      ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
      Integrable (fun p => W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp) *
        ‖Ψ p‖ ^ 2) volume →
      E0 * ∫ p, ‖Ψ p‖ ^ 2 ∂volume ≤
        torusHfForm L halfVec volume Ψ +
        ∫ p, W (torusPhysFieldCont L n_e halfVec ((sincVecEquiv L).symm p).ofLp) *
          ‖Ψ p‖ ^ 2 ∂volume)
    {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (hb : ∀ i, (torusConj L).toEquiv (b i) = b i)
    (φ : Lp ℂ 2 (qMeasure ι)) :
    ENNReal.ofReal E0 * ENNReal.ofReal (‖φ‖ ^ 2) ≤
      dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) φ +
        ∫⁻ q : QSpace ι,
          ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q) *
            ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
  classical
  obtain ⟨r₁, b_tr, hb_tr⟩ := Foundations.Gaussian.exists_real_hilbertBasis (torusTransConj L)
  obtain ⟨r_long, b_long, hb_long⟩ := Foundations.Gaussian.exists_real_hilbertBasis (torusLongConj L)
  let b_torus_split : HilbertBasis (Fin r₁ ⊕ Fin r_long) ℂ (TorusPhotonSpace L) :=
    bridgeSplitHilbertBasis b_tr b_long (torusTransSplitEquiv L)
  have hb_tor_inl : ∀ k : Fin r₁,
      b_torus_split (Sum.inl k) = torusTransSplitEquiv L (WithLp.toLp 2 (b_tr k, 0)) := fun k => by
    simp [b_torus_split, bridgeSplitHilbertBasis]
  have hb_tor_inr : ∀ j : Fin r_long,
      b_torus_split (Sum.inr j) = torusTransSplitEquiv L (WithLp.toLp 2 (0, b_long j)) := fun j => by
    simp [b_torus_split, bridgeSplitHilbertBasis]
  have hb_tor_real : ∀ x : Fin r₁ ⊕ Fin r_long,
      (torusConj L).toEquiv (b_torus_split x) = b_torus_split x := fun x => by
    cases x with
    | inl k =>
      rw [hb_tor_inl k]
      change (torusConj L).toEquiv ((b_tr k).1 + 0) = (b_tr k).1 + 0
      rw [add_zero]; exact congrArg Subtype.val (hb_tr k)
    | inr j =>
      rw [hb_tor_inr j]
      change (torusConj L).toEquiv (0 + (b_long j).1) = 0 + (b_long j).1
      rw [zero_add]; exact congrArg Subtype.val (hb_long j)
  let w_tr : Fin r₁ → FieldContSpace n_e := fun k => torusBasisFieldCont L n_e (b_tr k).1
  let h_tor : Fin r₁ → TorusPhotonSpace L := fun k => (b_tr k).1
  have hh_tor_real : ∀ k : Fin r₁, (torusConj L).IsReal (h_tor k) := fun k =>
    congrArg Subtype.val (hb_tr k)
  have htor_split_field : ∀ q : QSpace (Fin r₁ ⊕ Fin r_long),
      torusClassicalFieldCont L n_e b_torus_split q = ∑ k : Fin r₁, q (Sum.inl k) • w_tr k := fun q => by
    ext z i
    rw [eval_sum_smul_fieldCont]
    change ∑ x : Fin r₁ ⊕ Fin r_long, q x * (⟪b_torus_split x, torusFieldVec L z.1 i⟫_ℂ).re =
      ∑ k : Fin r₁, q (Sum.inl k) * (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re
    rw [Fintype.sum_sum_type]
    have hr0 : ∑ j : Fin r_long, q (Sum.inr j) *
        (⟪b_torus_split (Sum.inr j), torusFieldVec L z.1 i⟫_ℂ).re = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hb_tor_inr j]
      have horth : ⟪(0 : TorusPhotonSpace L) + (b_long j).1, torusFieldVec L z.1 i⟫_ℂ = 0 := by
        rw [zero_add, ← inner_conj_symm,
          (Submodule.mem_orthogonal _ _).1 (b_long j).2 _ (torusFieldVec_mem_torusTransverse L z.1 i),
          map_zero]
      change q (Sum.inr j) * (⟪(0 : TorusPhotonSpace L) + (b_long j).1, torusFieldVec L z.1 i⟫_ℂ).re = 0
      rw [horth, Complex.zero_re, mul_zero]
    rw [hr0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb_tor_inl k]
    change q (Sum.inl k) * (⟪(b_tr k).1 + 0, torusFieldVec L z.1 i⟫_ℂ).re = _
    rw [add_zero]
  have hY1_ae : (fun q : QSpace (Fin r₁ ⊕ Fin r_long) =>
        ∑ k : Fin r₁, ((qField b_torus_split (h_tor k) : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) q).re • w_tr k)
      =ᵐ[qMeasure (Fin r₁ ⊕ Fin r_long)]
      fun q => torusClassicalFieldCont L n_e b_torus_split q := by
    have hall : ∀ᵐ q ∂qMeasure (Fin r₁ ⊕ Fin r_long), ∀ k : Fin r₁,
        ((qField b_torus_split (h_tor k) : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) q).re = q (Sum.inl k) := by
      refine ae_all_iff.2 fun k => ?_
      have hqf : qField b_torus_split (h_tor k) = coordLp (Sum.inl k) := by
        have heq : h_tor k = b_torus_split (Sum.inl k) := by
          rw [hb_tor_inl k]; change (b_tr k).1 = (b_tr k).1 + 0; rw [add_zero]
        rw [heq, qField, b_torus_split.repr_self, gaussField_single]
      filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 (qMeasure (Fin r₁ ⊕ Fin r_long)) =>
        (f : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ)) hqf), coordLp_coeFn (Sum.inl k)] with q h1 h2
      rw [h1, h2, Complex.ofReal_re]
    filter_upwards [hall] with q hq
    rw [htor_split_field q]
    exact Finset.sum_congr rfl fun k _ => by rw [hq k]
  have hY2_ae : (fun q : QSpace ι =>
        ∑ k : Fin r₁, ((qField b (h_tor k) : QSpace ι → ℂ) q).re • w_tr k)
      =ᵐ[qMeasure ι]
      fun q => torusClassicalFieldCont L n_e b q := by
    have hall : ∀ᵐ q ∂qMeasure ι, ∀ k : Fin r₁,
        ((qField b (h_tor k) : QSpace ι → ℂ) q).re = ∑ a : ι, q a * (⟪b a, h_tor k⟫_ℂ).re :=
      ae_all_iff.2 fun k => qField_fin_re_ae_eq_sum (torusConj L) b hb (hh_tor_real k)
    filter_upwards [hall] with q hq
    ext z i
    rw [eval_sum_smul_fieldCont]
    change ∑ k : Fin r₁, ((qField b (h_tor k) : QSpace ι → ℂ) q).re *
        (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re =
      ∑ a : ι, q a * (⟪b a, torusFieldVec L z.1 i⟫_ℂ).re
    simp_rw [hq]
    have hcomm : ∑ k : Fin r₁, (∑ a : ι, q a * (⟪b a, h_tor k⟫_ℂ).re) *
          (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re =
        ∑ a : ι, q a *
          ∑ k : Fin r₁, (⟪b a, h_tor k⟫_ℂ).re * (⟪(b_tr k).1, torusFieldVec L z.1 i⟫_ℂ).re := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcomm]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact re_inner_torus_fieldVec_eq_sum b_tr hb_tr (b a) z.1 i
  let Vfin := wisChangeBasis (torusConj L) b_torus_split hb_tor_real b hb
  let g : Lp ℂ 2 (qMeasure (Fin r₁ ⊕ Fin r_long)) := Vfin.symm φ
  have hVg : Vfin g = φ := Vfin.apply_symm_apply φ
  have hnorm_g : ‖g‖ = ‖φ‖ := by rw [← hVg, Vfin.norm_map]
  have hdG_g : dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) φ =
      dGammaQExt (torusConj L) b_torus_split hb_tor_real
        (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) g := by
    rw [← hVg]
    exact dGammaQExt_wisChangeBasis (torusConj L) b_torus_split hb_tor_real b hb
      (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) g
  have hW_g : ∫⁻ q : QSpace (Fin r₁ ⊕ Fin r_long),
        ENNReal.ofReal (W (torusClassicalFieldCont L n_e b_torus_split q) *
          ‖(g : QSpace (Fin r₁ ⊕ Fin r_long) → ℂ) q‖ ^ 2) ∂qMeasure (Fin r₁ ⊕ Fin r_long) =
      ∫⁻ q : QSpace ι,
        ENNReal.ofReal (W (torusClassicalFieldCont L n_e b q) *
          ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
    rw [← hVg]
    exact wisChangeBasis_lintegral_ofReal_eq (torusConj L) b_torus_split hb_tor_real b hb
      (torusClassicalFieldCont L n_e b_torus_split) (torusClassicalFieldCont L n_e b)
      (fun _ => r₁) (fun _ => h_tor) (fun _ => hh_tor_real) (fun _ => w_tr)
      (tendstoInMeasure_const_of_ae_eq hY1_ae)
      (tendstoInMeasure_const_of_ae_eq hY2_ae)
      g hW_cont hW_nn
  rw [← hnorm_g, hdG_g, ← hW_g]
  exact torusQSpace_torusSplit_lower hW_cont b_tr hb_tr b_long hb_long
    (fun φ₁ => torusQSpace_transverse_lower hL hW_nn hW_cont hA0 hB0 hW_quad hschr b_tr hb_tr φ₁)
    hb_tor_real g

/-- Continuous-field version of `magDirichletGroundEnergy U lam e` on `FieldContSpace n_e`. -/
def magDirichletGroundEnergyCont (U : Set Vec3) (n_e : ℝ) (lam e : ℝ)
    (a : FieldContSpace n_e) : ℝ :=
  open Classical in
  magDirichletGroundEnergy U lam e
    (fun x => if hx : x ∈ closedCenteredCube n_e then a ⟨x, hx⟩ else 0)

lemma magDirichletGroundEnergyCont_nonneg {U : Set Vec3} {n_e lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ)
    (a : FieldContSpace n_e) :
    0 ≤ magDirichletGroundEnergyCont U n_e lam e a :=
  magDirichletGroundEnergy_nonneg hlam e _

lemma magDirichletGroundEnergyCont_eq_of_subset {U : Set Vec3} (hU_meas : MeasurableSet U) {n_e : ℝ}
    (hU_sub : U ⊆ closedCenteredCube n_e) (lam e : ℝ) (a : FieldContSpace n_e) (B : Vec3 → Vec3)
    (hB : ∀ x : closedCenteredCube n_e, a x = B x.1) :
    magDirichletGroundEnergyCont U n_e lam e a = magDirichletGroundEnergy U lam e B := by
  classical
  refine magDirichletGroundEnergy_congr_on hU_meas lam e fun x hx => ?_
  have hxc : x ∈ closedCenteredCube n_e := hU_sub hx
  simp only [hxc, ↓reduceDIte]
  exact hB ⟨x, hxc⟩

private lemma magDirichletGroundEnergyCont_perturb_le {U : Set Vec3} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {n_e : ℝ} (hU_sub : U ⊆ closedCenteredCube n_e)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a₁ a₂ : FieldContSpace n_e) :
    magDirichletGroundEnergyCont U n_e lam e a₂ ≤
      (1 + δ) * magDirichletGroundEnergyCont U n_e lam e a₁ +
        (lam / 2) * (1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2 := by
  classical
  have : Nonempty (ElectronState U) := electronState_nonempty hU_open hU_ne
  set B₁ : Vec3 → Vec3 := fun x => if hx : x ∈ closedCenteredCube n_e then a₁ ⟨x, hx⟩ else 0
  set B₂ : Vec3 → Vec3 := fun x => if hx : x ∈ closedCenteredCube n_e then a₂ ⟨x, hx⟩ else 0
  have hbdd₁ : BddBelow (Set.range fun ψ : ElectronState U =>
      (lam / 2) * ∫ x in U, magGradSq (fun y => e • B₁ y) ψ.val ψ.grad x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbdd₂ : BddBelow (Set.range fun ψ : ElectronState U =>
      (lam / 2) * ∫ x in U, magGradSq (fun y => e • B₂ y) ψ.val ψ.grad x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB_int : ∀ (a : FieldContSpace n_e) (ψ : ElectronState U),
      Integrable (magGradSq (fun y => e • (if hy : y ∈ closedCenteredCube n_e then a ⟨y, hy⟩ else 0))
        ψ.val ψ.grad) (volume.restrict U) := fun a ψ => by
    have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    have hwg2 : MemLp ψ.grad 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.2.1
    have hB_meas : AEStronglyMeasurable
        (fun y : Vec3 => if hy : y ∈ closedCenteredCube n_e then a ⟨y, hy⟩ else 0)
        (volume.restrict U) := by
      have hcont : ContinuousOn (fun y : Vec3 => if hy : y ∈ closedCenteredCube n_e then a ⟨y, hy⟩ else 0) U := by
        intro y hy
        have hopen : U ∈ 𝓝 y := hU_open.mem_nhds hy
        have hcont_sub : ContinuousAt (fun x : closedCenteredCube n_e => a x) ⟨y, hU_sub hy⟩ :=
          a.continuous.continuousAt
        rw [Metric.continuousWithinAt_iff]
        rw [Metric.continuousAt_iff] at hcont_sub
        intro ε hε
        obtain ⟨r, hr, hsub⟩ := hcont_sub ε hε
        refine ⟨r, hr, fun z hz hzr => ?_⟩
        simp only [hU_sub hy, hU_sub hz, ↓reduceDIte]
        exact hsub hzr
      exact hcont.aestronglyMeasurable hU_open.measurableSet
    have hmeas : AEStronglyMeasurable
        (magGradSq (fun y => e • (if hy : y ∈ closedCenteredCube n_e then a ⟨y, hy⟩ else 0)) ψ.val ψ.grad)
        (volume.restrict U) := by
      unfold magGradSq
      refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ => ?_
      have h1 : AEStronglyMeasurable (fun x : Vec3 => (ψ.grad x) i) (volume.restrict U) :=
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hwg2.aestronglyMeasurable).mono_measure
          Measure.restrict_le_self
      have h2 : AEStronglyMeasurable (fun x : Vec3 =>
          Complex.I * (((e • (if hx : x ∈ closedCenteredCube n_e then a ⟨x, hx⟩ else 0)) i : ℝ) : ℂ) * ψ.val x)
          (volume.restrict U) :=
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (hB_meas.const_smul e)))).mul
          (hwg1.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      exact (h1.add h2).norm.pow 2
    have hdom : Integrable (fun x : Vec3 => 2 * ‖ψ.grad x‖ ^ 2 + 2 * e ^ 2 * ‖a‖ ^ 2 * ‖ψ.val x‖ ^ 2)
        (volume.restrict U) :=
      ((hwg2.norm.integrable_sq.mono_measure Measure.restrict_le_self).const_mul 2).add
        ((hwg1.norm.integrable_sq.mono_measure Measure.restrict_le_self).const_mul (2 * e ^ 2 * ‖a‖ ^ 2))
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
    unfold magGradSq
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hax : ‖a ⟨x, hU_sub hx⟩‖ ≤ ‖a‖ := ContinuousMap.norm_coe_le_norm a ⟨x, hU_sub hx⟩
    have hpt : ∀ i : Fin 3,
        ‖ψ.grad x i + Complex.I * (((e • (if hy : x ∈ closedCenteredCube n_e then a ⟨x, hy⟩ else 0)) i : ℝ) : ℂ) *
            ψ.val x‖ ^ 2 ≤
          2 * ‖ψ.grad x i‖ ^ 2 + 2 * e ^ 2 * (a ⟨x, hU_sub hx⟩ i) ^ 2 * ‖ψ.val x‖ ^ 2 := fun i => by
      simp only [hU_sub hx, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
      set u := ψ.grad x i
      set v := Complex.I * ((e * a ⟨x, hU_sub hx⟩ i : ℝ) : ℂ) * ψ.val x
      have htri := norm_add_le u v
      have hnv : ‖v‖ ^ 2 = e ^ 2 * (a ⟨x, hU_sub hx⟩ i) ^ 2 * ‖ψ.val x‖ ^ 2 := by
        simp only [v, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]
    calc ∑ i : Fin 3, _ ≤ ∑ i : Fin 3, (2 * ‖ψ.grad x i‖ ^ 2 + 2 * e ^ 2 * (a ⟨x, hU_sub hx⟩ i) ^ 2 * ‖ψ.val x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * ‖ψ.grad x‖ ^ 2 + 2 * e ^ 2 * ‖a ⟨x, hU_sub hx⟩‖ ^ 2 * ‖ψ.val x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            EuclideanSpace.norm_sq_eq, norm_sq_vec, ← Finset.mul_sum]
      _ ≤ 2 * ‖ψ.grad x‖ ^ 2 + 2 * e ^ 2 * ‖a‖ ^ 2 * ‖ψ.val x‖ ^ 2 := by
          have h1 : ‖a ⟨x, hU_sub hx⟩‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hax 2
          have h2 : 2 * e ^ 2 * ‖a ⟨x, hU_sub hx⟩‖ ^ 2 * ‖ψ.val x‖ ^ 2 ≤
              2 * e ^ 2 * ‖a‖ ^ 2 * ‖ψ.val x‖ ^ 2 := by
            have hc : 0 ≤ 2 * e ^ 2 * ‖ψ.val x‖ ^ 2 := by positivity
            have hm := mul_le_mul_of_nonneg_left h1 hc
            linarith
          linarith
  have hψ_le : ∀ ψ : ElectronState U,
      (lam / 2) * ∫ x in U, magGradSq (fun y => e • B₂ y) ψ.val ψ.grad x ≤
        (1 + δ) * ((lam / 2) * ∫ x in U, magGradSq (fun y => e • B₁ y) ψ.val ψ.grad x) +
          (lam / 2) * (1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2 := fun ψ => by
    have hpt : ∀ᵐ x ∂(volume.restrict U),
        magGradSq (fun y => e • B₂ y) ψ.val ψ.grad x ≤
          (1 + δ) * magGradSq (fun y => e • B₁ y) ψ.val ψ.grad x +
            (1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2 * ‖ψ.val x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
      have hxc := hU_sub hx
      unfold magGradSq
      have hi : ∀ i : Fin 3,
          ‖ψ.grad x i + Complex.I * (((e • B₂ x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 ≤
            (1 + δ) * ‖ψ.grad x i + Complex.I * (((e • B₁ x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 +
            (1 + δ⁻¹) * (e * ((a₂ - a₁) ⟨x, hxc⟩ i)) ^ 2 * ‖ψ.val x‖ ^ 2 := fun i => by
        set u := ψ.grad x i + Complex.I * (((e • B₁ x) i : ℝ) : ℂ) * ψ.val x
        set v := Complex.I * ((e * ((a₂ - a₁) ⟨x, hxc⟩ i) : ℝ) : ℂ) * ψ.val x
        have huv : ψ.grad x i + Complex.I * (((e • B₂ x) i : ℝ) : ℂ) * ψ.val x = u + v := by
          dsimp only [u, v, B₁, B₂]
          simp only [hxc, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, ContinuousMap.coe_sub,
            Pi.sub_apply, PiLp.sub_apply]
          push_cast; ring
        rw [huv]
        have htri := norm_add_le u v
        have hnv : ‖v‖ ^ 2 = (e * ((a₂ - a₁) ⟨x, hxc⟩ i)) ^ 2 * ‖ψ.val x‖ ^ 2 := by
          simp only [v, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]
        have hcs : 2 * ‖u‖ * ‖v‖ ≤ δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 := by
          have hsq := sq_nonneg (Real.sqrt δ * ‖u‖ - (Real.sqrt δ)⁻¹ * ‖v‖)
          have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
          have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
          have hinv : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 := mul_inv_cancel₀ hne
          have h1 : (Real.sqrt δ * ‖u‖ - (Real.sqrt δ)⁻¹ * ‖v‖) ^ 2 =
              δ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + δ⁻¹ * ‖v‖ ^ 2 := by
            calc (Real.sqrt δ * ‖u‖ - (Real.sqrt δ)⁻¹ * ‖v‖) ^ 2
                = Real.sqrt δ ^ 2 * ‖u‖ ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (‖u‖ * ‖v‖) +
                    ((Real.sqrt δ)⁻¹) ^ 2 * ‖v‖ ^ 2 := by ring
              _ = δ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + δ⁻¹ * ‖v‖ ^ 2 := by rw [inv_pow, hsqd, hinv]; ring
          linarith
        have hsq_add : ‖u + v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
          nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]
        rw [hnv] at hsq_add; linarith
      calc ∑ i : Fin 3, _ ≤ ∑ i : Fin 3, ((1 + δ) * ‖ψ.grad x i + Complex.I * (((e • B₁ x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2 +
              (1 + δ⁻¹) * (e * ((a₂ - a₁) ⟨x, hxc⟩ i)) ^ 2 * ‖ψ.val x‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hi i
        _ = (1 + δ) * (∑ i : Fin 3, ‖ψ.grad x i + Complex.I * (((e • B₁ x) i : ℝ) : ℂ) * ψ.val x‖ ^ 2) +
            (1 + δ⁻¹) * e ^ 2 * ‖(a₂ - a₁) ⟨x, hxc⟩‖ ^ 2 * ‖ψ.val x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, norm_sq_vec]
            congr 1; rw [Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := by
            have hnb : ‖(a₂ - a₁) ⟨x, hxc⟩‖ ^ 2 ≤ ‖a₂ - a₁‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (a₂ - a₁) ⟨x, hxc⟩) 2
            have hfac : 0 ≤ (1 + δ⁻¹) * e ^ 2 * ‖ψ.val x‖ ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hnb hfac
            linarith
    have hwg1 : MemLp ψ.val 2 volume := by simpa only [Measure.restrict_univ] using ψ.hasWeakGrad.1
    have hval_int : IntegrableOn (fun x : Vec3 => ‖ψ.val x‖ ^ 2) U volume :=
      hwg1.norm.integrable_sq.mono_measure Measure.restrict_le_self
    have hint1 := hB_int a₁ ψ
    have hint2 := hB_int a₂ ψ
    have hint_rhs : Integrable (fun x : Vec3 =>
        (1 + δ) * magGradSq (fun y => e • B₁ y) ψ.val ψ.grad x +
          (1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2 * ‖ψ.val x‖ ^ 2) (volume.restrict U) :=
      (hint1.const_mul (1 + δ)).add (hval_int.const_mul ((1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2))
    have hint_le := integral_mono_ae hint2 hint_rhs hpt
    rw [integral_add (hint1.const_mul _) (hval_int.const_mul _),
      integral_const_mul, integral_const_mul, ψ.norm_sq_eq_one, mul_one] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ lam / 2)
    linarith
  have h1 : (1 + δ)⁻¹ * (magDirichletGroundEnergyCont U n_e lam e a₂ -
      (lam / 2) * (1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2) ≤
      magDirichletGroundEnergyCont U n_e lam e a₁ := by
    refine le_ciInf fun ψ => ?_
    have hle : magDirichletGroundEnergyCont U n_e lam e a₂ ≤
        (1 + δ) * ((lam / 2) * ∫ x in U, magGradSq (fun y => e • B₁ y) ψ.val ψ.grad x) +
          (lam / 2) * (1 + δ⁻¹) * e ^ 2 * ‖a₂ - a₁‖ ^ 2 :=
      (ciInf_le hbdd₂ ψ).trans (hψ_le ψ)
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  rw [inv_mul_le_iff₀ (by linarith)] at h1
  linarith

lemma continuous_magDirichletGroundEnergyCont {U : Set Vec3} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {n_e : ℝ} (hU_sub : U ⊆ closedCenteredCube n_e)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : ℝ) :
    Continuous (magDirichletGroundEnergyCont U n_e lam e) := by
  rw [Metric.continuous_iff]
  intro a₀ ε hε
  set C₁ : ℝ := (lam / 2) * e ^ 2
  have hC₁ : 0 ≤ C₁ := by positivity
  set M₀ : ℝ := 2 * magDirichletGroundEnergyCont U n_e lam e a₀ + 2 * C₁
  have hM₀ : 0 ≤ M₀ := by
    have := magDirichletGroundEnergyCont_nonneg (U := U) (n_e := n_e) hlam e a₀
    dsimp only [M₀]; linarith
  set δ : ℝ := min 1 (ε / (4 * (M₀ + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδM : δ * M₀ < ε / 2 := by
    have hle : δ ≤ ε / (4 * (M₀ + 1)) := min_le_right _ _
    have hpos : 0 < 4 * (M₀ + 1) := by positivity
    calc δ * M₀ ≤ (ε / (4 * (M₀ + 1))) * M₀ := mul_le_mul_of_nonneg_right hle hM₀
      _ < (ε / (4 * (M₀ + 1))) * (2 * (M₀ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']; ring
  set K : ℝ := C₁ * (1 + δ⁻¹) + 1
  have hK : 0 < K := by positivity
  set r : ℝ := min 1 (Real.sqrt (ε / (2 * K)))
  have hr : 0 < r := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  refine ⟨r, hr, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha
  have ha1 : ‖a - a₀‖ ≤ 1 := ha.le.trans (min_le_left _ _)
  have ha_sq : ‖a - a₀‖ ^ 2 < ε / (2 * K) := by
    have hlt : ‖a - a₀‖ < Real.sqrt (ε / (2 * K)) := ha.trans_le (min_le_right _ _)
    calc ‖a - a₀‖ ^ 2 < Real.sqrt (ε / (2 * K)) ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      _ = ε / (2 * K) := Real.sq_sqrt (by positivity)
  have hK_bd : C₁ * (1 + δ⁻¹) * ‖a - a₀‖ ^ 2 < ε / 2 := by
    have hle : C₁ * (1 + δ⁻¹) ≤ K := by dsimp only [K]; linarith
    calc C₁ * (1 + δ⁻¹) * ‖a - a₀‖ ^ 2 ≤ K * ‖a - a₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left ha_sq hK
      _ = ε / 2 := by field_simp [hK.ne']
  have hW_a_le_M₀ : magDirichletGroundEnergyCont U n_e lam e a ≤ M₀ := by
    have h1 := magDirichletGroundEnergyCont_perturb_le hU_open hU_ne hU_sub hlam e one_pos a₀ a
    have hsq1 : ‖a - a₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a - a₀)]
    have hC_le : (lam / 2) * (1 + (1 : ℝ)⁻¹) * e ^ 2 * ‖a - a₀‖ ^ 2 ≤ 2 * C₁ := by
      have : (lam / 2) * (1 + (1 : ℝ)⁻¹) * e ^ 2 = 2 * C₁ := by dsimp only [C₁]; ring
      rw [this]; nlinarith
    dsimp only [M₀]; linarith
  have hW_a0_le_M₀ : magDirichletGroundEnergyCont U n_e lam e a₀ ≤ M₀ := by
    have := magDirichletGroundEnergyCont_nonneg (U := U) (n_e := n_e) hlam e a₀
    dsimp only [M₀]; linarith
  have hup := magDirichletGroundEnergyCont_perturb_le hU_open hU_ne hU_sub hlam e hδ a₀ a
  have hlo := magDirichletGroundEnergyCont_perturb_le hU_open hU_ne hU_sub hlam e hδ a a₀
  rw [norm_sub_rev] at hlo
  have hC_eq : (lam / 2) * (1 + δ⁻¹) * e ^ 2 = C₁ * (1 + δ⁻¹) := by dsimp only [C₁]; ring
  rw [hC_eq] at hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : δ * magDirichletGroundEnergyCont U n_e lam e a ≤ δ * M₀ :=
      mul_le_mul_of_nonneg_left hW_a_le_M₀ hδ.le
    linarith
  · have h1 : δ * magDirichletGroundEnergyCont U n_e lam e a₀ ≤ δ * M₀ :=
      mul_le_mul_of_nonneg_left hW_a0_le_M₀ hδ.le
    linarith

/-- **Main Bridge Theorem (Scalar Q-space Block BO lower bound on `TorusPhotonSpace L`)**:
for any odd `L ≥ max 4 (max (m * s) (gramThresholdL s))`, any box `blockBox n₀ 0 m s`, and any
finite `(torusConj L)`-real Hilbert basis `b` of `TorusPhotonSpace L`,
`blockBOLowerConst m s ν lam e η N_b * ‖φ‖² ≤ dΓ(torusFreqOp L)(φ) + ∫ E_el(blockBox n₀ 0 m s; A^L_q) |φ(q)|² dγ`
for ALL `φ : Lp ℂ 2 (qMeasure ι)`. -/
theorem torusQSpace_blockBO_scalar_lower
    {L m s ν : ℕ} (hL : Odd L) (hL4 : 4 ≤ L) (hm : 0 < m) (hs : 1 ≤ s) (hnbL : m * s ≤ L)
    (hLG : gramThresholdL s ≤ L) (hν : 1 ≤ ν) (n₀ : Fin 3 → ℤ)
    {lam e η N_b : ℝ} (hlam : 0 < lam) (he : 0 < e) (hη0 : 0 < η) (hη1 : η < 1) (hNb : 0 < N_b)
    (hF : NeumannLowerBoundCond L s ν η e (N_b / ((ν : ℝ) ^ 2 * e ^ 2))
      (2 * Cw * (1 - η) * lam * e ^ 2 / (s : ℝ) ^ 3) halfVec)
    {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (hb : ∀ i, (torusConj L).toEquiv (b i) = b i)
    (φ : Lp ℂ 2 (qMeasure ι)) :
    ENNReal.ofReal (blockBOLowerConst m s ν lam e η N_b) * ENNReal.ofReal (‖φ‖ ^ 2) ≤
      dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) φ +
        ∫⁻ q : QSpace ι,
          ENNReal.ofReal (magDirichletGroundEnergy (blockBox n₀ 0 m s) lam e
            (torusClassicalFieldVec L b q) * ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
  set U := blockBox n₀ 0 m s
  have hU_open : IsOpen U := isOpen_blockBox n₀ 0 m s
  have hms_pos : (0 : ℝ) < ((m * s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos hm (by omega : 0 < s))
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 fun i : Fin 3 => (n₀ i : ℝ) + ((m * s : ℕ) : ℝ) / 2, fun i => ?_⟩
    change (n₀ i : ℝ) + (0 : Vec3) i < (n₀ i : ℝ) + ((m * s : ℕ) : ℝ) / 2 ∧
      (n₀ i : ℝ) + ((m * s : ℕ) : ℝ) / 2 < (n₀ i : ℝ) + (0 : Vec3) i + ((m * s : ℕ) : ℝ)
    simp only [PiLp.zero_apply, add_zero]
    exact ⟨by linarith, by linarith⟩
  -- Choose `n_e` large enough so `U ⊆ closedCenteredCube n_e`.
  set Rbox : ℝ := max |(n₀ 0 : ℝ)| (max |(n₀ 1 : ℝ)| |(n₀ 2 : ℝ)|) + ((m * s : ℕ) : ℝ) + 1
  set n_e : ℝ := 2 * Rbox
  have hU_sub : U ⊆ closedCenteredCube n_e := fun x hx i => by
    have hxi := hx i
    simp only [PiLp.zero_apply, add_zero] at hxi
    have hni : |(n₀ i : ℝ)| ≤ max |(n₀ 0 : ℝ)| (max |(n₀ 1 : ℝ)| |(n₀ 2 : ℝ)|) := by
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    rw [abs_le] at hni
    have hdiv : n_e / 2 = Rbox := by dsimp only [n_e]; ring
    rw [hdiv, abs_le]
    rw [Set.mem_Ioo] at hxi
    constructor <;> dsimp only [Rbox] <;> linarith
  have hW_phys : ∀ q : EuclideanSpace ℝ (SincIdx L),
      magDirichletGroundEnergyCont U n_e lam e (torusPhysFieldCont L n_e halfVec q.ofLp) =
        electronGroundEnergy U lam e L halfVec q := fun q => by
    rw [magDirichletGroundEnergyCont_eq_of_subset hU_open.measurableSet hU_sub lam e _
      (torusPhysFieldVecReal L halfVec q.ofLp) (fun _ => rfl),
      magDirichletGroundEnergy_torusPhysField_eq]
  have hW_class : ∀ q : QSpace ι,
      magDirichletGroundEnergyCont U n_e lam e (torusClassicalFieldCont L n_e b q) =
        magDirichletGroundEnergy U lam e (torusClassicalFieldVec L b q) := fun q =>
    magDirichletGroundEnergyCont_eq_of_subset hU_open.measurableSet hU_sub lam e _
      (torusClassicalFieldVec L b q) (fun _ => rfl)
  obtain ⟨A, B, hA0, hB0, hAB⟩ := electronGroundEnergy_quad_bound hU_open hU_ne hlam.le e L halfVec
  have hres := torusQSpace_lower_of_schrodinger_lower hL (n_e := n_e)
    (W := magDirichletGroundEnergyCont U n_e lam e)
    (fun a => magDirichletGroundEnergyCont_nonneg hlam.le e a)
    (continuous_magDirichletGroundEnergyCont hU_open hU_ne hU_sub hlam.le e)
    hA0 hB0
    (fun q => by rw [hW_phys q]; exact hAB q)
    (E0 := blockBOLowerConst m s ν lam e η N_b)
    (fun Ψ hcd hcs hint => by
      simp_rw [hW_phys] at hint ⊢
      exact paperI_corollary_6_10_blockBO hL hL4 hm hs hnbL hLG hν n₀ hlam he hη0 hη1 hNb hF
        hcd hcs hint)
    b hb φ
  simp_rw [hW_class] at hres
  exact hres

end TorusTransfer

end PauliFierzUV.PaperI
