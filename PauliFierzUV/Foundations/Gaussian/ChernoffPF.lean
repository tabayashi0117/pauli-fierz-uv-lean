import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import PauliFierzUV.Foundations.Operators.Convergence

/-!
# Symmetric Chernoff–Trotter Semigroup for Fiber Hamiltonians

This module constructs the symmetric Chernoff–Trotter approximation `F_P(τ)` for general
minimal-coupling fiber Hamiltonians
```
  H(P) = (c / 2) ∑_μ (P_μ - P_{f,μ} - e Φ(u_μ))² + dΓ(ω)
```
on `FockSpace ℌ`, using only finite-dimensional Gaussian Bochner integrals over `Fin d → ℝ`
and elementary Fock-space Weyl / second-quantization identities (zero Brownian motion and
zero stochastic integrals).

## Main definitions and results
- `stdGaussPi d`: the standard Gaussian probability measure on `Fin d → ℝ`.
- `norm_expVec_taylor1_le` and `norm_expVec_taylor2_le`: 1st- and 2nd-order Taylor estimates
  for `expVec` using the exact Fock inner-product and CCR identities.
- `expNegSemigroup_dGamma_eq_secondQuantContraction`:
  `expNegSemigroup (dGamma T) t = secondQuantContraction (expNegSemigroup T t)`.
- `hasCore_expVec_of_hasCore_finiteParticleCore`: power-series + polarization upgrade from a
  finite-particle core `finiteParticleCore V` to the exponential-vector core
  `span { expVec h | h ∈ V }`.
- `ChernoffFiberData`, `chernoffKernel`, `chernoffQOp`, `chernoffStep`: the self-adjoint
  contraction approximant `F_P(τ) = Γ(e^{-(τ/2)ω}) Q_τ(P) Γ(e^{-(τ/2)ω})`.
- `tendsto_chernoffStep_deriv_expVec` and `tendsto_chernoff_fiber`: convergence
  `F_P(t / n)^n ψ → expNegSemigroup H_P t ψ` via `chernoff_product_formula`.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace ENNReal NNReal
open MeasureTheory Filter Topology ProbabilityTheory
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.Gaussian

/-! ### Section 1: Standard `d`-dimensional Gaussian measure `stdGaussPi d` -/

/-- Standard Gaussian product probability measure on `Fin d → ℝ`. -/
def stdGaussPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1

instance instIsProbabilityMeasure_stdGaussPi (d : ℕ) :
    IsProbabilityMeasure (stdGaussPi d) := by
  dsimp [stdGaussPi]
  infer_instance

/-- Flipping a single coordinate `μ` preserves `stdGaussPi d`. -/
lemma stdGaussPi_map_flipCoord (d : ℕ) (μ : Fin d) :
    (stdGaussPi d).map (fun w : Fin d → ℝ => fun i => if i = μ then -w i else w i) =
      stdGaussPi d := by
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    (f := fun i (x : ℝ) => if i = μ then -x else x)
    (hf := fun i => by
      by_cases hi : i = μ
      · simp only [hi, ↓reduceIte]; exact measurable_neg.aemeasurable
      · simp only [hi, ↓reduceIte]; exact measurable_id.aemeasurable)
  change (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1).map
      (fun w i => if i = μ then -w i else w i) =
    Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1
  rw [hmap]
  congr 1; funext i
  by_cases hi : i = μ
  · simp only [hi, ↓reduceIte]
    simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  · simp only [hi, ↓reduceIte, Measure.map_id']

/-- Negation `w ↦ -w` preserves `stdGaussPi d`. -/
lemma stdGaussPi_map_neg (d : ℕ) :
    (stdGaussPi d).map (fun w : Fin d → ℝ => -w) = stdGaussPi d := by
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    (f := fun (_ : Fin d) (x : ℝ) => -x)
    (hf := fun _ => measurable_neg.aemeasurable)
  have hneg : (fun w : Fin d → ℝ => -w) = (fun w i => -w i) := rfl
  change (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1).map (fun w => -w) =
    Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1
  rw [hneg, hmap]
  congr 1; funext _
  simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))

lemma integral_stdGaussPi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (f : (Fin d → ℝ) → E) :
    ∫ w, f (-w) ∂(stdGaussPi d) = ∫ w, f w ∂(stdGaussPi d) := by
  have hmp : MeasurePreserving (fun w : Fin d → ℝ => -w) (stdGaussPi d) (stdGaussPi d) :=
    ⟨measurable_neg, stdGaussPi_map_neg d⟩
  exact hmp.integral_comp (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding f

lemma integrable_coord_pow_stdGaussPi (d : ℕ) (μ : Fin d) (k : ℕ) :
    Integrable (fun w : Fin d → ℝ => |w μ| ^ k) (stdGaussPi d) := by
  have hmp : MeasurePreserving (Function.eval μ) (stdGaussPi d)
      (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_eval (μ := fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) μ
  have h1d : Integrable (fun x : ℝ => |x| ^ k) (ProbabilityTheory.gaussianReal 0 1) := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hmem : MemLp id (k : ℝ≥0) (ProbabilityTheory.gaussianReal 0 1) :=
        ProbabilityTheory.memLp_id_gaussianReal (k : ℝ≥0)
      have hint := hmem.integrable_norm_rpow (by exact_mod_cast hk) (by simp)
      refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
      simp [Real.norm_eq_abs, Real.rpow_natCast]
  have hmap : Integrable (fun x : ℝ => |x| ^ k) ((stdGaussPi d).map (Function.eval μ)) := by
    rwa [hmp.map_eq]
  exact (integrable_map_measure hmap.aestronglyMeasurable hmp.measurable.aemeasurable).mp hmap

lemma integrable_norm_pow_stdGaussPi (d : ℕ) (k : ℕ) :
    Integrable (fun w : Fin d → ℝ => ‖w‖ ^ k) (stdGaussPi d) := by
  have hsum : Integrable (fun w : Fin d → ℝ => ∑ μ : Fin d, |w μ| ^ k) (stdGaussPi d) :=
    integrable_finsetSum _ fun μ _ => integrable_coord_pow_stdGaussPi d μ k
  refine (hsum.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k)]
  change ‖w‖ ^ k ≤ (∑ μ : Fin d, |w μ| ^ k) + 1
  by_cases hd : Nonempty (Fin d)
  · have hle : ‖w‖ ^ k ≤ ∑ μ : Fin d, |w μ| ^ k := by
      rw [Pi.norm_def]
      obtain ⟨μ₀, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun μ : Fin d => ‖w μ‖₊)
      rw [hmax, coe_nnnorm, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun μ _ => pow_nonneg (abs_nonneg (w μ)) k) (Finset.mem_univ μ₀)
    linarith
  · have hw : w = 0 := by ext i; exact (hd ⟨i⟩).elim
    rw [hw, norm_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [zero_pow hk.ne']
      have hnn : (0 : ℝ) ≤ ∑ μ : Fin d, |(0 : Fin d → ℝ) μ| ^ k :=
        Finset.sum_nonneg fun μ _ => pow_nonneg (abs_nonneg _) k
      linarith

lemma integral_coord_sq_stdGaussPi (d : ℕ) (μ : Fin d) :
    ∫ w, w μ * w μ ∂(stdGaussPi d) = 1 := by
  have hmp : MeasurePreserving (Function.eval μ) (stdGaussPi d)
      (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_eval (μ := fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) μ
  have hcomp : ∫ w, w μ * w μ ∂(stdGaussPi d) =
      ∫ x, x * x ∂(ProbabilityTheory.gaussianReal 0 1) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [hcomp]
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hmean := ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hmem : MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  rw [ProbabilityTheory.variance_eq_sub hmem, hmean] at hvar
  simpa [sq] using hvar

lemma integral_coord_mul_stdGaussPi (d : ℕ) (μ ν : Fin d) :
    ∫ w, w μ * w ν ∂(stdGaussPi d) = if μ = ν then 1 else 0 := by
  by_cases hμν : μ = ν
  · subst hμν; simp [integral_coord_sq_stdGaussPi]
  · simp only [hμν, ↓reduceIte]
    let flip : (Fin d → ℝ) → (Fin d → ℝ) := fun w i => if i = μ then -w i else w i
    have hflip_inv : Function.Involutive flip := fun w => by
      ext i; dsimp [flip]; split_ifs <;> simp
    have hmeas_flip : Measurable flip :=
      measurable_pi_iff.mpr fun i => by
        by_cases hi : i = μ
        · subst hi; simp only [flip, ↓reduceIte]; exact measurable_neg.comp (measurable_pi_apply i)
        · simp only [flip, hi, ↓reduceIte]; exact measurable_pi_apply i
    let eFlip : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
      { toEquiv := hflip_inv.toPerm
        measurable_toFun := hmeas_flip
        measurable_invFun := hmeas_flip }
    have hmp : MeasurePreserving flip (stdGaussPi d) (stdGaussPi d) :=
      ⟨hmeas_flip, stdGaussPi_map_flipCoord d μ⟩
    have hneg : ∫ w, w μ * w ν ∂(stdGaussPi d) = -∫ w, w μ * w ν ∂(stdGaussPi d) := by
      have h1 := hmp.integral_comp eFlip.measurableEmbedding (fun w : Fin d → ℝ => w μ * w ν)
      have h2 : ∀ w : Fin d → ℝ, (flip w) μ * (flip w) ν = -(w μ * w ν) := fun w => by
        dsimp [flip]
        simp only [↓reduceIte, Ne.symm hμν, neg_mul]
      simp_rw [h2, integral_neg] at h1
      exact h1.symm
    linarith

/-! ### Section 2: Complex exponential Taylor bound, `expVec` Taylor calculus, and `dΓ` semigroup -/

/-- Global complex exponential Taylor remainder bound (valid for all `x : ℂ` and `n : ℕ`):
`‖exp x - ∑_{m < n} x^m / m!‖ ≤ (‖x‖^n / n!) * exp ‖x‖`. -/
lemma norm_exp_sub_sum_le (x : ℂ) (n : ℕ) :
    ‖Complex.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℂ)‖ ≤
      ‖x‖ ^ n / (n.factorial : ℝ) * Real.exp ‖x‖ := by
  have hhas : HasSum (fun m : ℕ => x ^ m / (m.factorial : ℂ)) (Complex.exp x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have htail : HasSum (fun k : ℕ => x ^ (k + n) / ((k + n).factorial : ℂ))
      (Complex.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℂ)) :=
    (hasSum_nat_add_iff' n).mpr hhas
  have hreal : HasSum (fun k : ℕ => (‖x‖ ^ n / (n.factorial : ℝ)) * (‖x‖ ^ k / (k.factorial : ℝ)))
      (‖x‖ ^ n / (n.factorial : ℝ) * Real.exp ‖x‖) := by
    have hre : HasSum (fun k : ℕ => ‖x‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖x‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
    exact hre.mul_left _
  rw [← htail.tsum_eq]
  have hterm_le : ∀ k : ℕ, ‖x ^ (k + n) / ((k + n).factorial : ℂ)‖ ≤
      (‖x‖ ^ n / (n.factorial : ℝ)) * (‖x‖ ^ k / (k.factorial : ℝ)) := fun k => by
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_add, mul_comm (‖x‖ ^ k),
      ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hfac : n.factorial * k.factorial ≤ (k + n).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n k)
      rw [Nat.add_sub_cancel] at h1
      have hpos : 1 ≤ (k + n).choose n := Nat.choose_pos (Nat.le_add_left n k)
      calc n.factorial * k.factorial
          ≤ (k + n).choose n * (n.factorial * k.factorial) := Nat.le_mul_of_pos_left _ hpos
        _ = (k + n).factorial := by rw [← mul_assoc]; exact h1
    exact_mod_cast hfac
  have hnorm_sum : Summable (fun k : ℕ => ‖x ^ (k + n) / ((k + n).factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hreal.summable
  calc ‖∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖x ^ (k + n) / ((k + n).factorial : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (‖x‖ ^ n / (n.factorial : ℝ)) * (‖x‖ ^ k / (k.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm_le hreal.summable
    _ = ‖x‖ ^ n / (n.factorial : ℝ) * Real.exp ‖x‖ := hreal.tsum_eq

section FockExpVecCalculus

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Shorthand `a*(v) Exp(h)`. -/
def createExpVec (v h : ℌ) : FockSpace ℌ :=
  create v ⟨expVec h, expVec_mem_createDomain v h⟩

lemma createExpVec_zero_left (h : ℌ) : createExpVec (0 : ℌ) h = 0 := by
  apply lp.ext; funext n
  cases n with
  | zero => rfl
  | succ m =>
    change createSector m 0 (expVec h m) = 0
    have h0 : createSector m (0 : ℌ) = 0 := by
      have hsm := createSector_smul m (0 : ℂ) (0 : ℌ)
      simpa using hsm
    simp [h0]

lemma createExpVec_add_left (v₁ v₂ h : ℌ) :
    createExpVec (v₁ + v₂) h = createExpVec v₁ h + createExpVec v₂ h := by
  apply lp.ext; funext n
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) = 0 + 0; simp
  | succ m =>
    change createSector m (v₁ + v₂) (expVec h m) =
      createSector m v₁ (expVec h m) + createSector m v₂ (expVec h m)
    rw [createSector_add]; rfl

lemma createExpVec_smul_left (c : ℂ) (v h : ℌ) :
    createExpVec (c • v) h = c • createExpVec v h := by
  apply lp.ext; funext n
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) = c • 0; simp
  | succ m =>
    change createSector m (c • v) (expVec h m) = c • createSector m v (expVec h m)
    rw [createSector_smul]; rfl

lemma createExpVec_real_smul_left (t : ℝ) (v h : ℌ) :
    createExpVec (t • v) h = t • createExpVec v h := by
  have h1 : t • v = (t : ℂ) • v := by
    rw [← algebraMap_smul ℂ t v]; rfl
  have h2 : t • createExpVec v h = (t : ℂ) • createExpVec v h := by
    rw [← algebraMap_smul ℂ t (createExpVec v h)]; rfl
  rw [h1, h2, createExpVec_smul_left]

lemma createExpVec_neg_left (v h : ℌ) :
    createExpVec (-v) h = -createExpVec v h := by
  rw [← neg_one_smul ℂ v, createExpVec_smul_left, neg_one_smul]

lemma createExpVec_sub_left (v₁ v₂ h : ℌ) :
    createExpVec (v₁ - v₂) h = createExpVec v₁ h - createExpVec v₂ h := by
  rw [sub_eq_add_neg, createExpVec_add_left, createExpVec_neg_left, ← sub_eq_add_neg]

lemma createExpVec_sum_left {ι : Type*} (s : Finset ι) (v : ι → ℌ) (h : ℌ) :
    createExpVec (∑ i ∈ s, v i) h = ∑ i ∈ s, createExpVec (v i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [createExpVec_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, createExpVec_add_left, ih, Finset.sum_insert ha]

/-- `a*(v) Exp(h)` lies in `numFormDomain ℌ`, hence in every `createDomain u`. -/
lemma createExpVec_mem_numFormDomain (v h : ℌ) :
    createExpVec v h ∈ numFormDomain ℌ := by
  rw [mem_numFormDomain_iff]
  have hsum_exp : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2 * ‖v‖ ^ 2) *
      ((‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ))) := by
    have hpow2 : Summable (fun m : ℕ => (4 * ‖v‖ ^ 2) * ((2 * ‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ))) :=
      (Real.summable_pow_div_factorial (2 * ‖h‖ ^ 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hpow2
    have hm2 : ((m + 1 : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ m := by
      have hind : ∀ n : ℕ, (n + 1 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ k ih =>
          rcases k with _ | _ | k'
          · norm_num
          · norm_num
          · have h1 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
            have h2k : (2 : ℝ) ^ (k' + 3) = 2 * (2 : ℝ) ^ (k' + 2) := by
              rw [pow_succ]; ring
            push_cast at ih ⊢
            rw [h2k]
            nlinarith
      exact hind m
    have hnn : 0 ≤ (‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ) := by positivity
    have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    have hmul : (m + 1 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 * (2 : ℝ) ^ m := by nlinarith
    calc ((m + 1 : ℝ) ^ 2 * ‖v‖ ^ 2) * ((‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ))
        ≤ (4 * ‖v‖ ^ 2 * (2 : ℝ) ^ m) * ((‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul hnn
      _ = (4 * ‖v‖ ^ 2) * ((2 * ‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
          rw [mul_pow]; ring
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hsum_exp
  have hcr : ‖createExpVec v h (m + 1)‖ ≤ Real.sqrt (m + 1 : ℝ) * ‖v‖ * ‖expVec h m‖ := by
    change ‖createSector m v (expVec h m)‖ ≤ _
    calc ‖createSector m v (expVec h m)‖
        ≤ ‖createSector m v‖ * ‖expVec h m‖ := (createSector m v).le_opNorm _
      _ ≤ (Real.sqrt (m + 1 : ℝ) * ‖v‖) * ‖expVec h m‖ :=
          mul_le_mul_of_nonneg_right (norm_createSector_le m v) (norm_nonneg _)
  have hexp_n : ‖expVec h m‖ ^ 2 = (‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ) := by
    rw [expVec_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), SymHilbert.norm_symPow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm m 2, pow_mul, div_eq_inv_mul]
  have hsq : ‖createExpVec v h (m + 1)‖ ^ 2 ≤ (m + 1 : ℝ) * ‖v‖ ^ 2 * ‖expVec h m‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hcr 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  rw [hexp_n] at hsq
  push_cast
  calc ((m : ℝ) + 1) * ‖createExpVec v h (m + 1)‖ ^ 2
      ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * ‖v‖ ^ 2 * ((‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((m : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 * ((‖h‖ ^ 2) ^ m / (Nat.factorial m : ℝ)) := by ring

lemma createExpVec_mem_createDomain (u v h : ℌ) :
    createExpVec v h ∈ createDomain u :=
  numFormDomain_le_createDomain u (createExpVec_mem_numFormDomain v h)

/-- Shorthand `a*(u) a*(v) Exp(h)`. -/
def create2ExpVec (u v h : ℌ) : FockSpace ℌ :=
  create u ⟨createExpVec v h, createExpVec_mem_createDomain u v h⟩

lemma create2ExpVec_add_left (u₁ u₂ v h : ℌ) :
    create2ExpVec (u₁ + u₂) v h = create2ExpVec u₁ v h + create2ExpVec u₂ v h := by
  apply lp.ext; funext n
  cases n with
  | zero => change (0 : SymHilbert 0 ℌ) = 0 + 0; simp
  | succ m =>
    change createSector m (u₁ + u₂) (createExpVec v h m) =
      createSector m u₁ (createExpVec v h m) + createSector m u₂ (createExpVec v h m)
    rw [createSector_add]; rfl

lemma create2ExpVec_smul_left (c : ℂ) (u v h : ℌ) :
    create2ExpVec (c • u) v h = c • create2ExpVec u v h := by
  apply lp.ext; funext n
  cases n with
  | zero => change (0 : SymHilbert 0 ℌ) = c • 0; simp
  | succ m =>
    change createSector m (c • u) (createExpVec v h m) = c • createSector m u (createExpVec v h m)
    rw [createSector_smul]; rfl

lemma create2ExpVec_add_right (u v₁ v₂ h : ℌ) :
    create2ExpVec u (v₁ + v₂) h = create2ExpVec u v₁ h + create2ExpVec u v₂ h := by
  have h1 : (⟨createExpVec (v₁ + v₂) h, createExpVec_mem_createDomain u (v₁ + v₂) h⟩ :
      (create u).domain) =
      ⟨createExpVec v₁ h, createExpVec_mem_createDomain u v₁ h⟩ +
      ⟨createExpVec v₂ h, createExpVec_mem_createDomain u v₂ h⟩ := by
    ext : 1; exact createExpVec_add_left v₁ v₂ h
  change create u _ = create u _ + create u _
  rw [h1, (create u).map_add]

lemma create2ExpVec_smul_right (c : ℂ) (u v h : ℌ) :
    create2ExpVec u (c • v) h = c • create2ExpVec u v h := by
  have h1 : (⟨createExpVec (c • v) h, createExpVec_mem_createDomain u (c • v) h⟩ :
      (create u).domain) =
      c • ⟨createExpVec v h, createExpVec_mem_createDomain u v h⟩ := by
    ext : 1; exact createExpVec_smul_left c v h
  change create u _ = c • create u _
  rw [h1, (create u).map_smul]

lemma create2ExpVec_zero_left (v h : ℌ) : create2ExpVec (0 : ℌ) v h = 0 := by
  have h1 := create2ExpVec_smul_left (0 : ℂ) v v h
  simpa using h1

lemma create2ExpVec_zero_right (u h : ℌ) : create2ExpVec u (0 : ℌ) h = 0 := by
  have h1 := create2ExpVec_smul_right (0 : ℂ) u u h
  simpa using h1

/-- Exact CCR on `Exp(h)`: `a(f) a*(v) Exp(h) = ⟪f, v⟫ • Exp(h) + ⟪f, h⟫ • a*(v) Exp(h)`. -/
lemma annihilate_createExpVec (f v h : ℌ) :
    annihilate f ⟨createExpVec v h, createExpVec_mem_createDomain f v h⟩ =
      ⟪f, v⟫_ℂ • expVec h + ⟪f, h⟫_ℂ • createExpVec v h := by
  apply lp.ext; funext n
  cases n with
  | zero =>
    change annihilateSector 0 f (createSector 0 v (expVec h 0)) =
      ⟪f, v⟫_ℂ • expVec h 0 + ⟪f, h⟫_ℂ • (0 : SymHilbert 0 ℌ)
    have hccr := congrArg (fun T => T (expVec h 0)) (sector_ccr_zero f v)
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hccr
    rw [hccr, smul_zero, add_zero]
  | succ m =>
    change annihilateSector (m + 1) f (createSector (m + 1) v (expVec h (m + 1))) =
      ⟪f, v⟫_ℂ • expVec h (m + 1) + ⟪f, h⟫_ℂ • createSector m v (expVec h m)
    have hccr := congrArg (fun T => T (expVec h (m + 1))) (sector_ccr_succ m f v)
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply] at hccr
    have hEq := eq_add_of_sub_eq' hccr
    have hann : annihilateSector m f (expVec h (m + 1)) = ⟪f, h⟫_ℂ • expVec h m :=
      congrArg (fun ψ : FockSpace ℌ => ψ m) (annihilate_expVec f h)
    rw [hEq, hann, map_smul]
    exact add_comm _ _

lemma inner_expVec_createExpVec (x v y : ℌ) :
    ⟪expVec x, createExpVec v y⟫_ℂ = ⟪x, v⟫_ℂ * Complex.exp ⟪x, y⟫_ℂ := by
  rw [← inner_conj_symm]
  have hadj : ⟪createExpVec v y, expVec x⟫_ℂ =
      ⟪expVec y, annihilate v ⟨expVec x, expVec_mem_createDomain v x⟩⟫_ℂ :=
    inner_create_eq_inner_annihilate v
      ⟨expVec y, expVec_mem_createDomain v y⟩ ⟨expVec x, expVec_mem_createDomain v x⟩
  rw [hadj, annihilate_expVec, inner_smul_right, inner_expVec, map_mul, inner_conj_symm,
    ← Complex.exp_conj, inner_conj_symm]

lemma inner_createExpVec_createExpVec (u x v y : ℌ) :
    ⟪createExpVec u x, createExpVec v y⟫_ℂ =
      (⟪u, v⟫_ℂ + ⟪x, v⟫_ℂ * ⟪u, y⟫_ℂ) * Complex.exp ⟪x, y⟫_ℂ := by
  have hadj : ⟪createExpVec u x, createExpVec v y⟫_ℂ =
      ⟪expVec x, annihilate u ⟨createExpVec v y, createExpVec_mem_createDomain u v y⟩⟫_ℂ :=
    inner_create_eq_inner_annihilate u
      ⟨expVec x, expVec_mem_createDomain u x⟩
      ⟨createExpVec v y, createExpVec_mem_createDomain u v y⟩
  rw [hadj, annihilate_createExpVec, inner_add_right, inner_smul_right, inner_smul_right,
    inner_expVec, inner_expVec_createExpVec]
  ring

lemma norm_createExpVec_sq (v h : ℌ) :
    ‖createExpVec v h‖ ^ 2 = (‖v‖ ^ 2 + ‖⟪h, v⟫_ℂ‖ ^ 2) * Real.exp (‖h‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_createExpVec_createExpVec]
  have h1 : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have h2 : ⟪h, v⟫_ℂ * ⟪v, h⟫_ℂ = ((‖⟪h, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm h v, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.norm_conj]
  have h3 : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [h1, h2, h3, ← Complex.ofReal_add, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    RCLike.re_to_complex, Complex.ofReal_re]

lemma norm_createExpVec_le (v h : ℌ) :
    ‖createExpVec v h‖ ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖v‖ := by
  have hsq := norm_createExpVec_sq v h
  have hcs : ‖⟪h, v⟫_ℂ‖ ≤ ‖h‖ * ‖v‖ := norm_inner_le_norm h v
  have hbd : ‖createExpVec v h‖ ^ 2 ≤ ((1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖v‖) ^ 2 := by
    rw [hsq, mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (‖h‖ ^ 2 / 2) = ‖h‖ ^ 2 := by ring
    rw [h2]
    have hcs2 : ‖⟪h, v⟫_ℂ‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖v‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      rwa [mul_pow] at this
    have hexp : 0 ≤ Real.exp (‖h‖ ^ 2) := (Real.exp_pos _).le
    have h1 : ‖v‖ ^ 2 + ‖⟪h, v⟫_ℂ‖ ^ 2 ≤ (1 + ‖h‖) ^ 2 * ‖v‖ ^ 2 := by
      have hhn : 0 ≤ ‖h‖ := norm_nonneg h
      have hvn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
      nlinarith
    calc (‖v‖ ^ 2 + ‖⟪h, v⟫_ℂ‖ ^ 2) * Real.exp (‖h‖ ^ 2)
        ≤ ((1 + ‖h‖) ^ 2 * ‖v‖ ^ 2) * Real.exp (‖h‖ ^ 2) := mul_le_mul_of_nonneg_right h1 hexp
      _ = (1 + ‖h‖) ^ 2 * Real.exp (‖h‖ ^ 2) * ‖v‖ ^ 2 := by ring
  have hrhs_nn : 0 ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (createExpVec v h)]

/-- Lipschitz-type bound on `expVec (h + δ) - expVec h`. -/
lemma norm_expVec_sub_le (h δ : ℌ) :
    ‖expVec (h + δ) - expVec h‖ ≤
      (2 * ‖h‖ + ‖δ‖ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ := by
  have hsq : ‖expVec (h + δ) - expVec h‖ ^ 2 =
      Real.exp (‖h‖ ^ 2) * (Real.exp (2 * (⟪h, δ⟫_ℂ).re + ‖δ‖ ^ 2) -
        2 * (Complex.exp ⟪h, δ⟫_ℂ).re + 1) := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_expVec, norm_expVec, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hre : ⟪expVec (h + δ), expVec h⟫_ℂ = Complex.exp (((‖h‖ ^ 2 : ℝ) : ℂ) + ⟪δ, h⟫_ℂ) := by
      rw [inner_expVec, inner_add_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    have hre2 : (Complex.exp (((‖h‖ ^ 2 : ℝ) : ℂ) + ⟪δ, h⟫_ℂ)).re =
        Real.exp (‖h‖ ^ 2) * (Complex.exp ⟪h, δ⟫_ℂ).re := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, ← inner_conj_symm h δ,
        Complex.exp_conj, Complex.conj_re]
    have hnorm_add : ‖h + δ‖ ^ 2 = ‖h‖ ^ 2 + 2 * (⟪h, δ⟫_ℂ).re + ‖δ‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ)]; simp only [RCLike.re_to_complex]
    have h2a : (2 : ℕ) * (‖h + δ‖ ^ 2 / 2) = ‖h‖ ^ 2 + (2 * (⟪h, δ⟫_ℂ).re + ‖δ‖ ^ 2) := by
      rw [hnorm_add]; ring
    have h2b : (2 : ℕ) * (‖h‖ ^ 2 / 2) = ‖h‖ ^ 2 := by ring
    rw [h2a, h2b, RCLike.re_to_complex, hre, hre2, Real.exp_add]
    ring
  set α : ℂ := ⟪h, δ⟫_ℂ
  set β : ℝ := ‖δ‖ ^ 2
  set γ : ℝ := 2 * α.re + β
  have hα : ‖α‖ ≤ ‖h‖ * ‖δ‖ := norm_inner_le_norm h δ
  have hαre : |α.re| ≤ ‖h‖ * ‖δ‖ := (Complex.abs_re_le_norm α).trans hα
  have hγ : |γ| ≤ (2 * ‖h‖ + ‖δ‖) * ‖δ‖ := by
    calc |γ| ≤ |2 * α.re| + |β| := abs_add_le _ _
      _ = 2 * |α.re| + ‖δ‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖δ‖)]
      _ ≤ 2 * (‖h‖ * ‖δ‖) + ‖δ‖ ^ 2 := by linarith
      _ = (2 * ‖h‖ + ‖δ‖) * ‖δ‖ := by ring
  have hγ2 : |Real.exp γ - 1 - γ| ≤ γ ^ 2 / 2 * Real.exp |γ| := by
    have hb := norm_exp_sub_sum_le (γ : ℂ) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      Complex.norm_real, Real.norm_eq_abs] at hb
    have hsub : Complex.exp (γ : ℂ) - (1 + (γ : ℂ)) = ((Real.exp γ - 1 - γ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hb
    exact hb
  have hα2 : ‖Complex.exp α - 1 - α‖ ≤ ‖α‖ ^ 2 / 2 * Real.exp ‖α‖ := by
    have hb := norm_exp_sub_sum_le α 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
    simpa [sub_sub] using hb
  have hid : Real.exp γ - 2 * (Complex.exp α).re + 1 =
      (Real.exp γ - 1 - γ) - 2 * (Complex.exp α - 1 - α).re + β := by
    simp only [Complex.sub_re, Complex.one_re, γ]; ring
  have hre_α2 : |(Complex.exp α - 1 - α).re| ≤ ‖α‖ ^ 2 / 2 * Real.exp ‖α‖ :=
    (Complex.abs_re_le_norm _).trans hα2
  have hexp_le1 : Real.exp |γ| ≤ Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_le2 : Real.exp ‖α‖ ≤ Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg h, norm_nonneg δ])
  have h1_le : (1 : ℝ) ≤ Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) :=
    Real.one_le_exp (by positivity)
  have hγ_sq : γ ^ 2 ≤ ((2 * ‖h‖ + ‖δ‖) * ‖δ‖) ^ 2 := by
    rw [← sq_abs γ]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hα_sq : ‖α‖ ^ 2 ≤ (‖h‖ * ‖δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
  have hmain : Real.exp γ - 2 * (Complex.exp α).re + 1 ≤
      (2 * ‖h‖ + ‖δ‖ + 1) ^ 2 * ‖δ‖ ^ 2 * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := by
    rw [hid]
    have hle1 : Real.exp γ - 1 - γ ≤ γ ^ 2 / 2 * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) :=
      (le_abs_self _).trans (hγ2.trans (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)))
    have hle2 : -2 * (Complex.exp α - 1 - α).re ≤
        ‖α‖ ^ 2 * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := by
      have hneg := neg_le_abs (Complex.exp α - 1 - α).re
      have hmul := mul_le_mul_of_nonneg_left hexp_le2 (by positivity : 0 ≤ ‖α‖ ^ 2 / 2)
      linarith
    have hle3 : β ≤ ‖δ‖ ^ 2 * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := by
      dsimp [β]; nlinarith [sq_nonneg ‖δ‖]
    have hexp_nn : 0 ≤ Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := (Real.exp_pos _).le
    have hcoef : γ ^ 2 / 2 + ‖α‖ ^ 2 + ‖δ‖ ^ 2 ≤ (2 * ‖h‖ + ‖δ‖ + 1) ^ 2 * ‖δ‖ ^ 2 := by
      have hhn : 0 ≤ ‖h‖ := norm_nonneg h
      have hδn : 0 ≤ ‖δ‖ := norm_nonneg δ
      have hδ2 : 0 ≤ ‖δ‖ ^ 2 := sq_nonneg _
      have h1 : γ ^ 2 / 2 + ‖α‖ ^ 2 + ‖δ‖ ^ 2 ≤
          ((2 * ‖h‖ + ‖δ‖) ^ 2 / 2 + ‖h‖ ^ 2 + 1) * ‖δ‖ ^ 2 := by
        rw [mul_pow] at hγ_sq hα_sq; linarith
      have h2 : (2 * ‖h‖ + ‖δ‖) ^ 2 / 2 + ‖h‖ ^ 2 + 1 ≤ (2 * ‖h‖ + ‖δ‖ + 1) ^ 2 := by
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hδ2)
    calc (Real.exp γ - 1 - γ) - 2 * (Complex.exp α - 1 - α).re + β
        ≤ (γ ^ 2 / 2 + ‖α‖ ^ 2 + ‖δ‖ ^ 2) * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := by linarith
      _ ≤ ((2 * ‖h‖ + ‖δ‖ + 1) ^ 2 * ‖δ‖ ^ 2) * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hexp_nn
  have hsq_le : ‖expVec (h + δ) - expVec h‖ ^ 2 ≤
      ((2 * ‖h‖ + ‖δ‖ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖) ^ 2 := by
    rw [hsq, mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) =
        ‖h‖ ^ 2 + (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := by ring
    conv_rhs => rw [h2, Real.exp_add]
    have hnn := (Real.exp_pos (‖h‖ ^ 2)).le
    have hstep := mul_le_mul_of_nonneg_left hmain hnn
    have hgoal : Real.exp (‖h‖ ^ 2) *
        ((2 * ‖h‖ + ‖δ‖ + 1) ^ 2 * ‖δ‖ ^ 2 * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2)) =
        (2 * ‖h‖ + ‖δ‖ + 1) ^ 2 * (Real.exp (‖h‖ ^ 2) * Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2)) *
          ‖δ‖ ^ 2 := by ring
    exact hstep.trans_eq hgoal
  have hrhs_nn : 0 ≤ (2 * ‖h‖ + ‖δ‖ + 1) *
      Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ := by positivity
  nlinarith [norm_nonneg (expVec (h + δ) - expVec h)]

/-- First-order Taylor remainder bound for `expVec`:
`‖expVec (h + δ) - expVec h - createExpVec δ h‖ ≤ C(‖h‖, ‖δ‖) * ‖δ‖²`. -/
lemma norm_expVec_taylor1_le (h δ : ℌ) :
    ‖expVec (h + δ) - expVec h - createExpVec δ h‖ ≤
      (2 * ‖h‖ + 2 * ‖δ‖ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ ^ 2 := by
  set α : ℂ := ⟪h, δ⟫_ℂ
  set β : ℝ := ‖δ‖ ^ 2
  set γ : ℝ := 2 * α.re + β
  have hsq : ‖expVec (h + δ) - expVec h - createExpVec δ h‖ ^ 2 =
      Real.exp (‖h‖ ^ 2) *
        (Real.exp γ - 2 * (Complex.exp α * (1 + conj α + (β : ℂ))).re +
          (1 + 2 * α.re + ‖α‖ ^ 2 + β)) := by
    set E := expVec (h + δ) - expVec h - createExpVec δ h
    have hexpand : ‖E‖ ^ 2 =
        ‖expVec (h + δ)‖ ^ 2 + ‖expVec h‖ ^ 2 + ‖createExpVec δ h‖ ^ 2 -
          2 * (⟪expVec (h + δ), expVec h⟫_ℂ).re -
          2 * (⟪expVec (h + δ), createExpVec δ h⟫_ℂ).re +
          2 * (⟪expVec h, createExpVec δ h⟫_ℂ).re := by
      dsimp [E]
      rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_sub_left, map_sub]
      simp only [RCLike.re_to_complex]
      ring
    rw [hexpand, norm_expVec, norm_expVec, norm_createExpVec_sq, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    have hnorm_add : ‖h + δ‖ ^ 2 = ‖h‖ ^ 2 + γ := by
      rw [norm_add_sq (𝕜 := ℂ)]; simp only [RCLike.re_to_complex]; dsimp [γ, α, β]; ring
    have h2a : (2 : ℕ) * (‖h + δ‖ ^ 2 / 2) = ‖h‖ ^ 2 + γ := by rw [hnorm_add]; ring
    have h2b : (2 : ℕ) * (‖h‖ ^ 2 / 2) = ‖h‖ ^ 2 := by ring
    have hip1 : (⟪expVec (h + δ), expVec h⟫_ℂ).re = Real.exp (‖h‖ ^ 2) * (Complex.exp α).re := by
      have h1 : ⟪expVec (h + δ), expVec h⟫_ℂ =
          Complex.exp (((‖h‖ ^ 2 : ℝ) : ℂ) + conj α) := by
        rw [inner_expVec, inner_add_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          ← inner_conj_symm δ h]; dsimp [α]; norm_cast
      rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_conj,
        Complex.conj_re]
    have hip2 : (⟪expVec (h + δ), createExpVec δ h⟫_ℂ).re =
        Real.exp (‖h‖ ^ 2) * (Complex.exp α * (conj α + (β : ℂ))).re := by
      have h1 : ⟪expVec (h + δ), createExpVec δ h⟫_ℂ =
          (α + (β : ℂ)) * (((Real.exp (‖h‖ ^ 2) : ℝ) : ℂ) * Complex.exp (conj α)) := by
        rw [inner_expVec_createExpVec, inner_add_left, inner_add_left,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp only [RCLike.ofReal_eq_complex_ofReal]
        have ha : ⟪h, δ⟫_ℂ + ((‖δ‖ : ℂ) ^ 2) = α + (β : ℂ) := by dsimp [α, β]; push_cast; rfl
        have hb : ((‖h‖ : ℂ) ^ 2) + ⟪δ, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) + conj α := by
          rw [← inner_conj_symm δ h]; dsimp [α]; push_cast; rfl
        rw [ha, hb, Complex.exp_add, Complex.ofReal_exp]
      rw [h1, ← mul_assoc, mul_comm (α + (β : ℂ)), mul_assoc, Complex.re_ofReal_mul]
      congr 1
      rw [← Complex.conj_re (Complex.exp α * (conj α + (β : ℂ))), map_mul, Complex.exp_conj,
        map_add, Complex.conj_conj, Complex.conj_ofReal, mul_comm]
    have hip3 : (⟪expVec h, createExpVec δ h⟫_ℂ).re = Real.exp (‖h‖ ^ 2) * α.re := by
      have h1 : ⟪expVec h, createExpVec δ h⟫_ℂ = ((Real.exp (‖h‖ ^ 2) : ℝ) : ℂ) * α := by
        rw [inner_expVec_createExpVec, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp only [RCLike.ofReal_eq_complex_ofReal]
        have hc : ((‖h‖ : ℂ) ^ 2) = ((‖h‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, ← Complex.ofReal_exp, mul_comm]
      rw [h1, Complex.re_ofReal_mul]
    rw [h2a, h2b, Real.exp_add, hip1, hip2, hip3]
    have hlin : (Complex.exp α * (1 + conj α + (β : ℂ))).re =
        (Complex.exp α).re + (Complex.exp α * (conj α + (β : ℂ))).re := by
      rw [show (1 : ℂ) + conj α + (β : ℂ) = 1 + (conj α + (β : ℂ)) by ring, mul_add, mul_one,
        Complex.add_re]
    rw [hlin]
    dsimp [α, β]
    ring
  set rγ : ℝ := Real.exp γ - 1 - γ - γ ^ 2 / 2 - γ ^ 3 / 6
  set rα : ℂ := Complex.exp α - 1 - α - α ^ 2 / 2 - α ^ 3 / 6
  have hrγ : |rγ| ≤ γ ^ 4 / 24 * Real.exp |γ| := by
    have hb := norm_exp_sub_sum_le (γ : ℂ) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      show Nat.factorial 3 = 6 by decide, show Nat.factorial 4 = 24 by decide,
      Complex.norm_real, Real.norm_eq_abs] at hb
    have hsub : Complex.exp (γ : ℂ) - (1 + (γ : ℂ) + (γ : ℂ) ^ 2 / 2 + (γ : ℂ) ^ 3 / 6) =
        (rγ : ℂ) := by
      rw [← Complex.ofReal_exp]; dsimp [rγ]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hb
    have hpow4 : |γ| ^ 4 = γ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rwa [hpow4] at hb
  have hrα : ‖rα‖ ≤ ‖α‖ ^ 4 / 24 * Real.exp ‖α‖ := by
    have hb := norm_exp_sub_sum_le α 4
    have hsum4 : ∑ m ∈ Finset.range 4, α ^ m / (m.factorial : ℂ) =
        1 + α + α ^ 2 / 2 + α ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hsum4, hf4] at hb
    have hsub : Complex.exp α - (1 + α + α ^ 2 / 2 + α ^ 3 / 6) = rα := by dsimp [rα]; ring
    rwa [hsub] at hb
  have hcancel :
      Real.exp γ - 2 * (Complex.exp α * (1 + conj α + (β : ℂ))).re +
        (1 + 2 * α.re + ‖α‖ ^ 2 + β) =
      rγ - 2 * (rα * (1 + conj α + (β : ℂ))).re +
        (β ^ 2 / 2 + α.re * β ^ 2 + β ^ 3 / 6 +
          (2 * α.re ^ 2 - (α ^ 2).re) * β - (α ^ 3 * (conj α + (β : ℂ))).re / 3) := by
    have heγ : Real.exp γ = 1 + γ + γ ^ 2 / 2 + γ ^ 3 / 6 + rγ := by dsimp [rγ]; ring
    have heα : Complex.exp α = 1 + α + α ^ 2 / 2 + α ^ 3 / 6 + rα := by dsimp [rα]; ring
    rw [heγ, heα]
    have hmul : (1 + α + α ^ 2 / 2 + α ^ 3 / 6 + rα) * (1 + conj α + (β : ℂ)) =
        (1 + α + α ^ 2 / 2 + α ^ 3 / 6) * (1 + conj α + (β : ℂ)) +
          rα * (1 + conj α + (β : ℂ)) := by ring
    rw [hmul, Complex.add_re]
    have hnorm2 : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have ha2re : (α ^ 2).re = α.re ^ 2 - α.im ^ 2 := by simp [pow_two, Complex.mul_re]
    have ha2im : (α ^ 2).im = 2 * α.re * α.im := by simp [pow_two, Complex.mul_im]; ring
    have ha3re : (α ^ 3).re = α.re ^ 3 - 3 * α.re * α.im ^ 2 := by
      rw [pow_succ, Complex.mul_re, ha2re, ha2im]; ring
    have ha2c_re : (α ^ 2 * conj α).re = α.re * (α.re ^ 2 + α.im ^ 2) := by
      rw [Complex.mul_re, ha2re, ha2im, Complex.conj_re, Complex.conj_im]; ring
    have hre_poly : ((1 + α + α ^ 2 / 2 + α ^ 3 / 6) * (1 + conj α + (β : ℂ))).re =
        1 + 2 * α.re + β + (α.re ^ 2 + α.im ^ 2) + α.re * β +
          (α.re ^ 2 - α.im ^ 2) / 2 + (α.re ^ 2 - α.im ^ 2) * β / 2 +
          α.re * (α.re ^ 2 + α.im ^ 2) / 2 +
          (α.re ^ 3 - 3 * α.re * α.im ^ 2) / 6 +
          (α ^ 3 * (conj α + (β : ℂ))).re / 6 := by
      have hsplit : (1 + α + α ^ 2 / 2 + α ^ 3 / 6) * (1 + conj α + (β : ℂ)) =
          1 + α + conj α + (β : ℂ) + α * conj α + α * (β : ℂ) +
            α ^ 2 / 2 + α ^ 2 * (β : ℂ) / 2 + (α ^ 2 * conj α) / 2 + α ^ 3 / 6 +
            (α ^ 3 * (conj α + (β : ℂ))) / 6 := by ring
      rw [hsplit]
      simp only [Complex.add_re, Complex.one_re, Complex.conj_re, Complex.ofReal_re,
        Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_im, Complex.conj_im,
        ha2re, ha2c_re, ha3re]
      ring
    rw [hre_poly, hnorm2, ha2re]
    dsimp [γ]
    ring
  have hα : ‖α‖ ≤ ‖h‖ * ‖δ‖ := norm_inner_le_norm h δ
  have hαre : |α.re| ≤ ‖h‖ * ‖δ‖ := (Complex.abs_re_le_norm α).trans hα
  have hγ : |γ| ≤ (2 * ‖h‖ + ‖δ‖) * ‖δ‖ := by
    calc |γ| ≤ |2 * α.re| + |β| := abs_add_le _ _
      _ = 2 * |α.re| + ‖δ‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖δ‖)]
      _ ≤ 2 * (‖h‖ * ‖δ‖) + ‖δ‖ ^ 2 := by linarith
      _ = (2 * ‖h‖ + ‖δ‖) * ‖δ‖ := by ring
  set E_exp : ℝ := Real.exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2)
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have h1_le_E : (1 : ℝ) ≤ E_exp := Real.one_le_exp (by positivity)
  have hexp_γ : Real.exp |γ| ≤ E_exp := Real.exp_le_exp.mpr (by linarith)
  have hexp_α : Real.exp ‖α‖ ≤ E_exp :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg h, norm_nonneg δ])
  set M : ℝ := 2 * ‖h‖ + 2 * ‖δ‖ + 2
  have hM_nn : 0 ≤ M := by positivity
  have hδ_nn : 0 ≤ ‖δ‖ := norm_nonneg δ
  have hh_nn : 0 ≤ ‖h‖ := norm_nonneg h
  have h1_αβ : 1 + ‖α‖ + β ≤ Real.exp (‖α‖ + β) := by
    have := Real.add_one_le_exp (‖α‖ + β); linarith
  have hprod_rα : 2 * |(rα * (1 + conj α + (β : ℂ))).re| ≤
      ‖α‖ ^ 4 / 12 * E_exp := by
    have hnorm1 : ‖(1 : ℂ) + conj α + (β : ℂ)‖ ≤ 1 + ‖α‖ + β := by
      calc ‖(1 : ℂ) + conj α + (β : ℂ)‖
          ≤ ‖(1 : ℂ) + conj α‖ + ‖(β : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(1 : ℂ)‖ + ‖conj α‖ + ‖(β : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ = 1 + ‖α‖ + β := by
            rw [norm_one, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hre_le : |(rα * (1 + conj α + (β : ℂ))).re| ≤ ‖rα‖ * (1 + ‖α‖ + β) :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _))
    have hexp_prod : Real.exp ‖α‖ * (1 + ‖α‖ + β) ≤ E_exp := by
      calc Real.exp ‖α‖ * (1 + ‖α‖ + β)
          ≤ Real.exp ‖α‖ * Real.exp (‖α‖ + β) := mul_le_mul_of_nonneg_left h1_αβ (Real.exp_pos _).le
        _ = Real.exp (2 * ‖α‖ + β) := by rw [← Real.exp_add]; ring_nf
        _ ≤ E_exp := Real.exp_le_exp.mpr (by dsimp [β]; linarith)
    have hstep1 : 2 * |(rα * (1 + conj α + (β : ℂ))).re| ≤
        2 * ((‖α‖ ^ 4 / 24 * Real.exp ‖α‖) * (1 + ‖α‖ + β)) :=
      mul_le_mul_of_nonneg_left
        (hre_le.trans (mul_le_mul_of_nonneg_right hrα (by positivity))) two_pos.le
    calc 2 * |(rα * (1 + conj α + (β : ℂ))).re|
        ≤ 2 * ((‖α‖ ^ 4 / 24 * Real.exp ‖α‖) * (1 + ‖α‖ + β)) := hstep1
      _ = ‖α‖ ^ 4 / 12 * (Real.exp ‖α‖ * (1 + ‖α‖ + β)) := by ring
      _ ≤ ‖α‖ ^ 4 / 12 * E_exp := mul_le_mul_of_nonneg_left hexp_prod (by positivity)
  have hγ4 : γ ^ 4 ≤ ((2 * ‖h‖ + ‖δ‖) * ‖δ‖) ^ 4 := by
    have : |γ| ^ 4 = γ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← this]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 4
  have hα4 : ‖α‖ ^ 4 ≤ (‖h‖ * ‖δ‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hα 4
  have ha3_term : |(α ^ 3 * (conj α + (β : ℂ))).re| ≤ ‖α‖ ^ 3 * (‖α‖ + β) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖conj α + (β : ℂ)‖ ≤ ‖conj α‖ + ‖(β : ℂ)‖ := norm_add_le _ _
      _ = ‖α‖ + β := by rw [RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hpoly_part :
      β ^ 2 / 2 + α.re * β ^ 2 + β ^ 3 / 6 +
        (2 * α.re ^ 2 - (α ^ 2).re) * β - (α ^ 3 * (conj α + (β : ℂ))).re / 3 ≤
      ((‖h‖ + ‖δ‖ + 1) ^ 4 * ‖δ‖ ^ 4) * E_exp := by
    have hδ2_le : ‖δ‖ ^ 2 ≤ E_exp := by
      have := Real.add_one_le_exp (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2)
      have hhm : 0 ≤ 2 * ‖h‖ * ‖δ‖ := by positivity
      linarith
    have hre_a2 : |(α ^ 2).re| ≤ ‖α‖ ^ 2 := by
      have h1 := Complex.abs_re_le_norm (α ^ 2)
      rwa [norm_pow] at h1
    have ha_re_sq : α.re ^ 2 ≤ ‖α‖ ^ 2 := by
      rw [← sq_abs α.re]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm α) 2
    have hα_sq : ‖α‖ ^ 2 ≤ (‖h‖ * ‖δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
    have hα_cb : ‖α‖ ^ 3 ≤ (‖h‖ * ‖δ‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hα 3
    have hneg_a3 : -(α ^ 3 * (conj α + (β : ℂ))).re / 3 ≤ (‖α‖ ^ 4 + ‖α‖ ^ 3 * β) / 3 := by
      have := neg_le_abs (α ^ 3 * (conj α + (β : ℂ))).re
      linarith
    have hb1 : β ^ 2 / 2 ≤ (‖δ‖ ^ 4 / 2) * E_exp := by
      have heq : β ^ 2 / 2 = ‖δ‖ ^ 4 / 2 := by dsimp [β]; ring
      rw [heq]; exact le_mul_of_one_le_right (by positivity) h1_le_E
    have hb2 : α.re * β ^ 2 ≤ (2 * ‖h‖ * ‖δ‖ ^ 5) * E_exp := by
      have h1 : α.re ≤ 2 * (‖h‖ * ‖δ‖) := by
        have := (le_abs_self α.re).trans hαre
        have hnn : 0 ≤ ‖h‖ * ‖δ‖ := by positivity
        linarith
      have h2 : α.re * β ^ 2 ≤ 2 * ‖h‖ * ‖δ‖ ^ 5 := by
        have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg β)
        refine hmul.trans_eq ?_; dsimp [β]; ring
      exact h2.trans (le_mul_of_one_le_right (by positivity) h1_le_E)
    have hb3 : β ^ 3 / 6 ≤ (‖δ‖ ^ 4 / 6) * E_exp := by
      have h1 : β ^ 3 / 6 = (‖δ‖ ^ 4 / 6) * ‖δ‖ ^ 2 := by dsimp [β]; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hδ2_le (by positivity)
    have hb4 : (2 * α.re ^ 2 - (α ^ 2).re) * β ≤ (3 * ‖h‖ ^ 2 * ‖δ‖ ^ 4) * E_exp := by
      have h1 : 2 * α.re ^ 2 - (α ^ 2).re ≤ 3 * ‖α‖ ^ 2 := by
        have := neg_le_abs (α ^ 2).re; linarith
      have h2 : (2 * α.re ^ 2 - (α ^ 2).re) * β ≤ 3 * ‖h‖ ^ 2 * ‖δ‖ ^ 4 := by
        have hstep := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hα_sq (by norm_num)))
          (sq_nonneg ‖δ‖)
        refine hstep.trans_eq ?_; rw [mul_pow]; ring
      exact h2.trans (le_mul_of_one_le_right (by positivity) h1_le_E)
    have hb5 : (‖α‖ ^ 4 + ‖α‖ ^ 3 * β) / 3 ≤
        ((‖h‖ ^ 4 * ‖δ‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖ ^ 5) / 3) * E_exp := by
      have h1 : (‖α‖ ^ 4 + ‖α‖ ^ 3 * β) / 3 ≤ (‖h‖ ^ 4 * ‖δ‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖ ^ 5) / 3 := by
        have ha4' : ‖α‖ ^ 4 ≤ ‖h‖ ^ 4 * ‖δ‖ ^ 4 := by rwa [mul_pow] at hα4
        have ha3' : ‖α‖ ^ 3 * β ≤ ‖h‖ ^ 3 * ‖δ‖ ^ 5 := by
          have hm := mul_le_mul_of_nonneg_right hα_cb (sq_nonneg ‖δ‖)
          refine hm.trans_eq ?_; rw [mul_pow]; ring
        linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) h1_le_E)
    have hcoef : ‖δ‖ ^ 4 / 2 + 2 * ‖h‖ * ‖δ‖ ^ 5 + ‖δ‖ ^ 4 / 6 + 3 * ‖h‖ ^ 2 * ‖δ‖ ^ 4 +
        (‖h‖ ^ 4 * ‖δ‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖ ^ 5) / 3 ≤
        (‖h‖ + ‖δ‖ + 1) ^ 4 * ‖δ‖ ^ 4 := by
      have hδ4 : 0 ≤ ‖δ‖ ^ 4 := pow_nonneg hδ_nn 4
      have h1 : (‖h‖ + ‖δ‖ + 1) ^ 4 -
          (1 / 2 + 2 * ‖h‖ * ‖δ‖ + 1 / 6 + 3 * ‖h‖ ^ 2 + (‖h‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖) / 3) =
          1 / 3 + 4 * ‖h‖ + 4 * ‖δ‖ + 3 * ‖h‖ ^ 2 + 10 * ‖h‖ * ‖δ‖ + 6 * ‖δ‖ ^ 2 +
            4 * ‖h‖ ^ 3 + 12 * ‖h‖ ^ 2 * ‖δ‖ + 12 * ‖h‖ * ‖δ‖ ^ 2 + 4 * ‖δ‖ ^ 3 +
            2 / 3 * ‖h‖ ^ 4 + 11 / 3 * ‖h‖ ^ 3 * ‖δ‖ + 6 * ‖h‖ ^ 2 * ‖δ‖ ^ 2 +
            4 * ‖h‖ * ‖δ‖ ^ 3 + ‖δ‖ ^ 4 := by ring
      have hpos : 0 ≤ (‖h‖ + ‖δ‖ + 1) ^ 4 -
          (1 / 2 + 2 * ‖h‖ * ‖δ‖ + 1 / 6 + 3 * ‖h‖ ^ 2 + (‖h‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖) / 3) := by
        rw [h1]; positivity
      calc ‖δ‖ ^ 4 / 2 + 2 * ‖h‖ * ‖δ‖ ^ 5 + ‖δ‖ ^ 4 / 6 + 3 * ‖h‖ ^ 2 * ‖δ‖ ^ 4 +
            (‖h‖ ^ 4 * ‖δ‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖ ^ 5) / 3
          = (1 / 2 + 2 * ‖h‖ * ‖δ‖ + 1 / 6 + 3 * ‖h‖ ^ 2 + (‖h‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖) / 3) *
              ‖δ‖ ^ 4 := by ring
        _ ≤ (‖h‖ + ‖δ‖ + 1) ^ 4 * ‖δ‖ ^ 4 := mul_le_mul_of_nonneg_right (by linarith) hδ4
    have hsum_le :
        β ^ 2 / 2 + α.re * β ^ 2 + β ^ 3 / 6 +
          (2 * α.re ^ 2 - (α ^ 2).re) * β - (α ^ 3 * (conj α + (β : ℂ))).re / 3 ≤
        (‖δ‖ ^ 4 / 2 + 2 * ‖h‖ * ‖δ‖ ^ 5 + ‖δ‖ ^ 4 / 6 + 3 * ‖h‖ ^ 2 * ‖δ‖ ^ 4 +
          (‖h‖ ^ 4 * ‖δ‖ ^ 4 + ‖h‖ ^ 3 * ‖δ‖ ^ 5) / 3) * E_exp := by linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoef hE_pos.le)
  have hrγ_le : rγ ≤ (γ ^ 4 / 24) * E_exp :=
    (le_abs_self _).trans (hrγ.trans (mul_le_mul_of_nonneg_left hexp_γ (by positivity)))
  have hrα_le : -2 * (rα * (1 + conj α + (β : ℂ))).re ≤ (‖α‖ ^ 4 / 12) * E_exp := by
    have := neg_le_abs (rα * (1 + conj α + (β : ℂ))).re
    linarith
  have htot :
      Real.exp γ - 2 * (Complex.exp α * (1 + conj α + (β : ℂ))).re +
        (1 + 2 * α.re + ‖α‖ ^ 2 + β) ≤
      (M ^ 4 * ‖δ‖ ^ 4) * E_exp := by
    rw [hcancel]
    have hcoef2 : γ ^ 4 / 24 + ‖α‖ ^ 4 / 12 + (‖h‖ + ‖δ‖ + 1) ^ 4 * ‖δ‖ ^ 4 ≤
        M ^ 4 * ‖δ‖ ^ 4 := by
      have h1 : γ ^ 4 / 24 + ‖α‖ ^ 4 / 12 + (‖h‖ + ‖δ‖ + 1) ^ 4 * ‖δ‖ ^ 4 ≤
          ((2 * ‖h‖ + ‖δ‖) ^ 4 / 24 + ‖h‖ ^ 4 / 12 + (‖h‖ + ‖δ‖ + 1) ^ 4) * ‖δ‖ ^ 4 := by
        rw [mul_pow] at hγ4 hα4
        linarith
      have h2 : (2 * ‖h‖ + ‖δ‖) ^ 4 / 24 + ‖h‖ ^ 4 / 12 + (‖h‖ + ‖δ‖ + 1) ^ 4 ≤ M ^ 4 := by
        have hM_eq : M = 2 * (‖h‖ + ‖δ‖ + 1) := by dsimp [M]; ring
        have hle_a : 2 * ‖h‖ + ‖δ‖ ≤ 2 * (‖h‖ + ‖δ‖ + 1) := by linarith
        have hle_b : ‖h‖ ≤ ‖h‖ + ‖δ‖ + 1 := by linarith
        have ha4 : (2 * ‖h‖ + ‖δ‖) ^ 4 ≤ (2 * (‖h‖ + ‖δ‖ + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hle_a 4
        have hb4 : ‖h‖ ^ 4 ≤ (‖h‖ + ‖δ‖ + 1) ^ 4 :=
          pow_le_pow_left₀ hh_nn hle_b 4
        rw [hM_eq]
        rw [mul_pow] at ha4 ⊢
        have hnn : 0 ≤ (‖h‖ + ‖δ‖ + 1) ^ 4 := by positivity
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hδ_nn 4))
    calc rγ - 2 * (rα * (1 + conj α + (β : ℂ))).re +
          (β ^ 2 / 2 + α.re * β ^ 2 + β ^ 3 / 6 +
            (2 * α.re ^ 2 - (α ^ 2).re) * β - (α ^ 3 * (conj α + (β : ℂ))).re / 3)
        ≤ (γ ^ 4 / 24 + ‖α‖ ^ 4 / 12 + (‖h‖ + ‖δ‖ + 1) ^ 4 * ‖δ‖ ^ 4) * E_exp := by linarith
      _ ≤ (M ^ 4 * ‖δ‖ ^ 4) * E_exp := mul_le_mul_of_nonneg_right hcoef2 hE_pos.le
  have hsq_le : ‖expVec (h + δ) - expVec h - createExpVec δ h‖ ^ 2 ≤
      (M ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ ^ 2) ^ 2 := by
    rw [hsq, mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) =
        ‖h‖ ^ 2 + (2 * ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2) := by ring
    conv_rhs => rw [h2, Real.exp_add]
    have hnn := (Real.exp_pos (‖h‖ ^ 2)).le
    have hstep := mul_le_mul_of_nonneg_left htot hnn
    have hgoal : Real.exp (‖h‖ ^ 2) * ((M ^ 4 * ‖δ‖ ^ 4) * E_exp) =
        (M ^ 2) ^ 2 * (Real.exp (‖h‖ ^ 2) * E_exp) * (‖δ‖ ^ 2) ^ 2 := by ring
    exact hstep.trans_eq hgoal
  have hrhs_nn : 0 ≤ M ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ ^ 2 := by
    positivity
  have hnorm_nn : 0 ≤ ‖expVec (h + δ) - expVec h - createExpVec δ h‖ := norm_nonneg _
  exact le_of_sq_le_sq hsq_le hrhs_nn

/-- Derivative of `s ↦ expVec (h + s • δ)` in `FockSpace ℌ`. -/
lemma hasDerivAt_expVec_line (h δ : ℌ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => expVec (h + (t : ℂ) • δ))
      (createExpVec δ (h + (s : ℂ) • δ)) s := by
  rw [hasDerivAt_iff_isLittleO]
  set x : ℌ := h + (s : ℂ) • δ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (2 * ‖x‖ + 2 * ‖δ‖ + 2) ^ 2 * Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) *
    ‖δ‖ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hε_pos : 0 < min 1 (c / (K + 1)) := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds s hε_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  set u : ℝ := t - s
  have hu1 : |u| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have huc : |u| * K ≤ c := by
    have hle : |u| ≤ c / (K + 1) := (ht.trans_le (min_le_right _ _)).le
    calc |u| * K ≤ (c / (K + 1)) * K := mul_le_mul_of_nonneg_right hle hK_nn
      _ ≤ (c / (K + 1)) * (K + 1) := by gcongr; linarith
      _ = c := div_mul_cancel₀ _ (by positivity)
  have harg : h + (t : ℂ) • δ = x + ((u : ℂ) • δ) := by
    dsimp [x, u]; module
  have hsmul : u • createExpVec δ x = createExpVec ((u : ℂ) • δ) x := by
    rw [← createExpVec_real_smul_left]
    congr 1
  rw [harg, hsmul]
  have hbd := norm_expVec_taylor1_le x ((u : ℂ) • δ)
  have hnorm_uδ : ‖(u : ℂ) • δ‖ = |u| * ‖δ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_uδ] at hbd
  have hle_δ : |u| * ‖δ‖ ≤ ‖δ‖ := mul_le_of_le_one_left (norm_nonneg δ) hu1
  have hK_le :
      (2 * ‖x‖ + 2 * (|u| * ‖δ‖) + 2) ^ 2 *
        Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * (|u| * ‖δ‖) + (|u| * ‖δ‖) ^ 2 / 2) *
        (|u| * ‖δ‖) ^ 2 ≤ |u| * K * |u| := by
    have h1 : (2 * ‖x‖ + 2 * (|u| * ‖δ‖) + 2) ^ 2 ≤ (2 * ‖x‖ + 2 * ‖δ‖ + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * (|u| * ‖δ‖) + (|u| * ‖δ‖) ^ 2 / 2) ≤
        Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : (|u| * ‖δ‖) ^ 2 ≤ ‖δ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle_δ 2
      have hmul : ‖x‖ * (|u| * ‖δ‖) ≤ ‖x‖ * ‖δ‖ := mul_le_mul_of_nonneg_left hle_δ (norm_nonneg x)
      linarith
    have hprod :
        (2 * ‖x‖ + 2 * (|u| * ‖δ‖) + 2) ^ 2 *
          Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * (|u| * ‖δ‖) + (|u| * ‖δ‖) ^ 2 / 2) ≤
        (2 * ‖x‖ + 2 * ‖δ‖ + 2) ^ 2 * Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hstep := mul_le_mul_of_nonneg_right hprod (sq_nonneg (|u| * ‖δ‖))
    refine hstep.trans_eq ?_; dsimp [K]; ring
  calc ‖expVec (x + (u : ℂ) • δ) - expVec x - createExpVec ((u : ℂ) • δ) x‖
      ≤ |u| * K * |u| := hbd.trans hK_le
    _ ≤ c * |u| := mul_le_mul_of_nonneg_right huc (abs_nonneg u)
    _ = c * ‖t - s‖ := by rw [Real.norm_eq_abs]

/-- Helper: `a^2 = b^2 + c^2` with `a, b, c ≥ 0` implies `a ≤ b + c`. -/
private lemma le_add_of_sq_eq_add_sq {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 = b ^ 2 + c ^ 2) : a ≤ b + c := by
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  nlinarith

/-- Bound on `‖create v (expVec (x + ε) - expVec x)‖`. -/
lemma norm_createExpVec_sub_le (v x ε : ℌ) :
    ‖createExpVec v (x + ε) - createExpVec v x‖ ≤
      ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) *
        Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2) * ‖v‖ * ‖ε‖ := by
  let η : createDomain v :=
    ⟨expVec (x + ε) - expVec x, Submodule.sub_mem _ (expVec_mem_createDomain v _)
      (expVec_mem_createDomain v _)⟩
  have hcr : create v η = createExpVec v (x + ε) - createExpVec v x := by
    exact (create v).map_sub ⟨expVec (x + ε), expVec_mem_createDomain v _⟩
      ⟨expVec x, expVec_mem_createDomain v _⟩
  have hann : annihilate v η = ⟪v, x⟫_ℂ • (expVec (x + ε) - expVec x) +
      ⟪v, ε⟫_ℂ • expVec (x + ε) := by
    have hm := (annihilate v).map_sub ⟨expVec (x + ε), expVec_mem_createDomain v _⟩
      ⟨expVec x, expVec_mem_createDomain v _⟩
    have ha1 := annihilate_expVec v (x + ε)
    have ha2 := annihilate_expVec v x
    change annihilate v η = _
    rw [show annihilate v η =
        annihilate v ⟨expVec (x + ε), expVec_mem_createDomain v _⟩ -
        annihilate v ⟨expVec x, expVec_mem_createDomain v _⟩ from hm,
      ha1, ha2, inner_add_right, add_smul, smul_sub]
    abel
  have hη_le := norm_expVec_sub_le x ε
  set E := Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_xε : ‖expVec (x + ε)‖ ≤ E := by
    rw [norm_expVec]
    apply Real.exp_le_exp.mpr
    have htri := norm_add_le x ε
    have hsq : ‖x + ε‖ ^ 2 ≤ (‖x‖ + ‖ε‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith
  have hann_le : ‖annihilate v η‖ ≤
      (‖x‖ * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖v‖ * ‖ε‖ := by
    rw [hann]
    have h1 : ‖⟪v, x⟫_ℂ • (expVec (x + ε) - expVec x)‖ ≤
        ‖v‖ * ‖x‖ * ((2 * ‖x‖ + ‖ε‖ + 1) * E * ‖ε‖) := by
      rw [norm_smul]
      exact mul_le_mul (norm_inner_le_norm v x) hη_le (norm_nonneg _) (by positivity)
    have h2 : ‖⟪v, ε⟫_ℂ • expVec (x + ε)‖ ≤ ‖v‖ * ‖ε‖ * E := by
      rw [norm_smul]
      exact mul_le_mul (norm_inner_le_norm v ε) hexp_xε (norm_nonneg _) (by positivity)
    calc ‖⟪v, x⟫_ℂ • (expVec (x + ε) - expVec x) + ⟪v, ε⟫_ℂ • expVec (x + ε)‖
        ≤ ‖⟪v, x⟫_ℂ • (expVec (x + ε) - expVec x)‖ + ‖⟪v, ε⟫_ℂ • expVec (x + ε)‖ :=
          norm_add_le _ _
      _ ≤ ‖v‖ * ‖x‖ * ((2 * ‖x‖ + ‖ε‖ + 1) * E * ‖ε‖) + ‖v‖ * ‖ε‖ * E := add_le_add h1 h2
      _ = (‖x‖ * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖v‖ * ‖ε‖ := by ring
  have hsq := norm_create_sq_eq v η
  rw [hcr] at hsq
  have hnorm_sum : ‖createExpVec v (x + ε) - createExpVec v x‖ ≤
      ‖annihilate v η‖ + ‖v‖ * ‖η.1‖ :=
    le_add_of_sq_eq_add_sq (norm_nonneg _) (norm_nonneg _) (by positivity)
      (by rw [hsq, mul_pow])
  have hη_mul : ‖v‖ * ‖η.1‖ ≤ (2 * ‖x‖ + ‖ε‖ + 1) * E * ‖v‖ * ‖ε‖ := by
    calc ‖v‖ * ‖η.1‖ ≤ ‖v‖ * ((2 * ‖x‖ + ‖ε‖ + 1) * E * ‖ε‖) :=
          mul_le_mul_of_nonneg_left hη_le (norm_nonneg v)
      _ = (2 * ‖x‖ + ‖ε‖ + 1) * E * ‖v‖ * ‖ε‖ := by ring
  calc ‖createExpVec v (x + ε) - createExpVec v x‖
      ≤ (‖x‖ * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖v‖ * ‖ε‖ +
          (2 * ‖x‖ + ‖ε‖ + 1) * E * ‖v‖ * ‖ε‖ := hnorm_sum.trans (add_le_add hann_le hη_mul)
    _ = ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖v‖ * ‖ε‖ := by ring

/-- Bound on `‖create2ExpVec u v (x + ε) - create2ExpVec u v x‖`. -/
lemma norm_create2ExpVec_sub_le (u v x ε : ℌ) :
    ‖create2ExpVec u v (x + ε) - create2ExpVec u v x‖ ≤
      ((‖x‖ + 1) * ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) +
        (2 * ‖x‖ + ‖ε‖ + 1) + (1 + ‖x‖ + ‖ε‖)) *
        Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2) * ‖u‖ * ‖v‖ * ‖ε‖ := by
  let ζ : createDomain u :=
    ⟨createExpVec v (x + ε) - createExpVec v x,
      Submodule.sub_mem _ (createExpVec_mem_createDomain u v _)
        (createExpVec_mem_createDomain u v _)⟩
  have hcr : create u ζ = create2ExpVec u v (x + ε) - create2ExpVec u v x := by
    exact (create u).map_sub ⟨createExpVec v (x + ε), createExpVec_mem_createDomain u v _⟩
      ⟨createExpVec v x, createExpVec_mem_createDomain u v _⟩
  have hann : annihilate u ζ =
      ⟪u, v⟫_ℂ • (expVec (x + ε) - expVec x) +
      ⟪u, x⟫_ℂ • (createExpVec v (x + ε) - createExpVec v x) +
      ⟪u, ε⟫_ℂ • createExpVec v (x + ε) := by
    have hm := (annihilate u).map_sub ⟨createExpVec v (x + ε), createExpVec_mem_createDomain u v _⟩
      ⟨createExpVec v x, createExpVec_mem_createDomain u v _⟩
    have ha1 := annihilate_createExpVec u v (x + ε)
    have ha2 := annihilate_createExpVec u v x
    rw [show annihilate u ζ =
        annihilate u ⟨createExpVec v (x + ε), createExpVec_mem_createDomain u v _⟩ -
        annihilate u ⟨createExpVec v x, createExpVec_mem_createDomain u v _⟩ from hm,
      ha1, ha2, inner_add_right, add_smul, smul_sub, smul_sub]
    abel
  set E := Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have h1 : ‖⟪u, v⟫_ℂ • (expVec (x + ε) - expVec x)‖ ≤
      (2 * ‖x‖ + ‖ε‖ + 1) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by
    rw [norm_smul]
    calc ‖⟪u, v⟫_ℂ‖ * ‖expVec (x + ε) - expVec x‖
        ≤ (‖u‖ * ‖v‖) * ((2 * ‖x‖ + ‖ε‖ + 1) * E * ‖ε‖) :=
          mul_le_mul (norm_inner_le_norm u v) (norm_expVec_sub_le x ε) (norm_nonneg _) (by positivity)
      _ = (2 * ‖x‖ + ‖ε‖ + 1) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by ring
  have h2 : ‖⟪u, x⟫_ℂ • (createExpVec v (x + ε) - createExpVec v x)‖ ≤
      ‖x‖ * ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by
    rw [norm_smul]
    calc ‖⟪u, x⟫_ℂ‖ * ‖createExpVec v (x + ε) - createExpVec v x‖
        ≤ (‖u‖ * ‖x‖) * (((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖v‖ * ‖ε‖) :=
          mul_le_mul (norm_inner_le_norm u x) (norm_createExpVec_sub_le v x ε)
            (norm_nonneg _) (by positivity)
      _ = ‖x‖ * ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by ring
  have h3 : ‖⟪u, ε⟫_ℂ • createExpVec v (x + ε)‖ ≤
      (1 + ‖x‖ + ‖ε‖) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by
    rw [norm_smul]
    have hcr_bd := norm_createExpVec_le v (x + ε)
    have htri := norm_add_le x ε
    have hexp_le : Real.exp (‖x + ε‖ ^ 2 / 2) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hsq : ‖x + ε‖ ^ 2 ≤ (‖x‖ + ‖ε‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith
    have hcr_le : ‖createExpVec v (x + ε)‖ ≤ (1 + ‖x‖ + ‖ε‖) * E * ‖v‖ := by
      calc ‖createExpVec v (x + ε)‖
          ≤ (1 + ‖x + ε‖) * Real.exp (‖x + ε‖ ^ 2 / 2) * ‖v‖ := hcr_bd
        _ ≤ (1 + ‖x‖ + ‖ε‖) * E * ‖v‖ := by
            have h1' : 1 + ‖x + ε‖ ≤ 1 + ‖x‖ + ‖ε‖ := by linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h1' hexp_le (Real.exp_pos _).le (by positivity)) (norm_nonneg v)
    calc ‖⟪u, ε⟫_ℂ‖ * ‖createExpVec v (x + ε)‖
        ≤ (‖u‖ * ‖ε‖) * ((1 + ‖x‖ + ‖ε‖) * E * ‖v‖) :=
          mul_le_mul (norm_inner_le_norm u ε) hcr_le (norm_nonneg _) (by positivity)
      _ = (1 + ‖x‖ + ‖ε‖) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by ring
  have hann_le : ‖annihilate u ζ‖ ≤
      ((2 * ‖x‖ + ‖ε‖ + 1) + ‖x‖ * ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) + (1 + ‖x‖ + ‖ε‖)) *
        E * ‖u‖ * ‖v‖ * ‖ε‖ := by
    rw [hann]
    calc ‖⟪u, v⟫_ℂ • (expVec (x + ε) - expVec x) +
            ⟪u, x⟫_ℂ • (createExpVec v (x + ε) - createExpVec v x) +
            ⟪u, ε⟫_ℂ • createExpVec v (x + ε)‖
        ≤ ‖⟪u, v⟫_ℂ • (expVec (x + ε) - expVec x) +
            ⟪u, x⟫_ℂ • (createExpVec v (x + ε) - createExpVec v x)‖ +
          ‖⟪u, ε⟫_ℂ • createExpVec v (x + ε)‖ := norm_add_le _ _
      _ ≤ (‖⟪u, v⟫_ℂ • (expVec (x + ε) - expVec x)‖ +
            ‖⟪u, x⟫_ℂ • (createExpVec v (x + ε) - createExpVec v x)‖) +
          ‖⟪u, ε⟫_ℂ • createExpVec v (x + ε)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have hsq := norm_create_sq_eq u ζ
  rw [hcr] at hsq
  have hnorm_sum : ‖create2ExpVec u v (x + ε) - create2ExpVec u v x‖ ≤
      ‖annihilate u ζ‖ + ‖u‖ * ‖ζ.1‖ :=
    le_add_of_sq_eq_add_sq (norm_nonneg _) (norm_nonneg _) (by positivity)
      (by rw [hsq, mul_pow])
  have hζ_mul : ‖u‖ * ‖ζ.1‖ ≤
      ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by
    calc ‖u‖ * ‖ζ.1‖ ≤ ‖u‖ * (((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖v‖ * ‖ε‖) :=
          mul_le_mul_of_nonneg_left (norm_createExpVec_sub_le v x ε) (norm_nonneg u)
      _ = ((‖x‖ + 1) * (2 * ‖x‖ + ‖ε‖ + 1) + 1) * E * ‖u‖ * ‖v‖ * ‖ε‖ := by ring
  calc ‖create2ExpVec u v (x + ε) - create2ExpVec u v x‖
      ≤ ‖annihilate u ζ‖ + ‖u‖ * ‖ζ.1‖ := hnorm_sum
    _ ≤ _ := by linarith

/-- Derivative of `s ↦ createExpVec δ (h + s • δ)` in `FockSpace ℌ`. -/
lemma hasDerivAt_createExpVec_line (h δ : ℌ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => createExpVec δ (h + (t : ℂ) • δ))
      (create2ExpVec δ δ (h + (s : ℂ) • δ)) s := by
  rw [hasDerivAt_iff_isLittleO]
  set x : ℌ := h + (s : ℂ) • δ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set E := Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2)
  set K₁ : ℝ := (2 * ‖x‖ + 2 * ‖δ‖ + 2) ^ 2 * E * ‖δ‖ ^ 2
  set K₂ : ℝ := (2 * ‖x‖ + ‖δ‖ + 1) * E * ‖δ‖
  set K : ℝ := (‖δ‖ * ‖x‖ + ‖δ‖) * K₁ + ‖δ‖ ^ 2 * K₂
  have hK_nn : 0 ≤ K := by positivity
  have hε_pos : 0 < min 1 (c / (K + 1)) := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds s hε_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  set u : ℝ := t - s
  have hu1 : |u| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have huc : |u| * K ≤ c := by
    have hle : |u| ≤ c / (K + 1) := (ht.trans_le (min_le_right _ _)).le
    calc |u| * K ≤ (c / (K + 1)) * K := mul_le_mul_of_nonneg_right hle hK_nn
      _ ≤ (c / (K + 1)) * (K + 1) := by gcongr; linarith
      _ = c := div_mul_cancel₀ _ (by positivity)
  have harg : h + (t : ℂ) • δ = x + ((u : ℂ) • δ) := by
    dsimp [x, u]; module
  rw [harg]
  set ψ : createDomain δ :=
    ⟨expVec (x + (u : ℂ) • δ) - expVec x - createExpVec ((u : ℂ) • δ) x,
      Submodule.sub_mem _
        (Submodule.sub_mem _ (expVec_mem_createDomain δ _) (expVec_mem_createDomain δ _))
        (createExpVec_mem_createDomain δ _ _)⟩
  have hcr : create δ ψ =
      createExpVec δ (x + (u : ℂ) • δ) - createExpVec δ x - u • create2ExpVec δ δ x := by
    have hm1 := (create δ).map_sub
      (⟨expVec (x + (u : ℂ) • δ), expVec_mem_createDomain δ _⟩ -
        ⟨expVec x, expVec_mem_createDomain δ _⟩)
      ⟨createExpVec ((u : ℂ) • δ) x, createExpVec_mem_createDomain δ _ _⟩
    have hm2 := (create δ).map_sub
      ⟨expVec (x + (u : ℂ) • δ), expVec_mem_createDomain δ _⟩
      ⟨expVec x, expVec_mem_createDomain δ _⟩
    have h2 : create δ ⟨createExpVec ((u : ℂ) • δ) x, createExpVec_mem_createDomain δ _ _⟩ =
        u • create2ExpVec δ δ x := by
      change create2ExpVec δ ((u : ℂ) • δ) x = u • create2ExpVec δ δ x
      rw [create2ExpVec_smul_right, ← algebraMap_smul ℂ u (create2ExpVec δ δ x)]; rfl
    calc create δ ψ
        = create δ (⟨expVec (x + (u : ℂ) • δ), expVec_mem_createDomain δ _⟩ -
            ⟨expVec x, expVec_mem_createDomain δ _⟩) -
          create δ ⟨createExpVec ((u : ℂ) • δ) x, createExpVec_mem_createDomain δ _ _⟩ := hm1
      _ = createExpVec δ (x + (u : ℂ) • δ) - createExpVec δ x - u • create2ExpVec δ δ x := by
          rw [hm2, h2]; rfl
  have hann : annihilate δ ψ =
      ⟪δ, x⟫_ℂ • ψ.1 + ⟪δ, (u : ℂ) • δ⟫_ℂ • (expVec (x + (u : ℂ) • δ) - expVec x) := by
    have hm1 := (annihilate δ).map_sub
      (⟨expVec (x + (u : ℂ) • δ), expVec_mem_createDomain δ _⟩ -
        ⟨expVec x, expVec_mem_createDomain δ _⟩)
      ⟨createExpVec ((u : ℂ) • δ) x, createExpVec_mem_createDomain δ _ _⟩
    have hm2 := (annihilate δ).map_sub
      ⟨expVec (x + (u : ℂ) • δ), expVec_mem_createDomain δ _⟩
      ⟨expVec x, expVec_mem_createDomain δ _⟩
    have hstep : annihilate δ ψ =
        annihilate δ ⟨expVec (x + (u : ℂ) • δ), expVec_mem_createDomain δ _⟩ -
        annihilate δ ⟨expVec x, expVec_mem_createDomain δ _⟩ -
        annihilate δ ⟨createExpVec ((u : ℂ) • δ) x, createExpVec_mem_createDomain δ _ _⟩ := by
      calc annihilate δ ψ = _ := hm1
        _ = _ := by rw [hm2]
    rw [hstep, annihilate_expVec, annihilate_expVec, annihilate_createExpVec, inner_add_right]
    dsimp [ψ]
    rw [add_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hnorm_uδ : ‖(u : ℂ) • δ‖ = |u| * ‖δ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hle_δ : |u| * ‖δ‖ ≤ ‖δ‖ := mul_le_of_le_one_left (norm_nonneg δ) hu1
  have hψ_bd : ‖ψ.1‖ ≤ |u| ^ 2 * K₁ := by
    have hb := norm_expVec_taylor1_le x ((u : ℂ) • δ)
    rw [hnorm_uδ] at hb
    have h1 : (2 * ‖x‖ + 2 * (|u| * ‖δ‖) + 2) ^ 2 ≤ (2 * ‖x‖ + 2 * ‖δ‖ + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * (|u| * ‖δ‖) + (|u| * ‖δ‖) ^ 2 / 2) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hsq : (|u| * ‖δ‖) ^ 2 ≤ ‖δ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle_δ 2
      have hmul : ‖x‖ * (|u| * ‖δ‖) ≤ ‖x‖ * ‖δ‖ := mul_le_mul_of_nonneg_left hle_δ (norm_nonneg x)
      linarith
    have hprod := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hstep := mul_le_mul_of_nonneg_right hprod (sq_nonneg (|u| * ‖δ‖))
    exact hb.trans (hstep.trans_eq (by dsimp [K₁]; ring))
  have hsub_bd : ‖expVec (x + (u : ℂ) • δ) - expVec x‖ ≤ |u| * K₂ := by
    have hb := norm_expVec_sub_le x ((u : ℂ) • δ)
    rw [hnorm_uδ] at hb
    have h1 : 2 * ‖x‖ + |u| * ‖δ‖ + 1 ≤ 2 * ‖x‖ + ‖δ‖ + 1 := by linarith
    have h2 : Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * (|u| * ‖δ‖) + (|u| * ‖δ‖) ^ 2 / 2) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hsq : (|u| * ‖δ‖) ^ 2 ≤ ‖δ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle_δ 2
      have hmul : ‖x‖ * (|u| * ‖δ‖) ≤ ‖x‖ * ‖δ‖ := mul_le_mul_of_nonneg_left hle_δ (norm_nonneg x)
      linarith
    have hprod := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    calc ‖expVec (x + (u : ℂ) • δ) - expVec x‖ ≤ _ := hb
      _ ≤ (2 * ‖x‖ + ‖δ‖ + 1) * E * (|u| * ‖δ‖) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = |u| * K₂ := by dsimp [K₂]; ring
  have hann_bd : ‖annihilate δ ψ‖ ≤ (‖δ‖ * ‖x‖ * K₁ + ‖δ‖ ^ 2 * K₂) * |u| ^ 2 := by
    rw [hann]
    have ha1 : ‖⟪δ, x⟫_ℂ • ψ.1‖ ≤ ‖δ‖ * ‖x‖ * (|u| ^ 2 * K₁) := by
      rw [norm_smul]
      exact mul_le_mul (norm_inner_le_norm δ x) hψ_bd (norm_nonneg _) (by positivity)
    have ha2 : ‖⟪δ, (u : ℂ) • δ⟫_ℂ • (expVec (x + (u : ℂ) • δ) - expVec x)‖ ≤
        (|u| * ‖δ‖ ^ 2) * (|u| * K₂) := by
      rw [norm_smul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg δ)]
      exact mul_le_mul_of_nonneg_left hsub_bd (by positivity)
    calc ‖⟪δ, x⟫_ℂ • ψ.1 + ⟪δ, (u : ℂ) • δ⟫_ℂ • (expVec (x + (u : ℂ) • δ) - expVec x)‖
        ≤ ‖⟪δ, x⟫_ℂ • ψ.1‖ + ‖⟪δ, (u : ℂ) • δ⟫_ℂ • (expVec (x + (u : ℂ) • δ) - expVec x)‖ :=
          norm_add_le _ _
      _ ≤ ‖δ‖ * ‖x‖ * (|u| ^ 2 * K₁) + (|u| * ‖δ‖ ^ 2) * (|u| * K₂) := add_le_add ha1 ha2
      _ = (‖δ‖ * ‖x‖ * K₁ + ‖δ‖ ^ 2 * K₂) * |u| ^ 2 := by ring
  have hsq := norm_create_sq_eq δ ψ
  rw [hcr] at hsq
  have hnorm_sum : ‖createExpVec δ (x + (u : ℂ) • δ) - createExpVec δ x -
      u • create2ExpVec δ δ x‖ ≤ ‖annihilate δ ψ‖ + ‖δ‖ * ‖ψ.1‖ :=
    le_add_of_sq_eq_add_sq (norm_nonneg _) (norm_nonneg _) (by positivity)
      (by rw [hsq, mul_pow])
  calc ‖createExpVec δ (x + (u : ℂ) • δ) - createExpVec δ x - u • create2ExpVec δ δ x‖
      ≤ (‖δ‖ * ‖x‖ * K₁ + ‖δ‖ ^ 2 * K₂) * |u| ^ 2 + ‖δ‖ * (|u| ^ 2 * K₁) :=
        hnorm_sum.trans (add_le_add hann_bd (mul_le_mul_of_nonneg_left hψ_bd (norm_nonneg δ)))
    _ = |u| * K * |u| := by dsimp [K]; ring
    _ ≤ c * |u| := mul_le_mul_of_nonneg_right huc (abs_nonneg u)
    _ = c * ‖t - s‖ := by rw [Real.norm_eq_abs]

/-- Second-order Taylor remainder bound for `expVec`, proved via 1D FTC on
`G(s) = expVec (h + s δ) + (1 - s) • createExpVec δ (h + s δ)`. -/
lemma norm_expVec_taylor2_le (h δ : ℌ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℌ), ‖x‖ ≤ ‖h‖ → ∀ (ε : ℌ), ‖ε‖ ≤ ‖δ‖ →
        ‖expVec (x + ε) - expVec x - createExpVec ε x - (2⁻¹ : ℂ) • create2ExpVec ε ε x‖ ≤
          C * ‖ε‖ ^ 3 := by
  set R : ℝ := ‖h‖
  set S : ℝ := ‖δ‖
  set C : ℝ := ((R + 1) * ((R + 1) * (2 * R + S + 1) + 1) + (2 * R + S + 1) + (1 + R + S)) *
    Real.exp (R ^ 2 / 2 + R * S + S ^ 2 / 2)
  refine ⟨C, by positivity, fun x hx ε hε => ?_⟩
  let F : ℝ → FockSpace ℌ := fun s => expVec (x + (s : ℂ) • ε)
  let F₁ : ℝ → FockSpace ℌ := fun s => createExpVec ε (x + (s : ℂ) • ε)
  let F₂ : ℝ → FockSpace ℌ := fun s => create2ExpVec ε ε (x + (s : ℂ) • ε)
  let G : ℝ → FockSpace ℌ := fun s => F s + (1 - s) • F₁ s
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 - s) • F₂ s) s := fun s _ => by
    have hF := hasDerivAt_expVec_line x ε s
    have hF₁ := hasDerivAt_createExpVec_line x ε s
    have hlin : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1 : ℝ) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hprod := hlin.smul hF₁
    have hadd := hF.add hprod
    convert hadd using 1
    simp only [neg_one_smul]
    abel
  have hF₂_cont : Continuous F₂ := by
    rw [Metric.continuous_iff]
    intro s r hr
    set xs := x + (s : ℂ) • ε
    set K := ((‖xs‖ + 1) * ((‖xs‖ + 1) * (2 * ‖xs‖ + ‖ε‖ + 1) + 1) +
        (2 * ‖xs‖ + ‖ε‖ + 1) + (1 + ‖xs‖ + ‖ε‖)) *
        Real.exp (‖xs‖ ^ 2 / 2 + ‖xs‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2) * ‖ε‖ ^ 3
    have hK_nn : 0 ≤ K := by positivity
    refine ⟨min 1 (r / (K + 1)), lt_min zero_lt_one (div_pos hr (by positivity)), fun t ht => ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at ht
    set u := t - s
    have hu1 : |u| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
    have harg : x + (t : ℂ) • ε = xs + (u : ℂ) • ε := by
      dsimp [xs, u]; module
    change ‖create2ExpVec ε ε (x + (t : ℂ) • ε) - create2ExpVec ε ε xs‖ < r
    rw [harg]
    have hbd := norm_create2ExpVec_sub_le ε ε xs ((u : ℂ) • ε)
    have hnu : ‖(u : ℂ) • ε‖ = |u| * ‖ε‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnu] at hbd
    have hle_ε : |u| * ‖ε‖ ≤ ‖ε‖ := mul_le_of_le_one_left (norm_nonneg ε) hu1
    have hbd2 : ‖create2ExpVec ε ε (xs + (u : ℂ) • ε) - create2ExpVec ε ε xs‖ ≤ |u| * K := by
      refine hbd.trans ?_
      have h1 : ((‖xs‖ + 1) * ((‖xs‖ + 1) * (2 * ‖xs‖ + |u| * ‖ε‖ + 1) + 1) +
          (2 * ‖xs‖ + |u| * ‖ε‖ + 1) + (1 + ‖xs‖ + |u| * ‖ε‖)) ≤
          ((‖xs‖ + 1) * ((‖xs‖ + 1) * (2 * ‖xs‖ + ‖ε‖ + 1) + 1) +
          (2 * ‖xs‖ + ‖ε‖ + 1) + (1 + ‖xs‖ + ‖ε‖)) := by
        nlinarith [norm_nonneg xs]
      have h2 : Real.exp (‖xs‖ ^ 2 / 2 + ‖xs‖ * (|u| * ‖ε‖) + (|u| * ‖ε‖) ^ 2 / 2) ≤
          Real.exp (‖xs‖ ^ 2 / 2 + ‖xs‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : (|u| * ‖ε‖) ^ 2 ≤ ‖ε‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle_ε 2
        have hmul : ‖xs‖ * (|u| * ‖ε‖) ≤ ‖xs‖ * ‖ε‖ := mul_le_mul_of_nonneg_left hle_ε (norm_nonneg xs)
        linarith
      have hprod := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      calc _ ≤ ((‖xs‖ + 1) * ((‖xs‖ + 1) * (2 * ‖xs‖ + ‖ε‖ + 1) + 1) +
            (2 * ‖xs‖ + ‖ε‖ + 1) + (1 + ‖xs‖ + ‖ε‖)) *
            Real.exp (‖xs‖ ^ 2 / 2 + ‖xs‖ * ‖ε‖ + ‖ε‖ ^ 2 / 2) * ‖ε‖ * ‖ε‖ * (|u| * ‖ε‖) := by
              gcongr
        _ = |u| * K := by dsimp [K]; ring
    have hlt : |u| * K < r := by
      have hu2 : |u| < r / (K + 1) := ht.trans_le (min_le_right _ _)
      calc |u| * K ≤ |u| * (K + 1) := by nlinarith [abs_nonneg u]
        _ < (r / (K + 1)) * (K + 1) := mul_lt_mul_of_pos_right hu2 (by positivity)
        _ = r := div_mul_cancel₀ _ (by positivity)
    exact hbd2.trans_lt hlt
  have hint_F₂ : IntervalIntegrable (fun s : ℝ => (1 - s) • F₂ s) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul hF₂_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_F₂
  have hG_diff : G 1 - G 0 = expVec (x + ε) - expVec x - createExpVec ε x := by
    simp only [G, F, F₁, sub_self, zero_smul, add_zero, sub_zero, one_smul, Complex.ofReal_one,
      Complex.ofReal_zero]
    abel
  have hconst_int : ∫ s in (0 : ℝ)..1, (1 - s) • F₂ 0 = (2⁻¹ : ℂ) • create2ExpVec ε ε x := by
    rw [intervalIntegral.integral_smul_const]
    have hval : ∫ s in (0 : ℝ)..1, (1 - s : ℝ) = 2⁻¹ := by
      have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun s : ℝ => s - s ^ 2 / 2) (f' := fun s : ℝ => 1 - s)
        (fun s _ => by
          have hd1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
          have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) s :=
            (hasDerivAt_pow 2 s).div_const (2 : ℝ)
          have hd := hd1.fun_sub hd2
          have heq : (1 : ℝ) - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = 1 - s := by norm_num
          rwa [heq] at hd)
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
      rw [hftc0]; norm_num
    rw [hval]
    have hF20 : F₂ 0 = create2ExpVec ε ε x := by simp [F₂]
    rw [hF20, ← algebraMap_smul ℂ (2⁻¹ : ℝ) (create2ExpVec ε ε x)]
    congr 1; simp
  have hrem_eq : expVec (x + ε) - expVec x - createExpVec ε x - (2⁻¹ : ℂ) • create2ExpVec ε ε x =
      ∫ s in (0 : ℝ)..1, (1 - s) • (F₂ s - F₂ 0) := by
    have hint_c : IntervalIntegrable (fun s : ℝ => (1 - s) • F₂ 0) volume 0 1 :=
      ((continuous_const.sub continuous_id).smul continuous_const).intervalIntegrable 0 1
    have hsub_int := intervalIntegral.integral_sub hint_F₂ hint_c
    rw [← hG_diff, ← hftc, ← hconst_int, ← hsub_int]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [smul_sub]
  rw [hrem_eq]
  have hbd_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(1 - s) • (F₂ s - F₂ 0)‖ ≤ C * ‖ε‖ ^ 3 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hF20 : F₂ 0 = create2ExpVec ε ε x := by simp [F₂]
    rw [hF20]
    have hsub := norm_create2ExpVec_sub_le ε ε x ((s : ℂ) • ε)
    have hns : ‖(s : ℂ) • ε‖ = s * ‖ε‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    rw [hns] at hsub
    have hsε : s * ‖ε‖ ≤ S := (mul_le_of_le_one_left (norm_nonneg ε) hs1).trans hε
    have h1 : ((‖x‖ + 1) * ((‖x‖ + 1) * (2 * ‖x‖ + s * ‖ε‖ + 1) + 1) +
        (2 * ‖x‖ + s * ‖ε‖ + 1) + (1 + ‖x‖ + s * ‖ε‖)) ≤
        ((R + 1) * ((R + 1) * (2 * R + S + 1) + 1) + (2 * R + S + 1) + (1 + R + S)) := by
      have hxn : 0 ≤ ‖x‖ := norm_nonneg x
      have hsεn : 0 ≤ s * ‖ε‖ := by positivity
      have hRn : 0 ≤ R := norm_nonneg h
      have hSn : 0 ≤ S := norm_nonneg δ
      have hinner : (‖x‖ + 1) * (2 * ‖x‖ + s * ‖ε‖ + 1) + 1 ≤
          (R + 1) * (2 * R + S + 1) + 1 := by nlinarith
      have houter : (‖x‖ + 1) * ((‖x‖ + 1) * (2 * ‖x‖ + s * ‖ε‖ + 1) + 1) ≤
          (R + 1) * ((R + 1) * (2 * R + S + 1) + 1) :=
        mul_le_mul (by linarith) hinner (by positivity) (by positivity)
      linarith
    have h2 : Real.exp (‖x‖ ^ 2 / 2 + ‖x‖ * (s * ‖ε‖) + (s * ‖ε‖) ^ 2 / 2) ≤
        Real.exp (R ^ 2 / 2 + R * S + S ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have hsq1 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
      have hsq2 : (s * ‖ε‖) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hsε 2
      have hmul : ‖x‖ * (s * ‖ε‖) ≤ R * S :=
        mul_le_mul hx hsε (by positivity) (by positivity)
      linarith
    have hprod := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hF2_le : ‖F₂ s - create2ExpVec ε ε x‖ ≤ C * ‖ε‖ ^ 3 := by
      calc ‖F₂ s - create2ExpVec ε ε x‖ ≤ _ := hsub
        _ ≤ C * ‖ε‖ * ‖ε‖ * (s * ‖ε‖) := by
            dsimp [C]; gcongr
        _ = s * (C * ‖ε‖ ^ 3) := by ring
        _ ≤ 1 * (C * ‖ε‖ ^ 3) := mul_le_mul_of_nonneg_right hs1 (by positivity)
        _ = C * ‖ε‖ ^ 3 := one_mul _
    calc (1 - s) * ‖F₂ s - create2ExpVec ε ε x‖
        ≤ 1 * (C * ‖ε‖ ^ 3) := mul_le_mul (by linarith) hF2_le (norm_nonneg _) zero_le_one
      _ = C * ‖ε‖ ^ 3 := one_mul _
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (C := C * ‖ε‖ ^ 3)
    fun s hs => by
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact hbd_int s (Set.Ioc_subset_Icc_self hs)
  simpa using hint_bd

/-- Right derivative of `t ↦ expVec (f t)` at `0⁺` when `t⁻¹ • (f t - h) → v`. -/
lemma tendsto_expVec_deriv_zero {f : ℝ → ℌ} {h v : ℌ}
    (hf : Tendsto (fun t : ℝ => t⁻¹ • (f t - h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds v)) :
    Tendsto (fun t : ℝ => t⁻¹ • (expVec (f t) - expVec h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (createExpVec v h)) := by
  have hsub_tend : Tendsto (fun t : ℝ => f t - h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => t • (t⁻¹ • (f t - h))) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((0 : ℝ) • v)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).smul hf
    rw [zero_smul] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hlin : Tendsto (fun t : ℝ => createExpVec (t⁻¹ • (f t - h)) h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (createExpVec v h)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM_pos : 0 < (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hf (ε / ((1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2)))
      (div_pos hε hM_pos)] with t ht
    rw [dist_eq_norm, ← createExpVec_sub_left]
    rw [dist_eq_norm] at ht
    calc ‖createExpVec (t⁻¹ • (f t - h) - v) h‖
        ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖t⁻¹ • (f t - h) - v‖ := norm_createExpVec_le _ _
      _ < (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * (ε / ((1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2))) :=
          mul_lt_mul_of_pos_left ht hM_pos
      _ = ε := mul_div_cancel₀ _ hM_pos.ne'
  have hrem : Tendsto (fun t : ℝ =>
      t⁻¹ • (expVec (f t) - expVec h) - createExpVec (t⁻¹ • (f t - h)) h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := (2 * ‖h‖ + 2 * 1 + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * 1 + 1 ^ 2 / 2)
    have hzero : Tendsto (fun t : ℝ => M * ‖t⁻¹ • (f t - h)‖ * ‖f t - h‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M * ‖v‖ * ‖(0 : ℌ)‖)) :=
      (tendsto_const_nhds.mul hf.norm).mul hsub_tend.norm
    rw [norm_zero, mul_zero] at hzero
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hsub_tend 1 zero_lt_one] with t ht h1
    have ht_pos : 0 < t := ht
    have hδ1 : ‖f t - h‖ ≤ 1 := by
      rw [dist_zero_right] at h1; exact h1.le
    rw [norm_norm, createExpVec_real_smul_left, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hbd : ‖expVec (f t) - expVec h - createExpVec (f t - h) h‖ ≤
        M * ‖f t - h‖ ^ 2 := by
      have harg : h + (f t - h) = f t := add_sub_cancel h (f t)
      have hb := norm_expVec_taylor1_le h (f t - h)
      rw [harg] at hb
      have h1' : (2 * ‖h‖ + 2 * ‖f t - h‖ + 2) ^ 2 ≤ (2 * ‖h‖ + 2 * 1 + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2' : Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖f t - h‖ + ‖f t - h‖ ^ 2 / 2) ≤
          Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * 1 + 1 ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : ‖f t - h‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ1 2
        have hmul : ‖h‖ * ‖f t - h‖ ≤ ‖h‖ * 1 := mul_le_mul_of_nonneg_left hδ1 (norm_nonneg h)
        linarith
      have hprod : (2 * ‖h‖ + 2 * ‖f t - h‖ + 2) ^ 2 *
          Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖f t - h‖ + ‖f t - h‖ ^ 2 / 2) ≤ M :=
        mul_le_mul h1' h2' (Real.exp_pos _).le (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_right hprod (sq_nonneg _))
    have hnt : ‖t⁻¹ • (f t - h)‖ = t⁻¹ * ‖f t - h‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc t⁻¹ * ‖expVec (f t) - expVec h - createExpVec (f t - h) h‖
        ≤ t⁻¹ * (M * ‖f t - h‖ ^ 2) := by gcongr
      _ = M * (t⁻¹ * ‖f t - h‖) * ‖f t - h‖ := by ring
      _ = M * ‖t⁻¹ • (f t - h)‖ * ‖f t - h‖ := by rw [hnt]
  have hsum := hrem.add hlin
  rw [zero_add] at hsum
  exact hsum.congr fun t => sub_add_cancel _ _

/-- **Semigroup second quantization identity**: for every nonnegative self-adjoint operator `T`
on `ℌ` and every `t ≥ 0`,
`expNegSemigroup (dGamma T) t = secondQuantContraction (expNegSemigroup T t)`. -/
theorem expNegSemigroup_dGamma_eq_secondQuantContraction [CompleteSpace ℌ]
    (T : SelfAdjointOperator ℌ) (hT : T.toPMap.IsSemiboundedBelow 0)
    (t : ℝ) (ht : 0 ≤ t) :
    expNegSemigroup (dGamma T) ⟨0, dGamma_isSemiboundedBelow_zero T hT⟩ t =
      secondQuantContraction (expNegSemigroup T ⟨0, hT⟩ t)
        (by simpa [Real.exp_zero] using norm_expNegSemigroup_le T ⟨0, hT⟩ hT ht) := by
  let F : ℝ → (FockSpace ℌ →L[ℂ] FockSpace ℌ) := fun s =>
    secondQuantContraction (expNegSemigroup T ⟨0, hT⟩ (max s 0))
      (by simpa [Real.exp_zero] using norm_expNegSemigroup_le T ⟨0, hT⟩ hT (le_max_right s 0))
  have hF0 : F 0 = 1 := by
    dsimp [F]
    have h0 : expNegSemigroup T ⟨0, hT⟩ 0 = 1 := expNegSemigroup_zero T ⟨0, hT⟩
    have hsq : secondQuantContraction (expNegSemigroup T ⟨0, hT⟩ (max 0 0))
        (by simpa [Real.exp_zero] using norm_expNegSemigroup_le T ⟨0, hT⟩ hT (le_max_right 0 0)) =
        secondQuantContraction (ContinuousLinearMap.id ℂ ℌ) ContinuousLinearMap.norm_id_le := by
      ext φ n
      change SymHilbert.map n (expNegSemigroup T ⟨0, hT⟩ (max 0 0)) (φ n) =
        SymHilbert.map n (ContinuousLinearMap.id ℂ ℌ) (φ n)
      rw [max_self, h0]; rfl
    rw [hsq, secondQuantContraction_id]; rfl
  have hFn : ∀ s ≥ 0, ‖F s‖ ≤ 1 := fun s _ => norm_secondQuantContraction_le _ _
  have hF_pow : ∀ n : ℕ, 0 < n → (F (t / (n : ℝ))) ^ n = F t := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : ∀ k : ℕ, (F (t / (n : ℝ))) ^ k = F (k * (t / (n : ℝ))) := by
      intro k
      induction k with
      | zero => simp [hF0]
      | succ k ih =>
        rw [pow_succ, ih]
        refine ContinuousLinearMap.ext fun ψ => ?_
        have hcomp := congrArg (fun S : FockSpace ℌ →L[ℂ] FockSpace ℌ => S ψ)
          (secondQuantContraction_comp
            (expNegSemigroup T ⟨0, hT⟩ (max (k * (t / (n : ℝ))) 0))
            (by simpa [Real.exp_zero] using norm_expNegSemigroup_le T ⟨0, hT⟩ hT (le_max_right _ 0))
            (expNegSemigroup T ⟨0, hT⟩ (max (t / (n : ℝ)) 0))
            (by simpa [Real.exp_zero] using norm_expNegSemigroup_le T ⟨0, hT⟩ hT (le_max_right _ 0)))
        change (F (k * (t / (n : ℝ)))).comp (F (t / (n : ℝ))) ψ = F (((k + 1 : ℕ) : ℝ) * (t / (n : ℝ))) ψ
        dsimp [F] at hcomp ⊢
        rw [← hcomp]
        refine congrArg (fun S : FockSpace ℌ →L[ℂ] FockSpace ℌ => S ψ) ?_
        ext φ n'
        simp only [secondQuantContraction_apply]
        have hadd := expNegSemigroup_add T ⟨0, hT⟩
          (le_max_right (k * (t / (n : ℝ))) 0) (le_max_right (t / (n : ℝ)) 0)
        have hEq : max (k * (t / (n : ℝ))) 0 + max (t / (n : ℝ)) 0 =
            max (((k + 1 : ℕ) : ℝ) * (t / (n : ℝ))) 0 := by
          rw [max_eq_left (by positivity), max_eq_left (by positivity), max_eq_left (by positivity)]
          push_cast; ring
        have hcomp_op : (expNegSemigroup T ⟨0, hT⟩ (max (k * (t / (n : ℝ))) 0)).comp
            (expNegSemigroup T ⟨0, hT⟩ (max (t / (n : ℝ)) 0)) =
            expNegSemigroup T ⟨0, hT⟩ (max (((k + 1 : ℕ) : ℝ) * (t / (n : ℝ))) 0) := by
          rw [← hEq]; exact hadd.symm
        simp [hcomp_op]
    rw [hsub n, mul_div_cancel₀ _ hn_pos.ne']
  let E : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : T.toPMap.domain, ψ = expVec (h : ℌ)}
  have hcore : (dGamma T).toPMap.HasCore E := dGamma_hasCore_expVec T
  have hderiv : ∀ x : E, Tendsto (fun s : ℝ => s⁻¹ • (F s x.1 - x.1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(dGamma T).toPMap ⟨x.1, hcore.1 x.2⟩)) := by
    rintro ⟨ψ, hψ⟩
    induction hψ using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨h, rfl⟩
      have h1 : Tendsto (fun s : ℝ => s⁻¹ • (expNegSemigroup T ⟨0, hT⟩ s (h : ℌ) - (h : ℌ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-T.toPMap h)) :=
        expNegSemigroup_tendsto_deriv_zero T ⟨0, hT⟩ h
      have h2 := tendsto_expVec_deriv_zero h1
      have hval : createExpVec (-T.toPMap h) (h : ℌ) =
          -(dGamma T).toPMap ⟨expVec (h : ℌ), hcore.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ := by
        rw [createExpVec_neg_left, dGamma_expVec T h]; rfl
      rw [hval] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp [F]
      rw [expVec_apply_secondQuantContraction, max_eq_left hs.le]
    | zero =>
      simp only [map_zero, sub_zero, smul_zero]
      have h0 : (dGamma T).toPMap ⟨0, hcore.1 (Submodule.zero_mem E)⟩ = 0 :=
        (dGamma T).toPMap.map_zero
      rw [h0, neg_zero]
      exact tendsto_const_nhds
    | add x y hx hy ihx ihy =>
      have hsum := ihx.add ihy
      have hlin : -(dGamma T).toPMap ⟨x, hcore.1 hx⟩ + -(dGamma T).toPMap ⟨y, hcore.1 hy⟩ =
          -(dGamma T).toPMap ⟨x + y, hcore.1 (Submodule.add_mem _ hx hy)⟩ := by
        have hadd : (⟨x + y, hcore.1 (Submodule.add_mem _ hx hy)⟩ : (dGamma T).toPMap.domain) =
            ⟨x, hcore.1 hx⟩ + ⟨y, hcore.1 hy⟩ := rfl
        rw [hadd, (dGamma T).toPMap.map_add, neg_add]
      rw [hlin] at hsum
      refine hsum.congr fun s => ?_
      rw [map_add, ← smul_add]
      congr 1; module
    | smul c x hx ihx =>
      have hsm := ihx.const_smul c
      have hlin : c • -(dGamma T).toPMap ⟨x, hcore.1 hx⟩ =
          -(dGamma T).toPMap ⟨c • x, hcore.1 (Submodule.smul_mem _ c hx)⟩ := by
        have hsm' : (⟨c • x, hcore.1 (Submodule.smul_mem _ c hx)⟩ : (dGamma T).toPMap.domain) =
            c • ⟨x, hcore.1 hx⟩ := rfl
        rw [hsm', (dGamma T).toPMap.map_smul, smul_neg]
      rw [hlin] at hsm
      refine hsm.congr fun s => ?_
      rw [map_smul, ← smul_sub, smul_comm]
  have hch := chernoff_product_formula (dGamma_isSemiboundedBelow_zero T hT) hcore F hF0 hFn hderiv t ht
  refine ContinuousLinearMap.ext fun ψ => ?_
  have hlim1 := hch ψ
  have hlim2 : Tendsto (fun n : ℕ => ((F (t / (n : ℝ))) ^ n) ψ) atTop (nhds (F t ψ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [hF_pow n hn]
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [heq]
  dsimp [F]
  have hmax : max t 0 = t := max_eq_left ht
  refine congrArg (fun S : FockSpace ℌ →L[ℂ] FockSpace ℌ => S ψ) ?_
  ext φ n; simp [secondQuantContraction_apply, hmax]

/-- Power-series uniqueness on `(0, 1]`: if `∑ ‖c n‖ < ∞` and `∑' n, c n * t^n = 0` for all
`t ∈ (0, 1]`, then `c n = 0` for all `n`. -/
private lemma power_series_eq_zero {c : ℕ → ℂ} (hsum : Summable fun n => ‖c n‖)
    (h0 : ∀ t : ℝ, 0 < t → t ≤ 1 → ∑' n : ℕ, c n * (t : ℂ) ^ n = 0) :
    ∀ n, c n = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖c k‖ ≤ t * ∑' m : ℕ, ‖c (k + 1 + m)‖ := fun t ht ht1 => by
      have hsumm_t : Summable (fun n : ℕ => c n * (t : ℂ) ^ n) := by
        refine Summable.of_norm_bounded (g := fun n => ‖c n‖) hsum fun n => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht1)
      have hsplit := hsumm_t.sum_add_tsum_nat_add (k + 1)
      rw [h0 t ht ht1] at hsplit
      have hfin : ∑ i ∈ Finset.range (k + 1), c i * (t : ℂ) ^ i = c k * (t : ℂ) ^ k := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ i ∈ Finset.range k, c i * (t : ℂ) ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
        rw [hprev, zero_add]
      rw [hfin] at hsplit
      have htail : ∑' m : ℕ, c (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)) =
          (t : ℂ) ^ k * ((t : ℂ) * ∑' m : ℕ, c (k + 1 + m) * (t : ℂ) ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [add_comm m (k + 1), pow_add, pow_add, pow_one]; ring
      rw [htail] at hsplit
      have hfactor : (t : ℂ) ^ k * (c k + (t : ℂ) * ∑' m : ℕ, c (k + 1 + m) * (t : ℂ) ^ m) = 0 := by
        linear_combination hsplit
      have htk : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht.ne')
      have hck : c k = -((t : ℂ) * ∑' m : ℕ, c (k + 1 + m) * (t : ℂ) ^ m) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfactor).resolve_left htk)
      rw [hck, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      gcongr
      have hshift : Summable (fun m : ℕ => ‖c (k + 1 + m)‖) :=
        (summable_nat_add_iff (k + 1)).mpr hsum |>.congr fun m => by rw [add_comm m (k + 1)]
      refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded
        (g := fun m => ‖c (k + 1 + m)‖) hshift fun m => ?_)).trans ?_
      · rw [norm_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht1)
      · refine Summable.tsum_le_tsum (fun m => ?_) ?_ hshift
        · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht1)
        · exact Summable.of_norm_bounded (g := fun m => ‖c (k + 1 + m)‖) hshift fun m => by
            rw [norm_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
            exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht1)
    by_contra hne
    have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
    let M : ℝ := ∑' m : ℕ, ‖c (k + 1 + m)‖
    have hM0 : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
    let t : ℝ := min 1 (‖c k‖ / (2 * (M + 1)))
    have ht : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle := hbound t ht (min_le_left _ _)
    have hlt : t * M < ‖c k‖ := by
      have ht2 : t ≤ ‖c k‖ / (2 * (M + 1)) := min_le_right _ _
      calc t * M ≤ (‖c k‖ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right ht2 hM0
        _ < (‖c k‖ / (2 * (M + 1))) * (2 * (M + 1)) := by gcongr; linarith
        _ = ‖c k‖ := div_mul_cancel₀ _ (by positivity)
    linarith

lemma sectorIncl_expVec_mem_finiteParticleCore (V : Submodule ℂ ℌ) {h : ℌ} (hh : h ∈ V) (n : ℕ) :
    sectorIncl n (expVec h n) ∈ finiteParticleCore V := by
  refine Submodule.mem_iSup_of_mem n ?_
  refine ⟨expVec h n, ?_, rfl⟩
  rw [expVec_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun _ => h, fun _ => hh, (SymHilbert.symTprod_const n h).symm⟩

/-- **Finite-particle core → exponential-vector core**:
If `A` is a closed operator (in particular, self-adjoint) with core `finiteParticleCore V`,
and for every `h ∈ V` the sector images `A (sectorIncl n (expVec h n))` are absolutely summable,
then:
1. `expVec h ∈ D(A)` with `A (expVec h) = ∑' n, A (sectorIncl n (expVec h n))`, and
2. `span { expVec h | h ∈ V }` is also a core of `A`. -/
theorem hasCore_expVec_of_hasCore_finiteParticleCore [CompleteSpace ℌ]
    (A : SelfAdjointOperator (FockSpace ℌ)) (V : Submodule ℂ ℌ)
    (hcore : A.toPMap.HasCore (finiteParticleCore V))
    (hsumm : ∀ h : V,
      Summable fun n : ℕ =>
        ‖A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩‖) :
    (∀ h : V, ∃ hmem : expVec (h : ℌ) ∈ A.toPMap.domain,
        A.toPMap ⟨expVec (h : ℌ), hmem⟩ =
          ∑' n : ℕ, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩) ∧
    A.toPMap.HasCore
      (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}) := by
  -- Step 1: By closedness of `A`, every `expVec h` (`h ∈ V`) lies in `D(A)` with the tsum formula.
  have hexp_mem : ∀ h : V, ∃ hmem : expVec (h : ℌ) ∈ A.toPMap.domain,
      A.toPMap ⟨expVec (h : ℌ), hmem⟩ =
        ∑' n : ℕ, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩ := fun h => by
    have hsum_v : HasSum (fun n : ℕ => sectorIncl n (expVec (h : ℌ) n)) (expVec (h : ℌ)) :=
      hasSum_sectorIncl (expVec (h : ℌ))
    have hsum_A : HasSum
        (fun n : ℕ => A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩)
        (∑' n : ℕ, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩) :=
      (Summable.of_norm (hsumm h)).hasSum
    have hpair : Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.range N, sectorIncl n (expVec (h : ℌ) n),
          ∑ n ∈ Finset.range N, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩))
        atTop
        (nhds (expVec (h : ℌ),
          ∑' n : ℕ, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩)) :=
      hsum_v.tendsto_sum_nat.prodMk_nhds hsum_A.tendsto_sum_nat
    have hmem_graph : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, sectorIncl n (expVec (h : ℌ) n),
          ∑ n ∈ Finset.range N, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩) ∈
          (A.toPMap.graph : Set (FockSpace ℌ × FockSpace ℌ)) := fun N => by
      have hdom : ∑ n ∈ Finset.range N, sectorIncl n (expVec (h : ℌ) n) ∈ A.toPMap.domain :=
        Submodule.sum_mem _ fun n _ => hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      refine ⟨⟨_, hdom⟩, rfl, ?_⟩
      have heq : (⟨∑ n ∈ Finset.range N, sectorIncl n (expVec (h : ℌ) n), hdom⟩ :
          A.toPMap.domain) =
          ∑ n ∈ Finset.range N, (⟨sectorIncl n (expVec (h : ℌ) n),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩ : A.toPMap.domain) := by
        ext : 1; simp
      change A.toPMap.toFun ⟨∑ n ∈ Finset.range N, sectorIncl n (expVec (h : ℌ) n), hdom⟩ = _
      rw [heq, map_sum]; rfl
    have hlim_mem := A.isClosed.mem_of_tendsto hpair (Eventually.of_forall hmem_graph)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hlim_mem
    rcases hlim_mem with ⟨⟨u, hu⟩, hu_eq, hAu_eq⟩
    dsimp at hu_eq hAu_eq
    subst hu_eq
    exact ⟨hu, hAu_eq⟩
  refine ⟨hexp_mem, ?_⟩
  -- Step 2: `HasCore E` via orthogonal complement in `WithLp 2 (FockSpace ℌ × FockSpace ℌ)`.
  set E : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}
  have hE_le : E ≤ A.toPMap.domain := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact (hexp_mem h).choose
  refine ⟨hE_le, ?_⟩
  have hclE : (A.toPMap.domRestrict E).IsClosable :=
    A.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hclF : (A.toPMap.domRestrict (finiteParticleCore V)).IsClosable :=
    A.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  -- Suffices to show `graph (A|_F) ⊆ closure (graph (A|_E))`.
  suffices hsub : ((A.toPMap.domRestrict (finiteParticleCore V)).graph :
      Set (FockSpace ℌ × FockSpace ℌ)) ⊆
      _root_.closure ((A.toPMap.domRestrict E).graph : Set (FockSpace ℌ × FockSpace ℌ)) by
    have hcl_le : (A.toPMap.domRestrict E).closure ≤ A.toPMap := by
      have h1 := A.isClosed.isClosable.closure_mono
        (LinearPMap.domRestrict_le : A.toPMap.domRestrict E ≤ A.toPMap)
      have hA_cl : A.toPMap.closure = A.toPMap := LinearPMap.eq_of_eq_graph
        (A.isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
          A.isClosed.submodule_topologicalClosure_eq)
      rwa [hA_cl] at h1
    apply le_antisymm hcl_le
    conv_lhs => rw [← hcore.2]
    refine LinearPMap.le_of_le_graph ?_
    intro p hp
    rw [← hclF.graph_closure_eq_closure_graph] at hp
    rw [← hclE.graph_closure_eq_closure_graph]
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hp ⊢
    exact closure_minimal hsub isClosed_closure hp
  -- Embed graphs as submodules of the Hilbert space `G := WithLp 2 (FockSpace ℌ × FockSpace ℌ)`.
  let toL2 : (FockSpace ℌ × FockSpace ℌ) ≃ₗ[ℂ] WithLp 2 (FockSpace ℌ × FockSpace ℌ) :=
    (WithLp.linearEquiv 2 ℂ (FockSpace ℌ × FockSpace ℌ)).symm
  let ME : Submodule ℂ (WithLp 2 (FockSpace ℌ × FockSpace ℌ)) :=
    (A.toPMap.domRestrict E).graph.map toL2.toLinearMap
  let MF : Submodule ℂ (WithLp 2 (FockSpace ℌ × FockSpace ℌ)) :=
    (A.toPMap.domRestrict (finiteParticleCore V)).graph.map toL2.toLinearMap
  have horth : MEᗮ ≤ MFᗮ := by
    intro η hη
    rw [Submodule.mem_orthogonal] at hη ⊢
    rintro z ⟨⟨u, w⟩, huw, rfl⟩
    change (u, w) ∈ (A.toPMap.domRestrict (finiteParticleCore V)).graph at huw
    rw [LinearPMap.mem_graph_iff] at huw
    rcases huw with ⟨⟨x, hx_F, hx_dom⟩, hu_eq, hw_eq⟩
    dsimp at hu_eq hw_eq
    subst hu_eq hw_eq
    -- Unpack `η ∈ MEᗮ` as `∀ h : V, ⟪η.1, expVec h⟫ + ⟪η.2, A (expVec h)⟫ = 0`.
    have hη_exp : ∀ h : V,
        ⟪(WithLp.ofLp η).1, expVec (h : ℌ)⟫_ℂ +
        ⟪(WithLp.ofLp η).2, A.toPMap ⟨expVec (h : ℌ), (hexp_mem h).choose⟩⟫_ℂ = 0 := fun h => by
      have hmem : toL2 (expVec (h : ℌ), A.toPMap ⟨expVec (h : ℌ), (hexp_mem h).choose⟩) ∈ ME := by
        refine ⟨(expVec (h : ℌ), A.toPMap ⟨expVec (h : ℌ), (hexp_mem h).choose⟩), ?_, rfl⟩
        change (expVec (h : ℌ), A.toPMap ⟨expVec (h : ℌ), (hexp_mem h).choose⟩) ∈
          (A.toPMap.domRestrict E).graph
        rw [LinearPMap.mem_graph_iff]
        exact ⟨⟨expVec (h : ℌ), Submodule.subset_span ⟨h, rfl⟩, (hexp_mem h).choose⟩, rfl, rfl⟩
      have h0 := hη _ hmem
      rw [← inner_conj_symm, map_eq_zero] at h0
      simpa [WithLp.prod_inner_apply, toL2] using h0
    -- By power series in `t ∈ (0, 1]`, every sector `sectorIncl n (symPow n h)` is orthogonal!
    have hη_pow : ∀ (n : ℕ) (h : V),
        ⟪(WithLp.ofLp η).1, sectorIncl n (SymHilbert.symPow n (h : ℌ))⟫_ℂ +
        ⟪(WithLp.ofLp η).2, A.toPMap ⟨sectorIncl n (SymHilbert.symPow n (h : ℌ)),
          hcore.1 (by
            refine Submodule.mem_iSup_of_mem n ⟨SymHilbert.symPow n (h : ℌ),
              Submodule.subset_span ⟨fun _ => (h : ℌ), fun _ => h.2,
                (SymHilbert.symTprod_const n (h : ℌ)).symm⟩, rfl⟩)⟩⟫_ℂ = 0 := by
      intro n h
      let c : ℕ → ℂ := fun m =>
        ⟪(WithLp.ofLp η).1, sectorIncl m (expVec (h : ℌ) m)⟫_ℂ +
        ⟪(WithLp.ofLp η).2, A.toPMap ⟨sectorIncl m (expVec (h : ℌ) m),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 m)⟩⟫_ℂ
      have hc_sum : Summable fun m => ‖c m‖ := by
        have h1 : Summable fun m => ‖(WithLp.ofLp η).1‖ * ‖expVec (h : ℌ) m‖ := by
          have hs_e : Summable fun m : ℕ => ‖expVec (h : ℌ) m‖ := by
            have hsum_exp : Summable fun m : ℕ => ‖h.1‖ ^ m / Real.sqrt (Nat.factorial m : ℝ) := by
              have hsq : Summable fun m : ℕ => ((‖h.1‖ + 1) ^ m / (Nat.factorial m : ℝ)) :=
                Real.summable_pow_div_factorial (‖h.1‖ + 1)
              -- Actually `‖expVec h m‖ = ‖h‖^m / √(m!) ≤ (‖h‖^2)^m / m! + 1`? No, by CS with `2^{-m}`:
              -- `‖h‖^m / √(m!) = (2^{-m/2}) * ((2‖h‖^2)^m / m!)^{1/2} ≤ 2^{-m} + (2‖h‖^2)^m / m!`!
              have hdom : Summable fun m : ℕ =>
                  (2⁻¹ : ℝ) ^ m + (2 * ‖h.1‖ ^ 2) ^ m / (Nat.factorial m : ℝ) :=
                (summable_geometric_of_lt_one (by positivity) (by norm_num)).add
                  (Real.summable_pow_div_factorial (2 * ‖h.1‖ ^ 2))
              refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom
              have hab : ‖h.1‖ ^ m / Real.sqrt (Nat.factorial m : ℝ) =
                  Real.sqrt ((2⁻¹ : ℝ) ^ m) *
                    Real.sqrt ((2 * ‖h.1‖ ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
                rw [← Real.sqrt_mul (by positivity), mul_div_assoc', ← mul_pow,
                  show (2⁻¹ : ℝ) * (2 * ‖h.1‖ ^ 2) = ‖h.1‖ ^ 2 by ring,
                  Real.sqrt_div (by positivity), ← pow_mul, mul_comm 2 m, pow_mul,
                  Real.sqrt_sq (pow_nonneg (norm_nonneg _) m)]
              rw [hab]
              have hsq1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m)
              have hsq2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 * ‖h.1‖ ^ 2) ^ m / (Nat.factorial m : ℝ))
              nlinarith [sq_nonneg (Real.sqrt ((2⁻¹ : ℝ) ^ m) -
                Real.sqrt ((2 * ‖h.1‖ ^ 2) ^ m / (Nat.factorial m : ℝ)))]
            refine hsum_exp.congr fun m => ?_
            rw [expVec_apply, norm_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), SymHilbert.norm_symPow, div_eq_inv_mul]
          exact hs_e.mul_left _
        have h2 : Summable fun m => ‖(WithLp.ofLp η).2‖ *
            ‖A.toPMap ⟨sectorIncl m (expVec (h : ℌ) m),
              hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 m)⟩‖ :=
          (hsumm h).mul_left _
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h1.add h2)
        calc ‖c m‖
            ≤ ‖⟪(WithLp.ofLp η).1, sectorIncl m (expVec (h : ℌ) m)⟫_ℂ‖ +
              ‖⟪(WithLp.ofLp η).2, A.toPMap ⟨sectorIncl m (expVec (h : ℌ) m), _⟩⟫_ℂ‖ :=
              norm_add_le _ _
          _ ≤ ‖(WithLp.ofLp η).1‖ * ‖sectorIncl m (expVec (h : ℌ) m)‖ +
              ‖(WithLp.ofLp η).2‖ * ‖A.toPMap ⟨sectorIncl m (expVec (h : ℌ) m), _⟩‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ = ‖(WithLp.ofLp η).1‖ * ‖expVec (h : ℌ) m‖ +
              ‖(WithLp.ofLp η).2‖ * ‖A.toPMap ⟨sectorIncl m (expVec (h : ℌ) m), _⟩‖ := by
              rw [(sectorIncl m).norm_map]
      have hc_zero : ∀ t : ℝ, 0 < t → t ≤ 1 → ∑' m : ℕ, c m * (t : ℂ) ^ m = 0 := by
        intro t _ _
        let th : V := ⟨(t : ℂ) • (h : ℌ), Submodule.smul_mem V (t : ℂ) h.2⟩
        have hscale : ∀ m : ℕ, expVec (th : ℌ) m = (t : ℂ) ^ m • expVec (h : ℌ) m := fun m => by
          rw [expVec_apply, expVec_apply, SymHilbert.symPow_smul, smul_comm]
        have hA_th := (hexp_mem th).choose_spec
        have h0 := hη_exp th
        rw [hA_th] at h0
        have hsum1 : HasSum (fun m : ℕ => ⟪(WithLp.ofLp η).1, sectorIncl m (expVec (th : ℌ) m)⟫_ℂ)
            ⟪(WithLp.ofLp η).1, expVec (th : ℌ)⟫_ℂ :=
          (hasSum_sectorIncl (expVec (th : ℌ))).map (innerSL ℂ (WithLp.ofLp η).1)
            (innerSL ℂ (WithLp.ofLp η).1).continuous
        have hsum2 : HasSum
            (fun m : ℕ => ⟪(WithLp.ofLp η).2, A.toPMap ⟨sectorIncl m (expVec (th : ℌ) m),
              hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V th.2 m)⟩⟫_ℂ)
            ⟪(WithLp.ofLp η).2, ∑' m : ℕ, A.toPMap ⟨sectorIncl m (expVec (th : ℌ) m),
              hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V th.2 m)⟩⟫_ℂ :=
          (Summable.of_norm (hsumm th)).hasSum.map (innerSL ℂ (WithLp.ofLp η).2)
            (innerSL ℂ (WithLp.ofLp η).2).continuous
        have hsum_tot := hsum1.add hsum2
        rw [h0] at hsum_tot
        rw [← hsum_tot.tsum_eq]
        refine tsum_congr fun m => ?_
        have hsec : sectorIncl m (expVec (th : ℌ) m) = (t : ℂ) ^ m • sectorIncl m (expVec (h : ℌ) m) := by
          rw [hscale m, map_smul]
        have hA_sec : A.toPMap ⟨sectorIncl m (expVec (th : ℌ) m),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V th.2 m)⟩ =
            (t : ℂ) ^ m • A.toPMap ⟨sectorIncl m (expVec (h : ℌ) m),
              hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 m)⟩ := by
          have heq : (⟨sectorIncl m (expVec (th : ℌ) m),
              hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V th.2 m)⟩ : A.toPMap.domain) =
              (t : ℂ) ^ m • ⟨sectorIncl m (expVec (h : ℌ) m),
                hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 m)⟩ := by
            ext : 1; exact hsec
          rw [heq, A.toPMap.map_smul]
        rw [hA_sec, hsec, inner_smul_right, inner_smul_right]
        dsimp [c]; ring
      have hcn := power_series_eq_zero hc_sum hc_zero n
      change ⟪(WithLp.ofLp η).1, sectorIncl n (expVec (h : ℌ) n)⟫_ℂ +
        ⟪(WithLp.ofLp η).2, A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩⟫_ℂ = 0 at hcn
      have hfac_ne : (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')
      have hsec_eq : sectorIncl n (expVec (h : ℌ) n) =
          (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ • sectorIncl n (SymHilbert.symPow n (h : ℌ)) := by
        rw [expVec_apply, map_smul]
      have hA_eq : A.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
          hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩ =
          (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ •
            A.toPMap ⟨sectorIncl n (SymHilbert.symPow n (h : ℌ)),
              hcore.1 (Submodule.mem_iSup_of_mem n ⟨SymHilbert.symPow n (h : ℌ),
                Submodule.subset_span ⟨fun _ => (h : ℌ), fun _ => h.2,
                  (SymHilbert.symTprod_const n (h : ℌ)).symm⟩, rfl⟩)⟩ := by
        have heq : (⟨sectorIncl n (expVec (h : ℌ) n),
            hcore.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩ : A.toPMap.domain) =
            (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ •
              ⟨sectorIncl n (SymHilbert.symPow n (h : ℌ)),
                hcore.1 (Submodule.mem_iSup_of_mem n ⟨SymHilbert.symPow n (h : ℌ),
                  Submodule.subset_span ⟨fun _ => (h : ℌ), fun _ => h.2,
                    (SymHilbert.symTprod_const n (h : ℌ)).symm⟩, rfl⟩)⟩ := by
          ext : 1; exact hsec_eq
        rw [heq, A.toPMap.map_smul]
      rw [hA_eq, hsec_eq, inner_smul_right, inner_smul_right, ← mul_add] at hcn
      exact (mul_eq_zero.mp hcn).resolve_left hfac_ne
    -- Now prove the orthogonal pairing vanishes on all of `finiteParticleCore V`!
    have hvanish : ∀ (ψ : FockSpace ℌ) (hψ : ψ ∈ finiteParticleCore V),
        ⟪(WithLp.ofLp η).1, ψ⟫_ℂ + ⟪(WithLp.ofLp η).2, A.toPMap ⟨ψ, hcore.1 hψ⟩⟫_ℂ = 0 := by
      -- Define the kernel submodule `K ≤ finiteParticleCore V`.
      let K : Submodule ℂ (FockSpace ℌ) :=
        { carrier := {ψ | ∃ hψ : ψ ∈ finiteParticleCore V,
            ⟪(WithLp.ofLp η).1, ψ⟫_ℂ + ⟪(WithLp.ofLp η).2, A.toPMap ⟨ψ, hcore.1 hψ⟩⟫_ℂ = 0}
          add_mem' := by
            rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
            refine ⟨Submodule.add_mem _ ha hb, ?_⟩
            have heq : (⟨a + b, hcore.1 (Submodule.add_mem _ ha hb)⟩ : A.toPMap.domain) =
                ⟨a, hcore.1 ha⟩ + ⟨b, hcore.1 hb⟩ := rfl
            rw [heq, A.toPMap.map_add, inner_add_right, inner_add_right]
            linear_combination ha0 + hb0
          zero_mem' := ⟨Submodule.zero_mem _, by
            have h0 : A.toPMap ⟨0, hcore.1 (Submodule.zero_mem _)⟩ = 0 := A.toPMap.map_zero
            rw [h0, inner_zero_right, inner_zero_right, add_zero]⟩
          smul_mem' := by
            rintro r a ⟨ha, ha0⟩
            refine ⟨Submodule.smul_mem _ r ha, ?_⟩
            have heq : (⟨r • a, hcore.1 (Submodule.smul_mem _ r ha)⟩ : A.toPMap.domain) =
                r • ⟨a, hcore.1 ha⟩ := rfl
            rw [heq, A.toPMap.map_smul, inner_smul_right, inner_smul_right]
            linear_combination r * ha0 }
      have hFK : finiteParticleCore V ≤ K := by
        dsimp [finiteParticleCore]
        refine iSup_le fun n => Submodule.map_le_iff_le_comap.mpr ?_
        rw [Submodule.span_le]
        rintro _ ⟨y, hyV, rfl⟩
        change sectorIncl n (SymHilbert.symTprod y) ∈ K
        have hpol := congrArg (sectorIncl n) (polarization_symTprod y)
        rw [map_sum, map_smul] at hpol
        have hsum_mem : ∑ s : Finset (Fin n),
            sectorIncl n (((-1 : ℂ) ^ (n - s.card)) • SymHilbert.symPow n (∑ i ∈ s, y i)) ∈ K := by
          refine Submodule.sum_mem K fun s _ => ?_
          rw [map_smul]
          refine Submodule.smul_mem K _ ?_
          have hsV : ∑ i ∈ s, y i ∈ V := Submodule.sum_mem V fun i _ => hyV i
          exact ⟨Submodule.mem_iSup_of_mem n ⟨SymHilbert.symPow n (∑ i ∈ s, y i),
            Submodule.subset_span ⟨fun _ => ∑ i ∈ s, y i, fun _ => hsV,
              (SymHilbert.symTprod_const n _).symm⟩, rfl⟩,
            hη_pow n ⟨∑ i ∈ s, y i, hsV⟩⟩
        rw [hpol] at hsum_mem
        have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have := Submodule.smul_mem K (Nat.factorial n : ℂ)⁻¹ hsum_mem
        rwa [inv_smul_smul₀ hfac_ne] at this
      intro ψ hψ
      exact (hFK hψ).2
    have h0 := hvanish x hx_F
    change ⟪toL2 (x, A.toPMap ⟨x, hx_dom⟩), η⟫_ℂ = 0
    rw [← inner_conj_symm, map_eq_zero]
    simpa [WithLp.prod_inner_apply, toL2] using h0
  -- `MEᗮ ≤ MFᗮ → MF ≤ ME.topologicalClosure`!
  have hMF_le : MF ≤ ME.topologicalClosure := by
    have : CompleteSpace ME.topologicalClosure :=
      ME.isClosed_topologicalClosure.completeSpace_coe
    have : ME.topologicalClosure.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have hcl_orth : ME.topologicalClosureᗮ ≤ MFᗮ :=
      (Submodule.orthogonal_le ME.le_topologicalClosure).trans horth
    have h1 : MFᗮᗮ ≤ ME.topologicalClosureᗮᗮ := Submodule.orthogonal_le hcl_orth
    rw [Submodule.orthogonal_orthogonal (K := ME.topologicalClosure)] at h1
    exact le_trans (Submodule.le_orthogonal_orthogonal MF) h1
  intro p hp
  have hp_mem : toL2 p ∈ ME.topologicalClosure := hMF_le ⟨p, hp, rfl⟩
  have hcont : Continuous (WithLp.linearEquiv 2 ℂ (FockSpace ℌ × FockSpace ℌ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (FockSpace ℌ) (FockSpace ℌ)).continuous
  have hinv_mem : p ∈ _root_.closure ((A.toPMap.domRestrict E).graph : Set (FockSpace ℌ × FockSpace ℌ)) := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hp_mem
    have hpre := continuous_iff_isClosed.mp hcont
      (_root_.closure ((A.toPMap.domRestrict E).graph : Set (FockSpace ℌ × FockSpace ℌ)))
      isClosed_closure
    have hsub_cl : (ME : Set _) ⊆
        (WithLp.linearEquiv 2 ℂ (FockSpace ℌ × FockSpace ℌ)) ⁻¹'
          _root_.closure ((A.toPMap.domRestrict E).graph : Set (FockSpace ℌ × FockSpace ℌ)) := by
      rintro _ ⟨q, hq, rfl⟩
      exact subset_closure (by simpa [toL2] using hq)
    have hmem := (hpre.closure_subset_iff.mpr hsub_cl) hp_mem
    simpa [toL2] using hmem
  exact hinv_mem

end FockExpVecCalculus

/-! ### Section 3: `ChernoffFiberData`, `chernoffKernel`, `chernoffQOp`, and `chernoffStep` -/

/-- General minimal-coupling fiber Hamiltonian data on an arbitrary 1-photon Hilbert space `ℌ`
and spatial dimension `d`:
`H(P) = (c / 2) ∑_μ (P_μ - P_{f,μ} - e Φ(u_μ))² + dΓ(ω)`.
Covers both continuum `TransversePhotonSpace d` and finite-mode momentum lattices. -/
structure ChernoffFiberData (d : ℕ) (ℌ : Type*)
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] where
  c : ℝ
  hc : 0 < c
  e : ℝ
  ω : SelfAdjointOperator ℌ
  hω_nonneg : ω.toPMap.IsSemiboundedBelow 0
  shiftU : (Fin d → ℝ) → (ℌ ≃ₗᵢ[ℂ] ℌ)
  shiftU_zero : shiftU 0 = LinearIsometryEquiv.refl ℂ ℌ
  shiftU_add : ∀ z₁ z₂ x, shiftU (z₁ + z₂) x = shiftU z₁ (shiftU z₂ x)
  shiftU_continuous : ∀ x, Continuous (fun z => shiftU z x)
  u : Fin d → ℌ

namespace ChernoffFiberData

variable {d : ℕ} {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (D : ChernoffFiberData d ℌ)

lemma shiftU_symm (z : Fin d → ℝ) : (D.shiftU z).symm = D.shiftU (-z) := by
  ext x
  apply (D.shiftU z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← D.shiftU_add, add_neg_cancel, D.shiftU_zero]
  rfl

/-- Midpoint Stratonovich coupling vector `g_z = (e / 2) ∑_μ z_μ (u_μ + U_z u_μ)`. -/
def chernoffCoupling (z : Fin d → ℝ) : ℌ :=
  ((D.e / 2 : ℝ) : ℂ) • ∑ μ : Fin d, ((z μ : ℝ) : ℂ) • (D.u μ + D.shiftU z (D.u μ))

lemma chernoffCoupling_zero : D.chernoffCoupling 0 = 0 := by
  simp [chernoffCoupling]

lemma shiftU_neg_chernoffCoupling (z : Fin d → ℝ) :
    D.shiftU (-z) (D.chernoffCoupling z) = -D.chernoffCoupling (-z) := by
  simp only [chernoffCoupling, map_smul, map_sum, map_add, ← D.shiftU_add, neg_add_cancel,
    D.shiftU_zero, LinearIsometryEquiv.coe_refl, id_eq, Pi.neg_apply, Complex.ofReal_neg, neg_smul,
    Finset.sum_neg_distrib, smul_neg, neg_neg]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => by rw [add_comm]

lemma continuous_chernoffCoupling : Continuous D.chernoffCoupling := by
  unfold chernoffCoupling
  refine continuous_const.smul (continuous_finsetSum _ fun μ _ => ?_)
  exact (Complex.continuous_ofReal.comp (continuous_apply μ)).smul
    (continuous_const.add (D.shiftU_continuous (D.u μ)))

lemma norm_chernoffCoupling_le (z : Fin d → ℝ) :
    ‖D.chernoffCoupling z‖ ≤ |D.e| * (∑ μ : Fin d, ‖D.u μ‖) * ‖z‖ := by
  unfold chernoffCoupling
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc |D.e| / 2 * ‖∑ μ : Fin d, ((z μ : ℝ) : ℂ) • (D.u μ + D.shiftU z (D.u μ))‖
      ≤ |D.e| / 2 * ∑ μ : Fin d, ‖((z μ : ℝ) : ℂ) • (D.u μ + D.shiftU z (D.u μ))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ |D.e| / 2 * ∑ μ : Fin d, ‖z‖ * (2 * ‖D.u μ‖) := by
        gcongr with μ
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hz : |z μ| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm z μ
        have hu : ‖D.u μ + D.shiftU z (D.u μ)‖ ≤ 2 * ‖D.u μ‖ := by
          calc ‖D.u μ + D.shiftU z (D.u μ)‖
              ≤ ‖D.u μ‖ + ‖D.shiftU z (D.u μ)‖ := norm_add_le _ _
            _ = 2 * ‖D.u μ‖ := by rw [(D.shiftU z).norm_map]; ring
        exact mul_le_mul hz hu (norm_nonneg _) (norm_nonneg z)
    _ = |D.e| * (∑ μ : Fin d, ‖D.u μ‖) * ‖z‖ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Strong continuity of `z ↦ secondQuantUnitary (D.shiftU z) ψ`. -/
lemma continuous_secondQuantUnitary_shiftU (ψ : FockSpace ℌ) :
    Continuous (fun z : Fin d → ℝ => secondQuantUnitary (D.shiftU z) ψ) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  have hdense : Dense ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Submodule ℂ (FockSpace ℌ)) :
      Set (FockSpace ℌ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, dense_span_expVec ℌ]; rfl
  have hcont_span : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))),
      Continuous (fun z : Fin d → ℝ => secondQuantUnitary (D.shiftU z) φ) := by
    intro φ hφ_mem
    induction hφ_mem using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, rfl⟩
      have hEq : (fun z : Fin d → ℝ => secondQuantUnitary (D.shiftU z) (expVec f)) =
          fun z => expVec (D.shiftU z f) := funext fun z => expVec_apply_secondQuantUnitary _ _
      rw [hEq]
      exact continuous_expVec.comp (D.shiftU_continuous f)
    | zero => simpa using continuous_const
    | add x y _ _ ihx ihy =>
      have hEq : (fun z : Fin d → ℝ => secondQuantUnitary (D.shiftU z) (x + y)) =
          fun z => secondQuantUnitary (D.shiftU z) x + secondQuantUnitary (D.shiftU z) y :=
        funext fun z => map_add _ _ _
      rw [hEq]; exact ihx.add ihy
    | smul c x _ ihx =>
      have hEq : (fun z : Fin d → ℝ => secondQuantUnitary (D.shiftU z) (c • x)) =
          fun z => c • secondQuantUnitary (D.shiftU z) x :=
        funext fun z => map_smul _ _ _
      rw [hEq]; exact Continuous.const_smul ihx c
  obtain ⟨φ, hφ_ball, hφ_mem⟩ := Metric.dense_iff.mp hdense ψ (ε / 3) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (hcont_span φ hφ_mem) z₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hφ_ball
  rw [dist_eq_norm]
  have hφ_norm : ‖ψ - φ‖ < ε / 3 := by simpa [norm_sub_rev] using hφ_ball
  have hmid : ‖secondQuantUnitary (D.shiftU z) φ - secondQuantUnitary (D.shiftU z₀) φ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ z hz
  calc ‖secondQuantUnitary (D.shiftU z) ψ - secondQuantUnitary (D.shiftU z₀) ψ‖
      = ‖secondQuantUnitary (D.shiftU z) (ψ - φ) +
          (secondQuantUnitary (D.shiftU z) φ - secondQuantUnitary (D.shiftU z₀) φ) -
          secondQuantUnitary (D.shiftU z₀) (ψ - φ)‖ := by
        simp only [map_sub]; congr 1; abel
    _ ≤ ‖secondQuantUnitary (D.shiftU z) (ψ - φ) +
          (secondQuantUnitary (D.shiftU z) φ - secondQuantUnitary (D.shiftU z₀) φ)‖ +
        ‖secondQuantUnitary (D.shiftU z₀) (ψ - φ)‖ := norm_sub_le _ _
    _ ≤ (‖secondQuantUnitary (D.shiftU z) (ψ - φ)‖ +
          ‖secondQuantUnitary (D.shiftU z) φ - secondQuantUnitary (D.shiftU z₀) φ‖) +
        ‖secondQuantUnitary (D.shiftU z₀) (ψ - φ)‖ := by gcongr; exact norm_add_le _ _
    _ = ‖ψ - φ‖ + ‖secondQuantUnitary (D.shiftU z) φ - secondQuantUnitary (D.shiftU z₀) φ‖ +
        ‖ψ - φ‖ := by
        rw [(secondQuantUnitary (D.shiftU z)).norm_map,
          (secondQuantUnitary (D.shiftU z₀)).norm_map]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Pointwise Chernoff kernel unitary:
`K_P(z) = e^{i P · z} e^{-i Φ(g_z)} Γ(U_z)`. -/
def chernoffKernel (P z : Fin d → ℝ) : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  (secondQuantUnitary (D.shiftU z)).trans
    ((expField (-1) (D.chernoffCoupling z)).trans
      (phaseUnitary (FockSpace ℌ)
        (Complex.exp (Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ)))
        (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])))

lemma chernoffKernel_apply (P z : Fin d → ℝ) (ψ : FockSpace ℌ) :
    D.chernoffKernel P z ψ =
      Complex.exp (Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ)) •
        expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z) ψ) := by
  simp [chernoffKernel, phaseUnitary_apply]

lemma chernoffKernel_zero (P : Fin d → ℝ) :
    D.chernoffKernel P 0 = LinearIsometryEquiv.refl ℂ (FockSpace ℌ) := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  rw [chernoffKernel_apply]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul, chernoffCoupling_zero, D.shiftU_zero]
  have h1 : expField (-1) (0 : ℌ) = LinearIsometryEquiv.refl ℂ (FockSpace ℌ) := by
    simp [expField, weylOp_zero]
  have h2 : secondQuantUnitary (LinearIsometryEquiv.refl ℂ ℌ) =
      LinearIsometryEquiv.refl ℂ (FockSpace ℌ) := by
    refine LinearIsometryEquiv.ext fun φ => ?_
    have hclm : (secondQuantUnitary (LinearIsometryEquiv.refl ℂ ℌ)).toLinearIsometry.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (FockSpace ℌ) :=
      ext_expVec fun f => by
        change secondQuantUnitary (LinearIsometryEquiv.refl ℂ ℌ) (expVec f) = expVec f
        rw [expVec_apply_secondQuantUnitary]; rfl
    exact congrArg (fun T => T φ) hclm
  rw [h1, h2]
  rfl

/-- Exact adjoint symmetry `K_P(z)⁻¹ = K_P(-z)`. -/
lemma chernoffKernel_symm (P z : Fin d → ℝ) :
    (D.chernoffKernel P z).symm = D.chernoffKernel P (-z) := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  apply (D.chernoffKernel P z).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [chernoffKernel_apply, chernoffKernel_apply, map_smul, map_smul, smul_smul, ← Complex.exp_add]
  have hphase : Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ) +
      Complex.I * ((∑ μ : Fin d, P μ * (-z) μ : ℝ) : ℂ) = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg,
      add_neg_cancel]
  rw [hphase, Complex.exp_zero, one_smul]
  -- Move `secondQuantUnitary (D.shiftU z)` past `expField (-1) (D.chernoffCoupling (-z))`!
  have hcomm : secondQuantUnitary (D.shiftU z)
      (expField (-1) (D.chernoffCoupling (-z)) (secondQuantUnitary (D.shiftU (-z)) ψ)) =
      expField (-1) (D.shiftU z (D.chernoffCoupling (-z)))
        (secondQuantUnitary (D.shiftU z) (secondQuantUnitary (D.shiftU (-z)) ψ)) := by
    simp only [expField, secondQuantUnitary_weylOp, map_smul]
  rw [hcomm]
  have hshift_cancel : secondQuantUnitary (D.shiftU z) (secondQuantUnitary (D.shiftU (-z)) ψ) = ψ := by
    rw [← D.shiftU_symm z, ← secondQuantUnitary_symm, LinearIsometryEquiv.apply_symm_apply]
  rw [hshift_cancel]
  have hg_sym : D.shiftU z (D.chernoffCoupling (-z)) = -D.chernoffCoupling z := by
    have h := D.shiftU_neg_chernoffCoupling (-z)
    simpa [neg_neg] using h
  rw [hg_sym]
  simp only [expField, smul_neg, ← weylOp_symm, LinearIsometryEquiv.apply_symm_apply]

lemma inner_chernoffKernel_left (P z : Fin d → ℝ) (φ ψ : FockSpace ℌ) :
    ⟪D.chernoffKernel P z φ, ψ⟫_ℂ = ⟪φ, D.chernoffKernel P (-z) ψ⟫_ℂ := by
  rw [← D.chernoffKernel_symm P z]
  simpa [LinearIsometryEquiv.apply_symm_apply] using
    (D.chernoffKernel P z).inner_map_map φ ((D.chernoffKernel P z).symm ψ)

lemma continuous_chernoffKernel_apply (P : Fin d → ℝ) (ψ : FockSpace ℌ) :
    Continuous (fun z : Fin d → ℝ => D.chernoffKernel P z ψ) := by
  have hphase : Continuous (fun z : Fin d → ℝ =>
      Complex.exp (Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ))) := by
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_apply μ)
  have hU := D.continuous_secondQuantUnitary_shiftU ψ
  have hg := D.continuous_chernoffCoupling
  -- Joint continuity `(g, φ) ↦ weylOp g φ` via triangle inequality + `‖weylOp g‖ = 1`!
  have hW : Continuous (fun z : Fin d → ℝ =>
      expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z) ψ)) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    have hcont1 : Continuous (fun z : Fin d → ℝ =>
        expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z₀) ψ)) := by
      have harg : Continuous (fun z : Fin d → ℝ =>
          (Complex.I * ((-1 : ℝ) : ℂ)) • D.chernoffCoupling z) := continuous_const.smul hg
      exact (continuous_weylOp_apply _).comp harg
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp hcont1 z₀ (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp hU z₀ (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz => ?_⟩
    rw [dist_eq_norm]
    have h1 := hδ₁ z (hz.trans_le (min_le_left _ _))
    have h2 := hδ₂ z (hz.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2
    calc ‖expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z) ψ) -
            expField (-1) (D.chernoffCoupling z₀) (secondQuantUnitary (D.shiftU z₀) ψ)‖
        = ‖expField (-1) (D.chernoffCoupling z)
            (secondQuantUnitary (D.shiftU z) ψ - secondQuantUnitary (D.shiftU z₀) ψ) +
          (expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z₀) ψ) -
            expField (-1) (D.chernoffCoupling z₀) (secondQuantUnitary (D.shiftU z₀) ψ))‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖expField (-1) (D.chernoffCoupling z)
            (secondQuantUnitary (D.shiftU z) ψ - secondQuantUnitary (D.shiftU z₀) ψ)‖ +
          ‖expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z₀) ψ) -
            expField (-1) (D.chernoffCoupling z₀) (secondQuantUnitary (D.shiftU z₀) ψ)‖ :=
          norm_add_le _ _
      _ = ‖secondQuantUnitary (D.shiftU z) ψ - secondQuantUnitary (D.shiftU z₀) ψ‖ +
          ‖expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z₀) ψ) -
            expField (-1) (D.chernoffCoupling z₀) (secondQuantUnitary (D.shiftU z₀) ψ)‖ := by
          rw [(expField (-1) (D.chernoffCoupling z)).norm_map]
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  have hEq : (fun z : Fin d → ℝ => D.chernoffKernel P z ψ) =
      (fun z : Fin d → ℝ =>
        Complex.exp (Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ)) •
          expField (-1) (D.chernoffCoupling z) (secondQuantUnitary (D.shiftU z) ψ)) :=
    funext fun z => D.chernoffKernel_apply P z ψ
  rw [hEq]
  exact hphase.smul hW

lemma integrable_chernoffKernel_apply (P : Fin d → ℝ) (τ : ℝ) (ψ : FockSpace ℌ) :
    Integrable (fun w : Fin d → ℝ =>
      D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ) (stdGaussPi d) := by
  have hcont : Continuous (fun w : Fin d → ℝ =>
      D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ) := by
    refine (D.continuous_chernoffKernel_apply P ψ).comp ?_
    exact continuous_pi fun μ => continuous_const.mul (continuous_apply μ)
  refine (integrable_const ‖ψ‖).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [(D.chernoffKernel P _).norm_map]

/-- Kinetic Chernoff step operator:
`Q_τ(P) ψ = ∫ w, K_P(√(c τ) w) ψ ∂(stdGaussPi d)` (with `max τ 0` so `Q_τ(P) = 1` for `τ ≤ 0`). -/
def chernoffQOp (P : Fin d → ℝ) (τ : ℝ) : FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ
        ∂(stdGaussPi d)
      map_add' := fun ψ₁ ψ₂ => by
        simp_rw [map_add]
        exact integral_add (D.integrable_chernoffKernel_apply P τ ψ₁)
          (D.integrable_chernoffKernel_apply P τ ψ₂)
      map_smul' := fun c ψ => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
    1
    (fun ψ => by
      rw [one_mul]
      calc ‖∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ ∂(stdGaussPi d)‖
          ≤ ∫ w, ‖D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ‖ ∂(stdGaussPi d) :=
            norm_integral_le_integral_norm _
        _ = ∫ _, ‖ψ‖ ∂(stdGaussPi d) := by
            congr 1; ext w; exact (D.chernoffKernel P _).norm_map ψ
        _ = ‖ψ‖ := by simp)

lemma chernoffQOp_apply (P : Fin d → ℝ) (τ : ℝ) (ψ : FockSpace ℌ) :
    D.chernoffQOp P τ ψ =
      ∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ ∂(stdGaussPi d) := rfl

lemma norm_chernoffQOp_le_one (P : Fin d → ℝ) (τ : ℝ) : ‖D.chernoffQOp P τ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma chernoffQOp_zero (P : Fin d → ℝ) : D.chernoffQOp P 0 = 1 := by
  ext ψ
  rw [chernoffQOp_apply]
  have hz : ∀ w : Fin d → ℝ, (fun μ => Real.sqrt (D.c * max (0 : ℝ) 0) * w μ) = 0 := fun w => by
    ext μ; simp
  have h1 : ∀ w : Fin d → ℝ,
      D.chernoffKernel P (fun μ => Real.sqrt (D.c * max (0 : ℝ) 0) * w μ) ψ = ψ := fun w => by
    rw [hz w, D.chernoffKernel_zero]; rfl
  simp_rw [h1]
  simp

lemma chernoffQOp_isSelfAdjoint (P : Fin d → ℝ) (τ : ℝ) :
    IsSelfAdjoint (D.chernoffQOp P τ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪D.chernoffQOp P τ φ, ψ⟫_ℂ = ⟪φ, D.chernoffQOp P τ ψ⟫_ℂ
  rw [chernoffQOp_apply, chernoffQOp_apply]
  have hL : ⟪∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) φ ∂(stdGaussPi d), ψ⟫_ℂ =
      ∫ w, ⟪D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) φ, ψ⟫_ℂ ∂(stdGaussPi d) := by
    have h1 := ((innerSL ℂ ψ).integral_comp_comm (D.integrable_chernoffKernel_apply P τ φ)).symm
    have h2 : ⟪∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) φ ∂(stdGaussPi d), ψ⟫_ℂ =
        conj ((innerSL ℂ ψ) (∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) φ
          ∂(stdGaussPi d))) := by
      rw [innerSL_apply_apply, inner_conj_symm]
    rw [h2, h1, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_conj_symm]
  have hR : ⟪φ, ∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ ∂(stdGaussPi d)⟫_ℂ =
      ∫ w, ⟪φ, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ⟫_ℂ ∂(stdGaussPi d) := by
    exact ((innerSL ℂ φ).integral_comp_comm (D.integrable_chernoffKernel_apply P τ ψ)).symm
  rw [hL, hR]
  have hswap : ∀ w : Fin d → ℝ,
      ⟪D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) φ, ψ⟫_ℂ =
      ⟪φ, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * (-w) μ) ψ⟫_ℂ := fun w => by
    rw [D.inner_chernoffKernel_left]
    have hz : -(fun μ => Real.sqrt (D.c * max τ 0) * w μ) =
        fun μ => Real.sqrt (D.c * max τ 0) * (-w) μ := by ext μ; simp
    rw [hz]
  simp_rw [hswap]
  exact integral_stdGaussPi_neg d (fun w =>
    ⟪φ, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) ψ⟫_ℂ)

/-- Strong continuity `Q_τ(P) ψ → ψ` as `τ → 0⁺`. -/
lemma chernoffQOp_tendsto_self (P : Fin d → ℝ) (ψ : FockSpace ℌ) :
    Tendsto (fun τ : ℝ => D.chernoffQOp P τ ψ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ψ) := by
  have hlim : ∫ _ : Fin d → ℝ, ψ ∂(stdGaussPi d) = ψ := by simp
  conv_rhs => rw [← hlim]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖ψ‖) ?_ ?_
    (integrable_const ‖ψ‖) ?_
  · exact Eventually.of_forall fun τ => (D.integrable_chernoffKernel_apply P τ ψ).aestronglyMeasurable
  · exact Eventually.of_forall fun τ => Eventually.of_forall fun w => by
      rw [(D.chernoffKernel P _).norm_map]
  · refine Eventually.of_forall fun w => ?_
    have h0 : Tendsto (fun τ : ℝ => (fun μ => Real.sqrt (D.c * max τ 0) * w μ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : Fin d → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro μ
      have hsq : Tendsto (fun τ : ℝ => Real.sqrt (D.c * max τ 0) * w μ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (D.c * max 0 0) * w μ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_id.max continuous_const))).mul
            continuous_const).continuousAt
      simpa using hsq
    have hK := (D.continuous_chernoffKernel_apply P ψ).continuousAt.tendsto.comp h0
    have hK0 : D.chernoffKernel P 0 ψ = ψ := by rw [D.chernoffKernel_zero]; rfl
    rw [hK0] at hK
    exact hK

/-- Half-step free-field heat contraction `Γ(e^{-(τ/2) ω})`. -/
def chernoffHalfHeat (τ : ℝ) : FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  secondQuantContraction (expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2))
    (by
      simpa [Real.exp_zero] using
        norm_expNegSemigroup_le D.ω ⟨0, D.hω_nonneg⟩ D.hω_nonneg (by positivity))

lemma chernoffHalfHeat_eq_expNegSemigroup {τ : ℝ} (hτ : 0 ≤ τ) :
    D.chernoffHalfHeat τ =
      expNegSemigroup (dGamma D.ω) ⟨0, dGamma_isSemiboundedBelow_zero D.ω D.hω_nonneg⟩ (τ / 2) := by
  rw [expNegSemigroup_dGamma_eq_secondQuantContraction D.ω D.hω_nonneg (τ / 2) (by positivity)]
  ext φ n
  simp [chernoffHalfHeat, secondQuantContraction_apply, max_eq_left hτ]

lemma chernoffHalfHeat_zero : D.chernoffHalfHeat 0 = 1 := by
  rw [D.chernoffHalfHeat_eq_expNegSemigroup le_rfl, zero_div]
  exact expNegSemigroup_zero (dGamma D.ω)
    (⟨0, dGamma_isSemiboundedBelow_zero D.ω D.hω_nonneg⟩ : (dGamma D.ω).toPMap.BddBelow)

lemma norm_chernoffHalfHeat_le_one (τ : ℝ) : ‖D.chernoffHalfHeat τ‖ ≤ 1 :=
  norm_secondQuantContraction_le _ _

lemma chernoffHalfHeat_isSelfAdjoint (τ : ℝ) : IsSelfAdjoint (D.chernoffHalfHeat τ) := by
  dsimp [chernoffHalfHeat]
  change ContinuousLinearMap.adjoint _ = _
  rw [secondQuantContraction_adjoint]
  have hsa : ContinuousLinearMap.adjoint (expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2)) =
      expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2) :=
    expNegSemigroup_isSelfAdjoint D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2)
  ext ψ n
  simp [secondQuantContraction_apply, hsa]

/-- Symmetric Chernoff–Trotter step operator:
`F_P(τ) = Γ(e^{-(τ/2) ω}) Q_τ(P) Γ(e^{-(τ/2) ω})`. -/
def chernoffStep (P : Fin d → ℝ) (τ : ℝ) : FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  (D.chernoffHalfHeat τ).comp ((D.chernoffQOp P τ).comp (D.chernoffHalfHeat τ))

lemma chernoffStep_zero (P : Fin d → ℝ) : D.chernoffStep P 0 = 1 := by
  simp [chernoffStep, chernoffHalfHeat_zero, chernoffQOp_zero]
  rfl

lemma norm_chernoffStep_le_one (P : Fin d → ℝ) (τ : ℝ) : ‖D.chernoffStep P τ‖ ≤ 1 := by
  calc ‖D.chernoffStep P τ‖
      ≤ ‖D.chernoffHalfHeat τ‖ * ‖(D.chernoffQOp P τ).comp (D.chernoffHalfHeat τ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖D.chernoffQOp P τ‖ * ‖D.chernoffHalfHeat τ‖) :=
        mul_le_mul (D.norm_chernoffHalfHeat_le_one τ)
          (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact D.norm_chernoffQOp_le_one P τ
        · exact D.norm_chernoffHalfHeat_le_one τ
    _ = 1 := by norm_num

lemma chernoffStep_isSelfAdjoint (P : Fin d → ℝ) (τ : ℝ) : IsSelfAdjoint (D.chernoffStep P τ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  dsimp [chernoffStep]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
  have hH : ContinuousLinearMap.adjoint (D.chernoffHalfHeat τ) = D.chernoffHalfHeat τ :=
    D.chernoffHalfHeat_isSelfAdjoint τ
  have hQ : ContinuousLinearMap.adjoint (D.chernoffQOp P τ) = D.chernoffQOp P τ :=
    D.chernoffQOp_isSelfAdjoint P τ
  rw [hH, hQ, ContinuousLinearMap.comp_assoc]

/-! ### Section 4: Second-Order Taylor Calculus & Right Derivative of `chernoffQOp` / `chernoffStep` -/

/-- Helper to pass cleanly from `ℝ`-scalar multiplication to `ℂ`-scalar multiplication
without triggering `Complex.coe_smul` simplification loops. -/
private lemma real_smul_eq_ofReal_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x]; rfl

/-- Variant for the `ℝ`-scalar multiplication induced via `InnerProductSpace ℂ` (used by generic
operator lemmas such as `chernoff_product_formula` and `expNegSemigroup_tendsto_deriv_zero`). -/
private lemma inner_rsmul_eq_ofReal_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x]; rfl

omit [CompleteSpace ℌ] in
/-- Norm bound on `create2ExpVec u v h = a*(u) a*(v) Exp(h)`. -/
lemma norm_create2ExpVec_le (u v h : ℌ) :
    ‖create2ExpVec u v h‖ ≤ ((1 + ‖h‖) ^ 2 + 1) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by
  let η : createDomain u := ⟨createExpVec v h, createExpVec_mem_createDomain u v h⟩
  have hsq := norm_create_sq_eq u η
  have hnorm_sum : ‖create2ExpVec u v h‖ ≤ ‖annihilate u η‖ + ‖u‖ * ‖createExpVec v h‖ :=
    le_add_of_sq_eq_add_sq (norm_nonneg _) (norm_nonneg _) (by positivity)
      (by simpa [create2ExpVec, η, mul_pow] using hsq)
  have hann : ‖annihilate u η‖ ≤ (1 + ‖h‖ * (1 + ‖h‖)) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by
    change ‖annihilate u ⟨createExpVec v h, createExpVec_mem_createDomain u v h⟩‖ ≤ _
    rw [annihilate_createExpVec]
    have h1 : ‖⟪u, v⟫_ℂ • expVec h‖ ≤ Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by
      rw [norm_smul, norm_expVec]
      calc ‖⟪u, v⟫_ℂ‖ * Real.exp (‖h‖ ^ 2 / 2)
          ≤ (‖u‖ * ‖v‖) * Real.exp (‖h‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm u v) (Real.exp_pos _).le
        _ = Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by ring
    have h2 : ‖⟪u, h⟫_ℂ • createExpVec v h‖ ≤
        ‖h‖ * (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by
      rw [norm_smul]
      calc ‖⟪u, h⟫_ℂ‖ * ‖createExpVec v h‖
          ≤ (‖u‖ * ‖h‖) * ((1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖v‖) :=
            mul_le_mul (norm_inner_le_norm u h) (norm_createExpVec_le v h)
              (norm_nonneg _) (by positivity)
        _ = ‖h‖ * (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by ring
    calc ‖⟪u, v⟫_ℂ • expVec h + ⟪u, h⟫_ℂ • createExpVec v h‖
        ≤ ‖⟪u, v⟫_ℂ • expVec h‖ + ‖⟪u, h⟫_ℂ • createExpVec v h‖ := norm_add_le _ _
      _ ≤ Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ +
          ‖h‖ * (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := add_le_add h1 h2
      _ = (1 + ‖h‖ * (1 + ‖h‖)) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by ring
  have hcr : ‖u‖ * ‖createExpVec v h‖ ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by
    calc ‖u‖ * ‖createExpVec v h‖
        ≤ ‖u‖ * ((1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_createExpVec_le v h) (norm_nonneg u)
      _ = (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by ring
  calc ‖create2ExpVec u v h‖
      ≤ (1 + ‖h‖ * (1 + ‖h‖)) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ +
          (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := hnorm_sum.trans (add_le_add hann hcr)
    _ = ((1 + ‖h‖) ^ 2 + 1) * Real.exp (‖h‖ ^ 2 / 2) * ‖u‖ * ‖v‖ := by ring

omit [CompleteSpace ℌ] in
lemma continuous_createExpVec_left (h : ℌ) : Continuous (fun v : ℌ => createExpVec v h) := by
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  set K := (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2)
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hsub : createExpVec v h - createExpVec v₀ h = createExpVec (v - v₀) h := by
    have h1 := createExpVec_add_left (v - v₀) v₀ h
    rw [sub_add_cancel] at h1
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [hsub]
  calc ‖createExpVec (v - v₀) h‖
      ≤ K * ‖v - v₀‖ := norm_createExpVec_le (v - v₀) h
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hv hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

omit [CompleteSpace ℌ] in
lemma tendsto_create2ExpVec_diag {ι : Type*} {l : Filter ι} {f : ι → ℌ} {v h : ℌ}
    (hf : Tendsto f l (nhds v)) :
    Tendsto (fun i => create2ExpVec (f i) (f i) h) l (nhds (create2ExpVec v v h)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := ((1 + ‖h‖) ^ 2 + 1) * Real.exp (‖h‖ ^ 2 / 2)
  have hK : 0 < K := by positivity
  have h1 : ∀ᶠ i in l, ‖f i - v‖ < min 1 (ε / (K * (2 * ‖v‖ + 1))) := by
    have hpos : 0 < min 1 (ε / (K * (2 * ‖v‖ + 1))) :=
      lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [Metric.tendsto_nhds.mp hf _ hpos] with i hi
    rwa [dist_eq_norm] at hi
  filter_upwards [h1] with i hi
  rw [dist_eq_norm]
  have hsub : create2ExpVec (f i) (f i) h - create2ExpVec v v h =
      create2ExpVec (f i - v) (f i) h + create2ExpVec v (f i - v) h := by
    have hL : create2ExpVec (f i) (f i) h - create2ExpVec v (f i) h =
        create2ExpVec (f i - v) (f i) h := by
      have h0 := create2ExpVec_add_left (f i - v) v (f i) h
      rw [sub_add_cancel] at h0; exact (eq_sub_of_add_eq h0.symm).symm
    have hR : create2ExpVec v (f i) h - create2ExpVec v v h =
        create2ExpVec v (f i - v) h := by
      have h0 := create2ExpVec_add_right v (f i - v) v h
      rw [sub_add_cancel] at h0; exact (eq_sub_of_add_eq h0.symm).symm
    rw [← hL, ← hR]; abel
  rw [hsub]
  have hfi_le : ‖f i‖ ≤ ‖v‖ + 1 := by
    have hlt1 : ‖f i - v‖ < 1 := hi.trans_le (min_le_left _ _)
    calc ‖f i‖ = ‖(f i - v) + v‖ := by congr 1; abel
      _ ≤ ‖f i - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 + ‖v‖ := by linarith
      _ = ‖v‖ + 1 := by ring
  have hlt2 : ‖f i - v‖ < ε / (K * (2 * ‖v‖ + 1)) := hi.trans_le (min_le_right _ _)
  calc ‖create2ExpVec (f i - v) (f i) h + create2ExpVec v (f i - v) h‖
      ≤ ‖create2ExpVec (f i - v) (f i) h‖ + ‖create2ExpVec v (f i - v) h‖ := norm_add_le _ _
    _ ≤ K * ‖f i - v‖ * ‖f i‖ + K * ‖v‖ * ‖f i - v‖ :=
        add_le_add (norm_create2ExpVec_le _ _ _) (norm_create2ExpVec_le _ _ _)
    _ ≤ K * ‖f i - v‖ * (‖v‖ + 1) + K * ‖v‖ * ‖f i - v‖ := by gcongr
    _ = K * (2 * ‖v‖ + 1) * ‖f i - v‖ := by ring
    _ < K * (2 * ‖v‖ + 1) * (ε / (K * (2 * ‖v‖ + 1))) :=
        mul_lt_mul_of_pos_left hlt2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

omit [CompleteSpace ℌ] in
/-- **Uniform quadratic bound for symmetric 2nd differences of `exp(S) • expVec (h + δ)`**:
whenever `0 ≤ r ≤ 1`, linear norms are `O(r)` and symmetric sums are `O(r²)`, the symmetric
combination `exp(S⁺) • expVec (h + δ⁺) + exp(S⁻) • expVec (h + δ⁻) - 2 • expVec h` is `O(r²)`
with an explicit constant depending only on `‖h‖, A₁, A₂, B₁, B₂`. -/
lemma norm_symm_second_diff_exp_expVec_le (h : ℌ) {S₁ S₂ : ℂ} {δ₁ δ₂ : ℌ}
    {r A₁ A₂ B₁ B₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA1 : 0 ≤ A₁) (_hA2 : 0 ≤ A₂) (hB1 : 0 ≤ B₁) (_hB2 : 0 ≤ B₂)
    (hS1 : ‖S₁‖ ≤ A₁ * r) (hS2 : ‖S₂‖ ≤ A₁ * r) (hSsum : ‖S₁ + S₂‖ ≤ A₂ * r ^ 2)
    (hδ1 : ‖δ₁‖ ≤ B₁ * r) (hδ2 : ‖δ₂‖ ≤ B₁ * r) (hδsum : ‖δ₁ + δ₂‖ ≤ B₂ * r ^ 2) :
    ‖Complex.exp S₁ • expVec (h + δ₁) + Complex.exp S₂ • expVec (h + δ₂) -
        (2 : ℂ) • expVec h‖ ≤
      (A₂ * Real.exp (‖h‖ ^ 2 / 2) +
       (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * B₂ +
       Real.exp A₁ * A₁ ^ 2 * Real.exp ((‖h‖ + B₁) ^ 2 / 2) +
       2 * A₁ * (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ +
       2 * (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2) *
        r ^ 2 := by
  let RS1 : ℂ := Complex.exp S₁ - (1 + S₁)
  let RS2 : ℂ := Complex.exp S₂ - (1 + S₂)
  let RE1 : FockSpace ℌ := expVec (h + δ₁) - expVec h - createExpVec δ₁ h
  let RE2 : FockSpace ℌ := expVec (h + δ₂) - expVec h - createExpVec δ₂ h
  have hdecomp :
      Complex.exp S₁ • expVec (h + δ₁) + Complex.exp S₂ • expVec (h + δ₂) - (2 : ℂ) • expVec h =
        (S₁ + S₂) • expVec h + createExpVec (δ₁ + δ₂) h +
        (RS1 • expVec (h + δ₁) + RS2 • expVec (h + δ₂)) +
        (S₁ • (expVec (h + δ₁) - expVec h) + S₂ • (expVec (h + δ₂) - expVec h)) +
        (RE1 + RE2) := by
    rw [createExpVec_add_left]
    have h1 : Complex.exp S₁ = 1 + S₁ + RS1 := by dsimp [RS1]; ring
    have h2 : Complex.exp S₂ = 1 + S₂ + RS2 := by dsimp [RS2]; ring
    rw [h1, h2]
    dsimp [RE1, RE2]
    module
  rw [hdecomp]
  have hS1_le : ‖S₁‖ ≤ A₁ := hS1.trans (mul_le_of_le_one_right hA1 hr1)
  have hS2_le : ‖S₂‖ ≤ A₁ := hS2.trans (mul_le_of_le_one_right hA1 hr1)
  have hδ1_le : ‖δ₁‖ ≤ B₁ := hδ1.trans (mul_le_of_le_one_right hB1 hr1)
  have hδ2_le : ‖δ₂‖ ≤ B₁ := hδ2.trans (mul_le_of_le_one_right hB1 hr1)
  have hRS_bound : ∀ (S : ℂ), ‖S‖ ≤ A₁ * r → ‖S‖ ≤ A₁ →
      ‖Complex.exp S - (1 + S)‖ ≤ Real.exp A₁ * A₁ ^ 2 / 2 * r ^ 2 := fun S hSr hSA => by
    have hsum2 : ∑ k ∈ Finset.range 2, S ^ k / (Nat.factorial k : ℂ) = 1 + S := by
      simp [Finset.sum_range_succ]
    have hbd := norm_exp_sub_sum_le S 2
    rw [hsum2] at hbd
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac] at hbd
    calc ‖Complex.exp S - (1 + S)‖
        ≤ ‖S‖ ^ 2 / 2 * Real.exp ‖S‖ := hbd
      _ ≤ (A₁ * r) ^ 2 / 2 * Real.exp A₁ := by gcongr
      _ = Real.exp A₁ * A₁ ^ 2 / 2 * r ^ 2 := by ring
  have hexp_bound : ∀ δ : ℌ, ‖δ‖ ≤ B₁ → ‖expVec (h + δ)‖ ≤ Real.exp ((‖h‖ + B₁) ^ 2 / 2) :=
    fun δ hδ => by
      rw [norm_expVec]
      apply Real.exp_le_exp.mpr
      have htri : ‖h + δ‖ ≤ ‖h‖ + B₁ := (norm_add_le h δ).trans (by linarith)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
  have hdiff_bound : ∀ δ : ℌ, ‖δ‖ ≤ B₁ * r → ‖δ‖ ≤ B₁ →
      ‖expVec (h + δ) - expVec h‖ ≤
        (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ * r :=
    fun δ hδr hδB => by
      have hbd := norm_expVec_sub_le h δ
      have h1 : 2 * ‖h‖ + ‖δ‖ + 1 ≤ 2 * ‖h‖ + B₁ + 1 := by linarith
      have h2 : Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) ≤
          Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : ‖δ‖ ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδB 2
        have hmul : ‖h‖ * ‖δ‖ ≤ ‖h‖ * B₁ := mul_le_mul_of_nonneg_left hδB (norm_nonneg h)
        linarith
      calc ‖expVec (h + δ) - expVec h‖
          ≤ (2 * ‖h‖ + ‖δ‖ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ := hbd
        _ ≤ (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * (B₁ * r) := by
            gcongr
        _ = (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ * r := by ring
  have hRE_bound : ∀ δ : ℌ, ‖δ‖ ≤ B₁ * r → ‖δ‖ ≤ B₁ →
      ‖expVec (h + δ) - expVec h - createExpVec δ h‖ ≤
        (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2 * r ^ 2 :=
    fun δ hδr hδB => by
      have hbd := norm_expVec_taylor1_le h δ
      have h1 : (2 * ‖h‖ + 2 * ‖δ‖ + 2) ^ 2 ≤ (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) ≤
          Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : ‖δ‖ ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδB 2
        have hmul : ‖h‖ * ‖δ‖ ≤ ‖h‖ * B₁ := mul_le_mul_of_nonneg_left hδB (norm_nonneg h)
        linarith
      calc ‖expVec (h + δ) - expVec h - createExpVec δ h‖
          ≤ (2 * ‖h‖ + 2 * ‖δ‖ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δ‖ + ‖δ‖ ^ 2 / 2) * ‖δ‖ ^ 2 := hbd
        _ ≤ (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * (B₁ * r) ^ 2 := by
            gcongr
        _ = (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2 * r ^ 2 := by ring
  have ht1 : ‖(S₁ + S₂) • expVec h‖ ≤ A₂ * Real.exp (‖h‖ ^ 2 / 2) * r ^ 2 := by
    rw [norm_smul, norm_expVec]
    calc ‖S₁ + S₂‖ * Real.exp (‖h‖ ^ 2 / 2)
        ≤ (A₂ * r ^ 2) * Real.exp (‖h‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hSsum (Real.exp_pos _).le
      _ = A₂ * Real.exp (‖h‖ ^ 2 / 2) * r ^ 2 := by ring
  have ht2 : ‖createExpVec (δ₁ + δ₂) h‖ ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * B₂ * r ^ 2 := by
    calc ‖createExpVec (δ₁ + δ₂) h‖
        ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * ‖δ₁ + δ₂‖ := norm_createExpVec_le _ _
      _ ≤ (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * (B₂ * r ^ 2) := by gcongr
      _ = (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * B₂ * r ^ 2 := by ring
  have ht3 : ‖RS1 • expVec (h + δ₁) + RS2 • expVec (h + δ₂)‖ ≤
      Real.exp A₁ * A₁ ^ 2 * Real.exp ((‖h‖ + B₁) ^ 2 / 2) * r ^ 2 := by
    calc ‖RS1 • expVec (h + δ₁) + RS2 • expVec (h + δ₂)‖
        ≤ ‖RS1‖ * ‖expVec (h + δ₁)‖ + ‖RS2‖ * ‖expVec (h + δ₂)‖ := by
          simpa [norm_smul] using norm_add_le (RS1 • expVec (h + δ₁)) (RS2 • expVec (h + δ₂))
      _ ≤ (Real.exp A₁ * A₁ ^ 2 / 2 * r ^ 2) * Real.exp ((‖h‖ + B₁) ^ 2 / 2) +
          (Real.exp A₁ * A₁ ^ 2 / 2 * r ^ 2) * Real.exp ((‖h‖ + B₁) ^ 2 / 2) :=
          add_le_add (mul_le_mul (hRS_bound S₁ hS1 hS1_le) (hexp_bound δ₁ hδ1_le) (norm_nonneg _) (by positivity))
            (mul_le_mul (hRS_bound S₂ hS2 hS2_le) (hexp_bound δ₂ hδ2_le) (norm_nonneg _) (by positivity))
      _ = Real.exp A₁ * A₁ ^ 2 * Real.exp ((‖h‖ + B₁) ^ 2 / 2) * r ^ 2 := by ring
  have ht4 : ‖S₁ • (expVec (h + δ₁) - expVec h) + S₂ • (expVec (h + δ₂) - expVec h)‖ ≤
      2 * A₁ * (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ * r ^ 2 := by
    calc ‖S₁ • (expVec (h + δ₁) - expVec h) + S₂ • (expVec (h + δ₂) - expVec h)‖
        ≤ ‖S₁‖ * ‖expVec (h + δ₁) - expVec h‖ + ‖S₂‖ * ‖expVec (h + δ₂) - expVec h‖ := by
          simpa [norm_smul] using norm_add_le (S₁ • (expVec (h + δ₁) - expVec h))
            (S₂ • (expVec (h + δ₂) - expVec h))
      _ ≤ (A₁ * r) * ((2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ * r) +
          (A₁ * r) * ((2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ * r) :=
          add_le_add
            (mul_le_mul hS1 (hdiff_bound δ₁ hδ1 hδ1_le) (norm_nonneg _) (by positivity))
            (mul_le_mul hS2 (hdiff_bound δ₂ hδ2 hδ2_le) (norm_nonneg _) (by positivity))
      _ = 2 * A₁ * (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ * r ^ 2 := by ring
  have ht5 : ‖RE1 + RE2‖ ≤
      2 * (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2 * r ^ 2 := by
    calc ‖RE1 + RE2‖ ≤ ‖RE1‖ + ‖RE2‖ := norm_add_le _ _
      _ ≤ (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2 * r ^ 2 +
          (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2 * r ^ 2 :=
          add_le_add (hRE_bound δ₁ hδ1 hδ1_le) (hRE_bound δ₂ hδ2 hδ2_le)
      _ = 2 * (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2 * r ^ 2 := by ring
  have htri :
      ‖(S₁ + S₂) • expVec h + createExpVec (δ₁ + δ₂) h +
        (RS1 • expVec (h + δ₁) + RS2 • expVec (h + δ₂)) +
        (S₁ • (expVec (h + δ₁) - expVec h) + S₂ • (expVec (h + δ₂) - expVec h)) +
        (RE1 + RE2)‖ ≤
      ‖(S₁ + S₂) • expVec h‖ + ‖createExpVec (δ₁ + δ₂) h‖ +
      ‖RS1 • expVec (h + δ₁) + RS2 • expVec (h + δ₂)‖ +
      ‖S₁ • (expVec (h + δ₁) - expVec h) + S₂ • (expVec (h + δ₂) - expVec h)‖ +
      ‖RE1 + RE2‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  calc _ ≤ _ := htri.trans (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5)
    _ = _ := by ring

omit [CompleteSpace ℌ] in
/-- **Pointwise 2nd-order symmetric difference limit** for `s ↦ exp(S s) • expVec (h + δ s)` as
`s → 0⁺`. -/
lemma tendsto_symm_second_diff_exp_expVec (h : ℌ) (S : ℝ → ℂ) (δ : ℝ → ℌ)
    {S₁ S₂ : ℂ} {f₁ f₂ : ℌ}
    (hS1 : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹) * S s) (nhdsWithin 0 ({0}ᶜ)) (nhds S₁))
    (hS2 : Tendsto (fun s : ℝ => ((s ^ 2 : ℝ) : ℂ)⁻¹ * (S s + S (-s)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds S₂))
    (hδ1 : Tendsto (fun s : ℝ => s⁻¹ • δ s) (nhdsWithin 0 ({0}ᶜ)) (nhds f₁))
    (hδ2 : Tendsto (fun s : ℝ => (s ^ 2)⁻¹ • (δ s + δ (-s)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds f₂)) :
    Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ • (Complex.exp (S s) • expVec (h + δ s) +
          Complex.exp (S (-s)) • expVec (h + δ (-s)) - (2 : ℂ) • expVec h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((S₁ ^ 2 + S₂) • expVec h + (2 * S₁) • createExpVec f₁ h +
        createExpVec f₂ h + create2ExpVec f₁ f₁ h)) := by
  have hsub_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
    nhdsWithin_mono 0 fun x hx => ne_of_gt hx
  have hneg_nhds : Tendsto (fun s : ℝ => -s) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_ne_zero.mpr (ne_of_gt hs)
  have hS1_pos : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹) * S s) (nhdsWithin 0 (Set.Ioi 0)) (nhds S₁) :=
    hS1.mono_left hsub_nhds
  have hS1_neg : Tendsto (fun s : ℝ => (((-s : ℝ) : ℂ)⁻¹) * S (-s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds S₁) := hS1.comp hneg_nhds
  have hδ1_pos : Tendsto (fun s : ℝ => s⁻¹ • δ s) (nhdsWithin 0 (Set.Ioi 0)) (nhds f₁) :=
    hδ1.mono_left hsub_nhds
  have hδ1_neg : Tendsto (fun s : ℝ => (-s)⁻¹ • δ (-s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds f₁) :=
    hδ1.comp hneg_nhds
  have hs0 : Tendsto (fun s : ℝ => s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hS0_pos : Tendsto S (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul := (Complex.continuous_ofReal.continuousAt.tendsto.comp hs0).mul hS1_pos
    rw [Complex.ofReal_zero, zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hS0_neg : Tendsto (fun s => S (-s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul := (Complex.continuous_ofReal.continuousAt.tendsto.comp hs0.neg).mul hS1_neg
    rw [neg_zero, Complex.ofReal_zero, zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : ((-s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hs))
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hδ0_pos : Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul := hs0.smul hδ1_pos
    rw [zero_smul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul]
  have hδ0_neg : Tendsto (fun s => δ (-s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul := hs0.neg.smul hδ1_neg
    rw [neg_zero, zero_smul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr (ne_of_gt hs)), one_smul]
  -- Remainder helper: given `S_a / a → S₁`, `δ_a / a → f₁`, `S_a → 0`, `δ_a → 0`,
  -- the 3rd-order remainder divided by `s^2` tends to `0`.
  have hrem_zero : ∀ (Sa : ℝ → ℂ) (δa : ℝ → ℌ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      Tendsto (fun s : ℝ => (((sgn * s : ℝ) : ℂ)⁻¹) * Sa s) (nhdsWithin 0 (Set.Ioi 0)) (nhds S₁) →
      Tendsto (fun s : ℝ => (sgn * s)⁻¹ • δa s) (nhdsWithin 0 (Set.Ioi 0)) (nhds f₁) →
      Tendsto Sa (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Tendsto δa (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ •
          ((Complex.exp (Sa s) - (1 + Sa s + Sa s ^ 2 / 2)) • expVec (h + δa s) +
           Sa s • (expVec (h + δa s) - expVec h - createExpVec (δa s) h) +
           (Sa s ^ 2 / 2) • (expVec (h + δa s) - expVec h) +
           (expVec (h + δa s) - expVec h - createExpVec (δa s) h -
             (2⁻¹ : ℂ) • create2ExpVec (δa s) (δa s) h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro Sa δa sgn hsgn hSa1 hδa1 hSa0 hδa0
    have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hδn0 : Tendsto (fun s => ‖δa s‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hδa0.norm
    have hE_lim : Tendsto (fun s => expVec (h + δa s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (expVec h)) := by
      have harg : Tendsto (fun s => h + δa s) (nhdsWithin 0 (Set.Ioi 0)) (nhds h) := by
        simpa using (tendsto_const_nhds (x := h)).add hδa0
      exact continuous_expVec.continuousAt.tendsto.comp harg
    -- Term R1: `(s^2)⁻¹ • (R3_S • E)` → `0`
    have hR1 : Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ • ((Complex.exp (Sa s) - (1 + Sa s + Sa s ^ 2 / 2)) • expVec (h + δa s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun s : ℝ =>
          Real.exp ‖Sa s‖ * ‖(((sgn * s : ℝ) : ℂ)⁻¹) * Sa s‖ ^ 2 * ‖Sa s‖ / 6 *
            ‖expVec (h + δa s)‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := ((((Real.continuous_exp.continuousAt.tendsto.comp hSa0.norm).mul
          (hSa1.norm.pow 2)).mul hSa0.norm).div_const 6).mul hE_lim.norm
        simpa using h
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum3 : ∑ k ∈ Finset.range 3, Sa s ^ k / (Nat.factorial k : ℂ) =
          1 + Sa s + Sa s ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      have hbd := norm_exp_sub_sum_le (Sa s) 3
      rw [hsum3] at hbd
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfac3] at hbd
      have hsq_eq : (s ^ 2)⁻¹ * ‖Sa s‖ ^ 3 = ‖(((sgn * s : ℝ) : ℂ)⁻¹) * Sa s‖ ^ 2 * ‖Sa s‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
          abs_of_pos hs, mul_pow, inv_pow]
        ring
      calc (s ^ 2)⁻¹ * (‖Complex.exp (Sa s) - (1 + Sa s + Sa s ^ 2 / 2)‖ * ‖expVec (h + δa s)‖)
          ≤ (s ^ 2)⁻¹ * ((‖Sa s‖ ^ 3 / 6 * Real.exp ‖Sa s‖) * ‖expVec (h + δa s)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)) (by positivity)
        _ = Real.exp ‖Sa s‖ * ((s ^ 2)⁻¹ * ‖Sa s‖ ^ 3) / 6 * ‖expVec (h + δa s)‖ := by ring
        _ = Real.exp ‖Sa s‖ * ‖(((sgn * s : ℝ) : ℂ)⁻¹) * Sa s‖ ^ 2 * ‖Sa s‖ / 6 *
              ‖expVec (h + δa s)‖ := by rw [hsq_eq]; ring
    -- Term R2: `(s^2)⁻¹ • (Sa • (E - E₀ - C₁))` → `0`
    have hR2 : Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ • (Sa s • (expVec (h + δa s) - expVec h - createExpVec (δa s) h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun s : ℝ =>
          ‖(((sgn * s : ℝ) : ℂ)⁻¹) * Sa s‖ *
            ((2 * ‖h‖ + 2 * ‖δa s‖ + 2) ^ 2 *
              Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δa s‖ + ‖δa s‖ ^ 2 / 2)) *
            ‖(sgn * s)⁻¹ • δa s‖ * ‖δa s‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hC : Tendsto (fun s : ℝ =>
            (2 * ‖h‖ + 2 * ‖δa s‖ + 2) ^ 2 *
              Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δa s‖ + ‖δa s‖ ^ 2 / 2))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds ((2 * ‖h‖ + 2 * 0 + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * 0 + 0 ^ 2 / 2))) := by
          refine (((tendsto_const_nhds.add (tendsto_const_nhds.mul hδn0)).add tendsto_const_nhds).pow 2).mul ?_
          exact Real.continuous_exp.continuousAt.tendsto.comp
            ((tendsto_const_nhds.add (tendsto_const_nhds.mul hδn0)).add ((hδn0.pow 2).div_const 2))
        have h := ((hSa1.norm.mul hC).mul hδa1.norm).mul hδn0
        simpa using h
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbd := norm_expVec_taylor1_le h (δa s)
      have hsq_eq : (s ^ 2)⁻¹ * (‖Sa s‖ * ‖δa s‖ ^ 2) =
          ‖(((sgn * s : ℝ) : ℂ)⁻¹) * Sa s‖ * ‖(sgn * s)⁻¹ • δa s‖ * ‖δa s‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_mul, hsgn_abs, one_mul, abs_of_pos hs]
        ring
      calc (s ^ 2)⁻¹ * (‖Sa s‖ * ‖expVec (h + δa s) - expVec h - createExpVec (δa s) h‖)
          ≤ (s ^ 2)⁻¹ * (‖Sa s‖ * ((2 * ‖h‖ + 2 * ‖δa s‖ + 2) ^ 2 *
              Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δa s‖ + ‖δa s‖ ^ 2 / 2) * ‖δa s‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (by positivity)
        _ = ((2 * ‖h‖ + 2 * ‖δa s‖ + 2) ^ 2 *
              Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δa s‖ + ‖δa s‖ ^ 2 / 2)) *
              ((s ^ 2)⁻¹ * (‖Sa s‖ * ‖δa s‖ ^ 2)) := by ring
        _ = ‖(((sgn * s : ℝ) : ℂ)⁻¹) * Sa s‖ *
              ((2 * ‖h‖ + 2 * ‖δa s‖ + 2) ^ 2 *
                Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * ‖δa s‖ + ‖δa s‖ ^ 2 / 2)) *
              ‖(sgn * s)⁻¹ • δa s‖ * ‖δa s‖ := by rw [hsq_eq]; ring
    -- Term R3: `(s^2)⁻¹ • ((Sa^2/2) • (E - E₀))` → `0`
    have hR3 : Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ • ((Sa s ^ 2 / 2) • (expVec (h + δa s) - expVec h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsc : Tendsto (fun s : ℝ => ((((sgn * s : ℝ) : ℂ)⁻¹) * Sa s) ^ 2 / 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (S₁ ^ 2 / 2)) := (hSa1.pow 2).div_const 2
      have hEsub : Tendsto (fun s => expVec (h + δa s) - expVec h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using hE_lim.sub (tendsto_const_nhds (x := expVec h))
      have h := hsc.smul hEsub
      rw [smul_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [real_smul_eq_ofReal_smul, smul_smul]
      congr 1
      have hsq_c : ((sgn * s : ℝ) : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [mul_pow]; norm_cast; rw [hsgn_sq, one_mul]
      rw [mul_pow, inv_pow, hsq_c]; push_cast; ring
    -- Term R4: `(s^2)⁻¹ • R3_E` → `0`
    have hR4 : Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ • (expVec (h + δa s) - expVec h - createExpVec (δa s) h -
          (2⁻¹ : ℂ) • create2ExpVec (δa s) (δa s) h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      by_cases hne : ∃ s₀ : ℝ, δa s₀ ≠ 0
      · rcases hne with ⟨s₀, hs₀⟩
        let δ₀ : ℌ := (‖δa s₀‖⁻¹ : ℝ) • δa s₀
        have hδ₀_norm : ‖δ₀‖ = 1 := by
          dsimp only [δ₀]
          rw [norm_smul, Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs₀)]
        obtain ⟨C, hC_nn, hC⟩ := norm_expVec_taylor2_le h δ₀
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun s : ℝ => C * ‖(sgn * s)⁻¹ • δa s‖ ^ 2 * ‖δa s‖)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hlim := ((tendsto_const_nhds (x := C)).mul (hδa1.norm.pow 2)).mul hδn0
          simpa using hlim
        have hsmall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖δa s‖ ≤ 1 := by
          filter_upwards [Metric.tendsto_nhds.mp hδa0 1 zero_lt_one] with s hs
          rw [dist_zero_right] at hs
          exact hs.le
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [self_mem_nhdsWithin, hsmall] with s hs hle1
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity)]
        have hbd := hC h le_rfl (δa s) (hδ₀_norm.symm ▸ hle1)
        have hsq_eq : (s ^ 2)⁻¹ * ‖δa s‖ ^ 3 = ‖(sgn * s)⁻¹ • δa s‖ ^ 2 * ‖δa s‖ := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul, abs_of_pos hs,
            mul_pow, inv_pow]
          ring
        calc (s ^ 2)⁻¹ * ‖expVec (h + δa s) - expVec h - createExpVec (δa s) h -
                (2⁻¹ : ℂ) • create2ExpVec (δa s) (δa s) h‖
            ≤ (s ^ 2)⁻¹ * (C * ‖δa s‖ ^ 3) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = C * ((s ^ 2)⁻¹ * ‖δa s‖ ^ 3) := by ring
          _ = C * ‖(sgn * s)⁻¹ • δa s‖ ^ 2 * ‖δa s‖ := by rw [hsq_eq]; ring
      · push Not at hne
        exact tendsto_const_nhds.congr fun s => by
          simp [hne s, createExpVec_zero_left, create2ExpVec_zero_left]
    have hsum := ((hR1.add hR2).add hR3).add hR4
    rw [add_zero, add_zero, add_zero] at hsum
    refine hsum.congr fun s => ?_
    simp only [smul_add]
  have hrem_pos := hrem_zero S δ 1 (Or.inl rfl) (by simpa using hS1_pos) (by simpa using hδ1_pos)
    hS0_pos hδ0_pos
  have hrem_neg := hrem_zero (fun s => S (-s)) (fun s => δ (-s)) (-1) (Or.inr rfl)
    (by simpa using hS1_neg) (by simpa using hδ1_neg) hS0_neg hδ0_neg
  -- Main terms:
  have hM1 : Tendsto (fun s : ℝ =>
      (((s ^ 2 : ℝ) : ℂ)⁻¹ * (S s + S (-s)) +
        (((s : ℂ)⁻¹ * S s) ^ 2 / 2 + ((((-s : ℝ) : ℂ)⁻¹) * S (-s)) ^ 2 / 2)) • expVec h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((S₁ ^ 2 + S₂) • expVec h)) := by
    have hlim := (hS2.add (((hS1_pos.pow 2).div_const 2).add ((hS1_neg.pow 2).div_const 2))).smul
      (tendsto_const_nhds (x := expVec h))
    have heq : S₂ + (S₁ ^ 2 / 2 + S₁ ^ 2 / 2) = S₁ ^ 2 + S₂ := by ring
    rwa [heq] at hlim
  have hM2 : Tendsto (fun s : ℝ =>
      (((s : ℂ)⁻¹) * S s) • createExpVec (s⁻¹ • δ s) h +
      ((((-s : ℝ) : ℂ)⁻¹) * S (-s)) • createExpVec ((-s)⁻¹ • δ (-s)) h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * S₁) • createExpVec f₁ h)) := by
    have h1 := hS1_pos.smul ((continuous_createExpVec_left h).continuousAt.tendsto.comp hδ1_pos)
    have h2 := hS1_neg.smul ((continuous_createExpVec_left h).continuousAt.tendsto.comp hδ1_neg)
    have hsum := h1.add h2
    have heq : S₁ • createExpVec f₁ h + S₁ • createExpVec f₁ h = (2 * S₁) • createExpVec f₁ h := by
      module
    rwa [heq] at hsum
  have hM3 : Tendsto (fun s : ℝ => createExpVec ((s ^ 2)⁻¹ • (δ s + δ (-s))) h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (createExpVec f₂ h)) :=
    (continuous_createExpVec_left h).continuousAt.tendsto.comp hδ2
  have hM4 : Tendsto (fun s : ℝ =>
      (2⁻¹ : ℂ) • create2ExpVec (s⁻¹ • δ s) (s⁻¹ • δ s) h +
      (2⁻¹ : ℂ) • create2ExpVec ((-s)⁻¹ • δ (-s)) ((-s)⁻¹ • δ (-s)) h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (create2ExpVec f₁ f₁ h)) := by
    have h1 := (tendsto_const_nhds (x := (2⁻¹ : ℂ))).smul
      (tendsto_create2ExpVec_diag (h := h) hδ1_pos)
    have h2 := (tendsto_const_nhds (x := (2⁻¹ : ℂ))).smul
      (tendsto_create2ExpVec_diag (h := h) hδ1_neg)
    have hsum := h1.add h2
    have heq : (2⁻¹ : ℂ) • create2ExpVec f₁ f₁ h + (2⁻¹ : ℂ) • create2ExpVec f₁ f₁ h =
        create2ExpVec f₁ f₁ h := by
      rw [← add_smul]; norm_num
    rwa [heq] at hsum
  have htot := ((((hM1.add hM2).add hM3).add hM4).add hrem_pos).add hrem_neg
  rw [add_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  -- Algebraic identity for `+s` and `-s`
  have h1step : ∀ (a : ℝ) (ha : a ≠ 0) (Sa : ℂ) (δa : ℌ),
      a ^ 2 = s ^ 2 →
      (s ^ 2)⁻¹ • (Complex.exp Sa • expVec (h + δa) - expVec h) =
        ((((s ^ 2 : ℝ) : ℂ)⁻¹ * Sa) + (((a : ℂ)⁻¹ * Sa) ^ 2 / 2)) • expVec h +
        ((a : ℂ)⁻¹ * Sa) • createExpVec (a⁻¹ • δa) h +
        createExpVec ((s ^ 2)⁻¹ • δa) h +
        (2⁻¹ : ℂ) • create2ExpVec (a⁻¹ • δa) (a⁻¹ • δa) h +
        (s ^ 2)⁻¹ •
          ((Complex.exp Sa - (1 + Sa + Sa ^ 2 / 2)) • expVec (h + δa) +
           Sa • (expVec (h + δa) - expVec h - createExpVec δa h) +
           (Sa ^ 2 / 2) • (expVec (h + δa) - expVec h) +
           (expVec (h + δa) - expVec h - createExpVec δa h -
             (2⁻¹ : ℂ) • create2ExpVec δa δa h)) := by
    intro a ha Sa δa ha_sq
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hpow_c : ((a : ℂ) ^ 2) = (s : ℂ) ^ 2 := by exact_mod_cast ha_sq
    have hraw : Complex.exp Sa • expVec (h + δa) - expVec h =
        (Sa + Sa ^ 2 / 2) • expVec h +
        Sa • createExpVec δa h +
        createExpVec δa h +
        (2⁻¹ : ℂ) • create2ExpVec δa δa h +
        ((Complex.exp Sa - (1 + Sa + Sa ^ 2 / 2)) • expVec (h + δa) +
         Sa • (expVec (h + δa) - expVec h - createExpVec δa h) +
         (Sa ^ 2 / 2) • (expVec (h + δa) - expVec h) +
         (expVec (h + δa) - expVec h - createExpVec δa h -
           (2⁻¹ : ℂ) • create2ExpVec δa δa h)) := by
      have hexp : Complex.exp Sa = (1 + Sa + Sa ^ 2 / 2) + (Complex.exp Sa - (1 + Sa + Sa ^ 2 / 2)) := by
        ring
      conv_lhs => rw [hexp]
      module
    rw [hraw, smul_add, smul_add, smul_add, smul_add]
    congr 1; congr 1; congr 1; congr 1
    · rw [real_smul_eq_ofReal_smul, smul_smul]
      congr 1
      push_cast; rw [mul_pow, inv_pow, hpow_c]; ring
    · rw [real_smul_eq_ofReal_smul (s ^ 2)⁻¹, smul_smul, real_smul_eq_ofReal_smul a⁻¹,
        createExpVec_smul_left, smul_smul]
      congr 1
      push_cast; rw [← hpow_c]; field_simp [ha_c]
    · rw [← createExpVec_real_smul_left]
    · rw [real_smul_eq_ofReal_smul (s ^ 2)⁻¹, smul_smul, real_smul_eq_ofReal_smul a⁻¹,
        create2ExpVec_smul_left, create2ExpVec_smul_right, smul_smul, smul_smul]
      congr 1
      push_cast; rw [← hpow_c]; field_simp [ha_c]
  have hp := h1step s hs_ne (S s) (δ s) rfl
  have hm := h1step (-s) (neg_ne_zero.mpr hs_ne) (S (-s)) (δ (-s)) (neg_sq s)
  have hcombine :
      (s ^ 2)⁻¹ • (Complex.exp (S s) • expVec (h + δ s) +
        Complex.exp (S (-s)) • expVec (h + δ (-s)) - (2 : ℂ) • expVec h) =
      (s ^ 2)⁻¹ • (Complex.exp (S s) • expVec (h + δ s) - expVec h) +
      (s ^ 2)⁻¹ • (Complex.exp (S (-s)) • expVec (h + δ (-s)) - expVec h) := by
    rw [← smul_add]; congr 1; module
  rw [hcombine, hp, hm, smul_add, createExpVec_add_left]
  module

/-- First-order differentiability hypothesis on the coupling vectors `D.u μ` under the shift group
`D.shiftU z`: `U_{s w} u_μ = u_μ - i s ∑_ν w_ν ku_{ν,μ} + o(s)` with global Lipschitz bound. -/
structure HasChernoffCouplingDeriv (D : ChernoffFiberData d ℌ) where
  ku : Fin d → Fin d → ℌ
  L_u : ℝ
  hL_u_nonneg : 0 ≤ L_u
  shiftU_u_lip : ∀ (μ : Fin d) (z : Fin d → ℝ), ‖D.shiftU z (D.u μ) - D.u μ‖ ≤ L_u * ‖z‖
  shiftU_u_deriv : ∀ (μ : Fin d) (w : Fin d → ℝ),
    Tendsto (fun s : ℝ => s⁻¹ • (D.shiftU (s • w) (D.u μ) - D.u μ))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (-Complex.I • ∑ ν : Fin d, (w ν : ℂ) • ku ν μ))

/-- Smoothness hypothesis on a 1-photon test vector `h : ℌ` for the 2nd-order Chernoff generator
calculation on `expVec h`: `h ∈ D(ω)`, `U_z h` has 2nd-order Taylor expansion in terms of `kh`
and `k2h`, and diagonal symmetry `⟪ku μ μ, h⟫ = ⟪u μ, kh μ⟫`. -/
structure SmoothChernoffVec (D : ChernoffFiberData d ℌ) (hku : HasChernoffCouplingDeriv D)
    (h : ℌ) where
  hω : h ∈ D.ω.toPMap.domain
  kh : Fin d → ℌ
  k2h : Fin d → Fin d → ℌ
  C2_h : ℝ
  hC2_h_nonneg : 0 ≤ C2_h
  shiftU_h_quad : ∀ z : Fin d → ℝ,
    ‖D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • kh μ‖ ≤ C2_h * ‖z‖ ^ 2
  shiftU_h_deriv2 : ∀ w : Fin d → ℝ,
    Tendsto (fun s : ℝ =>
        (s ^ 2)⁻¹ • (D.shiftU (s • w) h - h +
          Complex.I • ∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • kh μ))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (-(2⁻¹ : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • k2h μ ν))
  k_sym : ∀ μ : Fin d, ⟪hku.ku μ μ, h⟫_ℂ = ⟪D.u μ, kh μ⟫_ℂ

section ChernoffGenerator

variable {D : ChernoffFiberData d ℌ}

/-- Explicit action of `D.chernoffKernel P z` on an exponential vector `expVec h`:
`K_P(z) Exp(h) = exp(i P·z - ‖g_z‖²/2 - i ⟪g_z, U_z h⟫) • Exp(U_z h - i g_z)`. -/
lemma chernoffKernel_expVec (P z : Fin d → ℝ) (h : ℌ) :
    D.chernoffKernel P z (expVec h) =
      Complex.exp (Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ) -
        ((‖D.chernoffCoupling z‖ ^ 2 / 2 : ℝ) : ℂ) -
        Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ) •
      expVec (D.shiftU z h - Complex.I • D.chernoffCoupling z) := by
  rw [D.chernoffKernel_apply, expVec_apply_secondQuantUnitary, expField, weylOp_apply_expVec,
    smul_smul, ← Complex.exp_add]
  have hnorm : ‖(Complex.I * ((-1 : ℝ) : ℂ)) • D.chernoffCoupling z‖ = ‖D.chernoffCoupling z‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_one, mul_one, one_mul]
  have hinner : ⟪(Complex.I * ((-1 : ℝ) : ℂ)) • D.chernoffCoupling z, D.shiftU z h⟫_ℂ =
      Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ := by
    rw [inner_smul_left]
    simp [Complex.conj_I]
  have harg : D.shiftU z h + (Complex.I * ((-1 : ℝ) : ℂ)) • D.chernoffCoupling z =
      D.shiftU z h - Complex.I • D.chernoffCoupling z := by
    simp [mul_neg, neg_smul, sub_eq_add_neg]
  rw [hnorm, hinner, harg]
  congr 2
  push_cast; ring

/-- Kinetic generator `(c / 2) ∑_μ (P_μ - dΓ(k_μ) - e Φ(u_μ))² Exp(h)` evaluated explicitly
on an exponential vector `Exp(h)`. -/
def kineticGeneratorExpVec (D : ChernoffFiberData d ℌ) (hku : HasChernoffCouplingDeriv D)
    (P : Fin d → ℝ) {h : ℌ} (hv : SmoothChernoffVec D hku h) : FockSpace ℌ :=
  ((D.c / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
    let α : ℂ := (P μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ
    let v : ℌ := hv.kh μ + (D.e : ℂ) • D.u μ
    let kv : ℌ := hv.k2h μ μ + (D.e : ℂ) • hku.ku μ μ
    (α ^ 2 + (D.e : ℂ) * ⟪D.u μ, v⟫_ℂ) • expVec h +
    (-2 * α) • createExpVec v h +
    createExpVec kv h +
    create2ExpVec v v h

/-- Full minimal-coupling fiber generator `(dΓ(ω) + (c/2) ∑_μ (P_μ - P_{f,μ} - e Φ(u_μ))²) Exp(h)`. -/
def fiberGeneratorExpVec (D : ChernoffFiberData d ℌ) (hku : HasChernoffCouplingDeriv D)
    (P : Fin d → ℝ) {h : ℌ} (hv : SmoothChernoffVec D hku h) : FockSpace ℌ :=
  createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h + kineticGeneratorExpVec D hku P hv

/-- Helper: `SmoothChernoffVec.shiftU_h_quad` automatically implies the 1st-order derivative
`s⁻¹ • (U_{s w} h - h) → -i ∑ w_μ kh_μ` along `nhdsWithin 0 {0}ᶜ`. -/
lemma SmoothChernoffVec.shiftU_h_deriv1 {hku : HasChernoffCouplingDeriv D} {h : ℌ}
    (hv : SmoothChernoffVec D hku h) (w : Fin d → ℝ) :
    Tendsto (fun s : ℝ => s⁻¹ • (D.shiftU (s • w) h - h))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (-Complex.I • ∑ μ : Fin d, (w μ : ℂ) • hv.kh μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun s : ℝ => hv.C2_h * ‖w‖ ^ 2 * |s|)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    have hs0 : Tendsto (fun s : ℝ => s) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds.mul hs0.abs)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_ne : s ≠ 0 := hs
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hrew : s⁻¹ • (D.shiftU (s • w) h - h) - (-Complex.I • ∑ μ : Fin d, (w μ : ℂ) • hv.kh μ) =
      s⁻¹ • (D.shiftU (s • w) h - h + Complex.I • ∑ μ : Fin d, ((s • w) μ : ℂ) • hv.kh μ) := by
    rw [smul_add, neg_smul, sub_neg_eq_add]
    congr 1
    rw [real_smul_eq_ofReal_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_ne]
  rw [hrew, norm_smul, norm_inv, Real.norm_eq_abs]
  have hbd := hv.shiftU_h_quad (s • w)
  have hnsw : ‖s • w‖ = |s| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
  rw [hnsw] at hbd
  calc |s|⁻¹ * ‖D.shiftU (s • w) h - h + Complex.I • ∑ μ : Fin d, ((s • w) μ : ℂ) • hv.kh μ‖
      ≤ |s|⁻¹ * (hv.C2_h * (|s| * ‖w‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = hv.C2_h * ‖w‖ ^ 2 * |s| := by
        have habs : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
        field_simp [habs]

/-- **Right derivative of `chernoffQOp` on smooth exponential vectors**:
`τ⁻¹ • (Q_τ(P) Exp(h) - Exp(h)) → - kineticGeneratorExpVec D hku P hv` as `τ → 0⁺`. -/
theorem tendsto_chernoffQOp_deriv_expVec (hku : HasChernoffCouplingDeriv D) (P : Fin d → ℝ)
    {h : ℌ} (hv : SmoothChernoffVec D hku h) :
    Tendsto (fun τ : ℝ => τ⁻¹ • (D.chernoffQOp P τ (expVec h) - expVec h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-kineticGeneratorExpVec D hku P hv)) := by
  -- Define scalar exponent `S(z)` and vector increment `δ(z)` for `K_P(z) Exp(h)`.
  let S : (Fin d → ℝ) → ℂ := fun z =>
    Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ) -
    ((‖D.chernoffCoupling z‖ ^ 2 / 2 : ℝ) : ℂ) -
    Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ
  let δ : (Fin d → ℝ) → ℌ := fun z =>
    D.shiftU z h - h - Complex.I • D.chernoffCoupling z
  have hK_eq : ∀ z : Fin d → ℝ, D.chernoffKernel P z (expVec h) =
      Complex.exp (S z) • expVec (h + δ z) := fun z => by
    have harg : h + δ z = D.shiftU z h - Complex.I • D.chernoffCoupling z := by
      dsimp [δ]; abel
    rw [harg]
    exact D.chernoffKernel_expVec P z h
  -- Rewrite `τ⁻¹ • (Q_τ(P) Exp(h) - Exp(h))` as a symmetrized Gaussian integral over `stdGaussPi d`.
  let Δ : ℝ → (Fin d → ℝ) → FockSpace ℌ := fun τ w =>
    (2 * τ)⁻¹ •
      (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) (expVec h) +
       D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h) -
       (2 : ℂ) • expVec h)
  have hQ_eq : ∀ τ : ℝ, 0 < τ →
      τ⁻¹ • (D.chernoffQOp P τ (expVec h) - expVec h) =
        ∫ w, Δ τ w ∂(stdGaussPi d) := by
    intro τ hτ
    have hint_pos := D.integrable_chernoffKernel_apply P τ (expVec h)
    have hneg_eq : (fun w : Fin d → ℝ =>
        D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h)) =
        (fun w : Fin d → ℝ =>
          D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * (-w) μ) (expVec h)) :=
      funext fun w => congrArg (fun z => D.chernoffKernel P z (expVec h)) (funext fun μ => by simp)
    have hint_neg : Integrable (fun w : Fin d → ℝ =>
        D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h))
        (stdGaussPi d) := by
      have hcont : Continuous (fun w : Fin d → ℝ =>
          D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h)) :=
        (D.continuous_chernoffKernel_apply P (expVec h)).comp
          (continuous_pi fun μ => (continuous_const.mul (continuous_apply μ)).neg)
      exact (integrable_const ‖expVec h‖).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun w => by rw [(D.chernoffKernel P _).norm_map])
    have hInt_neg : ∫ w, D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ))
        (expVec h) ∂(stdGaussPi d) = D.chernoffQOp P τ (expVec h) := by
      rw [hneg_eq]
      exact integral_stdGaussPi_neg d (fun w =>
        D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) (expVec h))
    have hInt_2 : ∫ _ : Fin d → ℝ, (2 : ℂ) • expVec h ∂(stdGaussPi d) = (2 : ℂ) • expVec h := by
      simp
    have hadd_int : Integrable (fun w : Fin d → ℝ =>
        D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) (expVec h) +
        D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h))
        (stdGaussPi d) := hint_pos.add hint_neg
    have hInt_sum : ∫ w,
        (D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) (expVec h) +
         D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h) -
         (2 : ℂ) • expVec h) ∂(stdGaussPi d) =
        (2 : ℂ) • (D.chernoffQOp P τ (expVec h) - expVec h) := by
      rw [integral_sub hadd_int (integrable_const _),
        integral_add hint_pos hint_neg, hInt_neg, hInt_2]
      have hq : ∫ w, D.chernoffKernel P (fun μ => Real.sqrt (D.c * max τ 0) * w μ) (expVec h)
          ∂(stdGaussPi d) = D.chernoffQOp P τ (expVec h) := rfl
      rw [hq]
      generalize D.chernoffQOp P τ (expVec h) = q
      generalize expVec h = e
      module
    dsimp only [Δ]
    rw [integral_smul, hInt_sum, real_smul_eq_ofReal_smul (2 * τ)⁻¹, smul_smul,
      real_smul_eq_ofReal_smul τ⁻¹]
    congr 1
    push_cast
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
    field_simp [hτc]
  -- Uniform quadratic domination constant for `‖Δ τ w‖ ≤ M * ‖w‖ ^ 2`.
  set Cg : ℝ := |D.e| * ∑ μ : Fin d, ‖D.u μ‖
  have hCg_nn : 0 ≤ Cg := by positivity
  set Ck : ℝ := ∑ μ : Fin d, ‖hv.kh μ‖
  have hCk_nn : 0 ≤ Ck := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set CP : ℝ := ∑ μ : Fin d, |P μ|
  have hCP_nn : 0 ≤ CP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set A₁ : ℝ := CP + Cg ^ 2 / 2 + Cg * ‖h‖
  set A₂ : ℝ := Cg ^ 2 + |D.e| * (d : ℝ) * hku.L_u * ‖h‖ + 2 * Cg * (hv.C2_h + Ck)
  set B₁ : ℝ := hv.C2_h + Ck + Cg
  set B₂ : ℝ := 2 * hv.C2_h + |D.e| * (d : ℝ) * hku.L_u
  have hA1_nn : 0 ≤ A₁ := by positivity
  have hA2_nn : 0 ≤ A₂ := by have := hku.hL_u_nonneg; have := hv.hC2_h_nonneg; positivity
  have hB1_nn : 0 ≤ B₁ := by have := hv.hC2_h_nonneg; positivity
  have hB2_nn : 0 ≤ B₂ := by have := hv.hC2_h_nonneg; have := hku.hL_u_nonneg; positivity
  set K_small : ℝ :=
    A₂ * Real.exp (‖h‖ ^ 2 / 2) +
    (1 + ‖h‖) * Real.exp (‖h‖ ^ 2 / 2) * B₂ +
    Real.exp A₁ * A₁ ^ 2 * Real.exp ((‖h‖ + B₁) ^ 2 / 2) +
    2 * A₁ * (2 * ‖h‖ + B₁ + 1) * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ +
    2 * (2 * ‖h‖ + 2 * B₁ + 2) ^ 2 * Real.exp (‖h‖ ^ 2 / 2 + ‖h‖ * B₁ + B₁ ^ 2 / 2) * B₁ ^ 2
  set M : ℝ := max (2 * D.c * ‖expVec h‖) ((D.c / 2) * K_small)
  -- Helper bounds on `g_z`, `U_z h - h`, `S z`, `δ z` for `‖z‖ ≤ 1`.
  have hg_sum_le : ∀ z : Fin d → ℝ,
      ‖D.chernoffCoupling z + D.chernoffCoupling (-z)‖ ≤ |D.e| * (d : ℝ) * hku.L_u * ‖z‖ ^ 2 := by
    intro z
    have hEq : D.chernoffCoupling z + D.chernoffCoupling (-z) =
        ((D.e / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
          (z μ : ℂ) • ((D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ)) := by
      simp only [ChernoffFiberData.chernoffCoupling, Pi.neg_apply, Complex.ofReal_neg,
        neg_smul, ← smul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun μ _ => ?_; module
    rw [hEq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_le : ‖∑ μ : Fin d, (z μ : ℂ) •
        ((D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ))‖ ≤
        (d : ℝ) * (2 * hku.L_u * ‖z‖ ^ 2) := by
      calc ‖∑ μ : Fin d, (z μ : ℂ) •
              ((D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ))‖
          ≤ ∑ μ : Fin d, ‖(z μ : ℂ) •
              ((D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _μ : Fin d, (2 * hku.L_u * ‖z‖ ^ 2) := by
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            have hz : |z μ| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z μ
            have hdiff : ‖(D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ)‖ ≤
                2 * hku.L_u * ‖z‖ := by
              calc _ ≤ ‖D.shiftU z (D.u μ) - D.u μ‖ + ‖D.shiftU (-z) (D.u μ) - D.u μ‖ :=
                    norm_sub_le _ _
                _ ≤ hku.L_u * ‖z‖ + hku.L_u * ‖-z‖ :=
                    add_le_add (hku.shiftU_u_lip μ z) (hku.shiftU_u_lip μ (-z))
                _ = 2 * hku.L_u * ‖z‖ := by rw [norm_neg]; ring
            calc |z μ| * ‖(D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ)‖
                ≤ ‖z‖ * (2 * hku.L_u * ‖z‖) :=
                  mul_le_mul hz hdiff (norm_nonneg _) (norm_nonneg z)
              _ = 2 * hku.L_u * ‖z‖ ^ 2 := by ring
        _ = (d : ℝ) * (2 * hku.L_u * ‖z‖ ^ 2) := by simp
    calc |D.e| / 2 * ‖∑ μ : Fin d, (z μ : ℂ) •
            ((D.shiftU z (D.u μ) - D.u μ) - (D.shiftU (-z) (D.u μ) - D.u μ))‖
        ≤ |D.e| / 2 * ((d : ℝ) * (2 * hku.L_u * ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = |D.e| * (d : ℝ) * hku.L_u * ‖z‖ ^ 2 := by ring
  have hUh_lip : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → ‖D.shiftU z h - h‖ ≤ (hv.C2_h + Ck) * ‖z‖ := by
    intro z hz1
    have hlin : ‖Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ‖ ≤ Ck * ‖z‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖∑ μ : Fin d, (z μ : ℂ) • hv.kh μ‖
          ≤ ∑ μ : Fin d, ‖(z μ : ℂ) • hv.kh μ‖ := norm_sum_le _ _
        _ ≤ ∑ μ : Fin d, ‖hv.kh μ‖ * ‖z‖ := by
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z μ)
              (norm_nonneg _)
        _ = Ck * ‖z‖ := by rw [← Finset.sum_mul]
    have hrew : D.shiftU z h - h =
        (D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ) -
        Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ := by abel
    rw [hrew]
    have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    calc _ ≤ ‖D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ‖ +
            ‖Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ‖ := norm_sub_le _ _
      _ ≤ hv.C2_h * ‖z‖ ^ 2 + Ck * ‖z‖ := add_le_add (hv.shiftU_h_quad z) hlin
      _ ≤ hv.C2_h * ‖z‖ + Ck * ‖z‖ := by
          have := hv.hC2_h_nonneg; gcongr
      _ = (hv.C2_h + Ck) * ‖z‖ := by ring
  have hS_le : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → ‖S z‖ ≤ A₁ * ‖z‖ := by
    intro z hz1
    dsimp [S]
    have h1 : ‖Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ)‖ ≤ CP * ‖z‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |∑ μ : Fin d, P μ * z μ| ≤ ∑ μ : Fin d, |P μ * z μ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ μ : Fin d, |P μ| * ‖z‖ := by
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z μ)
              (abs_nonneg _)
        _ = CP * ‖z‖ := by rw [← Finset.sum_mul]
    have hg := D.norm_chernoffCoupling_le z
    have h2 : ‖((‖D.chernoffCoupling z‖ ^ 2 / 2 : ℝ) : ℂ)‖ ≤ Cg ^ 2 / 2 * ‖z‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      calc ‖D.chernoffCoupling z‖ ^ 2 / 2 ≤ (Cg * ‖z‖) ^ 2 / 2 := by gcongr
        _ = Cg ^ 2 / 2 * ‖z‖ ^ 2 := by ring
        _ ≤ Cg ^ 2 / 2 * ‖z‖ := by gcongr
    have h3 : ‖Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ‖ ≤ Cg * ‖h‖ * ‖z‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ‖
          ≤ ‖D.chernoffCoupling z‖ * ‖D.shiftU z h‖ := norm_inner_le_norm _ _
        _ = ‖D.chernoffCoupling z‖ * ‖h‖ := by rw [(D.shiftU z).norm_map]
        _ ≤ (Cg * ‖z‖) * ‖h‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg h)
        _ = Cg * ‖h‖ * ‖z‖ := by ring
    calc ‖Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ) -
            ((‖D.chernoffCoupling z‖ ^ 2 / 2 : ℝ) : ℂ) -
            Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ‖
        ≤ ‖Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ) -
            ((‖D.chernoffCoupling z‖ ^ 2 / 2 : ℝ) : ℂ)‖ +
          ‖Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ (‖Complex.I * ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ)‖ +
            ‖((‖D.chernoffCoupling z‖ ^ 2 / 2 : ℝ) : ℂ)‖) +
          ‖Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (CP * ‖z‖ + Cg ^ 2 / 2 * ‖z‖) + Cg * ‖h‖ * ‖z‖ := by linarith
      _ = A₁ * ‖z‖ := by dsimp [A₁]; ring
  have hS_sum_le : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → ‖S z + S (-z)‖ ≤ A₂ * ‖z‖ ^ 2 := by
    intro z hz1
    have hP0 : (∑ μ : Fin d, P μ * z μ) + (∑ μ : Fin d, P μ * (-z) μ) = 0 := by
      simp [Finset.sum_neg_distrib]
    have hrew : S z + S (-z) =
        -(((‖D.chernoffCoupling z‖ ^ 2 / 2 + ‖D.chernoffCoupling (-z)‖ ^ 2 / 2 : ℝ) : ℂ)) -
        Complex.I * ⟪D.chernoffCoupling z + D.chernoffCoupling (-z), h⟫_ℂ -
        Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h - h⟫_ℂ -
        Complex.I * ⟪D.chernoffCoupling (-z), D.shiftU (-z) h - h⟫_ℂ := by
      dsimp only [S]
      have h1 : ⟪D.chernoffCoupling z, D.shiftU z h⟫_ℂ =
          ⟪D.chernoffCoupling z, h⟫_ℂ + ⟪D.chernoffCoupling z, D.shiftU z h - h⟫_ℂ := by
        rw [← inner_add_right, add_sub_cancel]
      have h2 : ⟪D.chernoffCoupling (-z), D.shiftU (-z) h⟫_ℂ =
          ⟪D.chernoffCoupling (-z), h⟫_ℂ + ⟪D.chernoffCoupling (-z), D.shiftU (-z) h - h⟫_ℂ := by
        rw [← inner_add_right, add_sub_cancel]
      rw [h1, h2, inner_add_left, Complex.ofReal_add]
      have hPc : ((∑ μ : Fin d, P μ * z μ : ℝ) : ℂ) + ((∑ μ : Fin d, P μ * (-z) μ : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_add, hP0, Complex.ofReal_zero]
      linear_combination Complex.I * hPc
    rw [hrew]
    have h1 : ‖-(((‖D.chernoffCoupling z‖ ^ 2 / 2 + ‖D.chernoffCoupling (-z)‖ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        Cg ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hg1 := D.norm_chernoffCoupling_le z
      have hg2 : ‖D.chernoffCoupling (-z)‖ ≤ Cg * ‖z‖ := by
        simpa [norm_neg] using D.norm_chernoffCoupling_le (-z)
      calc ‖D.chernoffCoupling z‖ ^ 2 / 2 + ‖D.chernoffCoupling (-z)‖ ^ 2 / 2
          ≤ (Cg * ‖z‖) ^ 2 / 2 + (Cg * ‖z‖) ^ 2 / 2 := by gcongr
        _ = Cg ^ 2 * ‖z‖ ^ 2 := by ring
    have h2 : ‖Complex.I * ⟪D.chernoffCoupling z + D.chernoffCoupling (-z), h⟫_ℂ‖ ≤
        |D.e| * (d : ℝ) * hku.L_u * ‖h‖ * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖⟪D.chernoffCoupling z + D.chernoffCoupling (-z), h⟫_ℂ‖
          ≤ ‖D.chernoffCoupling z + D.chernoffCoupling (-z)‖ * ‖h‖ := norm_inner_le_norm _ _
        _ ≤ (|D.e| * (d : ℝ) * hku.L_u * ‖z‖ ^ 2) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hg_sum_le z) (norm_nonneg h)
        _ = |D.e| * (d : ℝ) * hku.L_u * ‖h‖ * ‖z‖ ^ 2 := by ring
    have h3 : ‖Complex.I * ⟪D.chernoffCoupling z, D.shiftU z h - h⟫_ℂ‖ ≤
        Cg * (hv.C2_h + Ck) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc _ ≤ ‖D.chernoffCoupling z‖ * ‖D.shiftU z h - h‖ := norm_inner_le_norm _ _
        _ ≤ (Cg * ‖z‖) * ((hv.C2_h + Ck) * ‖z‖) :=
            mul_le_mul (D.norm_chernoffCoupling_le z) (hUh_lip z hz1) (norm_nonneg _) (by positivity)
        _ = Cg * (hv.C2_h + Ck) * ‖z‖ ^ 2 := by ring
    have h4 : ‖Complex.I * ⟪D.chernoffCoupling (-z), D.shiftU (-z) h - h⟫_ℂ‖ ≤
        Cg * (hv.C2_h + Ck) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hz1' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
      calc _ ≤ ‖D.chernoffCoupling (-z)‖ * ‖D.shiftU (-z) h - h‖ := norm_inner_le_norm _ _
        _ ≤ (Cg * ‖-z‖) * ((hv.C2_h + Ck) * ‖-z‖) :=
            mul_le_mul (D.norm_chernoffCoupling_le (-z)) (hUh_lip (-z) hz1') (norm_nonneg _) (by positivity)
        _ = Cg * (hv.C2_h + Ck) * ‖z‖ ^ 2 := by rw [norm_neg]; ring
    have htri : ∀ a b c e : ℂ, ‖a - b - c - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := fun a b c e => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_sub_le _ _
    calc _ ≤ _ := (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
      _ = A₂ * ‖z‖ ^ 2 := by dsimp only [A₂]; ring
  have hδ_le : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → ‖δ z‖ ≤ B₁ * ‖z‖ := by
    intro z hz1
    dsimp only [δ]
    calc ‖D.shiftU z h - h - Complex.I • D.chernoffCoupling z‖
        ≤ ‖D.shiftU z h - h‖ + ‖Complex.I • D.chernoffCoupling z‖ := norm_sub_le _ _
      _ = ‖D.shiftU z h - h‖ + ‖D.chernoffCoupling z‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ (hv.C2_h + Ck) * ‖z‖ + Cg * ‖z‖ := add_le_add (hUh_lip z hz1) (D.norm_chernoffCoupling_le z)
      _ = B₁ * ‖z‖ := by dsimp only [B₁]; ring
  have hδ_sum_le : ∀ z : Fin d → ℝ, ‖δ z + δ (-z)‖ ≤ B₂ * ‖z‖ ^ 2 := by
    intro z
    have hrew : δ z + δ (-z) =
        (D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ) +
        (D.shiftU (-z) h - h + Complex.I • ∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ) -
        Complex.I • (D.chernoffCoupling z + D.chernoffCoupling (-z)) := by
      dsimp only [δ]
      have hlin0 : (∑ μ : Fin d, (z μ : ℂ) • hv.kh μ) +
          (∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ) = 0 := by
        simp [Finset.sum_neg_distrib]
      rw [smul_add]
      have hlinI : Complex.I • (∑ μ : Fin d, (z μ : ℂ) • hv.kh μ) +
          Complex.I • (∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ) = 0 := by
        rw [← smul_add, hlin0, smul_zero]
      calc D.shiftU z h - h - Complex.I • D.chernoffCoupling z +
              (D.shiftU (-z) h - h - Complex.I • D.chernoffCoupling (-z))
          = (D.shiftU z h - h) + (D.shiftU (-z) h - h) + 0 -
              (Complex.I • D.chernoffCoupling z + Complex.I • D.chernoffCoupling (-z)) := by abel
        _ = (D.shiftU z h - h) + (D.shiftU (-z) h - h) +
              (Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ +
               Complex.I • ∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ) -
              (Complex.I • D.chernoffCoupling z + Complex.I • D.chernoffCoupling (-z)) := by
            rw [hlinI]
        _ = _ := by abel
    rw [hrew]
    calc ‖(D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ) +
            (D.shiftU (-z) h - h + Complex.I • ∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ) -
            Complex.I • (D.chernoffCoupling z + D.chernoffCoupling (-z))‖
        ≤ ‖(D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ) +
            (D.shiftU (-z) h - h + Complex.I • ∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ)‖ +
          ‖Complex.I • (D.chernoffCoupling z + D.chernoffCoupling (-z))‖ := norm_sub_le _ _
      _ ≤ (‖D.shiftU z h - h + Complex.I • ∑ μ : Fin d, (z μ : ℂ) • hv.kh μ‖ +
            ‖D.shiftU (-z) h - h + Complex.I • ∑ μ : Fin d, ((-z) μ : ℂ) • hv.kh μ‖) +
          ‖D.chernoffCoupling z + D.chernoffCoupling (-z)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]; gcongr; exact norm_add_le _ _
      _ ≤ (hv.C2_h * ‖z‖ ^ 2 + hv.C2_h * ‖-z‖ ^ 2) + |D.e| * (d : ℝ) * hku.L_u * ‖z‖ ^ 2 := by
          gcongr
          · exact hv.shiftU_h_quad z
          · exact hv.shiftU_h_quad (-z)
          · exact hg_sum_le z
      _ = B₂ * ‖z‖ ^ 2 := by rw [norm_neg]; dsimp [B₂]; ring
  -- Pointwise limit integrand `L w = (c / 2) • φ_w''(0)`.
  let αμ : Fin d → ℂ := fun μ => (P μ : ℂ) - (D.e : ℂ) * ⟪D.u μ, h⟫_ℂ
  let vμ : Fin d → ℌ := fun μ => hv.kh μ + (D.e : ℂ) • D.u μ
  let S1w : (Fin d → ℝ) → ℂ := fun w => Complex.I * ∑ μ : Fin d, (w μ : ℂ) * αμ μ
  let S2w : (Fin d → ℝ) → ℂ := fun w =>
    -((D.e : ℂ) ^ 2) * ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪D.u μ, D.u ν⟫_ℂ +
    (D.e : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪hku.ku ν μ, h⟫_ℂ -
    2 * (D.e : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ
  let f1w : (Fin d → ℝ) → ℌ := fun w => -Complex.I • ∑ μ : Fin d, (w μ : ℂ) • vμ μ
  let f2w : (Fin d → ℝ) → ℌ := fun w =>
    -∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • (hv.k2h μ ν + (D.e : ℂ) • hku.ku ν μ)
  let L : (Fin d → ℝ) → FockSpace ℌ := fun w =>
    ((D.c / 2 : ℝ) : ℂ) •
      ((S1w w ^ 2 + S2w w) • expVec h + (2 * S1w w) • createExpVec (f1w w) h +
        createExpVec (f2w w) h + create2ExpVec (f1w w) (f1w w) h)
  -- Step 1: Integral of `L w` over `stdGaussPi d` equals `-kineticGeneratorExpVec D hku P hv`.
  have hInt_L : ∫ w, L w ∂(stdGaussPi d) = -kineticGeneratorExpVec D hku P hv := by
    -- Helper: Gaussian expectation of `∑ μ ν, (w μ * w ν) • X μ ν` is `∑ μ, X μ μ`.
    have hint_quad : ∀ (X : Fin d → Fin d → FockSpace ℌ),
        ∫ w, (∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • X μ ν) ∂(stdGaussPi d) =
          ∑ μ : Fin d, X μ μ := by
      intro X
      have hint_term : ∀ μ ν : Fin d,
          Integrable (fun w : Fin d → ℝ => ((w μ * w ν : ℝ) : ℂ) • X μ ν) (stdGaussPi d) := by
        intro μ ν
        have hmul : Integrable (fun w : Fin d → ℝ => w μ * w ν) (stdGaussPi d) := by
          have hdom : Integrable (fun w : Fin d → ℝ => ‖w‖ ^ 2) (stdGaussPi d) :=
            integrable_norm_pow_stdGaussPi d 2
          refine hdom.mono'
            ((continuous_apply μ).mul (continuous_apply ν)).aestronglyMeasurable
            (Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w μ)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w ν) (abs_nonneg _) (norm_nonneg w)
        have hEq : (fun w : Fin d → ℝ => ((w μ * w ν : ℝ) : ℂ) • X μ ν) =
            (fun w : Fin d → ℝ => (w μ * w ν) • X μ ν) := funext fun w =>
          (real_smul_eq_ofReal_smul (w μ * w ν) (X μ ν)).symm
        rw [hEq]
        exact hmul.smul_const (X μ ν)
      rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => hint_term μ ν]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [integral_finsetSum _ fun ν _ => hint_term μ ν]
      have hterm_eq : ∀ ν : Fin d,
          ∫ w, ((w μ * w ν : ℝ) : ℂ) • X μ ν ∂(stdGaussPi d) =
            (if μ = ν then (1 : ℝ) else 0) • X μ ν := fun ν => by
        have hEq : (fun w : Fin d → ℝ => ((w μ * w ν : ℝ) : ℂ) • X μ ν) =
            (fun w : Fin d → ℝ => (w μ * w ν) • X μ ν) := funext fun w =>
          (real_smul_eq_ofReal_smul (w μ * w ν) (X μ ν)).symm
        rw [hEq, integral_smul_const, integral_coord_mul_stdGaussPi]
      simp_rw [hterm_eq]
      simp [ite_smul]
    -- Rewrite `L w` explicitly as `((D.c/2 : ℝ) : ℂ) • ∑ μ ν, (w μ * w ν) • (-term μ ν)`.
    let X : Fin d → Fin d → FockSpace ℌ := fun μ ν =>
      (-(αμ μ * αμ ν) - (D.e : ℂ) ^ 2 * ⟪D.u μ, D.u ν⟫_ℂ +
        (D.e : ℂ) * ⟪hku.ku ν μ, h⟫_ℂ - 2 * (D.e : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ) • expVec h +
      (2 * αμ μ) • createExpVec (vμ ν) h -
      createExpVec (hv.k2h μ ν + (D.e : ℂ) • hku.ku ν μ) h -
      create2ExpVec (vμ μ) (vμ ν) h
    have hL_eq : ∀ w : Fin d → ℝ, L w =
        ((D.c / 2 : ℝ) : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • X μ ν := by
      intro w
      dsimp only [L]
      congr 1
      have hS1sq : S1w w ^ 2 =
          ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * (-(αμ μ * αμ ν)) := by
        dsimp only [S1w]
        rw [mul_pow, Complex.I_sq, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_; push_cast; ring
      have hS12 : (S1w w ^ 2 + S2w w) • expVec h =
          ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) •
            ((-(αμ μ * αμ ν) - (D.e : ℂ) ^ 2 * ⟪D.u μ, D.u ν⟫_ℂ +
              (D.e : ℂ) * ⟪hku.ku ν μ, h⟫_ℂ - 2 * (D.e : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ) • expVec h) := by
        have hsc : S1w w ^ 2 + S2w w =
            ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) *
              (-(αμ μ * αμ ν) - (D.e : ℂ) ^ 2 * ⟪D.u μ, D.u ν⟫_ℂ +
                (D.e : ℂ) * ⟪hku.ku ν μ, h⟫_ℂ - 2 * (D.e : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ) := by
          rw [hS1sq]; dsimp only [S2w]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hsc, Finset.sum_smul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun ν _ => by rw [smul_smul]
      have hcr_sum : ∀ (g : Fin d → ℌ), createExpVec (∑ μ : Fin d, g μ) h =
          ∑ μ : Fin d, createExpVec (g μ) h := fun g => by
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
        · simp [createExpVec_zero_left]
        · intro a s ha ih
          rw [Finset.sum_insert ha, createExpVec_add_left, Finset.sum_insert ha, ih]
      have hcr2_sumL : ∀ (g : Fin d → ℌ) (y : ℌ), create2ExpVec (∑ μ : Fin d, g μ) y h =
          ∑ μ : Fin d, create2ExpVec (g μ) y h := fun g y => by
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
        · simp [create2ExpVec_zero_left]
        · intro a s ha ih
          rw [Finset.sum_insert ha, create2ExpVec_add_left, Finset.sum_insert ha, ih]
      have hcr2_sumR : ∀ (x : ℌ) (g : Fin d → ℌ), create2ExpVec x (∑ ν : Fin d, g ν) h =
          ∑ ν : Fin d, create2ExpVec x (g ν) h := fun x g => by
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
        · simp [create2ExpVec_zero_right]
        · intro a s ha ih
          rw [Finset.sum_insert ha, create2ExpVec_add_right, Finset.sum_insert ha, ih]
      have hT2 : (2 * S1w w) • createExpVec (f1w w) h =
          ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • ((2 * αμ μ) • createExpVec (vμ ν) h) := by
        dsimp only [S1w, f1w]
        rw [createExpVec_smul_left, hcr_sum]
        simp_rw [createExpVec_smul_left]
        rw [smul_smul, Finset.smul_sum]
        have hI : 2 * (Complex.I * ∑ μ : Fin d, (w μ : ℂ) * αμ μ) * -Complex.I =
            ∑ μ : Fin d, (w μ : ℂ) * (2 * αμ μ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -2 * (w μ : ℂ) * αμ μ * hII
        rw [hI]
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      have hT3 : createExpVec (f2w w) h =
          ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) •
            (-createExpVec (hv.k2h μ ν + (D.e : ℂ) • hku.ku ν μ) h) := by
        dsimp only [f2w]
        rw [show (-∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • (hv.k2h μ ν + (D.e : ℂ) • hku.ku ν μ)) =
            (-1 : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • (hv.k2h μ ν + (D.e : ℂ) • hku.ku ν μ) by
          simp, createExpVec_smul_left, hcr_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hcr_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [createExpVec_smul_left]; module
      have hT4 : create2ExpVec (f1w w) (f1w w) h =
          ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • (-create2ExpVec (vμ μ) (vμ ν) h) := by
        dsimp only [f1w]
        rw [create2ExpVec_smul_left, create2ExpVec_smul_right, smul_smul]
        have hII : (-Complex.I) * (-Complex.I) = -1 := by
          rw [neg_mul_neg, Complex.I_mul_I]
        rw [hII, hcr2_sumL, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hcr2_sumR, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [create2ExpVec_smul_left, create2ExpVec_smul_right, smul_smul, smul_smul]
        push_cast; module
      rw [hS12, hT2, hT3, hT4]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [X]; module
    simp_rw [hL_eq]
    rw [integral_smul, hint_quad X]
    dsimp only [kineticGeneratorExpVec]
    rw [← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp only [X]
    have hcoeff :
        (-(αμ μ * αμ μ) - (D.e : ℂ) ^ 2 * ⟪D.u μ, D.u μ⟫_ℂ +
          (D.e : ℂ) * ⟪hku.ku μ μ, h⟫_ℂ - 2 * (D.e : ℂ) * ⟪D.u μ, hv.kh μ⟫_ℂ) =
        -(αμ μ ^ 2 + (D.e : ℂ) * ⟪D.u μ, vμ μ⟫_ℂ) := by
      rw [hv.k_sym μ]
      dsimp only [vμ]
      rw [inner_add_right, inner_smul_right]
      ring
    rw [hcoeff]
    dsimp only [αμ, vμ]
    module
  -- Step 2: Apply Dominated Convergence to `∫ w, Δ τ w ∂(stdGaussPi d) → ∫ w, L w ∂(stdGaussPi d)`.
  rw [← hInt_L]
  have hLim_int : Tendsto (fun τ : ℝ => ∫ w, Δ τ w ∂(stdGaussPi d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ w, L w ∂(stdGaussPi d))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun w : Fin d → ℝ => M * ‖w‖ ^ 2) ?_ ?_
      ((integrable_norm_pow_stdGaussPi d 2).const_mul M) ?_
    · -- Measurability of `w ↦ Δ τ w`
      refine Eventually.of_forall fun τ => ?_
      dsimp only [Δ]
      have h1 := (D.integrable_chernoffKernel_apply P τ (expVec h)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun w : Fin d → ℝ =>
          D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h))
          (stdGaussPi d) := by
        have hcont : Continuous (fun w : Fin d → ℝ =>
            D.chernoffKernel P (fun μ => -(Real.sqrt (D.c * max τ 0) * w μ)) (expVec h)) :=
          (D.continuous_chernoffKernel_apply P (expVec h)).comp
            (continuous_pi fun μ => (continuous_const.mul (continuous_apply μ)).neg)
        exact hcont.aestronglyMeasurable
      exact ((h1.add h2).sub aestronglyMeasurable_const).const_smul ((2 * τ)⁻¹)
    · -- Uniform bound `‖Δ τ w‖ ≤ M * ‖w‖ ^ 2` for `τ > 0`
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ_pos : 0 < τ := hτ
      have hc_pos : 0 < D.c := D.hc
      have hmax : max τ 0 = τ := max_eq_left hτ_pos.le
      refine Eventually.of_forall fun w => ?_
      let s : ℝ := Real.sqrt (D.c * τ)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hc_pos hτ_pos)
      have hs_sq : s ^ 2 = D.c * τ := Real.sq_sqrt (mul_pos hc_pos hτ_pos).le
      let z : Fin d → ℝ := fun μ => s * w μ
      have hz_norm : ‖z‖ = s * ‖w‖ := by
        have hz_eq : z = s • w := rfl
        rw [hz_eq, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hΔ_eq : Δ τ w = (2 * τ)⁻¹ •
          (D.chernoffKernel P z (expVec h) + D.chernoffKernel P (-z) (expVec h) -
            (2 : ℂ) • expVec h) := by
        dsimp only [Δ, z, s]; rw [hmax]; rfl
      rw [hΔ_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      by_cases hbig : 1 ≤ ‖z‖
      · -- Large `‖z‖ ≥ 1`: unitarity gives `‖·‖ ≤ 4 ‖expVec h‖`, and `1 / (s^2) ≤ ‖w‖^2`.
        have h4 : ‖D.chernoffKernel P z (expVec h) + D.chernoffKernel P (-z) (expVec h) -
            (2 : ℂ) • expVec h‖ ≤ 4 * ‖expVec h‖ := by
          calc _ ≤ ‖D.chernoffKernel P z (expVec h) + D.chernoffKernel P (-z) (expVec h)‖ +
                ‖(2 : ℂ) • expVec h‖ := norm_sub_le _ _
            _ ≤ (‖D.chernoffKernel P z (expVec h)‖ + ‖D.chernoffKernel P (-z) (expVec h)‖) +
                2 * ‖expVec h‖ := by
                rw [norm_smul, Complex.norm_ofNat]
                gcongr; exact norm_add_le _ _
            _ = 4 * ‖expVec h‖ := by
                rw [(D.chernoffKernel P z).norm_map, (D.chernoffKernel P (-z)).norm_map]; ring
        have h1_le : 1 ≤ ‖w‖ ^ 2 * s ^ 2 := by
          have h1 := pow_le_pow_left₀ zero_le_one hbig 2
          rw [one_pow, hz_norm, mul_pow, mul_comm] at h1
          exact h1
        have hinv_le : (2 * τ)⁻¹ * (4 * ‖expVec h‖) ≤ (2 * D.c * ‖expVec h‖) * ‖w‖ ^ 2 := by
          have hcτ : (2 * τ)⁻¹ * (4 * ‖expVec h‖) = (2 * D.c * ‖expVec h‖) * (D.c * τ)⁻¹ := by
            have hc_ne : D.c ≠ 0 := hc_pos.ne'
            have hτ_ne : τ ≠ 0 := hτ_pos.ne'
            field_simp [hc_ne, hτ_ne]; norm_num
          rw [hcτ, ← hs_sq]
          have hs2_le : (s ^ 2)⁻¹ ≤ ‖w‖ ^ 2 := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            exact h1_le
          exact mul_le_mul_of_nonneg_left hs2_le (by positivity)
        calc (2 * τ)⁻¹ * ‖D.chernoffKernel P z (expVec h) + D.chernoffKernel P (-z) (expVec h) -
                (2 : ℂ) • expVec h‖
            ≤ (2 * τ)⁻¹ * (4 * ‖expVec h‖) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ (2 * D.c * ‖expVec h‖) * ‖w‖ ^ 2 := hinv_le
          _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · -- Small `‖z‖ ≤ 1`: apply `norm_symm_second_diff_exp_expVec_le`.
        have hz1 : ‖z‖ ≤ 1 := le_of_not_ge hbig
        have hz1' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
        rw [hK_eq z, hK_eq (-z)]
        have hbd := norm_symm_second_diff_exp_expVec_le h (r := ‖z‖) (norm_nonneg z) hz1
          hA1_nn hA2_nn hB1_nn hB2_nn
          (hS_le z hz1) (by simpa [norm_neg] using hS_le (-z) hz1') (hS_sum_le z hz1)
          (hδ_le z hz1) (by simpa [norm_neg] using hδ_le (-z) hz1') (hδ_sum_le z)
        have hK_eq_val : (2 * τ)⁻¹ * (K_small * ‖z‖ ^ 2) = ((D.c / 2) * K_small) * ‖w‖ ^ 2 := by
          rw [hz_norm, mul_pow, hs_sq]
          have hτ_ne : τ ≠ 0 := hτ_pos.ne'
          field_simp [hτ_ne]
        calc (2 * τ)⁻¹ * ‖Complex.exp (S z) • expVec (h + δ z) +
                Complex.exp (S (-z)) • expVec (h + δ (-z)) - (2 : ℂ) • expVec h‖
            ≤ (2 * τ)⁻¹ * (K_small * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = ((D.c / 2) * K_small) * ‖w‖ ^ 2 := hK_eq_val
          _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · -- Pointwise limit `Δ τ w → L w` as `τ → 0⁺` for every `w : Fin d → ℝ`!
      refine Eventually.of_forall fun w => ?_
      -- Along `s ↦ s • w`, verify the 4 hypotheses of `tendsto_symm_second_diff_exp_expVec`.
      let Sw : ℝ → ℂ := fun s => S (s • w)
      let δw : ℝ → ℌ := fun s => δ (s • w)
      let g1w : ℌ := (D.e : ℂ) • ∑ μ : Fin d, (w μ : ℂ) • D.u μ
      let g2w : ℌ := (-Complex.I * (D.e : ℂ)) • ∑ μ : Fin d, ∑ ν : Fin d,
        ((w μ * w ν : ℝ) : ℂ) • hku.ku ν μ
      have hg_deriv1 : Tendsto (fun s : ℝ => s⁻¹ • D.chernoffCoupling (s • w))
          (nhdsWithin 0 ({0}ᶜ)) (nhds g1w) := by
        have hterm : ∀ μ : Fin d, Tendsto (fun s : ℝ =>
            ((D.e / 2 : ℝ) : ℂ) • (w μ : ℂ) • (D.u μ + D.shiftU (s • w) (D.u μ)))
            (nhdsWithin 0 ({0}ᶜ))
            (nhds (((D.e / 2 : ℝ) : ℂ) • (w μ : ℂ) • (D.u μ + D.u μ))) := fun μ => by
          have hs0 : Tendsto (fun s : ℝ => s • w) (nhdsWithin 0 ({0}ᶜ)) (nhds (0 : Fin d → ℝ)) := by
            have h0 : Tendsto (fun s : ℝ => s) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
            simpa using h0.smul_const w
          have hU0 := (D.shiftU_continuous (D.u μ)).continuousAt.tendsto.comp hs0
          rw [D.shiftU_zero] at hU0
          exact tendsto_const_nhds.smul (tendsto_const_nhds.smul (tendsto_const_nhds.add hU0))
        have hsum := tendsto_finsetSum Finset.univ fun μ _ => hterm μ
        have hlim_eq : ∑ μ : Fin d, ((D.e / 2 : ℝ) : ℂ) • (w μ : ℂ) • (D.u μ + D.u μ) = g1w := by
          dsimp only [g1w]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          push_cast; module
        rw [hlim_eq] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_ne : s ≠ 0 := hs
        dsimp only [ChernoffFiberData.chernoffCoupling]
        rw [real_smul_eq_ofReal_smul s⁻¹, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
        congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_ne]
      have hg_deriv2 : Tendsto (fun s : ℝ =>
          (s ^ 2)⁻¹ • (D.chernoffCoupling (s • w) + D.chernoffCoupling ((-s) • w)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds g2w) := by
        have hsub_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
          nhdsWithin_mono 0 fun x hx => ne_of_gt hx
        have hneg_nhds : Tendsto (fun s : ℝ => -s)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          · filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_ne_zero.mpr (ne_of_gt hs)
        have hterm : ∀ μ : Fin d, Tendsto (fun s : ℝ =>
            ((D.e / 2 : ℝ) : ℂ) • (w μ : ℂ) •
              (s⁻¹ • (D.shiftU (s • w) (D.u μ) - D.u μ) +
               (-s)⁻¹ • (D.shiftU ((-s) • w) (D.u μ) - D.u μ)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (((D.e / 2 : ℝ) : ℂ) • (w μ : ℂ) •
              ((-Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hku.ku ν μ) +
               (-Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hku.ku ν μ)))) := fun μ =>
          tendsto_const_nhds.smul (tendsto_const_nhds.smul
            (((hku.shiftU_u_deriv μ w).mono_left hsub_nhds).add
              ((hku.shiftU_u_deriv μ w).comp hneg_nhds)))
        have hsum := tendsto_finsetSum Finset.univ fun μ _ => hterm μ
        have hlim_eq : ∑ μ : Fin d, ((D.e / 2 : ℝ) : ℂ) • (w μ : ℂ) •
            ((-Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hku.ku ν μ) +
             (-Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hku.ku ν μ)) = g2w := by
          dsimp only [g2w]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          push_cast; module
        rw [hlim_eq] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_ne : s ≠ 0 := ne_of_gt hs
        have hadd : D.chernoffCoupling (s • w) + D.chernoffCoupling ((-s) • w) =
            ((D.e / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
              ((s * w μ : ℝ) : ℂ) •
                ((D.shiftU (s • w) (D.u μ) - D.u μ) - (D.shiftU ((-s) • w) (D.u μ) - D.u μ)) := by
          simp only [ChernoffFiberData.chernoffCoupling, Pi.smul_apply, smul_eq_mul, neg_mul,
            Complex.ofReal_neg, neg_smul, ← smul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun μ _ => ?_; module
        rw [hadd, real_smul_eq_ofReal_smul (s ^ 2)⁻¹, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [real_smul_eq_ofReal_smul s⁻¹, real_smul_eq_ofReal_smul (-s)⁻¹]
        simp only [smul_sub, smul_add, smul_smul]
        have hc1 : (((s ^ 2)⁻¹ : ℝ) : ℂ) * ((D.e / 2 : ℝ) : ℂ) * ((s * w μ : ℝ) : ℂ) =
            ((D.e / 2 : ℝ) : ℂ) * ((w μ : ℂ) * ((s⁻¹ : ℝ) : ℂ)) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_ne]
        have hneg_inv : (((-s)⁻¹ : ℝ) : ℂ) = -((s⁻¹ : ℝ) : ℂ) := by
          push_cast; rw [inv_neg]
        rw [hc1, hneg_inv]; module
      have hSw1 : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹) * Sw s)
          (nhdsWithin 0 ({0}ᶜ)) (nhds (S1w w)) := by
        have hs0 : Tendsto (fun s : ℝ => s) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hU0 : Tendsto (fun s : ℝ => D.shiftU (s • w) h) (nhdsWithin 0 ({0}ᶜ)) (nhds h) := by
          have h0 := (D.shiftU_continuous h).continuousAt.tendsto.comp
            (by simpa using hs0.smul_const w)
          rwa [D.shiftU_zero] at h0
        have hP_lim : Tendsto (fun _ : ℝ => Complex.I * ((∑ μ : Fin d, P μ * w μ : ℝ) : ℂ))
            (nhdsWithin 0 ({0}ᶜ)) (nhds (Complex.I * ((∑ μ : Fin d, P μ * w μ : ℝ) : ℂ))) :=
          tendsto_const_nhds
        have hg0 : Tendsto (fun s : ℝ => D.chernoffCoupling (s • w))
            (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
          have h := hs0.smul hg_deriv1
          rw [zero_smul] at h
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
        have hnorm_lim : Tendsto (fun s : ℝ =>
            ((s : ℂ)⁻¹) * ((‖D.chernoffCoupling (s • w)‖ ^ 2 / 2 : ℝ) : ℂ))
            (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hdom : Tendsto (fun s : ℝ => ‖s⁻¹ • D.chernoffCoupling (s • w)‖ *
              ‖D.chernoffCoupling (s • w)‖ / 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
            simpa using (hg_deriv1.norm.mul hg0.norm).div_const 2
          refine hdom.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
            Real.norm_eq_abs]
          ring
        have hinner_lim : Tendsto (fun s : ℝ =>
            Complex.I * ⟪s⁻¹ • D.chernoffCoupling (s • w), D.shiftU (s • w) h⟫_ℂ)
            (nhdsWithin 0 ({0}ᶜ)) (nhds (Complex.I * ⟪g1w, h⟫_ℂ)) :=
          tendsto_const_nhds.mul (hg_deriv1.inner hU0)
        have htot := (hP_lim.sub hnorm_lim).sub hinner_lim
        have hlim_eq : Complex.I * ((∑ μ : Fin d, P μ * w μ : ℝ) : ℂ) - 0 -
            Complex.I * ⟪g1w, h⟫_ℂ = S1w w := by
          dsimp only [S1w, g1w, αμ]
          rw [inner_smul_left, Complex.conj_ofReal, sum_inner, Complex.ofReal_sum]
          simp_rw [inner_smul_left, Complex.conj_ofReal]
          rw [sub_zero, ← mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_; push_cast; ring
        rw [hlim_eq] at htot
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
        dsimp only [Sw, S]
        rw [mul_sub, mul_sub]
        congr 1
        · congr 1
          simp only [Complex.ofReal_sum, Complex.ofReal_mul]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
          field_simp [hs_c]
        · rw [real_smul_eq_ofReal_smul, inner_smul_left, Complex.conj_ofReal]
          push_cast; ring
      have hSw2 : Tendsto (fun s : ℝ => ((s ^ 2 : ℝ) : ℂ)⁻¹ * (Sw s + Sw (-s)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (S2w w)) := by
        have hsub_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
          nhdsWithin_mono 0 fun x hx => ne_of_gt hx
        have hneg_nhds : Tendsto (fun s : ℝ => -s)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          · filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_ne_zero.mpr (ne_of_gt hs)
        have hg1_pos := hg_deriv1.mono_left hsub_nhds
        have hg1_neg := hg_deriv1.comp hneg_nhds
        have hUh1_pos := (hv.shiftU_h_deriv1 w).mono_left hsub_nhds
        have hUh1_neg := (hv.shiftU_h_deriv1 w).comp hneg_nhds
        have hnorm_lim : Tendsto (fun s : ℝ =>
            -((((‖s⁻¹ • D.chernoffCoupling (s • w)‖ ^ 2 / 2 +
                ‖(-s)⁻¹ • D.chernoffCoupling ((-s) • w)‖ ^ 2 / 2 : ℝ) : ℂ))))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (-(((‖g1w‖ ^ 2 / 2 + ‖g1w‖ ^ 2 / 2 : ℝ) : ℂ)))) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (((hg1_pos.norm.pow 2).div_const 2).add ((hg1_neg.norm.pow 2).div_const 2))).neg
        have hg2_in : Tendsto (fun s : ℝ =>
            Complex.I * ⟪(s ^ 2)⁻¹ • (D.chernoffCoupling (s • w) + D.chernoffCoupling ((-s) • w)), h⟫_ℂ)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * ⟪g2w, h⟫_ℂ)) :=
          tendsto_const_nhds.mul (hg_deriv2.inner tendsto_const_nhds)
        have hcross1 : Tendsto (fun s : ℝ =>
            Complex.I * ⟪s⁻¹ • D.chernoffCoupling (s • w), s⁻¹ • (D.shiftU (s • w) h - h)⟫_ℂ)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (Complex.I * ⟪g1w, -Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hv.kh ν⟫_ℂ)) :=
          tendsto_const_nhds.mul (hg1_pos.inner hUh1_pos)
        have hcross2 : Tendsto (fun s : ℝ =>
            Complex.I * ⟪(-s)⁻¹ • D.chernoffCoupling ((-s) • w),
              (-s)⁻¹ • (D.shiftU ((-s) • w) h - h)⟫_ℂ)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (Complex.I * ⟪g1w, -Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hv.kh ν⟫_ℂ)) :=
          tendsto_const_nhds.mul (hg1_neg.inner hUh1_neg)
        have htot := ((hnorm_lim.sub hg2_in).sub hcross1).sub hcross2
        have hlim_eq :
            -(((‖g1w‖ ^ 2 / 2 + ‖g1w‖ ^ 2 / 2 : ℝ) : ℂ)) -
            Complex.I * ⟪g2w, h⟫_ℂ -
            Complex.I * ⟪g1w, -Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hv.kh ν⟫_ℂ -
            Complex.I * ⟪g1w, -Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hv.kh ν⟫_ℂ = S2w w := by
          have hg1_norm : (((‖g1w‖ ^ 2 / 2 + ‖g1w‖ ^ 2 / 2 : ℝ) : ℂ)) =
              (D.e : ℂ) ^ 2 * ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪D.u μ, D.u ν⟫_ℂ := by
            have hhalf : ‖g1w‖ ^ 2 / 2 + ‖g1w‖ ^ 2 / 2 = ‖g1w‖ ^ 2 := by ring
            rw [hhalf]
            have hself : ((‖g1w‖ ^ 2 : ℝ) : ℂ) = ⟪g1w, g1w⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
              norm_cast
            rw [hself]
            dsimp only [g1w]
            rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sum_inner]
            simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            rw [← mul_assoc, ← sq]
            congr 1
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            push_cast; ring
          have hg2_val : Complex.I * ⟪g2w, h⟫_ℂ =
              -(D.e : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪hku.ku ν μ, h⟫_ℂ := by
            dsimp only [g2w]
            rw [inner_smul_left, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
              sum_inner]
            simp_rw [sum_inner, inner_smul_left, Complex.conj_ofReal]
            have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination (D.e : ℂ) * (∑ μ : Fin d, ∑ ν : Fin d,
              ((w μ * w ν : ℝ) : ℂ) * ⟪hku.ku ν μ, h⟫_ℂ) * hII
          have hcr_val : Complex.I * ⟪g1w, -Complex.I • ∑ ν : Fin d, (w ν : ℂ) • hv.kh ν⟫_ℂ =
              (D.e : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ := by
            dsimp only [g1w]
            rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sum_inner]
            simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            have hsum_eq : ∑ μ : Fin d, ∑ ν : Fin d, (w μ : ℂ) * ((w ν : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ) =
                ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ :=
              Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by push_cast; ring
            rw [hsum_eq]
            have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination -(D.e : ℂ) * (∑ μ : Fin d, ∑ ν : Fin d,
              ((w μ * w ν : ℝ) : ℂ) * ⟪D.u μ, hv.kh ν⟫_ℂ) * hII
          rw [hg1_norm, hg2_val, hcr_val]
          dsimp only [S2w]; ring
        rw [hlim_eq] at htot
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_pos : 0 < s := hs
        have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        dsimp only [Sw, S]
        have hP0 : ((∑ μ : Fin d, P μ * (s • w) μ : ℝ) : ℂ) +
            ((∑ μ : Fin d, P μ * ((-s) • w) μ : ℝ) : ℂ) = 0 := by
          simp [Finset.sum_neg_distrib]
        have h1 : ⟪D.chernoffCoupling (s • w), D.shiftU (s • w) h⟫_ℂ =
            ⟪D.chernoffCoupling (s • w), h⟫_ℂ +
            ⟪D.chernoffCoupling (s • w), D.shiftU (s • w) h - h⟫_ℂ := by
          rw [← inner_add_right, add_sub_cancel]
        have h2 : ⟪D.chernoffCoupling ((-s) • w), D.shiftU ((-s) • w) h⟫_ℂ =
            ⟪D.chernoffCoupling ((-s) • w), h⟫_ℂ +
            ⟪D.chernoffCoupling ((-s) • w), D.shiftU ((-s) • w) h - h⟫_ℂ := by
          rw [← inner_add_right, add_sub_cancel]
        have hnorm_p : ‖s⁻¹ • D.chernoffCoupling (s • w)‖ ^ 2 =
            (s ^ 2)⁻¹ * ‖D.chernoffCoupling (s • w)‖ ^ 2 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le, mul_pow, inv_pow]
        have hnorm_m : ‖(-s)⁻¹ • D.chernoffCoupling ((-s) • w)‖ ^ 2 =
            (s ^ 2)⁻¹ * ‖D.chernoffCoupling ((-s) • w)‖ ^ 2 := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos, mul_pow, inv_pow]
        rw [hnorm_p, hnorm_m, h1, h2]
        rw [real_smul_eq_ofReal_smul (s ^ 2)⁻¹,
          real_smul_eq_ofReal_smul s⁻¹ (D.chernoffCoupling (s • w)),
          real_smul_eq_ofReal_smul s⁻¹ (D.shiftU (s • w) h - h),
          real_smul_eq_ofReal_smul (-s)⁻¹ (D.chernoffCoupling ((-s) • w)),
          real_smul_eq_ofReal_smul (-s)⁻¹ (D.shiftU ((-s) • w) h - h),
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_add_left]
        simp only [Complex.conj_ofReal]
        have hnorm_cast : (((s ^ 2)⁻¹ * ‖D.chernoffCoupling (s • w)‖ ^ 2 / 2 +
            (s ^ 2)⁻¹ * ‖D.chernoffCoupling ((-s) • w)‖ ^ 2 / 2 : ℝ) : ℂ) =
            ((s ^ 2 : ℝ) : ℂ)⁻¹ *
              (((‖D.chernoffCoupling (s • w)‖ ^ 2 / 2 : ℝ) : ℂ) +
               ((‖D.chernoffCoupling ((-s) • w)‖ ^ 2 / 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hnorm_cast]
        have hinv_s2 : (((s ^ 2)⁻¹ : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ)⁻¹ := by push_cast; rfl
        have hinv_pos : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ)⁻¹ := by
          push_cast; field_simp [hs_c]
        have hinv_neg : (((-s)⁻¹ : ℝ) : ℂ) * (((-s)⁻¹ : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ)⁻¹ := by
          push_cast; field_simp [hs_c]
        rw [hinv_s2]
        linear_combination
          -((s ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I * hP0 -
          Complex.I * ⟪D.chernoffCoupling (s • w), D.shiftU (s • w) h - h⟫_ℂ * hinv_pos -
          Complex.I * ⟪D.chernoffCoupling ((-s) • w), D.shiftU ((-s) • w) h - h⟫_ℂ * hinv_neg
      have hδw1 : Tendsto (fun s : ℝ => s⁻¹ • δw s) (nhdsWithin 0 ({0}ᶜ)) (nhds (f1w w)) := by
        have h := (hv.shiftU_h_deriv1 w).sub ((tendsto_const_nhds (x := Complex.I)).smul hg_deriv1)
        have hlim_eq : -Complex.I • ∑ μ : Fin d, (w μ : ℂ) • hv.kh μ - Complex.I • g1w = f1w w := by
          dsimp only [g1w, f1w]
          simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          dsimp only [vμ]; module
        rw [hlim_eq] at h
        refine h.congr fun s => ?_
        dsimp only [δw, δ]
        rw [real_smul_eq_ofReal_smul s⁻¹, real_smul_eq_ofReal_smul s⁻¹, real_smul_eq_ofReal_smul s⁻¹]
        module
      have hδw2 : Tendsto (fun s : ℝ => (s ^ 2)⁻¹ • (δw s + δw (-s)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f2w w)) := by
        have hsub_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
          nhdsWithin_mono 0 fun x hx => ne_of_gt hx
        have hneg_nhds : Tendsto (fun s : ℝ => -s)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          · filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_ne_zero.mpr (ne_of_gt hs)
        have hU2_pos := (hv.shiftU_h_deriv2 w).mono_left hsub_nhds
        have hU2_neg := (hv.shiftU_h_deriv2 w).comp hneg_nhds
        have htot := (hU2_pos.add hU2_neg).sub ((tendsto_const_nhds (x := Complex.I)).smul hg_deriv2)
        have hlim_eq :
            (-(2⁻¹ : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • hv.k2h μ ν) +
            (-(2⁻¹ : ℂ) • ∑ μ : Fin d, ∑ ν : Fin d, ((w μ * w ν : ℝ) : ℂ) • hv.k2h μ ν) -
            Complex.I • g2w = f2w w := by
          dsimp only [g2w, f2w]
          have hII : Complex.I * (-Complex.I * (D.e : ℂ)) = (D.e : ℂ) := by
            have h1 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination -(D.e : ℂ) * h1
          rw [smul_smul, hII, ← add_smul, show -(2⁻¹ : ℂ) + -(2⁻¹ : ℂ) = -1 by norm_num,
            neg_one_smul, sub_eq_add_neg, ← neg_add, Finset.smul_sum, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_; module
        rw [hlim_eq] at htot
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        dsimp only [Function.comp_apply, δw, δ]
        rw [neg_sq, ← smul_add, real_smul_eq_ofReal_smul (s ^ 2)⁻¹,
          real_smul_eq_ofReal_smul (s ^ 2)⁻¹, real_smul_eq_ofReal_smul (s ^ 2)⁻¹,
          smul_comm Complex.I, ← smul_sub]
        congr 1
        have hlin0 : (∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • hv.kh μ) +
            (∑ μ : Fin d, ((-s * w μ : ℝ) : ℂ) • hv.kh μ) = 0 := by
          simp [Finset.sum_neg_distrib]
        have hlinI : Complex.I • (∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • hv.kh μ) +
            Complex.I • (∑ μ : Fin d, ((-s * w μ : ℝ) : ℂ) • hv.kh μ) = 0 := by
          rw [← smul_add, hlin0, smul_zero]
        rw [smul_add]
        calc _ = (D.shiftU (s • w) h - h) + (D.shiftU ((-s) • w) h - h) +
                (Complex.I • ∑ μ : Fin d, ((s * w μ : ℝ) : ℂ) • hv.kh μ +
                 Complex.I • ∑ μ : Fin d, ((-s * w μ : ℝ) : ℂ) • hv.kh μ) -
                (Complex.I • D.chernoffCoupling (s • w) +
                 Complex.I • D.chernoffCoupling ((-s) • w)) := by abel
          _ = _ := by rw [hlinI]; abel
      -- Compose `tendsto_symm_second_diff_exp_expVec` with `τ ↦ √(c * τ)`!
      have hsq_tend : Tendsto (fun τ : ℝ => Real.sqrt (D.c * τ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : Tendsto (fun τ : ℝ => Real.sqrt (D.c * τ)) (nhds 0) (nhds (Real.sqrt (D.c * 0))) :=
            (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
          simpa using h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact Real.sqrt_pos.mpr (mul_pos D.hc hτ)
      have hbase := (tendsto_symm_second_diff_exp_expVec h Sw δw hSw1 hSw2 hδw1 hδw2).comp hsq_tend
      have hscaled := (tendsto_const_nhds (x := ((D.c / 2 : ℝ) : ℂ))).smul hbase
      refine hscaled.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hmax : max τ 0 = τ := max_eq_left (le_of_lt hτ)
      have hs_sq : (Real.sqrt (D.c * τ)) ^ 2 = D.c * τ := Real.sq_sqrt (mul_pos D.hc hτ).le
      dsimp only [Function.comp_apply, Δ, Sw, δw]
      rw [hmax, ← hK_eq (Real.sqrt (D.c * τ) • w), ← hK_eq ((-Real.sqrt (D.c * τ)) • w)]
      have harg1 : (fun μ => Real.sqrt (D.c * τ) * w μ) = Real.sqrt (D.c * τ) • w := rfl
      have harg2 : (fun μ => -(Real.sqrt (D.c * τ) * w μ)) = (-Real.sqrt (D.c * τ)) • w := by
        ext μ; simp [Pi.smul_apply]
      rw [harg1, harg2, hs_sq, real_smul_eq_ofReal_smul (D.c * τ)⁻¹, smul_smul,
        real_smul_eq_ofReal_smul (2 * τ)⁻¹]
      congr 1
      push_cast
      have hc_ne : (D.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hc.ne'
      have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
      field_simp [hc_ne, hτ_ne]
  refine hLim_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (hQ_eq τ hτ).symm

/-- **Right derivative of the symmetric Chernoff step `F_P(τ) = H_{τ/2} Q_τ(P) H_{τ/2}`**
on smooth exponential vectors `expVec h`:
`τ⁻¹ • (F_P(τ) Exp(h) - Exp(h)) → - fiberGeneratorExpVec D hku P hv` as `τ → 0⁺`. -/
theorem tendsto_chernoffStep_deriv_expVec (hku : HasChernoffCouplingDeriv D) (P : Fin d → ℝ)
    {h : ℌ} (hv : SmoothChernoffVec D hku h) :
    Tendsto (fun τ : ℝ => τ⁻¹ • (D.chernoffStep P τ (expVec h) - expVec h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-D.fiberGeneratorExpVec hku P hv)) := by
  have hBω : (dGamma D.ω).toPMap.IsSemiboundedBelow 0 :=
    dGamma_isSemiboundedBelow_zero D.ω D.hω_nonneg
  have hexp_dom : expVec h ∈ (dGamma D.ω).toPMap.domain :=
    expVec_mem_dGamma D.ω ⟨h, hv.hω⟩
  have hdG_eq : (dGamma D.ω).toPMap ⟨expVec h, hexp_dom⟩ =
      createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h :=
    dGamma_expVec D.ω ⟨h, hv.hω⟩
  -- Right derivative of `H_{τ/2} Exp(h)`: `τ⁻¹ • (H_{τ/2} Exp(h) - Exp(h)) → -(1/2) • dΓ(ω) Exp(h)`.
  have hhalf_tend : Tendsto (fun τ : ℝ => τ / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (((continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ_pos : 0 < τ := hτ
      exact half_pos hτ_pos
  have hH_deriv : Tendsto (fun τ : ℝ => τ⁻¹ • (D.chernoffHalfHeat τ (expVec h) - expVec h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(2⁻¹ : ℂ) • createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h)) := by
    have h1 := (expNegSemigroup_tendsto_deriv_zero (dGamma D.ω) ⟨0, hBω⟩
      ⟨expVec h, hexp_dom⟩).comp hhalf_tend
    have h2 := tendsto_const_nhds (x := (2⁻¹ : ℝ)).smul h1
    have hlim : (2⁻¹ : ℝ) • (-(dGamma D.ω).toPMap ⟨expVec h, hexp_dom⟩) =
        -(2⁻¹ : ℂ) • createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h := by
      rw [hdG_eq, real_smul_eq_ofReal_smul, smul_neg, neg_smul]
      congr 1; norm_num
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    dsimp only [Function.comp_apply]
    rw [D.chernoffHalfHeat_eq_expNegSemigroup (le_of_lt hτ),
      real_smul_eq_ofReal_smul (2⁻¹ : ℝ), inner_rsmul_eq_ofReal_smul (τ / 2)⁻¹,
      real_smul_eq_ofReal_smul τ⁻¹, smul_smul]
    congr 1; push_cast; field_simp
  -- Strong continuity of `H_{τ/2} ψ → ψ` as `τ → 0⁺`.
  have hH_cont : ∀ ψ : FockSpace ℌ,
      Tendsto (fun τ : ℝ => D.chernoffHalfHeat τ ψ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ψ) := fun ψ => by
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
    have h1 := ((expNegSemigroup_tendsto_self (dGamma D.ω) ⟨0, hBω⟩ ψ).mono_left hsub).comp hhalf_tend
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    dsimp only [Function.comp_apply]
    rw [D.chernoffHalfHeat_eq_expNegSemigroup (le_of_lt hτ)]
  -- Helper: if `‖T τ‖ ≤ 1`, `T τ y → y`, and `x τ → y`, then `T τ (x τ) → y`.
  have hstrong_apply : ∀ (T : ℝ → (FockSpace ℌ →L[ℂ] FockSpace ℌ))
      (x : ℝ → FockSpace ℌ) (y : FockSpace ℌ),
      (∀ τ, ‖T τ‖ ≤ 1) →
      Tendsto (fun τ => T τ y) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) →
      Tendsto x (nhdsWithin 0 (Set.Ioi 0)) (nhds y) →
      Tendsto (fun τ => T τ (x τ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    intro T x y hT hTy hx
    rw [tendsto_iff_norm_sub_tendsto_zero] at hTy hx ⊢
    have hdom : Tendsto (fun τ => ‖x τ - y‖ + ‖T τ y - y‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hx.add hTy
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards with τ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖T τ (x τ) - y‖
        = ‖T τ (x τ - y) + (T τ y - y)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖T τ (x τ - y)‖ + ‖T τ y - y‖ := norm_add_le _ _
      _ ≤ ‖T τ‖ * ‖x τ - y‖ + ‖T τ y - y‖ := add_le_add ((T τ).le_opNorm _) le_rfl
      _ ≤ 1 * ‖x τ - y‖ + ‖T τ y - y‖ := by gcongr; exact hT τ
      _ = ‖x τ - y‖ + ‖T τ y - y‖ := by ring
  -- 3-term telescope:
  -- `F_P(τ) ψ - ψ = (H_{τ/2} Q_τ)(H_{τ/2} ψ - ψ) + H_{τ/2}(Q_τ ψ - ψ) + (H_{τ/2} ψ - ψ)`.
  have hHQ_norm : ∀ τ, ‖(D.chernoffHalfHeat τ).comp (D.chernoffQOp P τ)‖ ≤ 1 := fun τ =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (D.norm_chernoffHalfHeat_le_one τ) (D.norm_chernoffQOp_le_one P τ)
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans (by norm_num))
  have hHQ_cont : ∀ ψ : FockSpace ℌ,
      Tendsto (fun τ => ((D.chernoffHalfHeat τ).comp (D.chernoffQOp P τ)) ψ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ψ) := fun ψ =>
    hstrong_apply D.chernoffHalfHeat (fun τ => D.chernoffQOp P τ ψ) ψ
      D.norm_chernoffHalfHeat_le_one (hH_cont ψ) (D.chernoffQOp_tendsto_self P ψ)
  have hT1 := hstrong_apply (fun τ => (D.chernoffHalfHeat τ).comp (D.chernoffQOp P τ))
    (fun τ => τ⁻¹ • (D.chernoffHalfHeat τ (expVec h) - expVec h))
    (-(2⁻¹ : ℂ) • createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h)
    hHQ_norm (hHQ_cont _) hH_deriv
  have hT2 := hstrong_apply D.chernoffHalfHeat
    (fun τ => τ⁻¹ • (D.chernoffQOp P τ (expVec h) - expVec h))
    (-D.kineticGeneratorExpVec hku P hv)
    D.norm_chernoffHalfHeat_le_one (hH_cont _) (D.tendsto_chernoffQOp_deriv_expVec hku P hv)
  have htot := (hT1.add hT2).add hH_deriv
  have hlim_eq :
      -(2⁻¹ : ℂ) • createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h +
      -D.kineticGeneratorExpVec hku P hv +
      -(2⁻¹ : ℂ) • createExpVec (D.ω.toPMap ⟨h, hv.hω⟩) h =
      -D.fiberGeneratorExpVec hku P hv := by
    dsimp only [fiberGeneratorExpVec]; module
  rw [hlim_eq] at htot
  refine htot.congr fun τ => ?_
  dsimp only [chernoffStep]
  simp only [ContinuousLinearMap.comp_apply, real_smul_eq_ofReal_smul τ⁻¹, map_smul, map_sub]
  rw [← smul_add, ← smul_add]
  congr 1; abel

/-! ### Section 5: Main Fiber Chernoff Product Theorem -/

/-- **Main Fiber Chernoff Product Formula (`tendsto_chernoff_fiber`)**:
given a nonnegative self-adjoint fiber Hamiltonian `H_P` having core `span { expVec h | h ∈ V }`
and agreeing with `D.fiberGeneratorExpVec hku P (hv h)` on every `h ∈ V`, the symmetric Chernoff
step `F_P(τ) = Γ(e^{-(τ/2)ω}) Q_τ(P) Γ(e^{-(τ/2)ω})` converges strongly to `e^{-t H_P}`:
`((F_P(t / n)) ^ n) ψ → expNegSemigroup H_P t ψ` for all `t ≥ 0` and all `ψ : FockSpace ℌ`. -/
theorem tendsto_chernoff_fiber (hku : HasChernoffCouplingDeriv D) (P : Fin d → ℝ)
    (H_P : SelfAdjointOperator (FockSpace ℌ)) (hH_nonneg : H_P.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ)
    (hcore : H_P.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)}))
    (hv : ∀ h : V, SmoothChernoffVec D hku (h : ℌ))
    (hH_apply : ∀ h : V,
      H_P.toPMap ⟨expVec (h : ℌ),
        hcore.1 (Submodule.subset_span ⟨h, rfl⟩)⟩ = D.fiberGeneratorExpVec hku P (hv h)) :
    ∀ t ≥ 0, ∀ ψ : FockSpace ℌ,
      Tendsto (fun n : ℕ => ((D.chernoffStep P (t / (n : ℝ))) ^ n) ψ) atTop
        (nhds (expNegSemigroup H_P ⟨0, hH_nonneg⟩ t ψ)) := by
  refine chernoff_product_formula hH_nonneg hcore (D.chernoffStep P)
    (D.chernoffStep_zero P) (fun τ _ => D.norm_chernoffStep_le_one P τ) ?_
  rintro ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨h, rfl⟩
    rw [hH_apply h]
    exact D.tendsto_chernoffStep_deriv_expVec hku P (hv h)
  | zero =>
    have h0 : H_P.toPMap ⟨0, hcore.1 (Submodule.zero_mem _)⟩ = 0 := H_P.toPMap.map_zero
    rw [h0, neg_zero]
    change Tendsto (fun t : ℝ => t⁻¹ • (D.chernoffStep P t 0 - 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : FockSpace ℌ))
    have hEq : (fun τ : ℝ => τ⁻¹ • (D.chernoffStep P τ 0 - 0)) = fun _ => (0 : FockSpace ℌ) :=
      funext fun τ => by simp
    rw [hEq]
    exact tendsto_const_nhds
  | add x y hx hy ihx ihy =>
    have hadd : H_P.toPMap ⟨x + y, hcore.1 (Submodule.add_mem _ hx hy)⟩ =
        H_P.toPMap ⟨x, hcore.1 hx⟩ + H_P.toPMap ⟨y, hcore.1 hy⟩ :=
      H_P.toPMap.map_add ⟨x, hcore.1 hx⟩ ⟨y, hcore.1 hy⟩
    rw [hadd, neg_add]
    refine (ihx.add ihy).congr fun τ => ?_
    simp only [map_add, inner_rsmul_eq_ofReal_smul τ⁻¹]
    rw [← smul_add]
    congr 1; abel
  | smul c x hx ihx =>
    have hsmul : H_P.toPMap ⟨c • x, hcore.1 (Submodule.smul_mem _ c hx)⟩ =
        c • H_P.toPMap ⟨x, hcore.1 hx⟩ :=
      H_P.toPMap.map_smul c ⟨x, hcore.1 hx⟩
    rw [hsmul, ← smul_neg]
    refine (tendsto_const_nhds.smul ihx).congr fun τ => ?_
    simp only [map_smul, ← smul_sub]
    rw [inner_rsmul_eq_ofReal_smul, inner_rsmul_eq_ofReal_smul, smul_comm]

/-- **Companion theorem from a finite-particle core**: if `H_P` has core `finiteParticleCore V`
and `H_P (expVec h) = ∑' n, H_P (sectorIncl n (expVec h n))` converges absolutely for `h ∈ V`,
then `tendsto_chernoff_fiber` holds automatically via `hasCore_expVec_of_hasCore_finiteParticleCore`. -/
theorem tendsto_chernoff_fiber_of_finiteParticleCore (hku : HasChernoffCouplingDeriv D)
    (P : Fin d → ℝ)
    (H_P : SelfAdjointOperator (FockSpace ℌ)) (hH_nonneg : H_P.toPMap.IsSemiboundedBelow 0)
    (V : Submodule ℂ ℌ) (hcoreF : H_P.toPMap.HasCore (finiteParticleCore V))
    (hsumm : ∀ h : V, Summable fun n : ℕ =>
      ‖H_P.toPMap ⟨sectorIncl n (expVec (h : ℌ) n),
        hcoreF.1 (sectorIncl_expVec_mem_finiteParticleCore V h.2 n)⟩‖)
    (hv : ∀ h : V, SmoothChernoffVec D hku (h : ℌ))
    (hH_apply : ∀ (h : V) (hmem : expVec (h : ℌ) ∈ H_P.toPMap.domain),
      H_P.toPMap ⟨expVec (h : ℌ), hmem⟩ = D.fiberGeneratorExpVec hku P (hv h)) :
    ∀ t ≥ 0, ∀ ψ : FockSpace ℌ,
      Tendsto (fun n : ℕ => ((D.chernoffStep P (t / (n : ℝ))) ^ n) ψ) atTop
        (nhds (expNegSemigroup H_P ⟨0, hH_nonneg⟩ t ψ)) := by
  have hcoreE := (hasCore_expVec_of_hasCore_finiteParticleCore H_P V hcoreF hsumm).2
  exact D.tendsto_chernoff_fiber hku P H_P hH_nonneg V hcoreE hv
    (fun h => hH_apply h (hcoreE.1 (Submodule.subset_span ⟨h, rfl⟩)))

end ChernoffGenerator

end ChernoffFiberData

end PauliFierzUV.Foundations.Gaussian
