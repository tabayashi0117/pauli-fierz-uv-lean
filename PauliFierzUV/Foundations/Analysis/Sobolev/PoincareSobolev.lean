import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension

/-!
# Neumann Poincaré, Full-Space GNS, Positivity of Nash Infimum, and Cube Sobolev–Poincaré

This module proves the core functional inequalities for `H¹` spaces on `ℝ^d` and cubes `Q ⊂ ℝ^d`:
1. **Exact Cube Neumann Poincaré** (`poincare_openOriginCubeD_one`, `poincare_openCubeD`,
   `poincare_openOriginCubeD`, `poincare_openCube`):
   for every `d : ℕ`, `c : Vec d`, `s > 0`, and `HasWeakGradOn (openCubeD c s) u g`,
   `∫ x in openCubeD c s, ‖u x - mean u‖ ^ 2 ≤ (s / π) ^ 2 * ∫ x in openCubeD c s, ‖g x‖ ^ 2`,
   proved with the sharp constant `(s / π)²` via the `2`-periodic even extension
   `cubePeriodicExtend` and Parseval's identity `UnitAddTorus.hasSum_sq_mFourierCoeff`.
2. **Full-Space Gagliardo–Nirenberg–Sobolev Inequality (`d ≥ 3`)** (`sobolev_gns_H1`,
   `sobolev_3d_H1`, `memLp_six_of_hasWeakGradOn_univ`):
   extending Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq_inner` from `C_c^∞` to all `H¹(ℝ^d)` via
   smooth density and Fatou's lemma.
3. **Sublevel-Set Sobolev Bound & Positivity of 3D Nash Infimum** (`setIntegral_norm_sq_le_H1_volume`,
   `nashInfH1_pos`):
   `∫ x in A, ‖u x‖ ^ 2 ≤ C_GNS² * (∫ ‖g‖²) * (volume.real A)^(2/3)` and `0 < nashInfH1 3 β`
   for every `β > 0`.
4. **Scale-Invariant 3D Cube Sobolev–Poincaré & `L⁴` Gagliardo–Nirenberg**
   (`sobolev_poincare_openCube`, `inv_pi_le_of_sobolev_poincare`, `cubeSobolevPoincareConst_ge_inv_pi`,
   `L6_le_openCube`, `L4_le_L2_L6_openCube`):
   `‖u - ū‖_{L⁶(Q)} ≤ S_* ‖g‖_{L²(Q)}` with an explicit scale-independent constant `S_* ≥ 1 / π`.
-/

noncomputable section

open MeasureTheory Filter Topology Real Complex Set PauliFierzUV.Foundations.Analysis.IMS
open scoped BigOperators InnerProductSpace ContDiff Pointwise NNReal

namespace PauliFierzUV.Foundations.Analysis

/-! ### 1. Smooth `2`-Periodic Partition of Unity and Tiling Identity on `(-1, 3)^d` -/

/-- Smooth 1D bump supported in `[-1/2, 5/2] ⊂ (-1, 3)` whose `2ℤ`-translates sum identically
to `1` on `[-3/2, 7/2]`. -/
def period2Bump (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1 / 2) - Real.smoothTransition (t - 3 / 2)

lemma contDiff_period2Bump : ContDiff ℝ ∞ period2Bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma period2Bump_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 2) : period2Bump t = 0 := by
  unfold period2Bump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma period2Bump_eq_zero_of_ge {t : ℝ} (ht : 5 / 2 ≤ t) : period2Bump t = 0 := by
  unfold period2Bump
  rw [Real.smoothTransition.one_of_one_le (x := t + 1 / 2) (by linarith),
    Real.smoothTransition.one_of_one_le (x := t - 3 / 2) (by linarith), sub_self]

lemma period2Bump_sum_three {t : ℝ} (ht0 : -3 / 2 ≤ t) (ht1 : t ≤ 7 / 2) :
    period2Bump (t - 2) + period2Bump t + period2Bump (t + 2) = 1 := by
  unfold period2Bump
  have h1 : t - 2 + 1 / 2 = t - 3 / 2 := by ring
  have h2 : t + 2 - 3 / 2 = t + 1 / 2 := by ring
  have h3 : Real.smoothTransition (t + 2 + 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h4 : Real.smoothTransition (t - 2 - 3 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h1, h2, h3, h4]
  ring

lemma deriv_period2Bump_sum_three {t : ℝ} (ht0 : -3 / 2 < t) (ht1 : t < 7 / 2) :
    deriv period2Bump (t - 2) + deriv period2Bump t + deriv period2Bump (t + 2) = 0 := by
  have hd : ∀ a : ℝ, HasDerivAt (fun s : ℝ => period2Bump (s + a)) (deriv period2Bump (t + a)) t := fun a => by
    have ha : HasDerivAt (fun s : ℝ => s + a) 1 t := by simpa using (hasDerivAt_id t).add_const a
    simpa only [Function.comp_def, mul_one] using
      ((contDiff_period2Bump.differentiable (by simp) (t + a)).hasDerivAt).comp t ha
  have hsum : HasDerivAt (fun s : ℝ => period2Bump (s + (-2)) + period2Bump (s + 0) + period2Bump (s + 2))
      (deriv period2Bump (t + (-2)) + deriv period2Bump (t + 0) + deriv period2Bump (t + 2)) t :=
    ((hd (-2)).add (hd 0)).add (hd 2)
  have hev : (fun s : ℝ => period2Bump (s + (-2)) + period2Bump (s + 0) + period2Bump (s + 2)) =ᶠ[𝓝 t]
      fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with s hs
    simpa only [add_zero, ← sub_eq_add_neg] using period2Bump_sum_three hs.1.le hs.2.le
  have h0 : HasDerivAt (fun s : ℝ => period2Bump (s + (-2)) + period2Bump (s + 0) + period2Bump (s + 2)) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  have heq := hsum.unique h0
  simpa only [add_zero, ← sub_eq_add_neg] using heq

/-- Product `2`-periodic partition-of-unity bump on `Vec d`. -/
def period2BumpD {d : ℕ} (x : Vec d) : ℝ :=
  ∏ j : Fin d, period2Bump (x j)

lemma contDiff_period2BumpD (d : ℕ) : ContDiff ℝ ∞ (period2BumpD (d := d)) :=
  contDiff_prod fun j _ => contDiff_period2Bump.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

lemma tsupport_period2BumpD_subset {d : ℕ} :
    tsupport (period2BumpD (d := d)) ⊆ closedBox (fun _ => (-1 / 2 : ℝ)) (fun _ => 5 / 2) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_closedBox _ _)
  rw [Function.mem_support] at hx
  intro j
  constructor
  · by_contra hlt; push Not at hlt
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (period2Bump_eq_zero_of_le hlt.le))
  · by_contra hgt; push Not at hgt
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (period2Bump_eq_zero_of_ge hgt.le))

lemma tsupport_period2BumpD_subset_openBox {d : ℕ} :
    tsupport (period2BumpD (d := d)) ⊆ openBox (fun _ => (-1 : ℝ)) (fun _ => 3) :=
  tsupport_period2BumpD_subset.trans fun _ hx j => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

lemma hasCompactSupport_period2BumpD (d : ℕ) : HasCompactSupport (period2BumpD (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox _ _)
    (subset_closure.trans tsupport_period2BumpD_subset)

lemma fderiv_period2BumpD_stdBasis {d : ℕ} (x : Vec d) (k : Fin d) :
    fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) =
      deriv period2Bump (x k) * ∏ j ∈ Finset.univ.erase k, period2Bump (x j) := by
  let rest : ℝ := ∏ j ∈ Finset.univ.erase k, period2Bump (x j)
  have hcurve : HasDerivAt (fun t : ℝ => period2BumpD (x + t • stdBasis k))
      (deriv period2Bump (x k) * rest) 0 := by
    have heq : (fun t : ℝ => period2BumpD (x + t • stdBasis k)) =
        fun t => period2Bump (x k + t) * rest := by
      ext t
      unfold period2BumpD
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [stdBasis_apply, hjk]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => period2Bump (x k + t)) (deriv period2Bump (x k)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => x k + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x k)
      simpa only [Function.comp_def, add_zero, mul_one] using
        ((contDiff_period2Bump.differentiable (by simp) (x k + 0)).hasDerivAt).comp 0 ha
    exact h1.mul_const rest
  have hchain : HasDerivAt (fun t : ℝ => period2BumpD (x + t • stdBasis k))
      (fderiv ℝ (period2BumpD (d := d)) x (stdBasis k)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis k)).const_add x
    simpa only [Function.comp_def, zero_smul, add_zero] using
      ((contDiff_period2BumpD d).differentiable (by simp) (x + (0 : ℝ) • stdBasis k)).hasFDerivAt.comp_hasDerivAt 0 ha
  exact hchain.unique hcurve

/-- Shift values `{-2, 0, 2}` indexed by `Fin 3`. -/
private def shiftVal (r : Fin 3) : ℝ :=
  if r.1 = 0 then -2 else if r.1 = 1 then 0 else 2

/-- Tiling shift vectors in `{-2, 0, 2}^d`. -/
private def shift3 {d : ℕ} (m : Fin d → Fin 3) : Vec d :=
  WithLp.toLp 2 fun j => shiftVal (m j)

private lemma sum_shiftVal_period2Bump {t : ℝ} (ht0 : -3 / 2 ≤ t) (ht1 : t ≤ 7 / 2) :
    ∑ r : Fin 3, period2Bump (t + shiftVal r) = 1 := by
  rw [Fin.sum_univ_three]
  simp only [shiftVal, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero, ← sub_eq_add_neg]
  exact period2Bump_sum_three ht0 ht1

private lemma sum_shiftVal_deriv_period2Bump {t : ℝ} (ht0 : -3 / 2 < t) (ht1 : t < 7 / 2) :
    ∑ r : Fin 3, deriv period2Bump (t + shiftVal r) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [shiftVal, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero, ← sub_eq_add_neg]
  exact deriv_period2Bump_sum_three ht0 ht1

private lemma sum_shift3_period2BumpD {d : ℕ} {x : Vec d} (hx : x ∈ openOriginCubeD 2) :
    ∑ m : Fin d → Fin 3, period2BumpD (x + shift3 m) = 1 := by
  have heq : (∑ m : Fin d → Fin 3, period2BumpD (x + shift3 m)) =
      ∑ m : Fin d → Fin 3, ∏ j : Fin d, period2Bump (x j + shiftVal (m j)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [period2BumpD, shift3]
  rw [heq, ← Fintype.prod_sum (fun j r => period2Bump (x j + shiftVal r))]
  refine Finset.prod_eq_one fun j _ => ?_
  exact sum_shiftVal_period2Bump (by linarith [(hx j).1]) (by linarith [(hx j).2])

private lemma sum_shift3_fderiv_period2BumpD {d : ℕ} {x : Vec d} (hx : x ∈ openOriginCubeD 2)
    (k : Fin d) :
    ∑ m : Fin d → Fin 3, fderiv ℝ (period2BumpD (d := d)) (x + shift3 m) (stdBasis k) = 0 := by
  let F : Fin d → Fin 3 → ℝ := fun j r =>
    if j = k then deriv period2Bump (x j + shiftVal r) else period2Bump (x j + shiftVal r)
  have heq : (∑ m : Fin d → Fin 3, fderiv ℝ (period2BumpD (d := d)) (x + shift3 m) (stdBasis k)) =
      ∑ m : Fin d → Fin 3, ∏ j : Fin d, F j (m j) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fderiv_period2BumpD_stdBasis, ← Finset.mul_prod_erase Finset.univ (fun j => F j (m j)) (Finset.mem_univ k)]
    congr 1
    · simp [F, shift3]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [F, hjk, shift3]
  rw [heq, ← Fintype.prod_sum]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [F, ↓reduceIte]
  exact sum_shiftVal_deriv_period2Bump (by linarith [(hx k).1]) (by linarith [(hx k).2])

/-- Global `2`-periodic 1D folding agreeing with `foldUnit` on `(-1, 3)` away from `{0, 2}`. -/
private def globalFold1D (t : ℝ) : ℝ :=
  foldUnit (2 * Int.fract (t / 2))

private def globalFoldSign (t : ℝ) : ℝ :=
  foldUnitSign (2 * Int.fract (t / 2))

private lemma globalFold1D_add_two (t : ℝ) : globalFold1D (t + 2) = globalFold1D t := by
  unfold globalFold1D
  have : (t + 2) / 2 = t / 2 + 1 := by ring
  rw [this, Int.fract_add_one]

private lemma globalFold1D_sub_two (t : ℝ) : globalFold1D (t - 2) = globalFold1D t := by
  unfold globalFold1D
  have : (t - 2) / 2 = t / 2 - 1 := by ring
  rw [this, Int.fract_sub_one]

private lemma globalFoldSign_add_two (t : ℝ) : globalFoldSign (t + 2) = globalFoldSign t := by
  unfold globalFoldSign
  have : (t + 2) / 2 = t / 2 + 1 := by ring
  rw [this, Int.fract_add_one]

private lemma globalFoldSign_sub_two (t : ℝ) : globalFoldSign (t - 2) = globalFoldSign t := by
  unfold globalFoldSign
  have : (t - 2) / 2 = t / 2 - 1 := by ring
  rw [this, Int.fract_sub_one]

private lemma globalFold1D_add_shiftVal (t : ℝ) (r : Fin 3) :
    globalFold1D (t + shiftVal r) = globalFold1D t := by
  fin_cases r
  · simpa only [shiftVal, Fin.val_zero, ↓reduceIte, ← sub_eq_add_neg] using globalFold1D_sub_two t
  · simp [shiftVal]
  · simpa only [shiftVal, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] using
      globalFold1D_add_two t

private lemma globalFoldSign_add_shiftVal (t : ℝ) (r : Fin 3) :
    globalFoldSign (t + shiftVal r) = globalFoldSign t := by
  fin_cases r
  · simpa only [shiftVal, Fin.val_zero, ↓reduceIte, ← sub_eq_add_neg] using globalFoldSign_sub_two t
  · simp [shiftVal]
  · simpa only [shiftVal, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] using
      globalFoldSign_add_two t

private lemma globalFold1D_eq_foldUnit {t : ℝ} (ht_lo : -1 < t) (ht_hi : t < 3) :
    globalFold1D t = foldUnit t := by
  unfold globalFold1D
  by_cases h0 : t < 0
  · have hfl : ⌊t / 2⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : 2 * Int.fract (t / 2) = t + 2 := by rw [Int.fract, hfl]; push_cast; ring
    rw [hfr]
    exact foldUnit_add_two (by linarith) (by linarith)
  · push Not at h0
    by_cases h2 : t < 2
    · have hfl : ⌊t / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr : 2 * Int.fract (t / 2) = t := by rw [Int.fract, hfl]; push_cast; ring
      rw [hfr]
    · push Not at h2
      have hfl : ⌊t / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr : 2 * Int.fract (t / 2) = t - 2 := by rw [Int.fract, hfl]; push_cast; ring
      rw [hfr]
      have h1 := foldUnit_add_two (t := t - 2) (by linarith) (by linarith)
      simpa only [sub_add_cancel] using h1.symm

private lemma globalFoldSign_eq_foldUnitSign {t : ℝ} (ht_lo : -1 < t) (ht_hi : t < 3)
    (ht0 : t ≠ 0) (ht2 : t ≠ 2) : globalFoldSign t = foldUnitSign t := by
  unfold globalFoldSign
  by_cases h0 : t < 0
  · have hfl : ⌊t / 2⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : 2 * Int.fract (t / 2) = t + 2 := by rw [Int.fract, hfl]; push_cast; ring
    rw [hfr]
    exact foldUnitSign_add_two (by linarith) ht0 (by linarith)
  · push Not at h0
    by_cases h2 : t < 2
    · have hfl : ⌊t / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr : 2 * Int.fract (t / 2) = t := by rw [Int.fract, hfl]; push_cast; ring
      rw [hfr]
    · push Not at h2
      have hfl : ⌊t / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr : 2 * Int.fract (t / 2) = t - 2 := by rw [Int.fract, hfl]; push_cast; ring
      rw [hfr]
      have ht2_gt : 2 < t := lt_of_le_of_ne h2 ht2.symm
      have h1 := foldUnitSign_add_two (t := t - 2) (by linarith) (by linarith) (by linarith)
      simpa only [sub_add_cancel] using h1.symm

/-- Global `2`-periodic extension of `u` (strictly `2`-periodic on all of `ℝ^d`). -/
private def globalPeriodicExtend {d : ℕ} (u : Vec d → ℂ) (x : Vec d) : ℂ :=
  u (WithLp.toLp 2 fun j => globalFold1D (x j))

private def globalPeriodicExtendGrad {d : ℕ} (g : Vec d → VecC d) (x : Vec d) : VecC d :=
  WithLp.toLp 2 fun j => (globalFoldSign (x j) : ℂ) * g (WithLp.toLp 2 fun i => globalFold1D (x i)) j

private lemma globalPeriodicExtend_add_shift3 {d : ℕ} (u : Vec d → ℂ) (x : Vec d)
    (m : Fin d → Fin 3) :
    globalPeriodicExtend u (x + shift3 m) = globalPeriodicExtend u x := by
  unfold globalPeriodicExtend
  congr 1; ext j
  simp only [PiLp.add_apply, shift3]
  exact globalFold1D_add_shiftVal (x j) (m j)

private lemma globalPeriodicExtendGrad_add_shift3 {d : ℕ} (g : Vec d → VecC d) (x : Vec d)
    (m : Fin d → Fin 3) :
    globalPeriodicExtendGrad g (x + shift3 m) = globalPeriodicExtendGrad g x := by
  ext j
  unfold globalPeriodicExtendGrad
  change (globalFoldSign ((x + shift3 m) j) : ℂ) *
      g (WithLp.toLp 2 fun i => globalFold1D ((x + shift3 m) i)) j =
    (globalFoldSign (x j) : ℂ) * g (WithLp.toLp 2 fun i => globalFold1D (x i)) j
  have h1 : (WithLp.toLp 2 fun i : Fin d => globalFold1D ((x + shift3 m) i)) =
      WithLp.toLp 2 fun i : Fin d => globalFold1D (x i) := by
    ext i; simp only [PiLp.add_apply, shift3]; exact globalFold1D_add_shiftVal (x i) (m i)
  rw [h1]
  congr 1
  simp only [PiLp.add_apply, shift3]
  rw [globalFoldSign_add_shiftVal]

/-- Tiling integral identity on `(-1, 3)^d`: for any continuous `ψ` with `tsupport ψ ⊆ (-1, 3)^d`
and any `shift3`-invariant function `H` that is integrable on `(0, 2)^d`,
`∫_{(-1, 3)^d} ψ * H = ∫_{(0, 2)^d} (∑ m, ψ (y + shift3 m)) * H y`. -/
private lemma setIntegral_tiling_period2 {d : ℕ} {ψ H : Vec d → ℂ}
    (hψ_cont : Continuous ψ)
    (hψ_supp : tsupport ψ ⊆ openBox (fun _ => (-1 : ℝ)) (fun _ => 3))
    (hH_per : ∀ x (m : Fin d → Fin 3), H (x + shift3 m) = H x)
    (hH_int : IntegrableOn H (openOriginCubeD 2) volume) :
    ∫ x in openBox (fun _ => (-1 : ℝ)) (fun _ => 3), ψ x * H x =
      ∫ y in openOriginCubeD 2, (∑ m : Fin d → Fin 3, ψ (y + shift3 m)) * H y := by
  let B1 : Set (Vec d) := openBox (fun _ => (-1 : ℝ)) (fun _ => 3)
  let B2 : Set (Vec d) := openBox (fun _ => (-2 : ℝ)) (fun _ => 4)
  let Q2 : Set (Vec d) := openOriginCubeD 2
  let tile : (Fin d → Fin 3) → Set (Vec d) := fun m => (fun y : Vec d => y + shift3 m) '' Q2
  have hB1_sub : B1 ⊆ B2 := fun x hx j => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hψ_zero_out : ∀ x : Vec d, x ∉ B1 → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (hψ_supp hm)
  -- Step 1: Enlarge `B1 = (-1, 3)^d` to `B2 = (-2, 4)^d`
  have hstep1 : ∫ x in B1, ψ x * H x = ∫ x in B2, ψ x * H x := by
    rw [← integral_indicator (measurableSet_openBox _ _), ← integral_indicator (measurableSet_openBox _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx1 : x ∈ B1
    · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem (hB1_sub hx1)]
    · rw [Set.indicator_of_notMem hx1]
      by_cases hx2 : x ∈ B2
      · rw [Set.indicator_of_mem hx2, hψ_zero_out x hx1, zero_mul]
      · rw [Set.indicator_of_notMem hx2]
  -- Step 2: Partition `B2` into the `3^d` disjoint open tiles `tile m` up to hyperplanes `{x j ∈ {0, 2}}`
  have htile_eq : ∀ m : Fin d → Fin 3,
      tile m = openBox (fun j => shiftVal (m j)) (fun j => shiftVal (m j) + 2) := fun m => by
    ext x
    simp only [tile, Q2, openOriginCubeD, openBox, mem_image, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      simp only [PiLp.add_apply, shift3]
      exact ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
    · intro hx
      refine ⟨x - shift3 m, fun j => ?_, sub_add_cancel x (shift3 m)⟩
      simp only [PiLp.sub_apply, shift3]
      exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have htile_meas : ∀ m, MeasurableSet (tile m) := fun m => by
    rw [htile_eq m]; exact measurableSet_openBox _ _
  have htile_disj : Pairwise (Function.onFun Disjoint tile) := fun m1 m2 hne => by
    rw [Function.onFun, htile_eq m1, htile_eq m2, Set.disjoint_left]
    intro x hx1 hx2
    have hex : ∃ j : Fin d, m1 j ≠ m2 j := Function.ne_iff.mp hne
    rcases hex with ⟨j, hj⟩
    have h1 := hx1 j
    have h2 := hx2 j
    dsimp only at h1 h2
    revert hj h1 h2
    generalize m1 j = r1
    generalize m2 j = r2
    fin_cases r1 <;> fin_cases r2 <;> intro hj h1 h2
    all_goals try exact hj rfl
    all_goals simp only [shiftVal] at h1 h2
    all_goals norm_num at h1 h2
    all_goals linarith
  have htile_sub : (⋃ m : Fin d → Fin 3, tile m) ⊆ B2 := by
    refine Set.iUnion_subset fun m x hx => ?_
    rw [htile_eq m] at hx
    intro j
    have hxj := hx j
    dsimp only at hxj ⊢
    revert hxj
    generalize m j = r
    fin_cases r <;> intro hxj
    all_goals simp only [shiftVal] at hxj
    all_goals norm_num at hxj
    all_goals exact ⟨by linarith, by linarith⟩
  have hae_B2 : (B2 : Set (Vec d)) =ᵐ[volume] (⋃ m ∈ (Finset.univ : Finset (Fin d → Fin 3)), tile m) := by
    rw [ae_eq_set]
    have hbi : (⋃ m ∈ (Finset.univ : Finset (Fin d → Fin 3)), tile m) = ⋃ m, tile m := by simp
    rw [hbi]
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr htile_sub]; simp⟩
    have hnull_sub : B2 \ ⋃ m, tile m ⊆ ⋃ j : Fin d, ({x : Vec d | x j = 0} ∪ {x : Vec d | x j = 2}) := by
      intro x hx
      rw [Set.mem_sdiff] at hx
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hnot
      have hne0 : ∀ j : Fin d, x j ≠ 0 := fun j => (hnot j).1
      have hne2 : ∀ j : Fin d, x j ≠ 2 := fun j => (hnot j).2
      let m : Fin d → Fin 3 := fun j => if x j < 0 then 0 else if x j < 2 then 1 else 2
      apply hx.2
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      rw [htile_eq m]
      intro j
      have hxj := hx.1 j
      dsimp only [m]
      by_cases hlt0 : x j < 0
      · simp only [hlt0, ↓reduceIte, shiftVal, Fin.val_zero]; exact ⟨hxj.1, by linarith⟩
      · by_cases hlt2 : x j < 2
        · simp only [hlt0, hlt2, ↓reduceIte, shiftVal, Fin.val_one, Nat.one_ne_zero]
          exact ⟨lt_of_le_of_ne (not_lt.mp hlt0) (hne0 j).symm, by linarith⟩
        · simp only [hlt0, hlt2, ↓reduceIte, shiftVal, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
          exact ⟨lt_of_le_of_ne (not_lt.mp hlt2) (hne2 j).symm, by linarith [hxj.2]⟩
    have hnull_zero : (volume : Measure (Vec d)) (⋃ j : Fin d, ({x : Vec d | x j = 0} ∪ {x : Vec d | x j = 2})) = 0 := by
      rw [measure_iUnion_null_iff]
      intro j
      exact measure_union_null (volume_hyperplane_eq_zero j 0) (volume_hyperplane_eq_zero j 2)
    exact measure_mono_null hnull_sub hnull_zero
  -- Step 3: Integrability and translation on each tile
  have hψ_bdd : ∃ M : ℝ, ∀ x : Vec d, ‖ψ x‖ ≤ M := by
    have hcs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox (fun _ => (-1 : ℝ)) (fun _ => 3))
        (subset_closure.trans (hψ_supp.trans (openBox_subset_closedBox _ _)))
    exact hψ_cont.bounded_above_of_compact_support hcs
  obtain ⟨M, hM⟩ := hψ_bdd
  have hmp_tile : ∀ m : Fin d → Fin 3,
      MeasurePreserving (fun x : Vec d => x - shift3 m) (volume.restrict (tile m)) (volume.restrict Q2) := fun m => by
    have hpre : (fun x : Vec d => x - shift3 m) ⁻¹' Q2 = tile m := by
      ext x; simp only [mem_preimage, tile, mem_image]
      exact ⟨fun hx => ⟨x - shift3 m, hx, sub_add_cancel x (shift3 m)⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [← hpre]
    exact (measurePreserving_sub_right volume (shift3 m)).restrict_preimage (measurableSet_openBox _ _)
  have hint_shift : ∀ m : Fin d → Fin 3, IntegrableOn (fun y => ψ (y + shift3 m) * H y) Q2 volume := fun m => by
    refine (hH_int.norm.const_mul (max M 0)).mono'
      ((hψ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul hH_int.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
  have hint_tile : ∀ m : Fin d → Fin 3, IntegrableOn (fun x => ψ x * H x) (tile m) volume := fun m => by
    have hcomp : IntegrableOn (fun x => (fun y => ψ (y + shift3 m) * H y) (x - shift3 m)) (tile m) volume :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hint_shift m)).comp_measurePreserving (hmp_tile m))
    refine hcomp.congr_fun (fun x _ => ?_) (htile_meas m)
    dsimp only
    rw [sub_add_cancel, ← hH_per (x - shift3 m) m, sub_add_cancel]
  have htile_int_eq : ∀ m : Fin d → Fin 3,
      ∫ x in tile m, ψ x * H x = ∫ y in Q2, ψ (y + shift3 m) * H y := fun m => by
    have hch := (hmp_tile m).integral_comp (Homeomorph.subRight (shift3 m)).measurableEmbedding
      (fun y => ψ (y + shift3 m) * H y)
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [sub_add_cancel, ← hH_per (x - shift3 m) m, sub_add_cancel]
  rw [hstep1, setIntegral_congr_set hae_B2,
    integral_biUnion_finset Finset.univ (fun m _ => htile_meas m)
      (fun m1 _ m2 _ hne => htile_disj hne) (fun m _ => hint_tile m)]
  simp_rw [htile_int_eq]
  rw [← integral_finsetSum Finset.univ (fun m _ => hint_shift m)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Finset.sum_mul]

/-! ### 2. Exact Cube Neumann Poincaré Inequality via `UnitAddTorus` Parseval -/

section UnitAddTorusPoincare

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Measurable embedding `UnitAddTorus (Fin d) → Vec d` mapping `[0, 1]^d` onto `[0, 2]^d`. -/
private def torusToCube2 (d : ℕ) (z : UnitAddTorus (Fin d)) : Vec d :=
  (2 : ℝ) • WithLp.toLp 2 (fun j : Fin d => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))

private lemma measurable_torusToCube2 (d : ℕ) : Measurable (torusToCube2 d) := by
  have heq : torusToCube2 d = fun z =>
      (2 : ℝ) • (vecMeasurableEquivPi d).symm
        (Subtype.val (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (0 : ℝ)) z)) := by
    ext z j; rfl
  rw [heq]
  exact (continuous_const_smul (2 : ℝ)).measurable.comp
    ((vecMeasurableEquivPi d).symm.measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (0 : ℝ))).measurable))

private lemma torusToCube2_coe_apply {d : ℕ} {x : Fin d → ℝ} (hx : ∀ j, x j ∈ Ioc (0 : ℝ) 1) :
    torusToCube2 d (fun j => (x j : UnitAddCircle)) = (2 : ℝ) • WithLp.toLp 2 x := by
  ext j
  simp only [torusToCube2, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact AddCircle.equivIoc_coe_of_mem (by simpa only [zero_add] using hx j)

private lemma map_torusToCube2 (d : ℕ) :
    Measure.map (torusToCube2 d) (volume : Measure (UnitAddTorus (Fin d))) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ d) • (volume.restrict (openOriginCubeD 2)) := by
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hS_ae : S =ᵐ[volume] (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) := by
    rw [ae_eq_set]
    have hsub : (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) ⊆ S := fun x hx j =>
      ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2.le⟩
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    have hnull_sub : S \ (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) ⊆
        ⋃ j : Fin d, {x : Fin d → ℝ | x j = 1} := by
      intro x hx
      rw [Set.mem_sdiff] at hx
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hx.2
      intro j _
      exact ⟨(hx.1 j).1, lt_of_le_of_ne (hx.1 j).2 (hnot j)⟩
    refine measure_mono_null hnull_sub ?_
    rw [measure_iUnion_null_iff]
    intro j
    have hpre : (vecMeasurableEquivPi d) ⁻¹' {x : Fin d → ℝ | x j = 1} = {x : Vec d | x j = 1} := by
      ext x; rfl
    have hmp := (measurePreserving_vecMeasurableEquivPi d).measure_preimage
      (isClosed_eq (continuous_apply j) (continuous_const (y := (1 : ℝ)))).measurableSet.nullMeasurableSet
    rw [hpre, volume_hyperplane_eq_zero j 1] at hmp
    exact hmp.symm
  -- Step 1: map under `Subtype.val ∘ measurableEquivPiIoc 0` gives `volume.restrict S`
  have hmap1 : Measure.map (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (0 : ℝ)))
      (volume : Measure (UnitAddTorus (Fin d))) = volume.restrict S := by
    rw [← Measure.map_map measurable_subtype_coe (UnitAddTorus.measurableEquivPiIoc _).measurable]
    have hmp := (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin d => (0 : ℝ))).map_eq
    have hS0_eq : {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)} = S := by simp [S]
    have hS0_meas : MeasurableSet {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)} := by
      rwa [hS0_eq]
    rw [hmp, ← hS0_eq]
    convert! map_comap_subtype_coe hS0_meas volume
  -- Step 2: push forward by `(vecMeasurableEquivPi d).symm` to `volume.restrict (openOriginCubeD 1)`
  have hmap2 : Measure.map (fun z : UnitAddTorus (Fin d) =>
      WithLp.toLp 2 (fun j : Fin d => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ)))
      (volume : Measure (UnitAddTorus (Fin d))) = volume.restrict (openOriginCubeD 1) := by
    have hcomp : (fun z : UnitAddTorus (Fin d) =>
        WithLp.toLp 2 (fun j : Fin d => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))) =
        (vecMeasurableEquivPi d).symm ∘
          (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (0 : ℝ))) := by
      ext z j; rfl
    rw [hcomp, ← Measure.map_map (vecMeasurableEquivPi d).symm.measurable
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable), hmap1,
      Measure.restrict_congr_set hS_ae]
    ext A hA
    rw [Measure.map_apply (vecMeasurableEquivPi d).symm.measurable hA,
      Measure.restrict_apply (hA.preimage (vecMeasurableEquivPi d).symm.measurable),
      Measure.restrict_apply hA]
    have hpreA : (vecMeasurableEquivPi d).symm ⁻¹' A ∩ (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) =
        (vecMeasurableEquivPi d).symm ⁻¹' (A ∩ openOriginCubeD 1) := by
      ext y; simp [openOriginCubeD, openBox, vecMeasurableEquivPi, PiLp.homeomorph]
    rw [hpreA]
    exact (measurePreserving_vecMeasurableEquivPi_symm d).measure_preimage
      (hA.inter (measurableSet_openBox _ _)).nullMeasurableSet
  -- Step 3: push forward by `2 • ·`
  have hcomp3 : torusToCube2 d = (fun x : Vec d => (2 : ℝ) • x) ∘
      (fun z : UnitAddTorus (Fin d) =>
        WithLp.toLp 2 (fun j : Fin d => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))) := rfl
  have hm2 : Measurable (fun z : UnitAddTorus (Fin d) =>
      WithLp.toLp 2 (fun j : Fin d => (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ))) :=
    (vecMeasurableEquivPi d).symm.measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)
  rw [hcomp3, ← Measure.map_map (continuous_const_smul (2 : ℝ)).measurable hm2, hmap2]
  ext A hA
  rw [Measure.map_apply (continuous_const_smul (2 : ℝ)).measurable hA,
    Measure.restrict_apply (hA.preimage (continuous_const_smul (2 : ℝ)).measurable),
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have hpreA : (fun x : Vec d => (2 : ℝ) • x) ⁻¹' A ∩ openOriginCubeD 1 =
      (2 : ℝ)⁻¹ • (A ∩ openOriginCubeD 2) := by
    rw [← smul_openOriginCubeD (by norm_num : (0 : ℝ) < 2)]
    ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set]
    constructor
    · rintro ⟨hyA, x, hx, rfl⟩; exact ⟨x, ⟨by rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hyA, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hx⟩, rfl⟩; exact ⟨by rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)], x, hx, rfl⟩
  rw [hpreA, Measure.addHaar_smul]
  simp

private lemma integral_torusToCube2 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Vec d → E) :
    ∫ z : UnitAddTorus (Fin d), G (torusToCube2 d z) =
      ((2⁻¹ : ℝ) ^ d) • ∫ x in openOriginCubeD 2, G x := by
  have hpre := UnitAddTorus.integral_preimage (fun z => G (torusToCube2 d z)) (fun _ : Fin d => (0 : ℝ))
  rw [hpre]
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hcongr : ∫ (x : Fin d → ℝ) in S, G (torusToCube2 d (fun i => x i)) =
      ∫ (x : Fin d → ℝ) in S, G ((2 : ℝ) • WithLp.toLp 2 x) :=
    setIntegral_congr_fun hS_meas fun x hx => by
      rw [torusToCube2_coe_apply (fun j => by simpa only [zero_add] using hx j)]
  rw [hcongr]
  have hS_ae : S =ᵐ[volume] (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) := by
    rw [ae_eq_set]
    have hsub : (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) ⊆ S := fun x hx j => by
      simpa only [zero_add] using ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2.le⟩
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    have hnull_sub : S \ (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) ⊆
        ⋃ j : Fin d, {x : Fin d → ℝ | x j = 1} := by
      intro x hx
      rw [Set.mem_sdiff] at hx
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hx.2; intro j _
      have hxj := hx.1 j; simp only [zero_add] at hxj
      exact ⟨hxj.1, lt_of_le_of_ne hxj.2 (hnot j)⟩
    refine measure_mono_null hnull_sub ?_
    rw [measure_iUnion_null_iff]
    intro j
    have hpre' : (vecMeasurableEquivPi d) ⁻¹' {x : Fin d → ℝ | x j = 1} = {x : Vec d | x j = 1} := by
      ext x; rfl
    have hmp := (measurePreserving_vecMeasurableEquivPi d).measure_preimage
      (isClosed_eq (continuous_apply j) (continuous_const (y := (1 : ℝ)))).measurableSet.nullMeasurableSet
    rw [hpre', volume_hyperplane_eq_zero j 1] at hmp
    exact hmp.symm
  rw [setIntegral_congr_set hS_ae]
  have hmp_pi : MeasurePreserving (vecMeasurableEquivPi d)
      (volume.restrict (openOriginCubeD 1))
      (volume.restrict (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1)) := by
    have hpre1 : (vecMeasurableEquivPi d) ⁻¹' (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) =
        openOriginCubeD 1 := by
      ext x; simp [openOriginCubeD, openBox, vecMeasurableEquivPi, PiLp.homeomorph]
    rw [← hpre1]
    exact (measurePreserving_vecMeasurableEquivPi d).restrict_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have hstep1 : ∫ (x : Fin d → ℝ) in Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1,
        G ((2 : ℝ) • WithLp.toLp 2 x) =
      ∫ y in openOriginCubeD 1, G ((2 : ℝ) • y) := by
    rw [← hmp_pi.integral_comp' (fun x : Fin d → ℝ => G ((2 : ℝ) • WithLp.toLp 2 x))]
    rfl
  rw [hstep1]
  have hmap2 : Measure.map (fun y : Vec d => (2 : ℝ) • y) (volume.restrict (openOriginCubeD 1)) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ d) • (volume.restrict (openOriginCubeD 2)) := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul (2 : ℝ)).measurable hA,
      Measure.restrict_apply (hA.preimage (continuous_const_smul (2 : ℝ)).measurable),
      Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    have hpreA : (fun y : Vec d => (2 : ℝ) • y) ⁻¹' A ∩ openOriginCubeD 1 =
        (2 : ℝ)⁻¹ • (A ∩ openOriginCubeD 2) := by
      rw [← smul_openOriginCubeD (by norm_num : (0 : ℝ) < 2)]
      ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set]
      constructor
      · rintro ⟨hyA, x, hx, rfl⟩; exact ⟨x, ⟨by rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hyA, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hx⟩, rfl⟩; exact ⟨by rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)], x, hx, rfl⟩
    rw [hpreA, Measure.addHaar_smul]
    simp
  have h2 := integral_map_equiv (MeasurableEquiv.smul₀ (2 : ℝ) (by norm_num))
    (μ := volume.restrict (openOriginCubeD 1)) G
  change ∫ x, G x ∂(Measure.map (fun y : Vec d => (2 : ℝ) • y) (volume.restrict (openOriginCubeD 1))) =
    ∫ y in openOriginCubeD 1, G ((2 : ℝ) • y) at h2
  rw [← h2, hmap2, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

private lemma mFourier_neg_eq_exp_torusToCube2 {d : ℕ} (n : Fin d → ℤ) {x : Fin d → ℝ}
    (hx : ∀ j, x j ∈ Ioc (0 : ℝ) 1) :
    UnitAddTorus.mFourier (-n) (fun j => (x j : UnitAddCircle)) =
      Complex.exp (-Complex.I * (Real.pi : ℂ) *
        ∑ j : Fin d, (n j : ℂ) * (((torusToCube2 d (fun i => (x i : UnitAddCircle))) j : ℝ) : ℂ)) := by
  rw [torusToCube2_coe_apply hx]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply,
    Complex.ofReal_one, div_one, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- **Exact Unit-Cube Neumann Poincaré Inequality**:
for any `d : ℕ` and `HasWeakGradOn (openOriginCubeD 1) u g`, with mean `ū := ∫ x in (0,1)^d, u x`,
`π² ∫_{(0,1)^d} ‖u x - ū‖² ≤ ∫_{(0,1)^d} ‖g x‖²`. -/
theorem poincare_openOriginCubeD_one {d : ℕ} {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn (openOriginCubeD 1) u g) :
    let uMean : ℂ := ∫ x in openOriginCubeD 1, u x
    Real.pi ^ 2 * ∫ x in openOriginCubeD 1, ‖u x - uMean‖ ^ 2 ≤
      ∫ x in openOriginCubeD 1, ‖g x‖ ^ 2 := by
  intro uMean
  obtain ⟨hper, -, -⟩ := hasWeakGradOn_cubePeriodicExtend h
  let B1 : Set (Vec d) := openBox (fun _ => (-1 : ℝ)) (fun _ => 3)
  let Q2 : Set (Vec d) := openOriginCubeD 2
  have hQ2_sub : Q2 ⊆ B1 := fun x hx j => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hEu_mem2 : MemLp (cubePeriodicExtend u) 2 (volume.restrict Q2) :=
    hper.1.mono_measure (Measure.restrict_mono hQ2_sub le_rfl)
  have hEg_mem2 : MemLp (cubePeriodicExtendGrad g) 2 (volume.restrict Q2) :=
    hper.2.1.mono_measure (Measure.restrict_mono hQ2_sub le_rfl)
  have hEu_int2 : IntegrableOn (cubePeriodicExtend u) Q2 volume := by
    have : IsFiniteMeasure (volume.restrict Q2) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
    exact memLp_one_iff_integrable.mp (hEu_mem2.mono_exponent one_le_two)
  have hEg_int2 : ∀ k : Fin d, IntegrableOn (fun x => cubePeriodicExtendGrad g x k) Q2 volume := fun k => by
    have : IsFiniteMeasure (volume.restrict Q2) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
    exact memLp_one_iff_integrable.mp ((hasWeakGradOn_coord_memLp hEg_mem2 k).mono_exponent one_le_two)
  -- Step 1: Agreement of `globalPeriodicExtend` with `cubePeriodicExtend` on `Q2` and a.e. on `B1`
  have hGu_Q2 : ∀ x ∈ Q2, globalPeriodicExtend u x = cubePeriodicExtend u x := fun x hx => by
    unfold globalPeriodicExtend cubePeriodicExtend
    congr 1; ext j
    exact globalFold1D_eq_foldUnit (by linarith [(hx j).1]) (by linarith [(hx j).2])
  have hGg_Q2 : ∀ x ∈ Q2, globalPeriodicExtendGrad g x = cubePeriodicExtendGrad g x := fun x hx => by
    ext j
    unfold globalPeriodicExtendGrad cubePeriodicExtendGrad
    have hv : (WithLp.toLp 2 fun i : Fin d => globalFold1D (x i)) =
        WithLp.toLp 2 fun i : Fin d => foldUnit (x i) := by
      ext i; exact globalFold1D_eq_foldUnit (by linarith [(hx i).1]) (by linarith [(hx i).2])
    change (globalFoldSign (x j) : ℂ) * g _ j = (foldUnitSign (x j) : ℂ) * g _ j
    rw [hv, globalFoldSign_eq_foldUnitSign (by linarith [(hx j).1]) (by linarith [(hx j).2])
      (hx j).1.ne' (hx j).2.ne]
  have hGu_ae_B1 : globalPeriodicExtend u =ᵐ[volume.restrict B1] cubePeriodicExtend u :=
    (ae_restrict_iff' (measurableSet_openBox _ _)).mpr (Eventually.of_forall fun x hx => by
      unfold globalPeriodicExtend cubePeriodicExtend
      congr 1; ext j
      exact globalFold1D_eq_foldUnit (hx j).1 (hx j).2)
  have hGg_ae_B1 : globalPeriodicExtendGrad g =ᵐ[volume.restrict B1] cubePeriodicExtendGrad g := by
    have hnull : (volume : Measure (Vec d)) (⋃ j : Fin d, ({x : Vec d | x j = 0} ∪ {x : Vec d | x j = 2})) = 0 := by
      rw [measure_iUnion_null_iff]
      intro j; exact measure_union_null (volume_hyperplane_eq_zero j 0) (volume_hyperplane_eq_zero j 2)
    have hae_ne : ∀ᵐ x ∂volume, x ∉ ⋃ j : Fin d, ({y : Vec d | y j = 0} ∪ {y : Vec d | y j = 2}) := by
      rw [ae_iff]; simp only [not_not]; exact hnull
    change ∀ᵐ x ∂volume.restrict B1, globalPeriodicExtendGrad g x = cubePeriodicExtendGrad g x
    rw [ae_restrict_iff' (measurableSet_openBox _ _)]
    filter_upwards [hae_ne] with x hne hx
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hne
    ext j
    unfold globalPeriodicExtendGrad cubePeriodicExtendGrad
    have hv : (WithLp.toLp 2 fun i : Fin d => globalFold1D (x i)) =
        WithLp.toLp 2 fun i : Fin d => foldUnit (x i) := by
      ext i; exact globalFold1D_eq_foldUnit (hx i).1 (hx i).2
    change (globalFoldSign (x j) : ℂ) * g _ j = (foldUnitSign (x j) : ℂ) * g _ j
    rw [hv, globalFoldSign_eq_foldUnitSign (hx j).1 (hx j).2 (hne j).1 (hne j).2]
  -- Step 2: Fourier-mode integration by parts on `Q2 = (0, 2)^d`!
  have hmode_ibp : ∀ (n : Fin d → ℤ) (k : Fin d),
      (∫ x in Q2, Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
          cubePeriodicExtendGrad g x k) =
        (Complex.I * (Real.pi : ℂ) * (n k : ℂ)) *
          ∫ x in Q2, Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
            cubePeriodicExtend u x := fun n k => by
    let θL : Vec d →L[ℝ] ℝ := Real.pi • ∑ j : Fin d, (n j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j
    let θ : Vec d → ℝ := fun x => Real.pi * ∑ j : Fin d, (n j : ℝ) * x j
    have hθ_eq : θ = θL := by
      ext x; simp [θ, θL, PiLp.proj_apply]
    have hθ_cd : ContDiff ℝ ∞ θ := by rw [hθ_eq]; exact θL.contDiff
    have hdθ : ∀ x : Vec d, fderiv ℝ θ x (stdBasis k) = Real.pi * (n k : ℝ) := fun x => by
      rw [hθ_eq, θL.fderiv]
      simp [θL, PiLp.proj_apply, stdBasis_apply]
    let φ1 : Vec d → ℝ := fun x => period2BumpD x * Real.cos (θ x)
    let φ2 : Vec d → ℝ := fun x => -period2BumpD x * Real.sin (θ x)
    have hφ1_cd : ContDiff ℝ ∞ φ1 := (contDiff_period2BumpD d).mul (Real.contDiff_cos.comp hθ_cd)
    have hφ2_cd : ContDiff ℝ ∞ φ2 := (contDiff_period2BumpD d).neg.mul (Real.contDiff_sin.comp hθ_cd)
    have hφ1_cs : HasCompactSupport φ1 := (hasCompactSupport_period2BumpD d).mul_right
    have hφ2_cs : HasCompactSupport φ2 := (hasCompactSupport_period2BumpD d).neg.mul_right
    have hφ1_supp : tsupport φ1 ⊆ B1 :=
      (tsupport_mul_subset_left (f := period2BumpD) (g := fun x => Real.cos (θ x))).trans
        tsupport_period2BumpD_subset_openBox
    have hφ2_supp : tsupport φ2 ⊆ B1 := by
      have h1 : tsupport (fun x : Vec d => -period2BumpD x) ⊆ B1 := by
        simpa [tsupport_neg] using tsupport_period2BumpD_subset_openBox (d := d)
      exact (tsupport_mul_subset_left (f := fun x => -period2BumpD x) (g := fun x => Real.sin (θ x))).trans h1
    have hibp1 := hper.2.2 φ1 hφ1_cd hφ1_cs hφ1_supp k
    have hibp2 := hper.2.2 φ2 hφ2_cd hφ2_cs hφ2_supp k
    -- Combine `hibp1 + I * hibp2` into the complex exponential `e_n(x) = exp(-I * π * ∑ n_j x_j)`!
    let e_n : Vec d → ℂ := fun x => Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))
    have he_eq : ∀ x : Vec d, (φ1 x : ℂ) + Complex.I * (φ2 x : ℂ) = (period2BumpD x : ℂ) * e_n x := fun x => by
      have harg : -Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ) = (-(θ x) : ℂ) * Complex.I := by
        simp only [θ, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast]
        ring
      rw [show e_n x = Complex.exp ((-(θ x) : ℂ) * Complex.I) by exact congrArg Complex.exp harg,
        Complex.exp_mul_I]
      simp only [φ1, φ2, Complex.ofReal_mul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hde_eq : ∀ x : Vec d,
        (fderiv ℝ φ1 x (stdBasis k) : ℂ) + Complex.I * (fderiv ℝ φ2 x (stdBasis k) : ℂ) =
          (fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) : ℂ) * e_n x +
          (period2BumpD x : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * e_n x := fun x => by
      have hcos : HasFDerivAt (fun y => Real.cos (θ y))
          ((-Real.sin (θ x)) • fderiv ℝ θ x) x :=
        (Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x (hθ_cd.differentiable (by simp) x).hasFDerivAt
      have hsin : HasFDerivAt (fun y => Real.sin (θ y))
          ((Real.cos (θ x)) • fderiv ℝ θ x) x :=
        (Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x (hθ_cd.differentiable (by simp) x).hasFDerivAt
      have hd1 := ((contDiff_period2BumpD d).differentiable (by simp) x).hasFDerivAt.mul hcos
      have hd2 := (((contDiff_period2BumpD d).differentiable (by simp) x).hasFDerivAt.neg).mul hsin
      change HasFDerivAt φ1 _ x at hd1
      change HasFDerivAt φ2 _ x at hd2
      rw [hd1.fderiv, hd2.fderiv]
      simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, hdθ x]
      have harg : -Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ) = (-(θ x) : ℂ) * Complex.I := by
        simp only [θ, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast]; ring
      rw [show e_n x = Complex.exp ((-(θ x) : ℂ) * Complex.I) by exact congrArg Complex.exp harg,
        Complex.exp_mul_I]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_intCast]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(period2BumpD x : ℂ) * (Real.pi : ℂ) * (n k : ℂ) * Complex.sin (θ x : ℂ) * hI2
    have hcomb :
        ∫ x in B1, ((fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) : ℂ) * e_n x +
            (period2BumpD x : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * e_n x) * cubePeriodicExtend u x =
          -∫ x in B1, ((period2BumpD x : ℂ) * e_n x) * cubePeriodicExtendGrad g x k := by
      have hiL1 : IntegrableOn (fun x => (fderiv ℝ φ1 x (stdBasis k) : ℂ) * cubePeriodicExtend u x) B1 volume :=
        integrable_contDiff_mul_memLp hper.1
          ((hφ1_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
          ((hφ1_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis k)) (by simp))
      have hiL2 : IntegrableOn (fun x => Complex.I * ((fderiv ℝ φ2 x (stdBasis k) : ℂ) * cubePeriodicExtend u x)) B1 volume :=
        (integrable_contDiff_mul_memLp hper.1
          ((hφ2_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
          ((hφ2_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis k)) (by simp))).const_mul Complex.I
      have hiR1 : IntegrableOn (fun x => (φ1 x : ℂ) * cubePeriodicExtendGrad g x k) B1 volume :=
        integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hper.2.1 k) hφ1_cd.continuous hφ1_cs
      have hiR2 : IntegrableOn (fun x => Complex.I * ((φ2 x : ℂ) * cubePeriodicExtendGrad g x k)) B1 volume :=
        (integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hper.2.1 k) hφ2_cd.continuous hφ2_cs).const_mul Complex.I
      have hLHS : ∫ x in B1, ((fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) : ℂ) * e_n x +
            (period2BumpD x : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * e_n x) * cubePeriodicExtend u x =
          (∫ x in B1, (fderiv ℝ φ1 x (stdBasis k) : ℂ) * cubePeriodicExtend u x) +
          Complex.I * ∫ x in B1, (fderiv ℝ φ2 x (stdBasis k) : ℂ) * cubePeriodicExtend u x := by
        rw [← integral_const_mul, ← integral_add hiL1 hiL2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [← hde_eq x]; ring
      have hRHS : ∫ x in B1, ((period2BumpD x : ℂ) * e_n x) * cubePeriodicExtendGrad g x k =
          (∫ x in B1, (φ1 x : ℂ) * cubePeriodicExtendGrad g x k) +
          Complex.I * ∫ x in B1, (φ2 x : ℂ) * cubePeriodicExtendGrad g x k := by
        rw [← integral_const_mul, ← integral_add hiR1 hiR2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [← he_eq x]; ring
      rw [hLHS, hRHS, hibp1, hibp2]
      ring
    -- Apply the tiling identity to LHS and RHS using `globalPeriodicExtend`!
    have he_per : ∀ x (m : Fin d → Fin 3), e_n (x + shift3 m) = e_n x := fun x m => by
      dsimp only [e_n]
      have hdiff : (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * ((x + shift3 m) j : ℂ)) =
          (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) +
          ((∑ j : Fin d, -n j * (if (m j).1 = 0 then (-1 : ℤ) else if (m j).1 = 1 then 0 else 1) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
        simp only [PiLp.add_apply, shift3, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
          Int.cast_sum, Int.cast_mul, Int.cast_neg, Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        generalize m j = r
        fin_cases r <;> simp [shiftVal] <;> ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have he_cont : Continuous e_n :=
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)))
    let ψL : Vec d → ℂ := fun x =>
      ((fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) : ℂ) +
        (period2BumpD x : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ))) * e_n x
    let ψR : Vec d → ℂ := fun x => (period2BumpD x : ℂ) * e_n x
    have hψL_cont : Continuous ψL :=
      ((Complex.continuous_ofReal.comp
        (((contDiff_period2BumpD d).continuous_fderiv (by simp)).clm_apply continuous_const)).add
        ((Complex.continuous_ofReal.comp (contDiff_period2BumpD d).continuous).mul continuous_const)).mul he_cont
    have hψR_cont : Continuous ψR :=
      (Complex.continuous_ofReal.comp (contDiff_period2BumpD d).continuous).mul he_cont
    have hψL_supp : tsupport ψL ⊆ B1 := by
      refine (tsupport_mul_subset_left (g := e_n)).trans ?_
      refine (tsupport_add (f := fun x => (fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) : ℂ))
        (g := fun x => (period2BumpD x : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)))).trans (Set.union_subset ?_ ?_)
      · intro x hx
        refine tsupport_period2BumpD_subset_openBox (tsupport_fderiv_subset ℝ ?_)
        have hsub : tsupport (fun y => (fderiv ℝ (period2BumpD (d := d)) y (stdBasis k) : ℂ)) ⊆
            tsupport (fderiv ℝ (period2BumpD (d := d))) :=
          closure_mono fun y hy => by
            rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [h0]
        exact hsub hx
      · refine (tsupport_mul_subset_left).trans ?_
        have hsub : tsupport (fun y : Vec d => (period2BumpD y : ℂ)) ⊆ tsupport (period2BumpD (d := d)) :=
          closure_mono fun y hy => by rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [h0]
        exact hsub.trans tsupport_period2BumpD_subset_openBox
    have hψR_supp : tsupport ψR ⊆ B1 := by
      refine (tsupport_mul_subset_left (g := e_n)).trans ?_
      have hsub : tsupport (fun y : Vec d => (period2BumpD y : ℂ)) ⊆ tsupport (period2BumpD (d := d)) :=
        closure_mono fun y hy => by rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [h0]
      exact hsub.trans tsupport_period2BumpD_subset_openBox
    have hGu_int2 : IntegrableOn (globalPeriodicExtend u) Q2 volume :=
      hEu_int2.congr_fun (fun x hx => (hGu_Q2 x hx).symm) (measurableSet_openBox _ _)
    have hGg_int2 : IntegrableOn (fun x => globalPeriodicExtendGrad g x k) Q2 volume :=
      (hEg_int2 k).congr_fun (fun x hx => by rw [hGg_Q2 x hx]) (measurableSet_openBox _ _)
    have hL_tile : ∫ x in B1, ψL x * cubePeriodicExtend u x =
        (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * ∫ y in Q2, e_n y * cubePeriodicExtend u y := by
      have hae : ∫ x in B1, ψL x * cubePeriodicExtend u x = ∫ x in B1, ψL x * globalPeriodicExtend u x :=
        integral_congr_ae (hGu_ae_B1.mono fun x hx => by dsimp only; rw [hx])
      rw [hae, setIntegral_tiling_period2 hψL_cont hψL_supp (globalPeriodicExtend_add_shift3 u) hGu_int2,
        ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y hy => ?_
      have hsumL : ∑ m : Fin d → Fin 3, ψL (y + shift3 m) =
          (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * e_n y := by
        have h1 : ∀ m : Fin d → Fin 3, ψL (y + shift3 m) =
            ((fderiv ℝ (period2BumpD (d := d)) (y + shift3 m) (stdBasis k) : ℂ) +
              (period2BumpD (y + shift3 m) : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ))) * e_n y := fun m => by
          simp only [ψL, he_per y m]
        simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
        rw [sum_shift3_fderiv_period2BumpD hy k, sum_shift3_period2BumpD hy]
        simp
      rw [hsumL, hGu_Q2 y hy]
      ring
    have hR_tile : ∫ x in B1, ψR x * cubePeriodicExtendGrad g x k =
        ∫ y in Q2, e_n y * cubePeriodicExtendGrad g y k := by
      have hae : ∫ x in B1, ψR x * cubePeriodicExtendGrad g x k =
          ∫ x in B1, ψR x * globalPeriodicExtendGrad g x k :=
        integral_congr_ae (hGg_ae_B1.mono fun x hx => by dsimp only; rw [hx])
      rw [hae, setIntegral_tiling_period2 hψR_cont hψR_supp
        (fun x m => by rw [globalPeriodicExtendGrad_add_shift3]) hGg_int2]
      refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y hy => ?_
      have hsumR : ∑ m : Fin d → Fin 3, ψR (y + shift3 m) = e_n y := by
        have h1 : ∀ m : Fin d → Fin 3, ψR (y + shift3 m) = (period2BumpD (y + shift3 m) : ℂ) * e_n y := fun m => by
          simp only [ψR, he_per y m]
        simp_rw [h1, ← Finset.sum_mul, ← Complex.ofReal_sum]
        rw [sum_shift3_period2BumpD hy]; simp
      rw [hsumR, hGg_Q2 y hy]
    have hL_eq : ∫ x in B1, ((fderiv ℝ (period2BumpD (d := d)) x (stdBasis k) : ℂ) * e_n x +
          (period2BumpD x : ℂ) * (-Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * e_n x) * cubePeriodicExtend u x =
        ∫ x in B1, ψL x * cubePeriodicExtend u x :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only [ψL]; ring)
    rw [hL_eq, hL_tile, hR_tile] at hcomb
    have hneg : ∀ a b : ℂ, -a = -b → a = b := fun a b hh => by simpa using congrArg Neg.neg hh
    apply hneg
    rw [← hcomb]; ring
  -- Step 3: Lift `cubePeriodicExtend u - uMean` and `cubePeriodicExtendGrad g` to `Lp ℂ 2 (UnitAddTorus (Fin d))`
  let F_fun : UnitAddTorus (Fin d) → ℂ := fun z => cubePeriodicExtend u (torusToCube2 d z) - uMean
  let G_fun : Fin d → UnitAddTorus (Fin d) → ℂ := fun k z => cubePeriodicExtendGrad g (torusToCube2 d z) k
  have hF_mem : MemLp F_fun 2 (volume : Measure (UnitAddTorus (Fin d))) := by
    have hsub : MemLp (fun x => cubePeriodicExtend u x - uMean) 2 (volume.restrict Q2) := by
      have : IsFiniteMeasure (volume.restrict Q2) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
      exact hEu_mem2.sub (memLp_const uMean)
    have hsm : MemLp (fun x => cubePeriodicExtend u x - uMean) 2
        (ENNReal.ofReal ((2⁻¹ : ℝ) ^ d) • (volume.restrict Q2)) :=
      hsub.smul_measure ENNReal.ofReal_ne_top
    rw [← map_torusToCube2 d] at hsm
    exact (memLp_map_measure_iff hsm.aestronglyMeasurable (measurable_torusToCube2 d).aemeasurable).mp hsm
  have hG_mem : ∀ k : Fin d, MemLp (G_fun k) 2 (volume : Measure (UnitAddTorus (Fin d))) := fun k => by
    have hsm : MemLp (fun x => cubePeriodicExtendGrad g x k) 2
        (ENNReal.ofReal ((2⁻¹ : ℝ) ^ d) • (volume.restrict Q2)) :=
      (hasWeakGradOn_coord_memLp hEg_mem2 k).smul_measure ENNReal.ofReal_ne_top
    rw [← map_torusToCube2 d] at hsm
    exact (memLp_map_measure_iff hsm.aestronglyMeasurable (measurable_torusToCube2 d).aemeasurable).mp hsm
  let F_Lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hF_mem.toLp F_fun
  let G_Lp : Fin d → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := fun k => (hG_mem k).toLp (G_fun k)
  -- Compute Fourier coefficients on `UnitAddTorus (Fin d)`
  have hcoeff_F_eq : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff F_Lp n =
        ((2⁻¹ : ℝ) ^ d : ℂ) * ∫ x in Q2,
          Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
            (cubePeriodicExtend u x - uMean) := fun n => by
    have h1 : UnitAddTorus.mFourierCoeff F_Lp n = UnitAddTorus.mFourierCoeff F_fun n := by
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [hF_mem.coeFn_toLp] with z hz
      rw [hz]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral F_fun n (fun _ => 0)]
    let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have h2 : ∫ (x : Fin d → ℝ) in S, UnitAddTorus.mFourier (-n) (fun i => x i) • F_fun (fun i => x i) =
        ∫ z : UnitAddTorus (Fin d),
          (fun w : Vec d => Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (w j : ℂ)) *
            (cubePeriodicExtend u w - uMean)) (torusToCube2 d z) := by
      rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
      refine setIntegral_congr_fun hS_meas fun x hx => ?_
      have hx' : ∀ j, x j ∈ Ioc (0 : ℝ) 1 := fun j => by simpa only [zero_add] using hx j
      rw [smul_eq_mul, mFourier_neg_eq_exp_torusToCube2 n hx']
    rw [h2, integral_torusToCube2 (fun w : Vec d =>
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (w j : ℂ)) *
          (cubePeriodicExtend u w - uMean)), Complex.real_smul]
    push_cast; rfl
  have hcoeff_G_eq : ∀ (k : Fin d) (n : Fin d → ℤ),
      UnitAddTorus.mFourierCoeff (G_Lp k) n =
        ((2⁻¹ : ℝ) ^ d : ℂ) * ∫ x in Q2,
          Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
            cubePeriodicExtendGrad g x k := fun k n => by
    have h1 : UnitAddTorus.mFourierCoeff (G_Lp k) n = UnitAddTorus.mFourierCoeff (G_fun k) n := by
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [(hG_mem k).coeFn_toLp] with z hz
      rw [hz]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral (G_fun k) n (fun _ => 0)]
    let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have h2 : ∫ (x : Fin d → ℝ) in S, UnitAddTorus.mFourier (-n) (fun i => x i) • G_fun k (fun i => x i) =
        ∫ z : UnitAddTorus (Fin d),
          (fun w : Vec d => Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (w j : ℂ)) *
            cubePeriodicExtendGrad g w k) (torusToCube2 d z) := by
      rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
      refine setIntegral_congr_fun hS_meas fun x hx => ?_
      have hx' : ∀ j, x j ∈ Ioc (0 : ℝ) 1 := fun j => by simpa only [zero_add] using hx j
      rw [smul_eq_mul, mFourier_neg_eq_exp_torusToCube2 n hx']
    rw [h2, integral_torusToCube2 (fun w : Vec d =>
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (w j : ℂ)) *
          cubePeriodicExtendGrad g w k), Complex.real_smul]
    push_cast; rfl
  -- Step 4: Verify `mFourierCoeff F_Lp 0 = 0`, and for `n ≠ 0`, `mFourierCoeff (G_Lp k) n = I * π * n k * mFourierCoeff F_Lp n`
  have hF0 : UnitAddTorus.mFourierCoeff F_Lp 0 = 0 := by
    rw [hcoeff_F_eq 0]
    have hexp0 : ∀ x : Vec d,
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, ((0 : Fin d → ℤ) j : ℂ) * (x j : ℂ)) = 1 := fun _ => by
      simp
    simp_rw [hexp0, one_mul]
    have hu_int1 : IntegrableOn u (openOriginCubeD 1) volume := by
      have : IsFiniteMeasure (volume.restrict (openOriginCubeD 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => (1 : ℝ))⟩
      exact memLp_one_iff_integrable.mp (h.1.mono_exponent one_le_two)
    have hEu_int_eq : ∫ x in Q2, cubePeriodicExtend u x = ((2 : ℝ) ^ d : ℂ) * uMean := by
      have hsc := setIntegral_foldUnit_openOriginCubeD_two hu_int1
      simpa [cubePeriodicExtend, Complex.real_smul, uMean, Q2] using hsc
    have hconst_int : ∫ _x in Q2, uMean = ((2 : ℝ) ^ d : ℂ) * uMean := by
      rw [setIntegral_const, Measure.real_def, volume_openOriginCubeD (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      push_cast; rfl
    have hsub_int : ∫ x in Q2, (cubePeriodicExtend u x - uMean) =
        (∫ x in Q2, cubePeriodicExtend u x) - ∫ _x in Q2, uMean :=
      integral_sub hEu_int2 (integrableOn_const (hs := (volume_openBox_lt_top _ _).ne))
    rw [hsub_int, hEu_int_eq, hconst_int, sub_self, mul_zero]
  have hconst_orth : ∀ n : Fin d → ℤ, n ≠ 0 →
      ∫ x in Q2, Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) = 0 := fun n hn => by
    have horth := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) n 0
    simp only [hn, ↓reduceIte, MeasureTheory.L2.inner_def] at horth
    have h1 : (∫ t : UnitAddTorus (Fin d), ⟪UnitAddTorus.mFourierLp 2 n t, UnitAddTorus.mFourierLp 2 0 t⟫_ℂ) =
        UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin d) => (1 : ℂ)) n := by
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 n, UnitAddTorus.coeFn_mFourierLp 2 0] with t htn ht0
      rw [htn, ht0, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, RCLike.inner_apply,
        one_mul, ← UnitAddTorus.mFourier_neg, smul_eq_mul, mul_one]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral _ n (fun _ => 0)] at horth
    let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)}
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have h2 : ∫ (x : Fin d → ℝ) in S, UnitAddTorus.mFourier (-n) (fun i => x i) • (1 : ℂ) =
        ((2⁻¹ : ℝ) ^ d : ℂ) *
          ∫ x in Q2, Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) := by
      have h3 : ∫ (x : Fin d → ℝ) in S, UnitAddTorus.mFourier (-n) (fun i => x i) • (1 : ℂ) =
          ∫ z : UnitAddTorus (Fin d),
            (fun w : Vec d => Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (w j : ℂ)))
              (torusToCube2 d z) := by
        rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
        refine setIntegral_congr_fun hS_meas fun x hx => ?_
        have hx' : ∀ j, x j ∈ Ioc (0 : ℝ) 1 := fun j => by simpa only [zero_add] using hx j
        rw [smul_eq_mul, mul_one, mFourier_neg_eq_exp_torusToCube2 n hx']
      rw [h3, integral_torusToCube2 (fun w : Vec d =>
          Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (w j : ℂ))), Complex.real_smul]
      push_cast; rfl
    rw [h2] at horth
    have hne : ((2⁻¹ : ℝ) ^ d : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) d).ne'
    exact (mul_eq_zero.mp horth).resolve_left hne
  -- Pointwise spectral bound for every `n : Fin d → ℤ`!
  have hmode_le : ∀ n : Fin d → ℤ,
      Real.pi ^ 2 * ‖UnitAddTorus.mFourierCoeff F_Lp n‖ ^ 2 ≤
        ∑ k : Fin d, ‖UnitAddTorus.mFourierCoeff (G_Lp k) n‖ ^ 2 := fun n => by
    by_cases hn : n = 0
    · subst hn; rw [hF0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hcoeff_rel : ∀ k : Fin d,
          UnitAddTorus.mFourierCoeff (G_Lp k) n =
            (Complex.I * (Real.pi : ℂ) * (n k : ℂ)) * UnitAddTorus.mFourierCoeff F_Lp n := fun k => by
        rw [hcoeff_G_eq k n, hcoeff_F_eq n, hmode_ibp n k]
        have hsub : ∫ x in Q2, Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
              (cubePeriodicExtend u x - uMean) =
            ∫ x in Q2, Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
              cubePeriodicExtend u x := by
          have he_cont : Continuous (fun x : Vec d =>
              Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finsetSum Finset.univ fun j _ =>
                continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)))
          have hi1 : IntegrableOn (fun x : Vec d =>
              Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
                cubePeriodicExtend u x) Q2 volume := by
            refine hEu_int2.norm.mono' (he_cont.aestronglyMeasurable.mul hEu_int2.aestronglyMeasurable)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            have hnorm1 : ‖Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))‖ = 1 := by
              have harg : -Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ) =
                  ((-(Real.pi * ∑ j : Fin d, (n j : ℝ) * x j) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hnorm1, one_mul]
          have hi2 : IntegrableOn (fun x : Vec d =>
              Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) * uMean) Q2 volume := by
            refine (integrableOn_const (C := ‖uMean‖) (hs := (volume_openBox_lt_top _ _).ne)).mono'
              (he_cont.aestronglyMeasurable.mul aestronglyMeasurable_const) (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            have hnorm1 : ‖Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))‖ = 1 := by
              have harg : -Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ) =
                  ((-(Real.pi * ∑ j : Fin d, (n j : ℝ) * x j) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hnorm1, one_mul]
          have hmul_sub : (fun x : Vec d =>
              Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
                (cubePeriodicExtend u x - uMean)) =
              fun x => Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) *
                cubePeriodicExtend u x -
              Complex.exp (-Complex.I * (Real.pi : ℂ) * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)) * uMean := by
            ext x; ring
          rw [hmul_sub, integral_sub hi1 hi2, integral_mul_const, hconst_orth n hn, zero_mul, sub_zero]
        rw [hsub]; ring
      have hsum_ge_one : (1 : ℝ) ≤ ∑ k : Fin d, (n k : ℝ) ^ 2 := by
        obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hn
        have hk0_ge : (1 : ℝ) ≤ (n k0 : ℝ) ^ 2 := by
          have habs : (1 : ℤ) ≤ |n k0| := Int.one_le_abs hk0
          have h1 : (1 : ℝ) ≤ |(n k0 : ℝ)| := by exact_mod_cast habs
          nlinarith [sq_abs (n k0 : ℝ)]
        exact hk0_ge.trans (Finset.single_le_sum (fun k _ => sq_nonneg (n k : ℝ)) (Finset.mem_univ k0))
      have hsum_eq : ∑ k : Fin d, ‖UnitAddTorus.mFourierCoeff (G_Lp k) n‖ ^ 2 =
          (∑ k : Fin d, (n k : ℝ) ^ 2) * (Real.pi ^ 2 * ‖UnitAddTorus.mFourierCoeff F_Lp n‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcoeff_rel k, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, mul_pow, mul_pow, sq_abs]
        ring
      rw [hsum_eq]
      exact le_mul_of_one_le_left (by positivity) hsum_ge_one
  -- Step 5: Sum over `n : Fin d → ℤ` via Parseval (`hasSum_sq_mFourierCoeff`)!
  have hPF := UnitAddTorus.hasSum_sq_mFourierCoeff F_Lp
  have hPG := fun k : Fin d => UnitAddTorus.hasSum_sq_mFourierCoeff (G_Lp k)
  have hLHS_sum : HasSum (fun n : Fin d → ℤ => Real.pi ^ 2 * ‖UnitAddTorus.mFourierCoeff F_Lp n‖ ^ 2)
      (Real.pi ^ 2 * ∫ z : UnitAddTorus (Fin d), ‖F_Lp z‖ ^ 2) :=
    hPF.mul_left (Real.pi ^ 2)
  have hRHS_sum : HasSum (fun n : Fin d → ℤ => ∑ k : Fin d, ‖UnitAddTorus.mFourierCoeff (G_Lp k) n‖ ^ 2)
      (∑ k : Fin d, ∫ z : UnitAddTorus (Fin d), ‖G_Lp k z‖ ^ 2) :=
    hasSum_sum fun k _ => hPG k
  have htorus_le : Real.pi ^ 2 * ∫ z : UnitAddTorus (Fin d), ‖F_Lp z‖ ^ 2 ≤
      ∑ k : Fin d, ∫ z : UnitAddTorus (Fin d), ‖G_Lp k z‖ ^ 2 :=
    hasSum_le hmode_le hLHS_sum hRHS_sum
  -- Step 6: Convert torus integrals back to `(0, 1)^d` via `integral_torusToCube2` & `setIntegral_foldUnit_openOriginCubeD_two`!
  have hF_int : ∫ z : UnitAddTorus (Fin d), ‖F_Lp z‖ ^ 2 = ∫ x in openOriginCubeD 1, ‖u x - uMean‖ ^ 2 := by
    have h1 : ∫ z : UnitAddTorus (Fin d), ‖F_Lp z‖ ^ 2 = ∫ z : UnitAddTorus (Fin d), ‖F_fun z‖ ^ 2 :=
      integral_congr_ae (hF_mem.coeFn_toLp.mono fun z hz => by dsimp only [F_Lp]; rw [hz])
    rw [h1]
    rw [integral_torusToCube2 (fun w : Vec d => ‖cubePeriodicExtend u w - uMean‖ ^ 2), smul_eq_mul]
    have hhint : IntegrableOn (fun x => ‖u x - uMean‖ ^ 2) (openOriginCubeD 1) volume := by
      have : IsFiniteMeasure (volume.restrict (openOriginCubeD 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => (1 : ℝ))⟩
      exact (h.1.sub (memLp_const uMean)).norm.integrable_sq
    have hsc := setIntegral_foldUnit_openOriginCubeD_two hhint
    change ∫ x in Q2, ‖cubePeriodicExtend u x - uMean‖ ^ 2 = (2 : ℝ) ^ d * ∫ x in openOriginCubeD 1, ‖u x - uMean‖ ^ 2 at hsc
    rw [hsc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  have hG_int : ∑ k : Fin d, ∫ z : UnitAddTorus (Fin d), ‖G_Lp k z‖ ^ 2 =
      ∫ x in openOriginCubeD 1, ‖g x‖ ^ 2 := by
    have h1 : ∀ k : Fin d, ∫ z : UnitAddTorus (Fin d), ‖G_Lp k z‖ ^ 2 =
        ∫ z : UnitAddTorus (Fin d), ‖G_fun k z‖ ^ 2 := fun k =>
      integral_congr_ae ((hG_mem k).coeFn_toLp.mono fun z hz => by dsimp only [G_Lp]; rw [hz])
    simp_rw [h1]
    have h2 : ∑ k : Fin d, ∫ z : UnitAddTorus (Fin d), ‖G_fun k z‖ ^ 2 =
        ∫ z : UnitAddTorus (Fin d), ‖cubePeriodicExtendGrad g (torusToCube2 d z)‖ ^ 2 := by
      rw [← integral_finsetSum Finset.univ fun k _ => (hG_mem k).norm.integrable_sq]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [G_fun]
      rw [EuclideanSpace.norm_sq_eq]
    rw [h2, integral_torusToCube2 (fun w : Vec d => ‖cubePeriodicExtendGrad g w‖ ^ 2), smul_eq_mul]
    have hnorm_eq : ∀ x : Vec d, ‖cubePeriodicExtendGrad g x‖ ^ 2 =
        ‖g (WithLp.toLp 2 fun j => foldUnit (x j))‖ ^ 2 := fun x => by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖(foldUnitSign (x j) : ℂ) * g (WithLp.toLp 2 fun i => foldUnit (x i)) j‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, foldUnitSign_sq, one_mul]
    simp_rw [hnorm_eq]
    have hsc := setIntegral_foldUnit_openOriginCubeD_two h.2.1.norm.integrable_sq
    rw [hsc, smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  rwa [hF_int, hG_int] at htorus_le

end UnitAddTorusPoincare

/-- Change-of-variables helper on `openCubeD c s` reducing any set integral to `openOriginCubeD 1`. -/
lemma setIntegral_openCubeD_eq_unit {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Vec d) {s : ℝ} (hs : 0 < s) (F : Vec d → E) :
    let shift : Vec d := WithLp.toLp 2 fun i => c i - s / 2
    ∫ x in openCubeD c s, F x = (s ^ d) • ∫ y in openOriginCubeD 1, F (s • y + shift) := by
  intro shift
  have h1 : ∫ x in openCubeD c s, F x = ∫ z in openOriginCubeD s, F (z + shift) := by
    rw [← image_add_openOriginCubeD c s]
    have hpre : (fun x : Vec d => x - shift) ⁻¹' openOriginCubeD s =
        (fun y : Vec d => y + shift) '' openOriginCubeD s := by
      ext x; simp only [mem_preimage, mem_image]
      exact ⟨fun hx => ⟨x - shift, hx, sub_add_cancel x shift⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    have hmp : MeasurePreserving (fun x : Vec d => x - shift)
        (volume.restrict ((fun y : Vec d => y + shift) '' openOriginCubeD s))
        (volume.restrict (openOriginCubeD s)) := by
      rw [← hpre]; exact (measurePreserving_sub_right volume shift).restrict_preimage (measurableSet_openBox _ _)
    have hc := hmp.integral_comp (Homeomorph.subRight shift).measurableEmbedding (fun z => F (z + shift))
    rw [← hc]
    refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_add_cancel])
  rw [h1]
  have hmap_res : Measure.map (fun y : Vec d => s • y) (volume.restrict (openOriginCubeD 1)) =
      ENNReal.ofReal (s⁻¹ ^ d) • (volume.restrict (openOriginCubeD s)) := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul s).measurable hA,
      Measure.restrict_apply (hA.preimage (continuous_const_smul s).measurable),
      Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    have hpreA : (fun y : Vec d => s • y) ⁻¹' A ∩ openOriginCubeD 1 = s⁻¹ • (A ∩ openOriginCubeD s) := by
      rw [← smul_openOriginCubeD hs]
      ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set]
      constructor
      · rintro ⟨hyA, x, hx, rfl⟩; exact ⟨x, ⟨by rwa [smul_inv_smul₀ hs.ne'] at hyA, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hx⟩, rfl⟩; exact ⟨by rwa [smul_inv_smul₀ hs.ne'], x, hx, rfl⟩
    rw [hpreA, Measure.addHaar_smul]
    simp [abs_of_pos hs]
  have heq := integral_map_equiv (MeasurableEquiv.smul₀ s hs.ne') (μ := volume.restrict (openOriginCubeD 1))
    (fun z => F (z + shift))
  change ∫ z, F (z + shift) ∂(Measure.map (fun y : Vec d => s • y) (volume.restrict (openOriginCubeD 1))) =
    ∫ y in openOriginCubeD 1, F (s • y + shift) at heq
  rw [hmap_res, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hs.le) d)] at heq
  rw [← heq, smul_smul, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_smul]

/-- Pullback of `HasWeakGradOn (openCubeD c s) u g` to the unit cube `openOriginCubeD 1`. -/
lemma HasWeakGradOn.to_unitCube {d : ℕ} {c : Vec d} {s : ℝ} (hs : 0 < s)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn (openCubeD c s) u g) :
    let shift : Vec d := WithLp.toLp 2 fun i => c i - s / 2
    HasWeakGradOn (openOriginCubeD 1) (fun y => u (s • y + shift))
      (fun y => (s : ℂ) • g (s • y + shift)) := by
  intro shift
  have htr : HasWeakGradOn (openOriginCubeD s) (fun y => u (y + shift)) (fun y => g (y + shift)) := by
    have h1 := h.comp_sub_const (measurableSet_openBox _ _) (-shift)
    have himg : (fun y : Vec d => y + (-shift)) '' openCubeD c s = openOriginCubeD s := by
      rw [← image_add_openOriginCubeD c s]
      ext x; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have heq : y + (WithLp.toLp 2 fun i => c i - s / 2) + -shift = y := add_neg_cancel_right y shift
        rwa [heq]
      · intro hx; exact ⟨x + shift, ⟨x, hx, rfl⟩, by simp⟩
    change HasWeakGradOn ((fun y : Vec d => y + (-shift)) '' openCubeD c s) _ _ at h1
    rw [himg] at h1
    simpa only [sub_neg_eq_add] using h1
  have h1 := htr.comp_smul (measurableSet_openBox _ _) hs
  change HasWeakGradOn (s⁻¹ • openOriginCubeD s) _ _ at h1
  rwa [smul_openOriginCubeD hs] at h1

/-- **Exact Cube Neumann Poincaré Inequality on Any Open Cube `openCubeD c s`**:
for every `d : ℕ`, `c : Vec d`, `s > 0`, and `HasWeakGradOn (openCubeD c s) u g`,
with mean `ū := ((s ^ d)⁻¹ : ℝ) • ∫ x in openCubeD c s, u x`,
`∫ x in openCubeD c s, ‖u x - ū‖ ^ 2 ≤ (s / π) ^ 2 * ∫ x in openCubeD c s, ‖g x‖ ^ 2`. -/
theorem poincare_openCubeD {d : ℕ} {c : Vec d} {s : ℝ} (hs : 0 < s)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn (openCubeD c s) u g) :
    let uMean : ℂ := ((s ^ d)⁻¹ : ℝ) • ∫ x in openCubeD c s, u x
    ∫ x in openCubeD c s, ‖u x - uMean‖ ^ 2 ≤
      (s / Real.pi) ^ 2 * ∫ x in openCubeD c s, ‖g x‖ ^ 2 := by
  intro uMean
  let shift : Vec d := WithLp.toLp 2 fun i => c i - s / 2
  have h1 := h.to_unitCube hs
  have hmean : ∫ y in openOriginCubeD 1, u (s • y + shift) = uMean := by
    dsimp only [uMean]
    rw [setIntegral_openCubeD_eq_unit c hs u, smul_smul, inv_mul_cancel₀ (pow_pos hs d).ne', one_smul]
  have hp := poincare_openOriginCubeD_one h1
  dsimp only at hp
  rw [hmean] at hp
  rw [setIntegral_openCubeD_eq_unit c hs (fun x => ‖u x - uMean‖ ^ 2),
    setIntegral_openCubeD_eq_unit c hs (fun x => ‖g x‖ ^ 2), smul_eq_mul, smul_eq_mul]
  have hgnorm : ∫ y in openOriginCubeD 1, ‖(s : ℂ) • g (s • y + shift)‖ ^ 2 =
      s ^ 2 * ∫ y in openOriginCubeD 1, ‖g (s • y + shift)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow]
  rw [hgnorm] at hp
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hdiv : ∫ y in openOriginCubeD 1, ‖u (s • y + shift) - uMean‖ ^ 2 ≤
      (s / Real.pi) ^ 2 * ∫ y in openOriginCubeD 1, ‖g (s • y + shift)‖ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpi2]
    linarith
  calc s ^ d * ∫ y in openOriginCubeD 1, ‖u (s • y + shift) - uMean‖ ^ 2
      ≤ s ^ d * ((s / Real.pi) ^ 2 * ∫ y in openOriginCubeD 1, ‖g (s • y + shift)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv (pow_nonneg hs.le d)
    _ = (s / Real.pi) ^ 2 * (s ^ d * ∫ y in openOriginCubeD 1, ‖g (s • y + shift)‖ ^ 2) := by ring

/-- Exact Neumann Poincaré inequality on `openOriginCubeD s = (0, s)^d`. -/
theorem poincare_openOriginCubeD {d : ℕ} {s : ℝ} (hs : 0 < s)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (h : HasWeakGradOn (openOriginCubeD s) u g) :
    let uMean : ℂ := ((s ^ d)⁻¹ : ℝ) • ∫ x in openOriginCubeD s, u x
    ∫ x in openOriginCubeD s, ‖u x - uMean‖ ^ 2 ≤
      (s / Real.pi) ^ 2 * ∫ x in openOriginCubeD s, ‖g x‖ ^ 2 := by
  let c : Vec d := WithLp.toLp 2 fun _ => s / 2
  have hcube : openCubeD c s = openOriginCubeD s := by
    ext x; simp only [openCubeD, openOriginCubeD, openBox, mem_ofPred_eq, mem_Ioo, c]
    constructor <;> intro hx i <;> exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  rw [← hcube] at h ⊢
  exact poincare_openCubeD hs h

/-- 3D specialization of `poincare_openCubeD` on `openCube c s`. -/
theorem poincare_openCube {c : Vec3} {s : ℝ} (hs : 0 < s)
    {u : Vec3 → ℂ} {g : Vec3 → Vec3C} (h : HasWeakGradOn (openCube c s) u g) :
    let uMean : ℂ := ((s ^ 3)⁻¹ : ℝ) • ∫ x in openCube c s, u x
    ∫ x in openCube c s, ‖u x - uMean‖ ^ 2 ≤
      (s / Real.pi) ^ 2 * ∫ x in openCube c s, ‖g x‖ ^ 2 :=
  poincare_openCubeD hs h

/-! ### 3. Full-Space Gagliardo–Nirenberg–Sobolev Inequality (`d ≥ 3`) and `0 < nashInfH1 3 β` -/

/-- Explicit positive GNS constant for `H¹(ℝ^d) ↪ L^{2d/(d-2)}(ℝ^d)`, floored at `1` so
`0 < gnsConst d` holds unconditionally. -/
def gnsConst (d : ℕ) : ℝ :=
  max 1 (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Vec d)) 2 : ℝ)

lemma one_le_gnsConst (d : ℕ) : 1 ≤ gnsConst d := le_max_left _ _

lemma gnsConst_pos (d : ℕ) : 0 < gnsConst d := lt_of_lt_of_le zero_lt_one (one_le_gnsConst d)

/-- Pointwise operator-norm bound `‖fderiv ℝ φ x‖ ≤ ‖gradCComplex φ x‖` for `φ : Vec d → ℂ`. -/
lemma opNorm_fderiv_le_norm_gradCComplex {d : ℕ} (φ : Vec d → ℂ) (x : Vec d) :
    ‖fderiv ℝ φ x‖ ≤ ‖gradCComplex φ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv_expand : v = ∑ i : Fin d, v i • stdBasis i := by
    ext j; simp [stdBasis_apply]
  have hval : fderiv ℝ φ x v = ∑ i : Fin d, v i • fderiv ℝ φ x (stdBasis i) := by
    conv_lhs => rw [hv_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hval]
  calc ‖∑ i : Fin d, v i • fderiv ℝ φ x (stdBasis i)‖
      ≤ ∑ i : Fin d, ‖v i • fderiv ℝ φ x (stdBasis i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |v i| * ‖gradCComplex φ x i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, gradCComplex_apply]
    _ ≤ Real.sqrt (∑ i : Fin d, |v i| ^ 2) * Real.sqrt (∑ i : Fin d, ‖gradCComplex φ x i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = ‖v‖ * ‖gradCComplex φ x‖ := by
        have hv_norm : ∑ i : Fin d, |v i| ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
        rw [hv_norm, ← EuclideanSpace.norm_sq_eq,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = ‖gradCComplex φ x‖ * ‖v‖ := mul_comm _ _

/-- Helper: `eLpNorm f p μ` equals `ENNReal.ofReal ((∫ ‖f‖^p)^(1/p))` for `0 < p < ∞` and `MemLp f p μ`. -/
private lemma eLpNorm_eq_ofReal_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ≥0} (hp : 0 < (p : ℝ)) (hf : MemLp f (p : ENNReal) μ) :
    eLpNorm f (p : ENNReal) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ (p : ℝ) ∂μ) ^ ((p : ℝ)⁻¹)) := by
  have hp_ne0 : (p : ENNReal) ≠ 0 := by intro h0; exact hp.ne' (by exact_mod_cast h0)
  rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.coe_ne_top hf.aestronglyMeasurable,
    eLpNorm', ENNReal.coe_toReal, one_div]
  have hint : Integrable (fun x => ‖f x‖ ^ (p : ℝ)) μ := by
    simpa only [ENNReal.coe_toReal] using hf.integrable_norm_rpow hp_ne0 ENNReal.coe_ne_top
  symm
  rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr hp.le),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

private lemma eLpNorm_nat_eq_ofReal_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {n : ℕ} (hn : 0 < n) (hf : MemLp f (n : ENNReal) μ) :
    eLpNorm f (n : ENNReal) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ n ∂μ) ^ ((1 : ℝ) / (n : ℝ))) := by
  have h1 := eLpNorm_eq_ofReal_rpow (p := (n : ℝ≥0)) (Nat.cast_pos.mpr hn) (by simpa using hf)
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, Real.rpow_natCast, one_div] using h1

private lemma integrable_norm_pow_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {n : ℕ} (hn : n ≠ 0) (hf : MemLp f (n : ENNReal) μ) :
    Integrable (fun x => ‖f x‖ ^ n) μ := by
  have h1 := hf.integrable_norm_rpow (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  simp [Real.rpow_natCast]

/-- **Full-Space GNS Inequality on `H¹(ℝ^d)` (`d ≥ 3`)**:
with critical exponent `p' = 2d / (d - 2)`,
`eLpNorm u p' volume ≤ ENNReal.ofReal (gnsConst d) * eLpNorm g 2 volume`. -/
theorem sobolev_gns_H1 {d : ℕ} (hd : 3 ≤ d) {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn Set.univ u g) :
    let p' : ℝ≥0 := ⟨(2 * d : ℝ) / ((d : ℝ) - 2), by
      have : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
      exact div_nonneg (by positivity) (by linarith)⟩
    eLpNorm u (p' : ENNReal) volume ≤ ENNReal.ofReal (gnsConst d) * eLpNorm g 2 volume := by
  intro p'
  have hd_gt2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hd_pos : 0 < Module.finrank ℝ (Vec d) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hp'_pos : (0 : ℝ) < (p' : ℝ) := div_pos (by positivity) (by linarith)
  have hp'_ne0 : (p' : ENNReal) ≠ 0 := by
    intro h0; exact hp'_pos.ne' (by exact_mod_cast h0)
  have hp'_inv : ((p' : ℝ)⁻¹) = ((2 : ℝ≥0) : ℝ)⁻¹ - (Module.finrank ℝ (Vec d) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    change (((2 * d : ℝ) / ((d : ℝ) - 2))⁻¹) = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹
    field_simp [(by linarith : (d : ℝ) ≠ 0), (by linarith : (d : ℝ) - 2 ≠ 0)]
  -- Step 1: Smooth `C_c^∞` inequality via Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq_inner`
  have hsmooth : ∀ φ : Vec d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      eLpNorm φ (p' : ENNReal) volume ≤ ENNReal.ofReal (gnsConst d) * eLpNorm (gradCComplex φ) 2 volume := fun φ hcd hcs => by
    have h1 := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Vec d))
      (hcd.of_le (by simp)) hcs (p := (2 : ℝ≥0)) (p' := p') (by norm_num) hd_pos hp'_inv
    have hconst_le : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Vec d)) 2 : ENNReal) ≤
        ENNReal.ofReal (gnsConst d) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_max_right 1 _)
    have hfd_le : eLpNorm (fderiv ℝ φ) 2 volume ≤ eLpNorm (gradCComplex φ) 2 volume :=
      eLpNorm_mono ((hcd.continuous_fderiv (by simp)).aestronglyMeasurable)
        fun x => opNorm_fderiv_le_norm_gradCComplex φ x
    exact h1.trans (mul_le_mul' hconst_le hfd_le)
  -- Step 2: Approximate `(u, g)` in `H¹(ℝ^d)` by `φ_n ∈ C_c^∞(ℝ^d; ℂ)` and pass to the limit via Fatou!
  have happrox : ∀ n : ℕ, ∃ φ : Vec d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x : Vec d, ‖φ x - u x‖ ^ 2 < 1 / ((n : ℝ) + 1) ∧
      ∫ x : Vec d, ‖gradCComplex φ x - g x‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n =>
    exists_contDiff_hasCompactSupport_approx_H1 h (by positivity)
  choose φn hφ_cd hφ_cs hφ_L2 hφ_G2 using happrox
  have hu_mem : MemLp u 2 volume := by simpa [Measure.restrict_univ] using h.1
  have hg_mem : MemLp g 2 volume := by simpa [Measure.restrict_univ] using h.2.1
  -- `eLpNorm (φn n - u) 2 → 0` ⇒ convergence in measure ⇒ a.e.-convergent subsequence `φn (ψ m) → u`!
  have hL2_zero : Tendsto (fun n : ℕ => eLpNorm (φn n - u) 2 volume) atTop (𝓝 0) := by
    have hsq : ∀ n : ℕ, eLpNorm (φn n - u) 2 volume =
        ENNReal.ofReal (Real.sqrt (∫ x : Vec d, ‖φn n x - u x‖ ^ 2)) := fun n => by
      have hmem : MemLp (φn n - u) 2 volume :=
        ((hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)).sub hu_mem
      have h2 := eLpNorm_eq_ofReal_rpow (p := (2 : ℝ≥0)) (by norm_num) hmem
      simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, Real.rpow_two, Real.sqrt_eq_rpow,
        one_div, Pi.sub_apply] using h2
    simp_rw [hsq]
    have h1div : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hreal : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, ‖φn n x - u x‖ ^ 2)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => Real.sqrt_le_sqrt (hφ_L2 n).le) h1div
    simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hmeas_tend : TendstoInMeasure volume φn atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2_zero
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  -- Also `eLpNorm (gradCComplex (φn n)) 2 → eLpNorm g 2`!
  have hG_tend : Tendsto (fun n : ℕ => eLpNorm (gradCComplex (φn n)) 2 volume) atTop (𝓝 (eLpNorm g 2 volume)) := by
    have hG_sub : Tendsto (fun n : ℕ => eLpNorm (gradCComplex (φn n) - g) 2 volume) atTop (𝓝 0) := by
      have hsq : ∀ n : ℕ, eLpNorm (gradCComplex (φn n) - g) 2 volume =
          ENNReal.ofReal (Real.sqrt (∫ x : Vec d, ‖gradCComplex (φn n) x - g x‖ ^ 2)) := fun n => by
        have hgc_mem : MemLp (gradCComplex (φn n)) 2 volume := by
          have h1 := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
            ((hφ_cd n).of_le (by simp)) (hφ_cs n)
          exact Measure.restrict_univ (μ := (volume : Measure (Vec d))) ▸ h1.2.1
        have hmem : MemLp (gradCComplex (φn n) - g) 2 volume := hgc_mem.sub hg_mem
        have h2 := eLpNorm_eq_ofReal_rpow (p := (2 : ℝ≥0)) (by norm_num) hmem
        simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, Real.rpow_two, Real.sqrt_eq_rpow,
          one_div, Pi.sub_apply] using h2
      simp_rw [hsq]
      have h1div : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hreal : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, ‖gradCComplex (φn n) x - g x‖ ^ 2)) atTop (𝓝 0) :=
        squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => Real.sqrt_le_sqrt (hφ_G2 n).le) h1div
      simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have hupper : ∀ n : ℕ, eLpNorm (gradCComplex (φn n)) 2 volume ≤
        eLpNorm g 2 volume + eLpNorm (gradCComplex (φn n) - g) 2 volume := fun n => by
      have heq : gradCComplex (φn n) = g + (gradCComplex (φn n) - g) := by ext x i; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le one_le_two
    have hlower : ∀ n : ℕ, eLpNorm g 2 volume ≤
        eLpNorm (gradCComplex (φn n)) 2 volume + eLpNorm (gradCComplex (φn n) - g) 2 volume := fun n => by
      have heq : g = gradCComplex (φn n) + (-(gradCComplex (φn n) - g)) := by ext x i; simp
      conv_lhs => rw [heq]
      calc eLpNorm (gradCComplex (φn n) + -(gradCComplex (φn n) - g)) 2 volume
          ≤ eLpNorm (gradCComplex (φn n)) 2 volume + eLpNorm (-(gradCComplex (φn n) - g)) 2 volume :=
            eLpNorm_add_le one_le_two
        _ = eLpNorm (gradCComplex (φn n)) 2 volume + eLpNorm (gradCComplex (φn n) - g) 2 volume := by
            rw [eLpNorm_neg]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => eLpNorm g 2 volume - eLpNorm (gradCComplex (φn n) - g) 2 volume)
      (h := fun n => eLpNorm g 2 volume + eLpNorm (gradCComplex (φn n) - g) 2 volume) ?_ ?_ ?_ hupper
    · simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds hG_sub (Or.inl hg_mem.eLpNorm_ne_top)
    · simpa only [add_zero] using tendsto_const_nhds.add hG_sub
    · intro n; exact tsub_le_iff_right.mpr (hlower n)
  -- Step 3: Fatou's lemma on `∫⁻ ‖φn (ψ m) x‖ₑ ^ (p' : ℝ)`!
  have hfatou : ∫⁻ x : Vec d, ‖u x‖ₑ ^ (p' : ℝ) ≤
      liminf (fun m : ℕ => ∫⁻ x : Vec d, ‖φn (ψ m) x‖ₑ ^ (p' : ℝ)) atTop := by
    have hae_lim : ∀ᵐ x ∂volume, ‖u x‖ₑ ^ (p' : ℝ) = liminf (fun m : ℕ => ‖φn (ψ m) x‖ₑ ^ (p' : ℝ)) atTop := by
      filter_upwards [hψ_ae] with x hx
      have hcont : Continuous (fun z : ℂ => ‖z‖ₑ ^ (p' : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (p' : ℝ))).comp continuous_enorm
      exact ((hcont.tendsto (u x)).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    exact lintegral_liminf_le' fun m =>
      ((hφ_cd (ψ m)).continuous.measurable.enorm.pow_const (p' : ℝ)).aemeasurable
  have hbound_m : ∀ m : ℕ, ∫⁻ x : Vec d, ‖φn (ψ m) x‖ₑ ^ (p' : ℝ) ≤
      (ENNReal.ofReal (gnsConst d) * eLpNorm (gradCComplex (φn (ψ m))) 2 volume) ^ (p' : ℝ) := fun m => by
    have hm := hsmooth (φn (ψ m)) (hφ_cd (ψ m)) (hφ_cs (ψ m))
    have heq := eLpNorm_eq_eLpNorm' hp'_ne0 ENNReal.coe_ne_top (hφ_cd (ψ m)).continuous.aestronglyMeasurable
      (μ := volume)
    rw [eLpNorm'] at heq
    have hr := ENNReal.rpow_le_rpow hm hp'_pos.le
    rw [heq, ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp'_pos.ne', ENNReal.rpow_one] at hr
    exact hr
  have hrhs_lim : Tendsto (fun m : ℕ =>
      (ENNReal.ofReal (gnsConst d) * eLpNorm (gradCComplex (φn (ψ m))) 2 volume) ^ (p' : ℝ))
      atTop (𝓝 ((ENNReal.ofReal (gnsConst d) * eLpNorm g 2 volume) ^ (p' : ℝ))) := by
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (gnsConst d) * eLpNorm (gradCComplex (φn (ψ m))) 2 volume)
        atTop (𝓝 (ENNReal.ofReal (gnsConst d) * eLpNorm g 2 volume)) :=
      ENNReal.Tendsto.const_mul (hG_tend.comp hψ_mono.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
  have hlin_le : ∫⁻ x : Vec d, ‖u x‖ₑ ^ (p' : ℝ) ≤
      (ENNReal.ofReal (gnsConst d) * eLpNorm g 2 volume) ^ (p' : ℝ) := by
    refine hfatou.trans ?_
    have hliminf_le : liminf (fun m : ℕ => ∫⁻ x : Vec d, ‖φn (ψ m) x‖ₑ ^ (p' : ℝ)) atTop ≤
        liminf (fun m : ℕ => (ENNReal.ofReal (gnsConst d) * eLpNorm (gradCComplex (φn (ψ m))) 2 volume) ^ (p' : ℝ)) atTop :=
      liminf_le_liminf (Eventually.of_forall hbound_m)
    rwa [hrhs_lim.liminf_eq] at hliminf_le
  rw [eLpNorm_eq_eLpNorm' hp'_ne0 ENNReal.coe_ne_top hu_mem.aestronglyMeasurable, eLpNorm', ENNReal.coe_toReal]
  have hr := ENNReal.rpow_le_rpow hlin_le (one_div_nonneg.mpr hp'_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp'_pos.ne', ENNReal.rpow_one] at hr

/-- **3D Full-Space Sobolev Embedding `H¹(ℝ³) ↪ L⁶(ℝ³)`** in `eLpNorm` form. -/
theorem sobolev_3d_eLpNorm {u : Vec3 → ℂ} {g : Vec3 → Vec3C} (h : HasWeakGradOn Set.univ u g) :
    eLpNorm u 6 volume ≤ ENNReal.ofReal (gnsConst 3) * eLpNorm g 2 volume := by
  have h1 := sobolev_gns_H1 (d := 3) le_rfl h
  dsimp only at h1
  let p6 : ℝ≥0 := ⟨(2 * (3 : ℕ) : ℝ) / ((3 : ℕ) - 2), by norm_num⟩
  have hp6 : (p6 : ENNReal) = 6 := by
    have h6 : p6 = (6 : ℝ≥0) := by
      apply NNReal.eq
      change (2 * (3 : ℕ) : ℝ) / ((3 : ℕ) - 2) = 6
      norm_num
    rw [h6]; exact ENNReal.coe_ofNat 6
  exact hp6 ▸ h1

/-- Every `u ∈ H¹(ℝ³)` belongs to `L⁶(ℝ³)`. -/
theorem memLp_six_of_hasWeakGradOn_univ {u : Vec3 → ℂ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ u g) : MemLp u 6 volume := by
  have hg_mem : MemLp g 2 volume := by simpa [Measure.restrict_univ] using h.2.1
  exact lt_of_le_of_lt (sobolev_3d_eLpNorm h) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_mem.eLpNorm_lt_top)

/-- **3D Full-Space Sobolev Inequality in Real Integral Form**:
`(∫ x : Vec3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ gnsConst 3 * √(∫ x : Vec3, ‖g x‖ ^ 2)`. -/
theorem sobolev_3d_H1 {u : Vec3 → ℂ} {g : Vec3 → Vec3C} (h : HasWeakGradOn Set.univ u g) :
    (∫ x : Vec3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      gnsConst 3 * Real.sqrt (∫ x : Vec3, ‖g x‖ ^ 2) := by
  have h6 := memLp_six_of_hasWeakGradOn_univ h
  have hg_mem : MemLp g 2 volume := by simpa [Measure.restrict_univ] using h.2.1
  have hL : eLpNorm u 6 volume = ENNReal.ofReal ((∫ x : Vec3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) := by
    simpa using eLpNorm_nat_eq_ofReal_rpow (n := 6) (by norm_num) h6
  have hR : eLpNorm g 2 volume = ENNReal.ofReal (Real.sqrt (∫ x : Vec3, ‖g x‖ ^ 2)) := by
    simpa [Real.sqrt_eq_rpow] using eLpNorm_nat_eq_ofReal_rpow (n := 2) (by norm_num) hg_mem
  have hle := sobolev_3d_eLpNorm h
  rw [hL, hR, ← ENNReal.ofReal_mul (gnsConst_pos 3).le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (gnsConst_pos 3).le (Real.sqrt_nonneg _))).mp hle

/-- **Sublevel-Set Sobolev Bound (`L²` mass on a finite-measure set `A ⊂ ℝ³`)**:
`∫ x in A, ‖u x‖ ^ 2 ≤ (gnsConst 3) ^ 2 * (∫ x : Vec3, ‖g x‖ ^ 2) * (volume.real A) ^ (2 / 3 : ℝ)`. -/
theorem setIntegral_norm_sq_le_H1_volume {u : Vec3 → ℂ} {g : Vec3 → Vec3C}
    (h : HasWeakGradOn Set.univ u g) {A : Set Vec3} (_hA : MeasurableSet A) (hA_fin : volume A < ⊤) :
    ∫ x in A, ‖u x‖ ^ 2 ≤
      (gnsConst 3) ^ 2 * (∫ x : Vec3, ‖g x‖ ^ 2) * (volume.real A) ^ (2 / 3 : ℝ) := by
  have hu_mem : MemLp u 2 volume := by simpa [Measure.restrict_univ] using h.1
  have h6 := memLp_six_of_hasWeakGradOn_univ h
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A)
    (p := (3 : ℝ)) (q := (3 / 2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => ‖u x‖ₑ ^ (2 : ℝ)) (g := fun _ => (1 : ENNReal))
    (hu_mem.aestronglyMeasurable.restrict.enorm.pow_const (2 : ℝ)) aemeasurable_const
  have hLHS : ∫⁻ x in A, ‖u x‖ₑ ^ (2 : ℝ) * 1 = ENNReal.ofReal (∫ x in A, ‖u x‖ ^ 2) := by
    symm
    rw [ofReal_integral_eq_lintegral_ofReal hu_mem.norm.integrable_sq.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    simp only [mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_cast
  have hfac1 : (∫⁻ x in A, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ (eLpNorm u 6 volume) ^ (2 : ℝ) := by
    have hpow : ∀ x : Vec3, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) = ‖u x‖ₑ ^ (6 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hpow]
    calc (∫⁻ x in A, ‖u x‖ₑ ^ (6 : ℝ)) ^ (1 / 3 : ℝ)
        ≤ (∫⁻ x : Vec3, ‖u x‖ₑ ^ (6 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow
            ((lintegral_mono_set (Set.subset_univ A)).trans_eq (by rw [Measure.restrict_univ])) (by norm_num)
      _ = ((∫⁻ x : Vec3, ‖u x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ = (eLpNorm u 6 volume) ^ (2 : ℝ) := by
          rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) h6.aestronglyMeasurable, eLpNorm']
          norm_num
  have hfac2 : (∫⁻ _x in A, (1 : ENNReal) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
      ENNReal.ofReal ((volume.real A) ^ (2 / 3 : ℝ)) := by
    simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [show (1 : ℝ) / (3 / 2 : ℝ) = (2 / 3 : ℝ) by norm_num,
      Measure.real_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hA_fin.ne]
  have hG2 : (eLpNorm u 6 volume) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((gnsConst 3) ^ 2 * ∫ x : Vec3, ‖g x‖ ^ 2) := by
    have hsob := sobolev_3d_H1 h
    have hL6 : eLpNorm u 6 volume = ENNReal.ofReal ((∫ x : Vec3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) := by
      simpa using eLpNorm_nat_eq_ofReal_rpow (n := 6) (by norm_num) h6
    rw [hL6, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((∫ x : Vec3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) ^ (2 : ℝ)
        ≤ (gnsConst 3 * Real.sqrt (∫ x : Vec3, ‖g x‖ ^ 2)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsob (by norm_num)
      _ = (gnsConst 3) ^ 2 * ∫ x : Vec3, ‖g x‖ ^ 2 := by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  change ∫⁻ x in A, ‖u x‖ₑ ^ (2 : ℝ) * 1 ≤ _ at hholder
  rw [hLHS, hfac2] at hholder
  have hfinal : ENNReal.ofReal (∫ x in A, ‖u x‖ ^ 2) ≤
      ENNReal.ofReal ((gnsConst 3) ^ 2 * (∫ x : Vec3, ‖g x‖ ^ 2) * (volume.real A) ^ (2 / 3 : ℝ)) := by
    calc ENNReal.ofReal (∫ x in A, ‖u x‖ ^ 2)
        ≤ (∫⁻ x in A, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * ENNReal.ofReal ((volume.real A) ^ (2 / 3 : ℝ)) :=
          hholder
      _ ≤ (eLpNorm u 6 volume) ^ (2 : ℝ) * ENNReal.ofReal ((volume.real A) ^ (2 / 3 : ℝ)) :=
          mul_le_mul' hfac1 le_rfl
      _ ≤ ENNReal.ofReal ((gnsConst 3) ^ 2 * ∫ x : Vec3, ‖g x‖ ^ 2) *
            ENNReal.ofReal ((volume.real A) ^ (2 / 3 : ℝ)) :=
          mul_le_mul' hG2 le_rfl
      _ = ENNReal.ofReal ((gnsConst 3) ^ 2 * (∫ x : Vec3, ‖g x‖ ^ 2) * (volume.real A) ^ (2 / 3 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal

/-- **3D Nash Interpolation Inequality (`L¹`–`L²`–`L⁶`)** and **Strict Positivity of `nashInfH1 3 β`**:
for every `β > 0`,
`0 < β ^ (2 / 5 : ℝ) * (gnsConst 3) ^ (-(6 / 5 : ℝ)) ≤ nashInfH1 3 β`. -/
theorem nashInfH1_ge_explicit {β : ℝ} (hβ : 0 < β) :
    β ^ (2 / 5 : ℝ) * (gnsConst 3) ^ (-(6 / 5 : ℝ)) ≤ nashInfH1 3 β := by
  let c0 : ℝ := β ^ (2 / 5 : ℝ) * (gnsConst 3) ^ (-(6 / 5 : ℝ))
  let S_H1 := { E : ℝ | ∃ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec3, ‖u x‖ ^ 2 = 1) ∧ E = nashEnergy β u g }
  have hne : S_H1.Nonempty := by
    obtain ⟨φ, hcd, hcs, _, hnorm⟩ := exists_normalized_smooth_nonneg 3
    have hwg : HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) (gradC φ) := by
      have h1 := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
        (Complex.ofRealCLM.contDiff.comp (hcd.of_le (by simp))) (hcs.comp_left Complex.ofReal_zero)
      change HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) (gradCComplex (fun y => (φ y : ℂ))) at h1
      have heq : gradCComplex (fun y => (φ y : ℂ)) = gradC φ :=
        funext fun x => gradCComplex_ofReal (hcd.of_le (by simp)) x
      rwa [heq] at h1
    exact ⟨nashEnergy β (fun x => (φ x : ℂ)) (gradC φ), fun x => (φ x : ℂ), gradC φ, hwg,
      Complex.ofRealCLM.integrable_comp (hcd.continuous.integrable_of_hasCompactSupport hcs),
      by simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm, rfl⟩
  refine le_csInf hne ?_
  rintro E ⟨u, g, hwg, hu_L1, hu_norm, rfl⟩
  have hu_mem : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hwg.1
  have h6 := memLp_six_of_hasWeakGradOn_univ hwg
  -- Hölder interpolation: `1 = ∫ ‖u‖² ≤ (∫ ‖u‖)^{4/5} * (eLpNorm u 6)^{6/5}`!
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Vec3)
    (p := (5 / 4 : ℝ)) (q := (5 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => ‖u x‖ₑ ^ (4 / 5 : ℝ)) (g := fun x => ‖u x‖ₑ ^ (6 / 5 : ℝ))
    (hu_mem.aestronglyMeasurable.enorm.pow_const _)
    (hu_mem.aestronglyMeasurable.enorm.pow_const _)
  have hLHS : ∫⁻ x : Vec3, ‖u x‖ₑ ^ (4 / 5 : ℝ) * ‖u x‖ₑ ^ (6 / 5 : ℝ) = 1 := by
    have hprod : ∀ x : Vec3, ‖u x‖ₑ ^ (4 / 5 : ℝ) * ‖u x‖ₑ ^ (6 / 5 : ℝ) = ‖u x‖ₑ ^ (2 : ℝ) := fun x => by
      rw [show (2 : ℝ) = (4 / 5 : ℝ) + (6 / 5 : ℝ) by norm_num]
      exact (ENNReal.rpow_add_of_nonneg (x := ‖u x‖ₑ) (y := (4 / 5 : ℝ)) (z := (6 / 5 : ℝ))
        (by norm_num) (by norm_num)).symm
    simp_rw [hprod]
    have hlin : ∫⁻ x : Vec3, ‖u x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x : Vec3, ‖u x‖ ^ 2) := by
      symm
      rw [ofReal_integral_eq_lintegral_ofReal hu_mem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
    rw [hlin, hu_norm, ENNReal.ofReal_one]
  have hf1 : (∫⁻ x : Vec3, (‖u x‖ₑ ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ)) ^ (1 / (5 / 4 : ℝ)) =
      ENNReal.ofReal ((∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ)) := by
    have hp1 : ∀ x : Vec3, (‖u x‖ₑ ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = ‖u x‖ₑ := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hp1]
    rw [show (1 : ℝ) / (5 / 4 : ℝ) = (4 / 5 : ℝ) by norm_num,
      ← ofReal_integral_norm_eq_lintegral_enorm hu_L1,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num)]
  have hf2 : (∫⁻ x : Vec3, (‖u x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) =
      (eLpNorm u 6 volume) ^ (6 / 5 : ℝ) := by
    have hp2 : ∀ x : Vec3, (‖u x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 : ℝ) = ‖u x‖ₑ ^ (6 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hp2]
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) h6.aestronglyMeasurable, eLpNorm']
    rw [show (6 : ENNReal).toReal = (6 : ℝ) by norm_num, ← ENNReal.rpow_mul]
    norm_num
  have hsob_rpow : (eLpNorm u 6 volume) ^ (6 / 5 : ℝ) ≤
      ENNReal.ofReal ((gnsConst 3 * Real.sqrt (∫ x : Vec3, ‖g x‖ ^ 2)) ^ (6 / 5 : ℝ)) := by
    have hsob := sobolev_3d_H1 hwg
    have hL6 : eLpNorm u 6 volume = ENNReal.ofReal ((∫ x : Vec3, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) := by
      simpa using eLpNorm_nat_eq_ofReal_rpow (n := 6) (by norm_num) h6
    rw [hL6, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hsob (by norm_num))
  change ∫⁻ x : Vec3, ‖u x‖ₑ ^ (4 / 5 : ℝ) * ‖u x‖ₑ ^ (6 / 5 : ℝ) ≤ _ at hholder
  rw [hLHS, hf1, hf2] at hholder
  have h1_le : (1 : ℝ) ≤ (∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ) *
      (gnsConst 3 * Real.sqrt (∫ x : Vec3, ‖g x‖ ^ 2)) ^ (6 / 5 : ℝ) := by
    have hprod := hholder.trans (mul_le_mul' le_rfl hsob_rpow)
    have hnn1 : 0 ≤ (∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _
    have hnn2 : 0 ≤ (gnsConst 3 * Real.sqrt (∫ x : Vec3, ‖g x‖ ^ 2)) ^ (6 / 5 : ℝ) :=
      Real.rpow_nonneg (mul_nonneg (gnsConst_pos 3).le (Real.sqrt_nonneg _)) _
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_one] at hprod
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn1 hnn2)).mp hprod
  -- Now let `A = ∫ ‖g‖²`, `B = β * (∫ ‖u‖)²`: `c0 ≤ A^(3/5) * B^(2/5) ≤ max A B ≤ A + B`!
  let A : ℝ := ∫ x : Vec3, ‖g x‖ ^ 2
  let B : ℝ := β * (∫ x : Vec3, ‖u x‖) ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg hβ.le (sq_nonneg _)
  have hL1_nn : 0 ≤ ∫ x : Vec3, ‖u x‖ := integral_nonneg fun _ => norm_nonneg _
  have hc0_nn : 0 ≤ c0 := mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg (gnsConst_pos 3).le _)
  have hprod_AB : c0 ≤ A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le hc0_nn
    rw [mul_one] at hmul
    refine hmul.trans_eq ?_
    have hA_pow : (Real.sqrt A) ^ (6 / 5 : ℝ) = A ^ (3 / 5 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA]; norm_num
    have hB_pow : B ^ (2 / 5 : ℝ) = β ^ (2 / 5 : ℝ) * (∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ) := by
      dsimp only [B]
      rw [Real.mul_rpow hβ.le (sq_nonneg _), ← Real.rpow_natCast (∫ x : Vec3, ‖u x‖) 2,
        ← Real.rpow_mul hL1_nn]
      norm_num
    have hC_cancel : (gnsConst 3) ^ (-(6 / 5 : ℝ)) * (gnsConst 3) ^ (6 / 5 : ℝ) = 1 := by
      rw [← Real.rpow_add (gnsConst_pos 3)]; norm_num
    rw [Real.mul_rpow (gnsConst_pos 3).le (Real.sqrt_nonneg A), hA_pow, hB_pow]
    dsimp only [c0]
    calc β ^ (2 / 5 : ℝ) * gnsConst 3 ^ (-(6 / 5 : ℝ)) *
          ((∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ) * (gnsConst 3 ^ (6 / 5 : ℝ) * A ^ (3 / 5 : ℝ)))
        = (gnsConst 3 ^ (-(6 / 5 : ℝ)) * gnsConst 3 ^ (6 / 5 : ℝ)) *
            (A ^ (3 / 5 : ℝ) * (β ^ (2 / 5 : ℝ) * (∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ))) := by ring
      _ = A ^ (3 / 5 : ℝ) * (β ^ (2 / 5 : ℝ) * (∫ x : Vec3, ‖u x‖) ^ (4 / 5 : ℝ)) := by rw [hC_cancel, one_mul]
  have hmax : A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) ≤ max A B := by
    have hm_nn : 0 ≤ max A B := le_trans hA (le_max_left A B)
    calc A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ)
        ≤ (max A B) ^ (3 / 5 : ℝ) * (max A B) ^ (2 / 5 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hA (le_max_left A B) (by norm_num))
            (Real.rpow_le_rpow hB (le_max_right A B) (by norm_num)) (by positivity) (by positivity)
      _ = (max A B) ^ ((3 / 5 : ℝ) + (2 / 5 : ℝ)) := (Real.rpow_add' hm_nn (by norm_num)).symm
      _ = max A B := by norm_num
  have hmax_le : max A B ≤ nashEnergy β u g := by
    unfold nashEnergy
    exact max_le (le_add_of_nonneg_right hB) (le_add_of_nonneg_left hA)
  exact hprod_AB.trans (hmax.trans hmax_le)

/-- Strict positivity of the 3D Nash infimum `0 < nashInfH1 3 β` for every `β > 0`. -/
theorem nashInfH1_pos {β : ℝ} (hβ : 0 < β) : 0 < nashInfH1 3 β :=
  lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos (gnsConst_pos 3) _))
    (nashInfH1_ge_explicit hβ)

/-! ### 4. Scale-Invariant 3D Cube Sobolev–Poincaré and `L⁴` Gagliardo–Nirenberg -/

/-- Explicit scale-independent 3D cube Sobolev–Poincaré constant `S_*` for
`‖u - ū‖_{L⁶(Q)} ≤ S_* ‖∇u‖_{L²(Q)}`. -/
def cubeSobolevPoincareConst : ℝ :=
  gnsConst 3 * Real.sqrt (128 + 128 * 3 * 128 ^ 2 / Real.pi ^ 2)

lemma cubeSobolevPoincareConst_pos : 0 < cubeSobolevPoincareConst :=
  mul_pos (gnsConst_pos 3) (Real.sqrt_pos.mpr (by positivity))

lemma inv_pi_le_cubeSobolevPoincareConst : 1 / Real.pi ≤ cubeSobolevPoincareConst := by
  have h1 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have h2 : 1 ≤ Real.sqrt (128 + 128 * 3 * 128 ^ 2 / Real.pi ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 0 ≤ 128 * 3 * 128 ^ 2 / Real.pi ^ 2 := by positivity
    linarith
  calc 1 / Real.pi ≤ 1 * 1 := by linarith
    _ ≤ gnsConst 3 * Real.sqrt (128 + 128 * 3 * 128 ^ 2 / Real.pi ^ 2) :=
        mul_le_mul (one_le_gnsConst 3) h2 zero_le_one (gnsConst_pos 3).le

/-- Subtracting a constant preserves `HasWeakGradOn` on any finite-measure open set. -/
lemma HasWeakGradOn.sub_const_of_volume_lt_top {d : ℕ} {Ω : Set (Vec d)}
    (_hΩ_open : IsOpen Ω) (hΩ_fin : volume Ω < ⊤) {u : Vec d → ℂ} {g : Vec d → VecC d}
    (h : HasWeakGradOn Ω u g) (c : ℂ) :
    HasWeakGradOn Ω (fun x => u x - c) g := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  refine ⟨h.1.sub (memLp_const c), h.2.1, fun φ hφ hcs hsupp i => ?_⟩
  have hfd_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfd_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hi1 : IntegrableOn (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * u x) Ω volume :=
    integrable_contDiff_mul_memLp h.1 hfd_cont hfd_cs
  have hi2 : IntegrableOn (fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * c) Ω volume :=
    integrable_contDiff_mul_memLp (memLp_const c) hfd_cont hfd_cs
  have hmul : (fun x : Vec d => (fderiv ℝ φ x (stdBasis i) : ℂ) * (u x - c)) =
      fun x => (fderiv ℝ φ x (stdBasis i) : ℂ) * u x - (fderiv ℝ φ x (stdBasis i) : ℂ) * c := by
    ext x; ring
  have hconst_zero : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * c = 0 := by
    have hconst_wg : HasWeakGradOn Ω (fun _ => c) (fun _ => 0) := by
      refine ⟨memLp_const c, memLp_const 0, fun ψ hψ hψ_cs hψ_supp j => ?_⟩
      simp only [PiLp.zero_apply, mul_zero, integral_zero, neg_zero]
      have hset : ∫ x in Ω, (fderiv ℝ ψ x (stdBasis j) : ℂ) * c =
          ∫ x : Vec d, (fderiv ℝ ψ x (stdBasis j) : ℂ) * c := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hnot : x ∉ tsupport (fderiv ℝ ψ) := fun hm => hx (hψ_supp (tsupport_fderiv_subset ℝ hm))
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hset, integral_mul_const]
      have hreal : ∫ x : Vec d, (fderiv ℝ ψ x (stdBasis j) : ℂ) =
          ((∫ x : Vec d, fderiv ℝ ψ x (stdBasis j) : ℝ) : ℂ) := integral_ofReal
      rw [hreal]
      have h0 : ∫ x : Vec d, fderiv ℝ ψ x (stdBasis j) = 0 := by
        have hdψ_cont : Continuous (fun x => fderiv ℝ ψ x (stdBasis j)) :=
          (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
        have hdψ_cs : HasCompactSupport (fun x => fderiv ℝ ψ x (stdBasis j)) :=
          (hψ_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis j)) (by simp)
        have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
          (f := fun _ : Vec d => (1 : ℝ)) (g := ψ) (v := stdBasis j)
          (by simp [fderiv_const_apply])
          (by simpa using hdψ_cont.integrable_of_hasCompactSupport hdψ_cs)
          (by simpa using hψ.continuous.integrable_of_hasCompactSupport hψ_cs)
          (fun _ _ => differentiableAt_const _) (fun x _ => hψ.differentiable (by simp) x)
        simpa [fderiv_const_apply] using hibp
      rw [h0, Complex.ofReal_zero, zero_mul]
    have h0 := hconst_wg.2.2 φ hφ hcs hsupp i
    simpa using h0
  rw [hmul, integral_sub hi1 hi2, hconst_zero, sub_zero]
  exact h.2.2 φ hφ hcs hsupp i

/-- **Scale-Invariant 3D Cube Sobolev–Poincaré Inequality (`H¹(Q) ↪ L⁶(Q)`)**:
for any `c : Vec3`, `s > 0`, and `HasWeakGradOn (openCube c s) u g`,
`u ∈ L⁶(openCube c s)` and with `ū := ((s ^ 3)⁻¹ : ℝ) • ∫ x in openCube c s, u x`,
`(∫ x in openCube c s, ‖u x - ū‖ ^ 6) ^ (1 / 6 : ℝ) ≤ cubeSobolevPoincareConst * √(∫ x in openCube c s, ‖g x‖ ^ 2)`. -/
theorem sobolev_poincare_openCube {c : Vec3} {s : ℝ} (hs : 0 < s)
    {u : Vec3 → ℂ} {g : Vec3 → Vec3C} (h : HasWeakGradOn (openCube c s) u g) :
    let uMean : ℂ := ((s ^ 3)⁻¹ : ℝ) • ∫ x in openCube c s, u x
    MemLp u 6 (volume.restrict (openCube c s)) ∧
    (∫ x in openCube c s, ‖u x - uMean‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      cubeSobolevPoincareConst * Real.sqrt (∫ x in openCube c s, ‖g x‖ ^ 2) := by
  intro uMean
  let shift : Vec3 := WithLp.toLp 2 fun i => c i - s / 2
  let u1 : Vec3 → ℂ := fun y => u (s • y + shift)
  let g1 : Vec3 → Vec3C := fun y => (s : ℂ) • g (s • y + shift)
  have h1 : HasWeakGradOn (openOriginCubeD 1) u1 g1 := h.to_unitCube hs
  have hmean : ∫ y in openOriginCubeD 1, u1 y = uMean := by
    dsimp only [uMean, u1]
    change ∫ y in openOriginCubeD 1, u (s • y + shift) = ((s ^ 3)⁻¹ : ℝ) • ∫ x in openCubeD c s, u x
    rw [setIntegral_openCubeD_eq_unit c hs u, smul_smul, inv_mul_cancel₀ (pow_pos hs 3).ne', one_smul]
  -- Subtract `uMean` on the unit cube and apply `hasWeakGradOn_cubeFullExtend`!
  let v1 : Vec3 → ℂ := fun y => u1 y - uMean
  have hv1 : HasWeakGradOn (openOriginCubeD 1) v1 g1 :=
    h1.sub_const_of_volume_lt_top (isOpen_openOriginCubeD 1) (volume_openBox_lt_top _ _) uMean
  obtain ⟨hext, hagree, -, hG_bd⟩ := hasWeakGradOn_cubeFullExtend hv1
  have hpoinc1 : ∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 2 ≤
      (1 / Real.pi ^ 2) * ∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2 := by
    have hp := poincare_openOriginCubeD_one h1
    dsimp only at hp
    rw [hmean] at hp
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos Real.pi_pos), mul_comm]
    exact hp
  have hGext_le : ∫ y : Vec3, ‖cubeFullExtendGrad v1 g1 y‖ ^ 2 ≤
      (128 + 128 * 3 * 128 ^ 2 / Real.pi ^ 2) * ∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2 := by
    calc ∫ y : Vec3, ‖cubeFullExtendGrad v1 g1 y‖ ^ 2
        ≤ 2 * (4 : ℝ) ^ 3 * (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) +
          2 * ((3 : ℕ) : ℝ) * 128 ^ 2 * (4 : ℝ) ^ 3 * (∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 2) := hG_bd
      _ ≤ 2 * (4 : ℝ) ^ 3 * (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) +
          2 * ((3 : ℕ) : ℝ) * 128 ^ 2 * (4 : ℝ) ^ 3 * ((1 / Real.pi ^ 2) * ∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpoinc1 (by norm_num : (0 : ℝ) ≤ 2 * ((3 : ℕ) : ℝ) * 128 ^ 2 * (4 : ℝ) ^ 3))
      _ = (128 + 128 * 3 * 128 ^ 2 / Real.pi ^ 2) * ∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2 := by
          norm_num; ring
  -- Full-space 3D Sobolev inequality on `cubeFullExtend v1`!
  have hsob := sobolev_3d_H1 hext
  have h6_ext : MemLp (cubeFullExtend v1) 6 volume := memLp_six_of_hasWeakGradOn_univ hext
  have h6_v1 : MemLp v1 6 (volume.restrict (openOriginCubeD 1)) := by
    refine (h6_ext.mono_measure Measure.restrict_le_self).ae_eq ?_
    exact (ae_restrict_iff' (measurableSet_openBox _ _)).mpr (Eventually.of_forall fun y hy => (hagree y hy).1)
  have h6_v1_int : Integrable (fun y : Vec3 => ‖cubeFullExtend v1 y‖ ^ 6) volume :=
    integrable_norm_pow_of_memLp (by norm_num) h6_ext
  have hunit_L6 : (∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      cubeSobolevPoincareConst * Real.sqrt (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) := by
    have hset_le : ∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6 ≤ ∫ y : Vec3, ‖cubeFullExtend v1 y‖ ^ 6 := by
      have heq : ∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6 = ∫ y in openOriginCubeD 1, ‖cubeFullExtend v1 y‖ ^ 6 :=
        setIntegral_congr_fun (measurableSet_openBox _ _) fun y hy => by rw [(hagree y hy).1]
      rw [heq]
      exact setIntegral_le_integral h6_v1_int (Eventually.of_forall fun _ => by positivity)
    calc (∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6) ^ (1 / 6 : ℝ)
        ≤ (∫ y : Vec3, ‖cubeFullExtend v1 y‖ ^ 6) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hset_le (by norm_num)
      _ ≤ gnsConst 3 * Real.sqrt (∫ y : Vec3, ‖cubeFullExtendGrad v1 g1 y‖ ^ 2) := hsob
      _ ≤ gnsConst 3 * Real.sqrt ((128 + 128 * 3 * 128 ^ 2 / Real.pi ^ 2) *
            ∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGext_le) (gnsConst_pos 3).le
      _ = cubeSobolevPoincareConst * Real.sqrt (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), cubeSobolevPoincareConst]; ring
  -- Transfer `MemLp u 6` and the scale-invariant inequality back to `openCube c s`!
  have h6_u : MemLp u 6 (volume.restrict (openCube c s)) := by
    have h6_u1 : MemLp u1 6 (volume.restrict (openOriginCubeD 1)) := by
      have : IsFiniteMeasure (volume.restrict (openOriginCubeD 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => (1 : ℝ))⟩
      have heq : u1 = fun y => v1 y + uMean := by ext y; simp [v1]
      rw [heq]; exact h6_v1.add (memLp_const uMean)
    have hmap : Measure.map (fun y : Vec3 => s • y + shift) (volume.restrict (openOriginCubeD 1)) =
        ENNReal.ofReal (s⁻¹ ^ 3) • (volume.restrict (openCube c s)) := by
      ext A hA
      have hcont : Continuous (fun y : Vec3 => s • y + shift) := (continuous_const_smul s).add continuous_const
      rw [Measure.map_apply hcont.measurable hA, Measure.restrict_apply (hA.preimage hcont.measurable),
        Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
      have hpreA : (fun y : Vec3 => s • y + shift) ⁻¹' A ∩ openOriginCubeD 1 =
          s⁻¹ • ((fun z : Vec3 => z + shift) ⁻¹' (A ∩ openCube c s)) := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_smul_set]
        constructor
        · rintro ⟨hyA, hy1⟩
          refine ⟨s • y, ⟨hyA, ?_⟩, inv_smul_smul₀ hs.ne' y⟩
          change s • y + shift ∈ openCubeD c s
          rw [← image_add_openOriginCubeD c s]
          refine ⟨s • y, fun i => ?_, rfl⟩
          simp only [PiLp.smul_apply, smul_eq_mul]
          exact ⟨mul_pos hs (hy1 i).1, by nlinarith [(hy1 i).2]⟩
        · rintro ⟨z, ⟨hzA, hzQ⟩, rfl⟩
          rw [smul_inv_smul₀ hs.ne']
          refine ⟨hzA, ?_⟩
          change z + shift ∈ openCubeD c s at hzQ
          rw [← image_add_openOriginCubeD c s] at hzQ
          rcases hzQ with ⟨w, hw, hwz⟩
          have hzw : w = z := add_right_cancel hwz
          subst hzw
          intro i
          simp only [PiLp.smul_apply, smul_eq_mul]
          exact ⟨mul_pos (inv_pos.mpr hs) (hw i).1, by rw [inv_mul_lt_iff₀ hs, mul_one]; exact (hw i).2⟩
      rw [hpreA, Measure.addHaar_smul,
        (measurePreserving_add_right volume shift).measure_preimage
          (hA.inter (measurableSet_openCube c s)).nullMeasurableSet]
      simp [abs_of_pos hs]
    have hsm : MemLp u 6 (ENNReal.ofReal (s⁻¹ ^ 3) • (volume.restrict (openCube c s))) := by
      have haesm : AEStronglyMeasurable u (Measure.map (fun y : Vec3 => s • y + shift)
          (volume.restrict (openOriginCubeD 1))) := by
        rw [hmap]
        exact h.1.aestronglyMeasurable.smul_measure _
      rw [← hmap]
      exact (memLp_map_measure_iff haesm
        ((continuous_const_smul s).add continuous_const).aemeasurable).mpr h6_u1
    have hsc := hsm.smul_measure (c := ENNReal.ofReal (s ^ 3)) ENNReal.ofReal_ne_top
    rw [smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hs.le 3), ← mul_pow,
      mul_inv_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_smul] at hsc
    exact hsc
  refine ⟨h6_u, ?_⟩
  change (∫ x in openCubeD c s, ‖u x - uMean‖ ^ 6) ^ (1 / 6 : ℝ) ≤
    cubeSobolevPoincareConst * Real.sqrt (∫ x in openCubeD c s, ‖g x‖ ^ 2)
  rw [setIntegral_openCubeD_eq_unit c hs (fun x => ‖u x - uMean‖ ^ 6),
    setIntegral_openCubeD_eq_unit c hs (fun x => ‖g x‖ ^ 2), smul_eq_mul, smul_eq_mul]
  have hgnorm : ∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2 = s ^ 2 * ∫ y in openOriginCubeD 1, ‖g (s • y + shift)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [g1]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow]
  have hs3_pow : (s ^ 3) ^ (1 / 6 : ℝ) = Real.sqrt s := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le, Real.sqrt_eq_rpow]; norm_num
  have hLHS_sc : (s ^ 3 * ∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6) ^ (1 / 6 : ℝ) =
      Real.sqrt s * (∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6) ^ (1 / 6 : ℝ) := by
    rw [Real.mul_rpow (pow_nonneg hs.le 3) (integral_nonneg fun _ => by positivity), hs3_pow]
  have hRHS_sc : Real.sqrt (s ^ 3 * ∫ y in openOriginCubeD 1, ‖g (s • y + shift)‖ ^ 2) =
      Real.sqrt s * Real.sqrt (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2) := by
    rw [hgnorm, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le,
      Real.sqrt_mul (pow_nonneg hs.le 3), ← mul_assoc,
      show Real.sqrt s * s = Real.sqrt (s ^ 3) by
        rw [show s ^ 3 = s * s ^ 2 by ring, Real.sqrt_mul hs.le, Real.sqrt_sq hs.le]]
  change (s ^ 3 * ∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6) ^ (1 / 6 : ℝ) ≤ _
  rw [hLHS_sc, hRHS_sc]
  calc Real.sqrt s * (∫ y in openOriginCubeD 1, ‖v1 y‖ ^ 6) ^ (1 / 6 : ℝ)
      ≤ Real.sqrt s * (cubeSobolevPoincareConst * Real.sqrt (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hunit_L6 (Real.sqrt_nonneg s)
    _ = cubeSobolevPoincareConst * (Real.sqrt s * Real.sqrt (∫ y in openOriginCubeD 1, ‖g1 y‖ ^ 2)) := by ring

/-- **Universal Sharp Lower Bound `1 / π ≤ S`** for any 3D cube Sobolev–Poincaré constant `S`:
if `S` satisfies `‖u - ū‖_{L⁶(Q)} ≤ S ‖g‖_{L²(Q)}` on `Q = openOriginCube s` (`s > 0`),
then `1 / π ≤ S` (proved by testing `u(x) = cos(π x₀ / s)` + Hölder `L² ≤ |Q|^{1/3} L⁶`). -/
theorem inv_pi_le_of_sobolev_poincare {s S : ℝ} (hs : 0 < s)
    (hS : ∀ (u : Vec3 → ℂ) (g : Vec3 → Vec3C), HasWeakGradOn (openOriginCube s) u g →
      (∫ x in openOriginCube s, ‖u x - ((s ^ 3)⁻¹ : ℝ) • ∫ y in openOriginCube s, u y‖ ^ 6) ^ (1 / 6 : ℝ) ≤
        S * Real.sqrt (∫ x in openOriginCube s, ‖g x‖ ^ 2)) :
    1 / Real.pi ≤ S := by
  let Q : Set Vec3 := openOriginCube s
  let u : Vec3 → ℂ := fun x => (Real.cos (Real.pi * x 0 / s) : ℂ)
  let g : Vec3 → Vec3C := fun x =>
    WithLp.toLp 2 fun i => if i = 0 then (-(Real.pi / s) * Real.sin (Real.pi * x 0 / s) : ℝ) else 0
  have hu_cd : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).div_const s))
  have hgrad_u : ∀ x : Vec3, gradCComplex u x = g x := fun x => by
    ext i
    rw [gradCComplex_apply]
    have harg : HasFDerivAt (fun y : Vec3 => Real.pi * y 0 / s)
        ((Real.pi / s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).const_mul (Real.pi / s)
      convert h1 using 1
      ext y; simp [PiLp.proj_apply]; ring
    have hcos : HasFDerivAt (fun y : Vec3 => Real.cos (Real.pi * y 0 / s))
        ((-Real.sin (Real.pi * x 0 / s)) • ((Real.pi / s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x :=
      (Real.hasDerivAt_cos _).comp_hasFDerivAt x harg
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp x hcos
    change HasFDerivAt u _ x at hcomp
    rw [hcomp.fderiv]
    by_cases hi : i = 0
    · subst hi; simp [g, PiLp.proj_apply, stdBasis_apply]; ring
    · simp [g, hi, Ne.symm hi, PiLp.proj_apply, stdBasis_apply]
  have hwg : HasWeakGradOn Q u g := by
    have hcont_g : Continuous g := by
      rw [show g = gradCComplex u from funext fun x => (hgrad_u x).symm]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
        (continuous_pi fun j => (hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hQ_sub : Q ⊆ closedBox (fun _ => (0 : ℝ)) (fun _ => s) := openBox_subset_closedBox _ _
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top (fun _ => (0 : ℝ)) (fun _ => s)⟩
    have hmem_u : MemLp u 2 (volume.restrict Q) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => s)).exists_bound_of_continuousOn
        hu_cd.continuous.continuousOn
      exact (memLp_const C).mono' hu_cd.continuous.aestronglyMeasurable
        ((ae_restrict_iff' (isOpen_openBox _ _).measurableSet).mpr
          (Eventually.of_forall fun x hx => hC x (hQ_sub hx)))
    have hmem_g : MemLp g 2 (volume.restrict Q) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => s)).exists_bound_of_continuousOn
        hcont_g.continuousOn
      exact (memLp_const C).mono' hcont_g.aestronglyMeasurable
        ((ae_restrict_iff' (isOpen_openBox _ _).measurableSet).mpr
          (Eventually.of_forall fun x hx => hC x (hQ_sub hx)))
    have hmem_grad : MemLp (fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm
        (fun i => fderiv ℝ u x (stdBasis i))) 2 (volume.restrict Q) :=
      hmem_g.ae_eq (Eventually.of_forall fun x => (hgrad_u x).symm)
    exact (HasWeakGradOn.of_contDiff (hu_cd.of_le (by simp)) hmem_u hmem_grad).congr_ae
      EventuallyEq.rfl (Eventually.of_forall hgrad_u)
  -- Compute `∫_Q u = 0`, `∫_Q ‖u‖² = s³ / 2`, `∫_Q ‖g‖² = π² s / 2` via 1D reduction on coordinate 0!
  have hint_coord0 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E), Continuous f →
      ∫ x in Q, f (x 0) = (s ^ 2) • ∫ t in (0 : ℝ)..s, f t := fun {E} _ _ f hf => by
    have hmp : MeasurePreserving (vecMeasurableEquivPi 3) (volume.restrict Q)
        (volume.restrict (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) s)) := by
      have hpre : (vecMeasurableEquivPi 3) ⁻¹' (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) s) = Q := by
        ext x; simp [Q, openOriginCube, openOriginCubeD, openBox, vecMeasurableEquivPi, PiLp.homeomorph]
      rw [← hpre]
      exact (measurePreserving_vecMeasurableEquivPi 3).restrict_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
    have h1 : ∫ x in Q, f (x 0) =
        ∫ y in Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s), f (y 0) :=
      (hmp.integral_comp' (fun y : Fin 3 → ℝ => f (y 0)))
    rw [h1]
    change ∫ y, f (y 0) ∂((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) s)) = _
    rw [Measure.restrict_pi_pi]
    -- Use `MeasurableEquiv.piFinSuccAbove` + `Measure.map_fst_prod` to peel off coordinate `0`!
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have hmp_e2 : MeasurePreserving e
        (Measure.pi fun _ : Fin 3 => volume.restrict (Ioo (0 : ℝ) s))
        ((volume.restrict (Ioo (0 : ℝ) s)).prod (Measure.pi fun _ : Fin 2 => volume.restrict (Ioo (0 : ℝ) s))) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => volume.restrict (Ioo (0 : ℝ) s)) 0
    have h2 : ∫ y, f (y 0) ∂(Measure.pi fun _ : Fin 3 => volume.restrict (Ioo (0 : ℝ) s)) =
        ∫ p : ℝ × (Fin 2 → ℝ), f p.1
          ∂((volume.restrict (Ioo (0 : ℝ) s)).prod (Measure.pi fun _ : Fin 2 => volume.restrict (Ioo (0 : ℝ) s))) :=
      hmp_e2.integral_comp' (fun p : ℝ × (Fin 2 → ℝ) => f p.1)
    rw [h2, ← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
      Measure.map_fst_prod, integral_smul_measure, Measure.pi_univ]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hs.le,
      ENNReal.toReal_ofReal (pow_nonneg hs.le 2)]
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
  have hmean0 : ∫ x in Q, u x = 0 := by
    change ∫ x in Q, (fun t : ℝ => (Real.cos (Real.pi * t / s) : ℂ)) (x 0) = 0
    rw [hint_coord0 (fun t : ℝ => (Real.cos (Real.pi * t / s) : ℂ))
      (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)))]
    have hreal : ∫ t in (0 : ℝ)..s, (Real.cos (Real.pi * t / s) : ℂ) =
        ((∫ t in (0 : ℝ)..s, Real.cos (Real.pi * t / s) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [hreal]
    have hftc : ∫ t in (0 : ℝ)..s, Real.cos (Real.pi * t / s) = 0 := by
      let F : ℝ → ℝ := fun t => (s / Real.pi) * Real.sin (Real.pi * t / s)
      have hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt F (Real.cos (Real.pi * t / s)) t := fun t _ => by
        have ha : HasDerivAt (fun r : ℝ => Real.pi * r / s) (Real.pi / s) t := by
          simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const s
        have h1 := ((Real.hasDerivAt_sin (Real.pi * t / s)).comp t ha).const_mul (s / Real.pi)
        have h1' : HasDerivAt F (s / Real.pi * (Real.cos (Real.pi * t / s) * (Real.pi / s))) t := h1
        convert h1' using 1
        field_simp [hs.ne', Real.pi_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)).intervalIntegrable 0 s)]
      simp [F, mul_div_cancel_right₀ Real.pi hs.ne']
    rw [hftc, Complex.ofReal_zero, smul_zero]
  have hu_L2 : ∫ x in Q, ‖u x‖ ^ 2 = s ^ 3 / 2 := by
    have hnorm : ∀ x : Vec3, ‖u x‖ ^ 2 = Real.cos (Real.pi * x 0 / s) ^ 2 := fun x => by
      dsimp only [u]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    rw [hint_coord0 (fun t : ℝ => Real.cos (Real.pi * t / s) ^ 2)
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)).pow 2), smul_eq_mul]
    have hftc : ∫ t in (0 : ℝ)..s, Real.cos (Real.pi * t / s) ^ 2 = s / 2 := by
      let F : ℝ → ℝ := fun t => t / 2 + (s / (4 * Real.pi)) * Real.sin (2 * Real.pi * t / s)
      have hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt F (Real.cos (Real.pi * t / s) ^ 2) t := fun t _ => by
        have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
        have ha : HasDerivAt (fun r : ℝ => 2 * Real.pi * r / s) (2 * Real.pi / s) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const s
        have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * t / s)).comp t ha).const_mul (s / (4 * Real.pi))
        have hsum : HasDerivAt F (1 / 2 + s / (4 * Real.pi) * (Real.cos (2 * Real.pi * t / s) * (2 * Real.pi / s))) t :=
          h1.add h2
        convert hsum using 1
        have hdouble : Real.cos (2 * Real.pi * t / s) = 2 * Real.cos (Real.pi * t / s) ^ 2 - 1 := by
          rw [show 2 * Real.pi * t / s = 2 * (Real.pi * t / s) by ring, Real.cos_two_mul]
        rw [hdouble]
        field_simp [hs.ne', Real.pi_pos.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const s)).pow 2).intervalIntegrable 0 s)]
      have h2pi : 2 * Real.pi * s / s = 2 * Real.pi := by field_simp [hs.ne']
      simp [F, h2pi, Real.sin_two_pi]
    rw [hftc]; ring
  have hg_L2 : ∫ x in Q, ‖g x‖ ^ 2 = Real.pi ^ 2 * s / 2 := by
    have hnorm : ∀ x : Vec3, ‖g x‖ ^ 2 = (Real.pi / s) ^ 2 * Real.sin (Real.pi * x 0 / s) ^ 2 := fun x => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [g, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        norm_zero, zero_pow two_ne_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hnorm]
    rw [hint_coord0 (fun t : ℝ => (Real.pi / s) ^ 2 * Real.sin (Real.pi * t / s) ^ 2)
      (continuous_const.mul ((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const s)).pow 2)), smul_eq_mul,
      intervalIntegral.integral_const_mul]
    have hftc : ∫ t in (0 : ℝ)..s, Real.sin (Real.pi * t / s) ^ 2 = s / 2 := by
      let F : ℝ → ℝ := fun t => t / 2 - (s / (4 * Real.pi)) * Real.sin (2 * Real.pi * t / s)
      have hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt F (Real.sin (Real.pi * t / s) ^ 2) t := fun t _ => by
        have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
        have ha : HasDerivAt (fun r : ℝ => 2 * Real.pi * r / s) (2 * Real.pi / s) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const s
        have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * t / s)).comp t ha).const_mul (s / (4 * Real.pi))
        have hsub : HasDerivAt F (1 / 2 - s / (4 * Real.pi) * (Real.cos (2 * Real.pi * t / s) * (2 * Real.pi / s))) t :=
          h1.sub h2
        convert hsub using 1
        have hdouble : Real.cos (2 * Real.pi * t / s) = 1 - 2 * Real.sin (Real.pi * t / s) ^ 2 := by
          rw [show 2 * Real.pi * t / s = 2 * (Real.pi * t / s) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (Real.pi * t / s)]
        rw [hdouble]
        field_simp [hs.ne', Real.pi_pos.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const s)).pow 2).intervalIntegrable 0 s)]
      have h2pi : 2 * Real.pi * s / s = 2 * Real.pi := by field_simp [hs.ne']
      simp [F, h2pi, Real.sin_two_pi]
    rw [hftc]; field_simp [hs.ne']
  -- Hölder on `Q`: `√(∫_Q ‖u‖²) ≤ s * (∫_Q ‖u‖⁶)^{1/6}`!
  have hholder_L2_L6 : Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) ≤ s * (∫ x in Q, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ) := by
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
      (p := (3 : ℝ)) (q := (3 / 2 : ℝ))
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (f := fun x => ‖u x‖ₑ ^ (2 : ℝ)) (g := fun _ => (1 : ENNReal))
      (hwg.1.aestronglyMeasurable.enorm.pow_const (2 : ℝ)) aemeasurable_const
    have hL : ∫⁻ x in Q, ‖u x‖ₑ ^ (2 : ℝ) * 1 = ENNReal.ofReal (∫ x in Q, ‖u x‖ ^ 2) := by
      symm
      rw [ofReal_integral_eq_lintegral_ofReal hwg.1.norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      simp only [mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
    have hint6 : IntegrableOn (fun x => ‖u x‖ ^ 6) Q volume :=
      ((hu_cd.continuous.norm.pow 6).continuousOn.integrableOn_compact
        (isCompact_closedBox (fun _ => (0 : ℝ)) (fun _ => s))).mono_set (openBox_subset_closedBox _ _)
    have hR1 : (∫⁻ x in Q, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
        ENNReal.ofReal ((∫ x in Q, ‖u x‖ ^ 6) ^ (1 / 3 : ℝ)) := by
      have hp : ∀ x : Vec3, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) = ‖u x‖ₑ ^ (6 : ℝ) := fun x => by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hp]
      symm
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal hint6 (Eventually.of_forall fun _ => by positivity)]
      congr 1; refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
    have hR2 : (∫⁻ _x in Q, (1 : ENNReal) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) = ENNReal.ofReal (s ^ 2) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply_univ]
      rw [show (1 : ℝ) / (3 / 2 : ℝ) = (2 / 3 : ℝ) by norm_num,
        volume_openOriginCube hs.le, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hs.le 3) (by norm_num),
        ← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le]
      norm_num
    change ∫⁻ x in Q, ‖u x‖ₑ ^ (2 : ℝ) * 1 ≤ _ at hholder
    rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hholder
    have hsq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hholder
    have hsqrt := Real.sqrt_le_sqrt hsq
    refine hsqrt.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, mul_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  -- Combine `hS u g hwg` with `hholder_L2_L6`, `hu_L2`, `hg_L2`!
  have hS_u := hS u g hwg
  change (∫ x in Q, ‖u x - ((s ^ 3)⁻¹ : ℝ) • ∫ y in Q, u y‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      S * Real.sqrt (∫ x in Q, ‖g x‖ ^ 2) at hS_u
  rw [hmean0, smul_zero] at hS_u
  simp only [sub_zero] at hS_u
  have hcomb : Real.sqrt (s ^ 3 / 2) ≤ s * (S * Real.sqrt (Real.pi ^ 2 * s / 2)) := by
    have h1 := hholder_L2_L6.trans (mul_le_mul_of_nonneg_left hS_u hs.le)
    rwa [hu_L2, hg_L2] at h1
  have hsqrt_rel : Real.sqrt (s ^ 3 / 2) = (s / Real.pi) * Real.sqrt (Real.pi ^ 2 * s / 2) := by
    have heq : s ^ 3 / 2 = (s / Real.pi) ^ 2 * (Real.pi ^ 2 * s / 2) := by field_simp [Real.pi_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hs.le Real.pi_pos.le)]
  rw [hsqrt_rel] at hcomb
  have hpos_fac : 0 < s * Real.sqrt (Real.pi ^ 2 * s / 2) :=
    mul_pos hs (Real.sqrt_pos.mpr (by positivity))
  have hcomb' : (1 / Real.pi) * (s * Real.sqrt (Real.pi ^ 2 * s / 2)) ≤
      S * (s * Real.sqrt (Real.pi ^ 2 * s / 2)) := by
    calc (1 / Real.pi) * (s * Real.sqrt (Real.pi ^ 2 * s / 2))
        = (s / Real.pi) * Real.sqrt (Real.pi ^ 2 * s / 2) := by ring
      _ ≤ s * (S * Real.sqrt (Real.pi ^ 2 * s / 2)) := hcomb
      _ = S * (s * Real.sqrt (Real.pi ^ 2 * s / 2)) := by ring
  exact le_of_mul_le_mul_right hcomb' hpos_fac

/-- **Full `L⁶` Sobolev Bound on Any 3D Open Cube `Q = openCube c s`** (without subtracting the mean):
`(∫ x in Q, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ cubeSobolevPoincareConst * √(∫ x in Q, ‖g x‖ ^ 2) + s⁻¹ * √(∫ x in Q, ‖u x‖ ^ 2)`. -/
theorem L6_le_openCube {c : Vec3} {s : ℝ} (hs : 0 < s)
    {u : Vec3 → ℂ} {g : Vec3 → Vec3C} (h : HasWeakGradOn (openCube c s) u g) :
    (∫ x in openCube c s, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      cubeSobolevPoincareConst * Real.sqrt (∫ x in openCube c s, ‖g x‖ ^ 2) +
      s⁻¹ * Real.sqrt (∫ x in openCube c s, ‖u x‖ ^ 2) := by
  let Q : Set Vec3 := openCube c s
  let uMean : ℂ := ((s ^ 3)⁻¹ : ℝ) • ∫ x in Q, u x
  obtain ⟨h6_u, hsp⟩ := sobolev_poincare_openCube hs h
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  have htri := eLpNorm_add_le (f := fun x => u x - uMean) (g := fun _ => uMean)
    (μ := volume.restrict Q) (by norm_num : (1 : ENNReal) ≤ 6)
  have heq_u : (fun x : Vec3 => u x - uMean) + (fun _ => uMean) = u := by ext x; simp
  rw [heq_u] at htri
  have hL_u : eLpNorm u 6 (volume.restrict Q) = ENNReal.ofReal ((∫ x in Q, ‖u x‖ ^ 6) ^ (1 / 6 : ℝ)) := by
    simpa using eLpNorm_nat_eq_ofReal_rpow (n := 6) (by norm_num) h6_u
  have hL_v : eLpNorm (fun x => u x - uMean) 6 (volume.restrict Q) =
      ENNReal.ofReal ((∫ x in Q, ‖u x - uMean‖ ^ 6) ^ (1 / 6 : ℝ)) := by
    change eLpNorm (u - fun _ => uMean) 6 (volume.restrict Q) = _
    simpa using eLpNorm_nat_eq_ofReal_rpow (n := 6) (by norm_num) (h6_u.sub (memLp_const uMean))
  have hL_c : eLpNorm (fun _ : Vec3 => uMean) 6 (volume.restrict Q) = ENNReal.ofReal (‖uMean‖ * Real.sqrt s) := by
    have hμ_ne0 : volume.restrict Q ≠ 0 := by
      intro h0
      have h1 := congrArg (fun m : Measure Vec3 => m Set.univ) h0
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at h1
      have hvol : volume Q = ENNReal.ofReal (s ^ 3) := volume_openCube c hs.le
      rw [hvol] at h1
      exact (pow_pos hs 3).ne' (le_antisymm (ENNReal.ofReal_eq_zero.mp h1) (pow_nonneg hs.le 3))
    rw [eLpNorm_const _ (by norm_num) hμ_ne0]
    rw [Measure.restrict_apply_univ, show volume Q = ENNReal.ofReal (s ^ 3) from volume_openCube c hs.le,
      show (6 : ENNReal).toReal = (6 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hs.le 3) (by norm_num), ← Real.rpow_natCast s 3,
      ← Real.rpow_mul hs.le, show ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  -- Bound `‖uMean‖ * √s ≤ s⁻¹ * √(∫_Q ‖u‖²)` by Cauchy–Schwarz on `Q`!
  have hmean_le : ‖uMean‖ * Real.sqrt s ≤ s⁻¹ * Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
      (p := (2 : ℝ)) (q := (2 : ℝ))
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (f := fun x => ‖u x‖ₑ) (g := fun _ => (1 : ENNReal))
      h.1.aestronglyMeasurable.enorm aemeasurable_const
    have hL1 : IntegrableOn u Q volume := memLp_one_iff_integrable.mp (h.1.mono_exponent one_le_two)
    have h1 : ∫⁻ x in Q, ‖u x‖ₑ * 1 = ENNReal.ofReal (∫ x in Q, ‖u x‖) := by
      simp only [mul_one]
      exact (ofReal_integral_norm_eq_lintegral_enorm hL1).symm
    have h2 : (∫⁻ x in Q, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (∫ x in Q, ‖u x‖ ^ 2)) := by
      symm
      rw [Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal h.1.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1; refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
    have h3 : (∫⁻ _x in Q, (1 : ENNReal) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (s ^ 3)) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply_univ]
      rw [show volume Q = ENNReal.ofReal (s ^ 3) from volume_openCube c hs.le,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hs.le 3) (by norm_num), Real.sqrt_eq_rpow]
    change ∫⁻ x in Q, ‖u x‖ₑ * 1 ≤ _ at hcs
    rw [h1, h2, h3, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hcs
    have hint_le : ∫ x in Q, ‖u x‖ ≤ Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) * Real.sqrt (s ^ 3) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcs
    have hnorm_mean : ‖uMean‖ ≤ (s ^ 3)⁻¹ * (Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) * Real.sqrt (s ^ 3)) := by
      dsimp only [uMean]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le 3))]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm u).trans hint_le) (by positivity)
    calc ‖uMean‖ * Real.sqrt s
        ≤ ((s ^ 3)⁻¹ * (Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) * Real.sqrt (s ^ 3))) * Real.sqrt s :=
          mul_le_mul_of_nonneg_right hnorm_mean (Real.sqrt_nonneg s)
      _ = ((s ^ 3)⁻¹ * (Real.sqrt (s ^ 3) * Real.sqrt s)) * Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) := by ring
      _ = s⁻¹ * Real.sqrt (∫ x in Q, ‖u x‖ ^ 2) := by
          congr 1
          rw [← Real.sqrt_mul (pow_nonneg hs.le 3), show s ^ 3 * s = (s ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg s)]
          field_simp [hs.ne']
  rw [hL_u, hL_v, hL_c, ← ENNReal.ofReal_add (by positivity) (by positivity)] at htri
  have hreal_tri := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htri
  linarith

/-- **3D Cube `L⁴` Gagliardo–Nirenberg Interpolation**:
`∫ x in Q, ‖v x‖ ^ 4 ≤ √(∫ x in Q, ‖v x‖ ^ 2) * √(∫ x in Q, ‖v x‖ ^ 6)`
for any `v ∈ L⁶(Q)` (`Q = openCube c s`). -/
theorem L4_le_L2_L6_openCube {c : Vec3} {s : ℝ} (_hs : 0 < s) {v : Vec3 → ℂ}
    (hv6 : MemLp v 6 (volume.restrict (openCube c s))) :
    ∫ x in openCube c s, ‖v x‖ ^ 4 ≤
      Real.sqrt (∫ x in openCube c s, ‖v x‖ ^ 2) * Real.sqrt (∫ x in openCube c s, ‖v x‖ ^ 6) := by
  let Q : Set Vec3 := openCube c s
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  have hv2 : MemLp v 2 (volume.restrict Q) := hv6.mono_exponent (by norm_num)
  have hv4 : MemLp v 4 (volume.restrict Q) := hv6.mono_exponent (by norm_num)
  have hint4 : IntegrableOn (fun x => ‖v x‖ ^ 4) Q volume :=
    integrable_norm_pow_of_memLp (by norm_num) hv4
  have hint6 : IntegrableOn (fun x => ‖v x‖ ^ 6) Q volume :=
    integrable_norm_pow_of_memLp (by norm_num) hv6
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => ‖v x‖ₑ) (g := fun x => ‖v x‖ₑ ^ (3 : ℝ))
    hv6.aestronglyMeasurable.enorm (hv6.aestronglyMeasurable.enorm.pow_const (3 : ℝ))
  have hL : ∫⁻ x in Q, ‖v x‖ₑ * ‖v x‖ₑ ^ (3 : ℝ) = ENNReal.ofReal (∫ x in Q, ‖v x‖ ^ 4) := by
    symm
    rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
    congr 1; norm_cast
  have hR1 : (∫⁻ x in Q, ‖v x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (∫ x in Q, ‖v x‖ ^ 2)) := by
    symm
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hv2.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
  have hR2 : (∫⁻ x in Q, (‖v x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∫ x in Q, ‖v x‖ ^ 6)) := by
    have hp : ∀ x : Vec3, (‖v x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ) = ‖v x‖ₑ ^ (6 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hp]
    symm
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hint6 (Eventually.of_forall fun _ => by positivity)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
  change ∫⁻ x in Q, ‖v x‖ₑ * ‖v x‖ₑ ^ (3 : ℝ) ≤ _ at hcs
  rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hcs
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcs

end PauliFierzUV.Foundations.Analysis
