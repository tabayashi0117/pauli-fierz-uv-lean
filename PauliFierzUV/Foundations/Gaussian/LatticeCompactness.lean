import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PauliFierzUV.Foundations.Gaussian.LatticePF

/-!
# Uniform Pull-Through Estimates and Strong Compactness of Lattice Ground States

This module establishes the uniform lattice estimates and strong compactness in continuum Fock
space for the finite-mode momentum-lattice Pauli–Fierz ground states constructed in
`PauliFierzUV.Foundations.Gaussian.LatticePF`:

1. **Lattice cube geometry & uniform Riemann-to-integral bounds**: half-open lattice momentum
   cubes `latCube L n`, exact measure `(latSpacing L) ^ 3`, pairwise disjointness, pointwise
   norm comparison `(1 / 8) ‖κ_L(n)‖ ≤ ‖k‖ ≤ 2 ‖κ_L(n)‖`, and uniform `p = 1, 2` Riemann
   sum bounds (IR balls and UV boundary shells) via 3D product integration.
2. **Uniform energy bound & exact momentum shift**: uniform vacuum energy upper bound
   `infSpectrum (H_L(0)) ≤ C_E(Λ, m, e)`, shared operator domain `D(H_L(P)) = D(H_L(0))`,
   and the exact quadratic shift formula for `H_L(P)`.
3. **Exact lattice pull-through formula**: algebraic pull-through commutator on `finiteParticle`
   (using exact lattice Coulomb gauge) and its rigorous ground-state identity
   `a(φ) ψ_L = (e / m) ∑_μ ⟪φ, u_{L,μ}⟫ R_L(κ) (π_{1,μ}(0) ψ_L)`.
4. **Sum rule, shift inequality, uniform resolvent bounds, and Lipschitz estimate**:
   Hellmann–Feynman `Re ⟪ψ_L, π_{1,μ}(0) ψ_L⟫ = 0`, 6-line lattice sum rule, the shift
   inequality `H_L(0) - E_L ≤ (1 + ‖κ‖ / (2 m)) (H_L(-κ) - E_L + ‖κ‖)` via
   `lat_diamagnetic_inequality`, uniform `L`-independent bounds on `R_L(κ) (π_{1,μ}(0) ψ_L)`
   and `π_{1,ρ}(-κ) R_L(κ) (π_{1,μ}(0) ψ_L)`, and the exact resolvent-difference Lipschitz
   bound away from `0`.
5. **Isometric cube embedding & uniform Fock compactness**: isometric embedding
   `latEmbed : LatSpace Λ L →ₗᵢ[ℂ] L²(ℝ³; ℂ³)`, exact `dΓ(ι_L^* Q ι_L)` representation,
   uniform photon-number bound `⟨N_L⟩ ≤ C_N`, IR/UV-boundary tail decay, cell-average
   oscillation decay, finite-rank grid projection, and strong subsequence convergence
   `exists_latGroundState_strong_subseq`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Real

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.Gaussian

/-! ### Section 1: Lattice Cube Geometry and Uniform Riemann-to-Integral Bounds -/

section LatticeCubeGeometry

/-- Half-open momentum lattice cube `Q_L(n) = ∏_μ [κ_L(n)_μ - δ_L / 2, κ_L(n)_μ + δ_L / 2)`
centered at `latMom L n` with side length `latSpacing L`. -/
def latCube (L : ℕ) (n : Fin 3 → ℤ) : Set Vec3 :=
  { k : Vec3 | ∀ μ : Fin 3,
      latMom L n μ - latSpacing L / 2 ≤ k μ ∧ k μ < latMom L n μ + latSpacing L / 2 }

lemma mem_latCube_iff {L : ℕ} {n : Fin 3 → ℤ} {k : Vec3} :
    k ∈ latCube L n ↔
      ∀ μ : Fin 3,
        latMom L n μ - latSpacing L / 2 ≤ k μ ∧ k μ < latMom L n μ + latSpacing L / 2 :=
  Iff.rfl

lemma latCube_eq_preimage_pi (L : ℕ) (n : Fin 3 → ℤ) :
    latCube L n = (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹'
      Set.univ.pi (fun μ => Set.Ico (latMom L n μ - latSpacing L / 2)
        (latMom L n μ + latSpacing L / 2)) := by
  ext k
  simp [latCube, Set.mem_Ico]

lemma measurableSet_latCube (L : ℕ) (n : Fin 3 → ℤ) : MeasurableSet (latCube L n) := by
  rw [latCube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable

lemma volume_latCube {L : ℕ} (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    volume (latCube L n) = ENNReal.ofReal ((latSpacing L) ^ 3) := by
  rw [latCube_eq_preimage_pi]
  have hmeas : MeasurableSet (Set.univ.pi fun μ : Fin 3 =>
      Set.Ico (latMom L n μ - latSpacing L / 2) (latMom L n μ + latSpacing L / 2)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  have hterm : ∀ μ : Fin 3,
      volume (Set.Ico (latMom L n μ - latSpacing L / 2) (latMom L n μ + latSpacing L / 2)) =
        ENNReal.ofReal (latSpacing L) := fun μ => by
    rw [Real.volume_Ico]
    congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (latSpacing_pos hL).le]

lemma volume_latCube_toReal {L : ℕ} (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    (volume (latCube L n)).toReal = (latSpacing L) ^ 3 := by
  rw [volume_latCube hL n, ENNReal.toReal_ofReal (pow_nonneg (latSpacing_pos hL).le 3)]

lemma disjoint_latCube {L : ℕ} (hL : 1 ≤ L) {n₁ n₂ : Fin 3 → ℤ} (hne : n₁ ≠ n₂) :
    Disjoint (latCube L n₁) (latCube L n₂) := by
  rw [Set.disjoint_left]
  intro k hk₁ hk₂
  have hex : ∃ μ : Fin 3, n₁ μ ≠ n₂ μ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨μ, hμ⟩ := hex
  have h1 := hk₁ μ
  have h2 := hk₂ μ
  have hδ := latSpacing_pos hL
  have hdiff : latSpacing L ≤ |latMom L n₁ μ - latMom L n₂ μ| := by
    have hge1 : (1 : ℝ) ≤ |((n₁ μ - n₂ μ : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |n₁ μ - n₂ μ| := Int.one_le_abs (sub_ne_zero.mpr hμ)
      exact_mod_cast this
    have heq : latMom L n₁ μ - latMom L n₂ μ = latSpacing L * ((n₁ μ - n₂ μ : ℤ) : ℝ) := by
      simp [latMom_apply]; ring
    rw [heq, abs_mul, abs_of_pos hδ]
    nlinarith
  have hlt : |latMom L n₁ μ - latMom L n₂ μ| < latSpacing L := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

lemma latCube_exists_unique {L : ℕ} (hL : 1 ≤ L) (k : Vec3) :
    ∃! n : Fin 3 → ℤ, k ∈ latCube L n := by
  have hδ := latSpacing_pos hL
  let n₀ : Fin 3 → ℤ := fun μ => Int.floor (k μ / latSpacing L + 1 / 2)
  refine ⟨n₀, fun μ => ?_, fun n hn => ?_⟩
  · have hle : (n₀ μ : ℝ) ≤ k μ / latSpacing L + 1 / 2 := Int.floor_le _
    have hlt : k μ / latSpacing L + 1 / 2 < (n₀ μ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [latMom_apply]
    constructor
    · have h1 : ((n₀ μ : ℝ) - 1 / 2) * latSpacing L ≤ k μ := by
        have := mul_le_mul_of_nonneg_right (show (n₀ μ : ℝ) - 1 / 2 ≤ k μ / latSpacing L by linarith) hδ.le
        rwa [div_mul_cancel₀ _ hδ.ne'] at this
      linarith
    · have h2 : k μ < ((n₀ μ : ℝ) + 1 / 2) * latSpacing L := by
        have := mul_lt_mul_of_pos_right (show k μ / latSpacing L < (n₀ μ : ℝ) + 1 / 2 by linarith) hδ
        rwa [div_mul_cancel₀ _ hδ.ne'] at this
      linarith
  · by_contra hne
    exact Set.disjoint_left.mp (disjoint_latCube hL hne) hn (fun μ => by
      have hle : (n₀ μ : ℝ) ≤ k μ / latSpacing L + 1 / 2 := Int.floor_le _
      have hlt : k μ / latSpacing L + 1 / 2 < (n₀ μ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [latMom_apply]
      constructor
      · have h1 : ((n₀ μ : ℝ) - 1 / 2) * latSpacing L ≤ k μ := by
          have := mul_le_mul_of_nonneg_right (show (n₀ μ : ℝ) - 1 / 2 ≤ k μ / latSpacing L by linarith) hδ.le
          rwa [div_mul_cancel₀ _ hδ.ne'] at this
        linarith
      · have h2 : k μ < ((n₀ μ : ℝ) + 1 / 2) * latSpacing L := by
          have := mul_lt_mul_of_pos_right (show k μ / latSpacing L < (n₀ μ : ℝ) + 1 / 2 by linarith) hδ
          rwa [div_mul_cancel₀ _ hδ.ne'] at this
        linarith)

lemma norm_sub_latMom_le_of_mem_latCube {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} {k : Vec3}
    (hk : k ∈ latCube L n) :
    ‖k - latMom L n‖ ≤ (Real.sqrt 3 / 2) * latSpacing L := by
  have hδ := latSpacing_pos hL
  have hsq : ‖k - latMom L n‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * latSpacing L) ^ 2 := by
    rw [norm_sq_vec]
    have hcoord : ∀ μ : Fin 3, ((k - latMom L n) μ) ^ 2 ≤ (latSpacing L / 2) ^ 2 := fun μ => by
      have hμ := hk μ
      have habs : |k μ - latMom L n μ| ≤ latSpacing L / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : (k μ - latMom L n μ) ^ 2 ≤ (latSpacing L / 2) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
      simpa [PiLp.sub_apply] using h1
    calc ∑ μ : Fin 3, ((k - latMom L n) μ) ^ 2
        ≤ ∑ _μ : Fin 3, (latSpacing L / 2) ^ 2 := Finset.sum_le_sum fun μ _ => hcoord μ
      _ = 3 * (latSpacing L / 2) ^ 2 := by simp
      _ = ((Real.sqrt 3 / 2) * latSpacing L) ^ 2 := by
          simp only [mul_pow, div_pow]; rw [Real.sq_sqrt (by norm_num)]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma norm_sub_latMom_le_latSpacing {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} {k : Vec3}
    (hk : k ∈ latCube L n) :
    ‖k - latMom L n‖ ≤ latSpacing L := by
  have h1 := norm_sub_latMom_le_of_mem_latCube hL hk
  have hsqrt : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hδ := (latSpacing_pos hL).le
  nlinarith

lemma norm_latMom_comp_of_mem_latCube {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} (hn : n ≠ 0)
    {k : Vec3} (hk : k ∈ latCube L n) :
    (1 / 8) * ‖latMom L n‖ ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * ‖latMom L n‖ := by
  have hsub := norm_sub_latMom_le_of_mem_latCube hL hk
  have hδ_le := latSpacing_le_norm_latMom hL hn
  have hsqrt : Real.sqrt 3 / 2 ≤ 7 / 8 := by
    have : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsub_le : ‖k - latMom L n‖ ≤ (7 / 8) * ‖latMom L n‖ := by
    calc ‖k - latMom L n‖
        ≤ (Real.sqrt 3 / 2) * latSpacing L := hsub
      _ ≤ (7 / 8) * ‖latMom L n‖ :=
          mul_le_mul hsqrt hδ_le (latSpacing_pos hL).le (by norm_num)
  have htri1 : ‖latMom L n‖ - ‖k - latMom L n‖ ≤ ‖k‖ := by
    have := norm_sub_norm_le (latMom L n) k
    rw [norm_sub_rev] at this
    linarith
  have htri2 : ‖k‖ ≤ ‖latMom L n‖ + ‖k - latMom L n‖ := by
    have := norm_add_le (latMom L n) (k - latMom L n)
    simpa [add_sub_cancel] using this
  constructor <;> linarith

/-! #### 1D and 3D product-integral bounds for `‖k‖⁻¹` and `‖k‖⁻²` -/

lemma integrableOn_abs_rpow_Icc {p : ℝ} (hp : -1 < p) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Icc (-R) R) volume := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ p) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hIoc_pos : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioc 0 R) volume := by
    have hpos : IntegrableOn (fun t : ℝ => t ^ p) (Set.Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp h1
    refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hIoc_neg : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioc (-R) 0) volume := by
    have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ p) (Set.Ico (-R) 0) volume := by
      have hIco : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioo 0 R) volume :=
        hIoc_pos.mono_set Set.Ioo_subset_Ioc_self
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) R = Set.Ioo (-R) 0 := by
        ext t; simp [Set.mem_Ioo]
      have hneg_Ioo : IntegrableOn (fun t : ℝ => |-t| ^ p) (Set.Ioo (-R) 0) volume := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage measurableEquiv_neg_iff_meas).mpr hIco
      have hIoo_ae : (Set.Ioo (-R) 0 : Set ℝ) =ᵐ[volume] Set.Ico (-R) 0 :=
        Ioo_ae_eq_Ico
      exact hneg_Ioo.congr_set_ae hIoo_ae.symm
    have hcongr : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ico (-R) 0) volume :=
      hcomp.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Ico
    exact hcongr.congr_set_ae Ico_ae_eq_Ioc.symm
  have hunion : Set.Ioc (-R) R = Set.Ioc (-R) 0 ∪ Set.Ioc 0 R := by
    ext t; simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · intro ⟨h1, h2⟩
      by_cases ht : t ≤ 0
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr ⟨not_le.mp ht, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hIoc_all : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioc (-R) R) volume := by
    rw [hunion]
    exact hIoc_neg.union hIoc_pos
  exact hIoc_all.congr_set_ae Ioc_ae_eq_Icc.symm
where
  measurableEquiv_neg_iff_meas : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding

lemma setIntegral_abs_rpow_Icc {p : ℝ} (hp : -1 < p) {R : ℝ} (hR : 0 < R) :
    ∫ t in Set.Icc (-R) R, |t| ^ p = 2 * (R ^ (p + 1) / (p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hunion : Set.Ioc (-R) R = Set.Ioc (-R) 0 ∪ Set.Ioc 0 R := by
    ext t; simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · intro ⟨h1, h2⟩
      by_cases ht : t ≤ 0
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr ⟨not_le.mp ht, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ioc (-R) 0) (Set.Ioc 0 R) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1]
  have hint_all := integrableOn_abs_rpow_Icc hp hR
  have hint_pos : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioc 0 R) volume :=
    hint_all.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hint_neg : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioc (-R) 0) volume :=
    hint_all.mono_set (fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_neg hint_pos]
  have hpos_val : ∫ t in Set.Ioc 0 R, |t| ^ p = R ^ (p + 1) / (p + 1) := by
    have heq : ∫ t in Set.Ioc 0 R, |t| ^ p = ∫ t in Set.Ioc 0 R, t ^ p :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [abs_of_pos ht.1]
    rw [heq, ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl hp),
      Real.zero_rpow hp1.ne', sub_zero]
  have hneg_val : ∫ t in Set.Ioc (-R) 0, |t| ^ p = R ^ (p + 1) / (p + 1) := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) R = Set.Ioo (-R) 0 := by
      ext t; simp [Set.mem_Ioo]
    have h1 : ∫ t in Set.Ioo (-R) 0, |t| ^ p = ∫ t in Set.Ioo (-R) 0, |-t| ^ p :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [abs_neg]
    rw [h1, ← hpre, hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => |t| ^ p) (Set.Ioo 0 R), setIntegral_congr_set Ioo_ae_eq_Ioc, hpos_val]
  rw [hpos_val, hneg_val]; ring

/-- 3D product bound `∫_{[-R, R]³} ∏_μ |k_μ|^p dk = (2 R^{p+1} / (p+1))³` for `p > -1`. -/
lemma integrableOn_prod_abs_rpow_closedBox {p : ℝ} (hp : -1 < p) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun k : Vec3 => ∏ μ : Fin 3, |k μ| ^ p)
      (closedBox (fun _ => -R) (fun _ => R)) volume ∧
    ∫ k in closedBox (fun _ => -R) (fun _ => R), (∏ μ : Fin 3, |k μ| ^ p) =
      (2 * (R ^ (p + 1) / (p + 1))) ^ 3 := by
  let f1 : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun t => |t| ^ p)
  have hf1_int : Integrable f1 volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_abs_rpow_Icc hp hR)
  have hpi_int : Integrable (fun x : Fin 3 → ℝ => ∏ μ : Fin 3, f1 (x μ)) volume :=
    Integrable.fintype_prod (f := fun _ : Fin 3 => f1) fun _ => hf1_int
  have hpi_val : ∫ x : Fin 3 → ℝ, (∏ μ : Fin 3, f1 (x μ)) = (∫ t : ℝ, f1 t) ^ 3 := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow f1, Fintype.card_fin]
  have hf1_val : ∫ t : ℝ, f1 t = 2 * (R ^ (p + 1) / (p + 1)) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_abs_rpow_Icc hp hR]
  have hprod_ind : ∀ k : Vec3,
      Set.indicator (closedBox (fun _ => -R) (fun _ => R)) (fun k : Vec3 => ∏ μ : Fin 3, |k μ| ^ p) k =
        ∏ μ : Fin 3, f1 (vecMeasurableEquivPi 3 k μ) := fun k => by
    by_cases hk : k ∈ closedBox (fun _ => -R) (fun _ => R)
    · rw [Set.indicator_of_mem hk]
      refine Finset.prod_congr rfl fun μ _ => ?_
      exact (Set.indicator_of_mem (hk μ) (fun t : ℝ => |t| ^ p)).symm
    · rw [Set.indicator_of_notMem hk]
      have hex : ∃ μ : Fin 3, k μ ∉ Set.Icc (-R) R := by
        by_contra h; push Not at h; exact hk h
      obtain ⟨μ, hμ⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ μ) (Set.indicator_of_notMem hμ _)
  have hmp := measurePreserving_vecMeasurableEquivPi 3
  have hind_int : Integrable
      (Set.indicator (closedBox (fun _ => -R) (fun _ => R)) (fun k : Vec3 => ∏ μ : Fin 3, |k μ| ^ p))
      volume := by
    have hcomp : Integrable ((fun x : Fin 3 → ℝ => ∏ μ : Fin 3, f1 (x μ)) ∘ vecMeasurableEquivPi 3) volume :=
      hmp.integrable_comp_emb (vecMeasurableEquivPi 3).measurableEmbedding |>.mpr hpi_int
    exact hcomp.congr (Eventually.of_forall fun k => (hprod_ind k).symm)
  have hint_on : IntegrableOn (fun k : Vec3 => ∏ μ : Fin 3, |k μ| ^ p)
      (closedBox (fun _ => -R) (fun _ => R)) volume :=
    (integrable_indicator_iff (measurableSet_closedBox _ _)).mp hind_int
  refine ⟨hint_on, ?_⟩
  rw [← integral_indicator (measurableSet_closedBox _ _)]
  have heq : ∫ k : Vec3, Set.indicator (closedBox (fun _ => -R) (fun _ => R))
      (fun k : Vec3 => ∏ μ : Fin 3, |k μ| ^ p) k =
      ∫ k : Vec3, (fun x : Fin 3 → ℝ => ∏ μ : Fin 3, f1 (x μ)) (vecMeasurableEquivPi 3 k) :=
    integral_congr_ae (Eventually.of_forall hprod_ind)
  rw [heq, hmp.integral_comp (vecMeasurableEquivPi 3).measurableEmbedding
    (fun x : Fin 3 → ℝ => ∏ μ : Fin 3, f1 (x μ)), hpi_val, hf1_val]

lemma inv_norm_le_prod_abs_rpow (k : Vec3) (hk : ∀ μ : Fin 3, k μ ≠ 0) :
    ‖k‖⁻¹ ≤ ∏ μ : Fin 3, |k μ| ^ (-(1 / 3 : ℝ)) := by
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr fun h => hk 0 (by simp [h])
  have hprod_le : (∏ μ : Fin 3, |k μ|) ≤ ‖k‖ ^ 3 := by
    have hcoord : ∀ μ : Fin 3, |k μ| ≤ ‖k‖ := fun μ => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k μ
    rw [Fin.prod_univ_three, pow_succ, pow_two]
    exact mul_le_mul
      (mul_le_mul (hcoord 0) (hcoord 1) (abs_nonneg _) (norm_nonneg _))
      (hcoord 2) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hprod_pos : 0 < ∏ μ : Fin 3, |k μ| :=
    Finset.prod_pos fun μ _ => abs_pos.mpr (hk μ)
  have hrpow : (∏ μ : Fin 3, |k μ|) ^ (1 / 3 : ℝ) ≤ ‖k‖ := by
    calc (∏ μ : Fin 3, |k μ|) ^ (1 / 3 : ℝ)
        ≤ (‖k‖ ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hprod_pos.le hprod_le (by norm_num)
      _ = ‖k‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
  have hprod_eq : ∏ μ : Fin 3, |k μ| ^ (-(1 / 3 : ℝ)) = ((∏ μ : Fin 3, |k μ|) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hprod_pos.le, ← Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _)]
  rw [hprod_eq]
  exact inv_anti₀ (Real.rpow_pos_of_pos hprod_pos _) hrpow

lemma inv_norm_sq_le_prod_abs_rpow (k : Vec3) (hk : ∀ μ : Fin 3, k μ ≠ 0) :
    (‖k‖ ^ 2)⁻¹ ≤ ∏ μ : Fin 3, |k μ| ^ (-(2 / 3 : ℝ)) := by
  have h1 := inv_norm_le_prod_abs_rpow k hk
  have hsq : (‖k‖⁻¹) ^ 2 ≤ (∏ μ : Fin 3, |k μ| ^ (-(1 / 3 : ℝ))) ^ 2 :=
    (sq_le_sq₀ (inv_nonneg.mpr (norm_nonneg k))
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)).mpr h1
  rw [inv_pow] at hsq
  refine hsq.trans (le_of_eq ?_)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

lemma ae_forall_coord_ne_zero : ∀ᵐ k : Vec3 ∂volume, ∀ μ : Fin 3, k μ ≠ 0 := by
  rw [ae_all_iff]
  intro μ
  have hzero : volume {k : Vec3 | k μ = 0} = 0 := by
    have hpre : {k : Vec3 | k μ = 0} = (vecMeasurableEquivPi 3) ⁻¹' {x : Fin 3 → ℝ | x μ = 0} := rfl
    rw [hpre, (measurePreserving_vecMeasurableEquivPi 3).measure_preimage
      ((isClosed_eq (continuous_apply μ) continuous_const).measurableSet.nullMeasurableSet)]
    have hset : {x : Fin 3 → ℝ | x μ = 0} =
        Set.univ.pi (fun ν : Fin 3 => if ν = μ then ({0} : Set ℝ) else Set.univ) := by
      ext x; simp
    rw [hset, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ μ) (by simp)
  exact measure_mono_null (fun k hk => by simpa using hk) hzero

lemma integrableOn_inv_norm_closedBox {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun k : Vec3 => ‖k‖⁻¹) (closedBox (fun _ => -R) (fun _ => R)) volume ∧
    ∫ k : Vec3 in closedBox (fun _ => -R) (fun _ => R), ‖k‖⁻¹ ≤ 27 * R ^ 2 := by
  have ⟨hprod_int, hprod_val⟩ := integrableOn_prod_abs_rpow_closedBox (p := -(1 / 3 : ℝ)) (by norm_num) hR
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => ‖k‖⁻¹)
      (volume.restrict (closedBox (fun _ => -R) (fun _ => R))) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  have hle_ae : ∀ᵐ k ∂(volume.restrict (closedBox (fun _ => -R) (fun _ => R))),
      ‖k‖⁻¹ ≤ ∏ μ : Fin 3, |k μ| ^ (-(1 / 3 : ℝ)) :=
    (ae_restrict_of_ae ae_forall_coord_ne_zero).mono fun k hk => inv_norm_le_prod_abs_rpow k hk
  have hint : IntegrableOn (fun k : Vec3 => ‖k‖⁻¹) (closedBox (fun _ => -R) (fun _ => R)) volume :=
    hprod_int.mono' hmeas (hle_ae.mono fun k hk => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]; exact hk)
  refine ⟨hint, ?_⟩
  calc ∫ k : Vec3 in closedBox (fun _ => -R) (fun _ => R), ‖k‖⁻¹
      ≤ ∫ k : Vec3 in closedBox (fun _ => -R) (fun _ => R), (∏ μ : Fin 3, |k μ| ^ (-(1 / 3 : ℝ))) :=
        integral_mono_ae hint hprod_int hle_ae
    _ = (2 * (R ^ (-(1 / 3 : ℝ) + 1) / (-(1 / 3 : ℝ) + 1))) ^ 3 := hprod_val
    _ = 27 * R ^ 2 := by
        have h1 : (-(1 / 3 : ℝ) + 1) = 2 / 3 := by norm_num
        rw [h1]
        have h2 : (2 * (R ^ (2 / 3 : ℝ) / (2 / 3))) ^ 3 = 27 * (R ^ (2 / 3 : ℝ)) ^ 3 := by ring
        rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
        norm_num

lemma integrableOn_inv_norm_sq_closedBox {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun k : Vec3 => (‖k‖ ^ 2)⁻¹) (closedBox (fun _ => -R) (fun _ => R)) volume ∧
    ∫ k : Vec3 in closedBox (fun _ => -R) (fun _ => R), (‖k‖ ^ 2)⁻¹ ≤ 216 * R := by
  have ⟨hprod_int, hprod_val⟩ := integrableOn_prod_abs_rpow_closedBox (p := -(2 / 3 : ℝ)) (by norm_num) hR
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => (‖k‖ ^ 2)⁻¹)
      (volume.restrict (closedBox (fun _ => -R) (fun _ => R))) :=
    ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  have hle_ae : ∀ᵐ k ∂(volume.restrict (closedBox (fun _ => -R) (fun _ => R))),
      (‖k‖ ^ 2)⁻¹ ≤ ∏ μ : Fin 3, |k μ| ^ (-(2 / 3 : ℝ)) :=
    (ae_restrict_of_ae ae_forall_coord_ne_zero).mono fun k hk => inv_norm_sq_le_prod_abs_rpow k hk
  have hint : IntegrableOn (fun k : Vec3 => (‖k‖ ^ 2)⁻¹) (closedBox (fun _ => -R) (fun _ => R)) volume :=
    hprod_int.mono' hmeas (hle_ae.mono fun k hk => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖k‖))]; exact hk)
  refine ⟨hint, ?_⟩
  calc ∫ k : Vec3 in closedBox (fun _ => -R) (fun _ => R), (‖k‖ ^ 2)⁻¹
      ≤ ∫ k : Vec3 in closedBox (fun _ => -R) (fun _ => R), (∏ μ : Fin 3, |k μ| ^ (-(2 / 3 : ℝ))) :=
        integral_mono_ae hint hprod_int hle_ae
    _ = (2 * (R ^ (-(2 / 3 : ℝ) + 1) / (-(2 / 3 : ℝ) + 1))) ^ 3 := hprod_val
    _ = 216 * R := by
        have h1 : (-(2 / 3 : ℝ) + 1) = 1 / 3 := by norm_num
        rw [h1]
        have h2 : (2 * (R ^ (1 / 3 : ℝ) / (1 / 3))) ^ 3 = 216 * (R ^ (1 / 3 : ℝ)) ^ 3 := by ring
        rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
        norm_num

/-- Uniform lattice Riemann-sum bound for `∑_{n ∈ S} δ³ ‖κ_L(n)‖⁻¹` inside ball `‖κ_L(n)‖ ≤ R`. -/
theorem latSum_inv_norm_le {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ n ∈ S, n ≠ 0) {R : ℝ} (hR : 0 ≤ R) (hR_le : ∀ n ∈ S, ‖latMom L n‖ ≤ R) :
    ∑ n ∈ S, (latSpacing L) ^ 3 * ‖latMom L n‖⁻¹ ≤ 54 * (R + latSpacing L) ^ 2 := by
  have hδ := latSpacing_pos hL
  set R' : ℝ := R + latSpacing L
  have hR' : 0 < R' := by positivity
  have ⟨hint_box, hval_box⟩ := integrableOn_inv_norm_closedBox hR'
  have hsub : ∀ n ∈ S, latCube L n ⊆ closedBox (fun _ => -R') (fun _ => R') := fun n hn k hk μ => by
    have hk_norm : ‖k‖ ≤ R' := by
      have htri : ‖k‖ ≤ ‖latMom L n‖ + ‖k - latMom L n‖ := by
        have := norm_add_le (latMom L n) (k - latMom L n)
        simpa [add_sub_cancel] using this
      linarith [hR_le n hn, norm_sub_latMom_le_latSpacing hL hk]
    have habs : |k μ| ≤ R' := by
      calc |k μ| = ‖k μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖k‖ := PiLp.norm_apply_le k μ
        _ ≤ R' := hk_norm
    exact abs_le.mp habs
  have hterm : ∀ n ∈ S,
      (latSpacing L) ^ 3 * ‖latMom L n‖⁻¹ ≤ 2 * ∫ k in latCube L n, ‖k‖⁻¹ := fun n hn => by
    have hvol : (volume (latCube L n)).toReal = (latSpacing L) ^ 3 := volume_latCube_toReal hL n
    have hconst : ∫ _k in latCube L n, ‖latMom L n‖⁻¹ = (latSpacing L) ^ 3 * ‖latMom L n‖⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
    rw [← hconst, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [volume_latCube hL n]; exact ENNReal.ofReal_ne_top))
      ((hint_box.mono_set (hsub n hn)).const_mul 2)
      (measurableSet_latCube L n) fun k hk => ?_
    have ⟨hlo, hhi⟩ := norm_latMom_comp_of_mem_latCube hL (hS n hn) hk
    have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le (mul_pos (by norm_num) (norm_latMom_pos hL (hS n hn))) hlo
    have hinv : ‖latMom L n‖⁻¹ ≤ 2 * ‖k‖⁻¹ := by
      rw [inv_le_comm₀ (norm_latMom_pos hL (hS n hn)) (by positivity)]
      rw [mul_inv, inv_inv]
      linarith
    exact hinv
  have hdisj : (S : Set (Fin 3 → ℤ)).PairwiseDisjoint (latCube L) := fun a _ b _ hab =>
    disjoint_latCube hL hab
  have hunion_sub : (⋃ n ∈ S, latCube L n) ⊆ closedBox (fun _ => -R') (fun _ => R') :=
    Set.iUnion₂_subset hsub
  calc ∑ n ∈ S, (latSpacing L) ^ 3 * ‖latMom L n‖⁻¹
      ≤ ∑ n ∈ S, 2 * ∫ k in latCube L n, ‖k‖⁻¹ := Finset.sum_le_sum hterm
    _ = 2 * ∑ n ∈ S, ∫ k in latCube L n, ‖k‖⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫ k in ⋃ n ∈ S, latCube L n, ‖k‖⁻¹ := by
        rw [integral_biUnion_finset S (fun n _ => measurableSet_latCube L n) hdisj
          (fun n hn => hint_box.mono_set (hsub n hn))]
    _ ≤ 2 * ∫ k in closedBox (fun _ => -R') (fun _ => R'), ‖k‖⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact setIntegral_mono_set hint_box
          (Eventually.of_forall fun k => inv_nonneg.mpr (norm_nonneg k)) hunion_sub.eventuallyLE
    _ ≤ 2 * (27 * R' ^ 2) := mul_le_mul_of_nonneg_left hval_box (by norm_num)
    _ = 54 * (R + latSpacing L) ^ 2 := by ring

/-- Uniform lattice Riemann-sum bound for `∑_{n ∈ S} δ³ ‖κ_L(n)‖⁻²` inside ball `‖κ_L(n)‖ ≤ R`. -/
theorem latSum_inv_norm_sq_le {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ n ∈ S, n ≠ 0) {R : ℝ} (hR : 0 ≤ R) (hR_le : ∀ n ∈ S, ‖latMom L n‖ ≤ R) :
    ∑ n ∈ S, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ ≤ 864 * (R + latSpacing L) := by
  have hδ := latSpacing_pos hL
  set R' : ℝ := R + latSpacing L
  have hR' : 0 < R' := by positivity
  have ⟨hint_box, hval_box⟩ := integrableOn_inv_norm_sq_closedBox hR'
  have hsub : ∀ n ∈ S, latCube L n ⊆ closedBox (fun _ => -R') (fun _ => R') := fun n hn k hk μ => by
    have hk_norm : ‖k‖ ≤ R' := by
      have htri : ‖k‖ ≤ ‖latMom L n‖ + ‖k - latMom L n‖ := by
        have := norm_add_le (latMom L n) (k - latMom L n)
        simpa [add_sub_cancel] using this
      linarith [hR_le n hn, norm_sub_latMom_le_latSpacing hL hk]
    have habs : |k μ| ≤ R' := by
      calc |k μ| = ‖k μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖k‖ := PiLp.norm_apply_le k μ
        _ ≤ R' := hk_norm
    exact abs_le.mp habs
  have hterm : ∀ n ∈ S,
      (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ ≤ 4 * ∫ k in latCube L n, (‖k‖ ^ 2)⁻¹ := fun n hn => by
    have hvol : (volume (latCube L n)).toReal = (latSpacing L) ^ 3 := volume_latCube_toReal hL n
    have hconst : ∫ _k in latCube L n, (‖latMom L n‖ ^ 2)⁻¹ =
        (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
    rw [← hconst, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [volume_latCube hL n]; exact ENNReal.ofReal_ne_top))
      ((hint_box.mono_set (hsub n hn)).const_mul 4)
      (measurableSet_latCube L n) fun k hk => ?_
    have ⟨hlo, hhi⟩ := norm_latMom_comp_of_mem_latCube hL (hS n hn) hk
    have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le (mul_pos (by norm_num) (norm_latMom_pos hL (hS n hn))) hlo
    have hsq_le : ‖k‖ ^ 2 ≤ 4 * ‖latMom L n‖ ^ 2 := by
      have := (sq_le_sq₀ hk_pos.le (by positivity)).mpr hhi
      linarith [show (2 * ‖latMom L n‖) ^ 2 = 4 * ‖latMom L n‖ ^ 2 by ring]
    rw [inv_le_comm₀ (sq_pos_of_pos (norm_latMom_pos hL (hS n hn))) (by positivity)]
    rw [mul_inv, inv_inv]
    linarith
  have hdisj : (S : Set (Fin 3 → ℤ)).PairwiseDisjoint (latCube L) := fun a _ b _ hab =>
    disjoint_latCube hL hab
  have hunion_sub : (⋃ n ∈ S, latCube L n) ⊆ closedBox (fun _ => -R') (fun _ => R') :=
    Set.iUnion₂_subset hsub
  calc ∑ n ∈ S, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹
      ≤ ∑ n ∈ S, 4 * ∫ k in latCube L n, (‖k‖ ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = 4 * ∑ n ∈ S, ∫ k in latCube L n, (‖k‖ ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = 4 * ∫ k in ⋃ n ∈ S, latCube L n, (‖k‖ ^ 2)⁻¹ := by
        rw [integral_biUnion_finset S (fun n _ => measurableSet_latCube L n) hdisj
          (fun n hn => hint_box.mono_set (hsub n hn))]
    _ ≤ 4 * ∫ k in closedBox (fun _ => -R') (fun _ => R'), (‖k‖ ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact setIntegral_mono_set hint_box
          (Eventually.of_forall fun k => inv_nonneg.mpr (sq_nonneg ‖k‖)) hunion_sub.eventuallyLE
    _ ≤ 4 * (216 * R') := mul_le_mul_of_nonneg_left hval_box (by norm_num)
    _ = 864 * (R + latSpacing L) := by ring

/-- Uniform shell Riemann-sum bound for `∑_{n ∈ S} δ³ ‖κ_L(n)‖⁻²` on `r₁ ≤ ‖κ_L(n)‖ ≤ r₂`. -/
theorem latSum_shell_inv_norm_sq_le {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin 3 → ℤ))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr12 : r₁ ≤ r₂) (hδ_lt : latSpacing L < r₁)
    (hS_lo : ∀ n ∈ S, r₁ ≤ ‖latMom L n‖) (hS_hi : ∀ n ∈ S, ‖latMom L n‖ ≤ r₂) :
    ∑ n ∈ S, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ ≤
      (r₁ ^ 2)⁻¹ * (((r₂ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3)) := by
  have hδ := latSpacing_pos hL
  have hr₁_sub_pos : 0 < r₁ - latSpacing L := sub_pos.mpr hδ_lt
  have hsub : (⋃ n ∈ S, latCube L n) ⊆
      Metric.closedBall (0 : Vec3) (r₂ + latSpacing L) \
        Metric.ball (0 : Vec3) (r₁ - latSpacing L) := by
    refine Set.iUnion₂_subset fun n hn k hk => ?_
    have hdist := norm_sub_latMom_le_latSpacing hL hk
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖k‖ ≤ ‖latMom L n‖ + ‖k - latMom L n‖ := by
        have := norm_add_le (latMom L n) (k - latMom L n); simpa [add_sub_cancel] using this
      linarith [hS_hi n hn]
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have htri : ‖latMom L n‖ - ‖k - latMom L n‖ ≤ ‖k‖ := by
        have := norm_sub_norm_le (latMom L n) k; rw [norm_sub_rev] at this; linarith
      linarith [hS_lo n hn]
  have hdisj : (S : Set (Fin 3 → ℤ)).PairwiseDisjoint (latCube L) := fun a _ b _ hab =>
    disjoint_latCube hL hab
  have hvol_union : volume (⋃ n ∈ S, latCube L n) =
      ENNReal.ofReal (∑ n ∈ S, (latSpacing L) ^ 3) := by
    rw [measure_biUnion_finset hdisj (fun n _ => measurableSet_latCube L n),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hδ.le 3)]
    exact Finset.sum_congr rfl fun n _ => volume_latCube hL n
  have hball_sub : Metric.ball (0 : Vec3) (r₁ - latSpacing L) ⊆
      Metric.closedBall (0 : Vec3) (r₂ + latSpacing L) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hvol_shell :
      volume (Metric.closedBall (0 : Vec3) (r₂ + latSpacing L) \
        Metric.ball (0 : Vec3) (r₁ - latSpacing L)) =
      ENNReal.ofReal (((r₂ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3)) := by
    have hfin : volume (Metric.ball (0 : Vec3) (r₁ - latSpacing L)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_three]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [measure_sdiff hball_sub Metric.isOpen_ball.nullMeasurableSet hfin,
      EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three]
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hr₁_sub_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg (by linarith) 3),
      ← ENNReal.ofReal_mul (pow_nonneg hr₁_sub_pos.le 3),
      ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hr₁_sub_pos.le 3) (by positivity))]
    congr 1; ring
  have hvol_le : ∑ n ∈ S, (latSpacing L) ^ 3 ≤
      ((r₂ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3) := by
    have h1 : volume (⋃ n ∈ S, latCube L n) ≤
        volume (Metric.closedBall (0 : Vec3) (r₂ + latSpacing L) \
          Metric.ball (0 : Vec3) (r₁ - latSpacing L)) := measure_mono hsub
    rw [hvol_union, hvol_shell] at h1
    have hdiff_nn : 0 ≤ ((r₂ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3) := by
      have hlt : r₁ - latSpacing L ≤ r₂ + latSpacing L := by linarith
      have hpow : (r₁ - latSpacing L) ^ 3 ≤ (r₂ + latSpacing L) ^ 3 :=
        pow_le_pow_left₀ hr₁_sub_pos.le hlt 3
      exact mul_nonneg (sub_nonneg.mpr hpow) (by positivity)
    exact (ENNReal.ofReal_le_ofReal_iff hdiff_nn).mp h1
  calc ∑ n ∈ S, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹
      ≤ ∑ n ∈ S, (latSpacing L) ^ 3 * (r₁ ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ (sq_pos_of_pos hr₁)
          ((sq_le_sq₀ hr₁.le (norm_nonneg _)).mpr (hS_lo n hn))
    _ = (r₁ ^ 2)⁻¹ * ∑ n ∈ S, (latSpacing L) ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (r₁ ^ 2)⁻¹ * (((r₂ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3)) :=
        mul_le_mul_of_nonneg_left hvol_le (by positivity)

end LatticeCubeGeometry

/-! ### Section 2: Uniform Energy Bound, Shared Domain, and Exact Momentum Shift -/

section UniformEnergyAndShift

lemma latSpacing_le_two_pi {L : ℕ} (hL : 1 ≤ L) : latSpacing L ≤ 2 * Real.pi := by
  unfold latSpacing
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  exact div_le_self (by positivity) hL1

/-- Uniform `L`-independent bound on `∑_μ ‖u_{L,μ}‖²`. -/
theorem latCouplingVec_norm_sq_sum_le {Λ : ℝ} (hΛ : 0 < Λ) {L : ℕ} (hL : 1 ≤ L) :
    ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 3 * (54 * (Λ + 2 * Real.pi) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsum_eq : ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ 3 * ∑ n ∈ latModes Λ L, (latSpacing L) ^ 3 * ‖latMom L n‖⁻¹ := by
    simp_rw [latSpace_norm_sq]
    rw [Finset.sum_comm]
    have hsub : ∑ n : latModes Λ L, ∑ μ : Fin 3, ‖(latCouplingVec Λ L μ).ofLp n‖ ^ 2 =
        ∑ n ∈ latModes Λ L, (2 * Real.pi)⁻¹ ^ 3 * ((latSpacing L) ^ 3 * ‖latMom L n‖⁻¹) := by
      rw [← Finset.sum_attach (latModes Λ L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hn : n.1 ≠ 0 := ((mem_latModes_iff hL).mp n.2).1
      have hkn_pos : 0 < ‖latMom L n.1‖ := norm_latMom_pos hL hn
      have hterm : ∀ μ : Fin 3,
          ‖(latCouplingVec Λ L μ).ofLp n‖ ^ 2 =
            (2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3)⁻¹ *
              ‖transverseProj (latMom L n.1) (stdBasis μ)‖ ^ 2 := fun μ => by
        change ‖((((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ)))‖ ^ 2 = _
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), (vecToComplex 3).norm_map,
          mul_pow]
        have hpow : ((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ))) ^ 2 =
            (2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h1 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
          rw [h1, Real.rpow_neg_one]
        rw [hpow]
      simp_rw [hterm, ← Finset.mul_sum]
      have htr := sum_norm_sq_transverseProj_stdBasis (latMom_ne_zero hL hn)
      have h31 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
      rw [h31] at htr
      rw [htr]
      unfold latSpacing
      field_simp [hpi.ne', hLpos.ne', hkn_pos.ne']
    rw [hsub, ← Finset.mul_sum]
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hriem := latSum_inv_norm_le hL (latModes Λ L)
    (fun n hn => ((mem_latModes_iff hL).mp hn).1) hΛ.le
    (fun n hn => ((mem_latModes_iff hL).mp hn).2)
  have hsp := latSpacing_le_two_pi hL
  have hsq : (Λ + latSpacing L) ^ 2 ≤ (Λ + 2 * Real.pi) ^ 2 :=
    (sq_le_sq₀ (by linarith [latSpacing_pos hL]) (by linarith)).mpr (by linarith)
  linarith

/-- Uniform `L`-independent upper bound on `E_L(0) = infSpectrum (H_L(0))`, obtained by
evaluating `H_L(0)` on the Fock vacuum `vacuum (LatSpace Λ L)`. -/
theorem latFiberHam_infSpectrum_le_uniform {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) :
    infSpectrum (latFiberHam Λ hm e hL 0).toPMap ≤
      (e ^ 2 / (2 * m)) * ((2 * Real.pi)⁻¹ ^ 3 * (54 * (Λ + 2 * Real.pi) ^ 2)) := by
  set H := latFiberHam Λ hm e hL 0
  have hH0 := latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0
  have : Nontrivial (FockSpace (LatSpace Λ L)) := nontrivial_fockSpace
  have hvac_dom : vacuum (LatSpace Λ L) ∈ H.toPMap.domain :=
    (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 vacuum_mem_finiteParticle
  have hinf_le : infSpectrum H.toPMap ≤
      (⟪vacuum (LatSpace Λ L), H.toPMap ⟨vacuum (LatSpace Λ L), hvac_dom⟩⟫_ℂ).re := by
    have hsb := (isSemiboundedBelow_infSpectrum H.isSelfAdjoint ⟨0, hH0⟩).2
      ⟨vacuum (LatSpace Λ L), hvac_dom⟩
    simpa [norm_vacuum] using hsb
  have hvac_en :
      (⟪vacuum (LatSpace Λ L), H.toPMap ⟨vacuum (LatSpace Λ L), hvac_dom⟩⟫_ℂ).re =
        (e ^ 2 / (2 * m)) * ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖ ^ 2 := by
    rw [latFiberHam_re_inner_eq hΛ hm e hL 0 ⟨vacuum (LatSpace Λ L), hvac_dom⟩]
    have hHf0 : (latHf Λ L).toPMap
        ⟨vacuum (LatSpace Λ L), latFiberHam_domain_le_latHf Λ hm e hL 0 hvac_dom⟩ = 0 := by
      apply lp.ext; funext n
      dsimp only [latHf, latOmegaOp]
      rw [dGamma_ofCLM_apply]
      cases n with
      | zero =>
        change dGammaSectorBounded 0 (latOmegaCLM Λ L) (vacuum (LatSpace Λ L) 0) = 0
        rw [← (SymHilbert.toTensor 0).injective.eq_iff, toTensor_dGammaSectorBounded, map_zero]
        simp [TensorPowerHilbert.dGammaBounded]
      | succ k =>
        rw [vacuum_apply_succ, map_zero]; rfl
    have hPf0 : ∀ μ : Fin 3, (latPf Λ L μ).toPMap
        ⟨vacuum (LatSpace Λ L), latFiberHam_domain_le_latPf hΛ hm e hL 0 μ hvac_dom⟩ = 0 := fun μ => by
      apply lp.ext; funext n
      dsimp only [latPf, latMomOp]
      rw [dGamma_ofCLM_apply]
      cases n with
      | zero =>
        change dGammaSectorBounded 0 (latMomCLM Λ L μ) (vacuum (LatSpace Λ L) 0) = 0
        rw [← (SymHilbert.toTensor 0).injective.eq_iff, toTensor_dGammaSectorBounded, map_zero]
        simp [TensorPowerHilbert.dGammaBounded]
      | succ k =>
        rw [vacuum_apply_succ, map_zero]; rfl
    have hA_norm : ∀ μ : Fin 3,
        ‖fieldOp (latCouplingVec Λ L μ)
          ⟨vacuum (LatSpace Λ L), latFiberHam_domain_le_createDomain Λ hm e hL 0 _ hvac_dom⟩‖ ^ 2 =
          ‖latCouplingVec Λ L μ‖ ^ 2 := fun μ => by
      have h1 := inner_fieldOp_vacuum (latCouplingVec Λ L μ) (latCouplingVec Λ L μ)
      have hre := congrArg Complex.re h1
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
        ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
      exact hre
    rw [hHf0, inner_zero_right, Complex.zero_re, add_zero]
    have hterm : ∀ μ : Fin 3,
        ‖((0 : Fin 3 → ℝ) μ : ℂ) • vacuum (LatSpace Λ L) -
          (latPf Λ L μ).toPMap ⟨vacuum (LatSpace Λ L), latFiberHam_domain_le_latPf hΛ hm e hL 0 μ hvac_dom⟩ -
          (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
            ⟨vacuum (LatSpace Λ L), latFiberHam_domain_le_createDomain Λ hm e hL 0 _ hvac_dom⟩‖ ^ 2 =
          e ^ 2 * ‖latCouplingVec Λ L μ‖ ^ 2 := fun μ => by
      rw [hPf0 μ]
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, sub_zero, zero_sub, norm_neg,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hA_norm μ]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  calc infSpectrum H.toPMap
      ≤ (e ^ 2 / (2 * m)) * ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖ ^ 2 := by linarith
    _ ≤ (e ^ 2 / (2 * m)) * ((2 * Real.pi)⁻¹ ^ 3 * (54 * (Λ + 2 * Real.pi) ^ 2)) :=
        mul_le_mul_of_nonneg_left (latCouplingVec_norm_sq_sum_le hΛ hL) (by positivity)

/-- Uniform energy bound constant `C_E(Λ, m, e)` dominating `infSpectrum (H_L(0))` for all `L ≥ 1`. -/
def latEnergyBound (Λ m e : ℝ) : ℝ :=
  (e ^ 2 / (2 * m)) * ((2 * Real.pi)⁻¹ ^ 3 * (54 * (Λ + 2 * Real.pi) ^ 2))

lemma latEnergyBound_nonneg {Λ m : ℝ} (hm : 0 < m) (e : ℝ) : 0 ≤ latEnergyBound Λ m e := by
  unfold latEnergyBound; positivity

lemma latFiberHam_infSpectrum_le_latEnergyBound {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    infSpectrum (latFiberHam Λ hm e hL 0).toPMap ≤ latEnergyBound Λ m e :=
  latFiberHam_infSpectrum_le_uniform hΛ hm e hL

/-! #### Shared domain `D(H_L(P)) = D(H_L(0))` and exact momentum-shift identity -/

private lemma latFreeSector_diff_norm_le {Λ : ℝ} {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 1 ≤ L)
    (P Q : Fin 3 → ℝ) (n : ℕ) (u : SymHilbert n (LatSpace Λ L)) :
    ‖latFreeSector Λ m L P n u - latFreeSector Λ m L Q n u‖ ≤
      ((1 / m) * (∑ μ : Fin 3, |P μ - Q μ|) * Real.sqrt m) * ‖latFreeSector Λ m L Q n u‖ +
        ((1 / m) * (∑ μ : Fin 3, |P μ - Q μ|) * Real.sqrt m +
          (1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2) * ‖u‖ := by
  have hQ_pos : (1 / (2 * m)) * ∑ μ : Fin 3, ‖latPi0Sector Λ L Q μ n u‖ ^ 2 ≤
      (⟪u, latFreeSector Λ m L Q n u⟫_ℂ).re := by
    have hpi : ∀ μ : Fin 3,
        (⟪u, (latPi0Sector Λ L Q μ n) (latPi0Sector Λ L Q μ n u)⟫_ℂ).re =
          ‖latPi0Sector Λ L Q μ n u‖ ^ 2 := fun μ => by
      have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (latPi0Sector_isSelfAdjoint Λ L Q μ n) u (latPi0Sector Λ L Q μ n u)
      simp only [ContinuousLinearMap.coe_coe] at hsym
      rw [← hsym, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hHf_nn : 0 ≤ (⟪u, dGammaSectorBounded n (latOmegaCLM Λ L) u⟫_ℂ).re := by
      have h1 := latOmegaSector_re_inner_ge Λ hL n u
      exact le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (latSpacing_pos hL).le) (sq_nonneg _)) h1
    have hexp : (⟪u, latFreeSector Λ m L Q n u⟫_ℂ).re =
        (1 / (2 * m)) * ∑ μ : Fin 3, ‖latPi0Sector Λ L Q μ n u‖ ^ 2 +
          (⟪u, dGammaSectorBounded n (latOmegaCLM Λ L) u⟫_ℂ).re := by
      change (⟪u, ((1 / (2 * m) : ℝ) : ℂ) • (∑ μ : Fin 3,
          (latPi0Sector Λ L Q μ n) (latPi0Sector Λ L Q μ n u)) +
          dGammaSectorBounded n (latOmegaCLM Λ L) u⟫_ℂ).re = _
      rw [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul,
        inner_sum, Complex.re_sum]
      congr 1; congr 1; exact Finset.sum_congr rfl fun μ _ => hpi μ
    linarith
  have hpi_le : ∀ μ : Fin 3,
      ‖latPi0Sector Λ L Q μ n u‖ ≤ Real.sqrt m * (‖latFreeSector Λ m L Q n u‖ + ‖u‖) := fun μ => by
    have h1 : ‖latPi0Sector Λ L Q μ n u‖ ^ 2 ≤
        ∑ ν : Fin 3, ‖latPi0Sector Λ L Q ν n u‖ ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 3 => ‖latPi0Sector Λ L Q ν n u‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    have h2 : ‖latPi0Sector Λ L Q μ n u‖ ^ 2 ≤ 2 * m * (⟪u, latFreeSector Λ m L Q n u⟫_ℂ).re := by
      have hmul := mul_le_mul_of_nonneg_left hQ_pos (show 0 ≤ 2 * m by positivity)
      have hsimp : 2 * m * (1 / (2 * m) * ∑ ν : Fin 3, ‖latPi0Sector Λ L Q ν n u‖ ^ 2) =
          ∑ ν : Fin 3, ‖latPi0Sector Λ L Q ν n u‖ ^ 2 := by field_simp [hm.ne']
      linarith
    have hcs : (⟪u, latFreeSector Λ m L Q n u⟫_ℂ).re ≤ ‖u‖ * ‖latFreeSector Λ m L Q n u‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2ab : 2 * ‖u‖ * ‖latFreeSector Λ m L Q n u‖ ≤ (‖latFreeSector Λ m L Q n u‖ + ‖u‖) ^ 2 := by
      nlinarith [sq_nonneg (‖latFreeSector Λ m L Q n u‖ - ‖u‖)]
    have hsq : ‖latPi0Sector Λ L Q μ n u‖ ^ 2 ≤
        (Real.sqrt m * (‖latFreeSector Λ m L Q n u‖ + ‖u‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm.le]
      nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * m by positivity)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  -- Exact difference: `latPi0Sector P μ = latPi0Sector Q μ + (P μ - Q μ) • id`.
  have hdiff_eq : latFreeSector Λ m L P n u - latFreeSector Λ m L Q n u =
      ((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, ((P μ - Q μ : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u +
        (((1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2 : ℝ) : ℂ) • u := by
    have hpi_diff : ∀ μ : Fin 3,
        (latPi0Sector Λ L P μ n) (latPi0Sector Λ L P μ n u) -
          (latPi0Sector Λ L Q μ n) (latPi0Sector Λ L Q μ n u) =
        ((2 * (P μ - Q μ) : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u +
          (((P μ - Q μ) ^ 2 : ℝ) : ℂ) • u := fun μ => by
      have hshift : ∀ w : SymHilbert n (LatSpace Λ L),
          latPi0Sector Λ L P μ n w =
            latPi0Sector Λ L Q μ n w + ((P μ - Q μ : ℝ) : ℂ) • w := fun w => by
        change ((P μ : ℂ) • w - dGammaSectorBounded n (latMomCLM Λ L μ) w) =
          ((Q μ : ℂ) • w - dGammaSectorBounded n (latMomCLM Λ L μ) w) + ((P μ - Q μ : ℝ) : ℂ) • w
        rw [Complex.ofReal_sub, sub_smul]; abel
      rw [hshift u, hshift, map_add, map_smul, smul_add, smul_smul]
      have h2c : ((2 * (P μ - Q μ) : ℝ) : ℂ) = ((P μ - Q μ : ℝ) : ℂ) + ((P μ - Q μ : ℝ) : ℂ) := by
        push_cast; ring
      have hsqc : (((P μ - Q μ) ^ 2 : ℝ) : ℂ) = ((P μ - Q μ : ℝ) : ℂ) * ((P μ - Q μ : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2c, hsqc, add_smul]
      abel
    change (((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
        (latPi0Sector Λ L P μ n) (latPi0Sector Λ L P μ n u) +
        dGammaSectorBounded n (latOmegaCLM Λ L) u) -
      (((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
        (latPi0Sector Λ L Q μ n) (latPi0Sector Λ L Q μ n u) +
        dGammaSectorBounded n (latOmegaCLM Λ L) u) = _
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hpi_diff, Finset.sum_add_distrib, smul_add]
    congr 1
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 2; field_simp [hm.ne']
    · rw [← Finset.sum_smul, smul_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [hdiff_eq]
  have h1 : ‖((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, ((P μ - Q μ : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u‖ ≤
      (1 / m) * (∑ μ : Fin 3, |P μ - Q μ|) * Real.sqrt m * (‖latFreeSector Λ m L Q n u‖ + ‖u‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / m) * ‖∑ μ : Fin 3, ((P μ - Q μ : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u‖
        ≤ (1 / m) * ∑ μ : Fin 3, ‖((P μ - Q μ : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (1 / m) * ∑ μ : Fin 3, |P μ - Q μ| * ‖latPi0Sector Λ L Q μ n u‖ := by
          congr 1; refine Finset.sum_congr rfl fun μ _ => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1 / m) * ∑ μ : Fin 3, |P μ - Q μ| * (Real.sqrt m * (‖latFreeSector Λ m L Q n u‖ + ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left (hpi_le μ) (abs_nonneg _))
            (by positivity)
      _ = (1 / m) * (∑ μ : Fin 3, |P μ - Q μ|) * Real.sqrt m * (‖latFreeSector Λ m L Q n u‖ + ‖u‖) := by
          rw [← Finset.sum_mul]; ring
  have h2 : ‖(((1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2 : ℝ) : ℂ) • u‖ =
      ((1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2) * ‖u‖ := by
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  calc ‖((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, ((P μ - Q μ : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u +
          (((1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2 : ℝ) : ℂ) • u‖
      ≤ ‖((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, ((P μ - Q μ : ℝ) : ℂ) • latPi0Sector Λ L Q μ n u‖ +
          ‖(((1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2 : ℝ) : ℂ) • u‖ := norm_add_le _ _
    _ ≤ (1 / m) * (∑ μ : Fin 3, |P μ - Q μ|) * Real.sqrt m * (‖latFreeSector Λ m L Q n u‖ + ‖u‖) +
          ((1 / (2 * m)) * ∑ μ : Fin 3, (P μ - Q μ) ^ 2) * ‖u‖ := by linarith
    _ = _ := by ring

/-- The operator domain `D(H_L(P))` is independent of the fiber momentum `P : Fin 3 → ℝ`. -/
theorem latFiberHam_domain_eq_zero (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFiberHam Λ hm e hL P).toPMap.domain = (latFiberHam Λ hm e hL 0).toPMap.domain := by
  rw [latFiberHam_domain, latFiberHam_domain]
  have hle : ∀ (Q₁ Q₂ : Fin 3 → ℝ),
      (latFreeHam Λ m L Q₂).toPMap.domain ≤ (latFreeHam Λ m L Q₁).toPMap.domain := fun Q₁ Q₂ ψ hψ => by
    change Summable fun n : ℕ => ‖latFreeSector Λ m L Q₁ n (ψ n)‖ ^ 2
    have hψ2 : Summable fun n : ℕ => ‖latFreeSector Λ m L Q₂ n (ψ n)‖ ^ 2 := hψ
    have hψ0 : Summable fun n : ℕ => ‖ψ n‖ ^ 2 :=
      ((lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
    set A : ℝ := 1 + (1 / m) * (∑ μ : Fin 3, |Q₁ μ - Q₂ μ|) * Real.sqrt m
    set B : ℝ := (1 / m) * (∑ μ : Fin 3, |Q₁ μ - Q₂ μ|) * Real.sqrt m +
      (1 / (2 * m)) * ∑ μ : Fin 3, (Q₁ μ - Q₂ μ) ^ 2
    have hdom : Summable fun n : ℕ =>
        2 * A ^ 2 * ‖latFreeSector Λ m L Q₂ n (ψ n)‖ ^ 2 + 2 * B ^ 2 * ‖ψ n‖ ^ 2 :=
      (hψ2.mul_left (2 * A ^ 2)).add (hψ0.mul_left (2 * B ^ 2))
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hdom
    have htri : ‖latFreeSector Λ m L Q₁ n (ψ n)‖ ≤
        A * ‖latFreeSector Λ m L Q₂ n (ψ n)‖ + B * ‖ψ n‖ := by
      have h1 := norm_add_le (latFreeSector Λ m L Q₂ n (ψ n))
        (latFreeSector Λ m L Q₁ n (ψ n) - latFreeSector Λ m L Q₂ n (ψ n))
      rw [add_sub_cancel] at h1
      have h2 := latFreeSector_diff_norm_le hm hL Q₁ Q₂ n (ψ n)
      dsimp only [A, B]
      linarith
    have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    have hsq2 : (A * ‖latFreeSector Λ m L Q₂ n (ψ n)‖ + B * ‖ψ n‖) ^ 2 ≤
        2 * A ^ 2 * ‖latFreeSector Λ m L Q₂ n (ψ n)‖ ^ 2 + 2 * B ^ 2 * ‖ψ n‖ ^ 2 := by
      nlinarith [sq_nonneg (A * ‖latFreeSector Λ m L Q₂ n (ψ n)‖ - B * ‖ψ n‖)]
    exact hsq1.trans hsq2
  exact le_antisymm (hle 0 P) (hle P 0)

lemma mem_latFiberHam_domain_of_zero {Λ : ℝ} {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) {ψ : FockSpace (LatSpace Λ L)}
    (hψ : ψ ∈ (latFiberHam Λ hm e hL 0).toPMap.domain) :
    ψ ∈ (latFiberHam Λ hm e hL P).toPMap.domain :=
  (latFiberHam_domain_eq_zero Λ hm e hL P).symm ▸ hψ

lemma latHf_re_inner_nonneg (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ψ : (latHf Λ L).toPMap.domain) :
    0 ≤ (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re := by
  have h := (dGamma_isSemiboundedBelow_zero (latOmegaOp Λ L)
    (latOmegaOp_isSemiboundedBelow_zero Λ hL)).2 ψ
  simpa [latHf] using h

/-- Lattice kinetic momentum (mass times velocity) `π_{1,μ}(P) ψ = (P_μ - P_{f,μ} - e A_μ) ψ`
defined on the shared domain `D(H_L(0))`. -/
def latVel {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) (μ : Fin 3) (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    FockSpace (LatSpace Λ L) :=
  (P μ : ℂ) • ψ.1 -
    (latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ψ.2⟩ -
    (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
      ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩

lemma latVel_apply_finiteParticle {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (μ : Fin 3) (ψ : finiteParticle (LatSpace Λ L)) :
    latVel hΛ hm e hL P μ ⟨ψ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψ.2⟩ =
      (latPi1Fin Λ e L P μ ψ).1 := by
  dsimp only [latVel]
  change (P μ : ℂ) • ψ.1 - (latPfFin Λ L μ ψ).1 - (e : ℂ) • (latFieldFin Λ L μ ψ).1 = _
  rfl

lemma latVel_shift {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P Q : Fin 3 → ℝ) (μ : Fin 3) (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    latVel hΛ hm e hL P μ ψ = latVel hΛ hm e hL Q μ ψ + ((P μ - Q μ : ℝ) : ℂ) • ψ.1 := by
  unfold latVel
  rw [Complex.ofReal_sub, sub_smul]
  abel

lemma latVel_tendsto_sectorCutoffCLM {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (μ : Fin 3)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    Tendsto (fun N : ℕ =>
        (latPi1Fin Λ e L P μ ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1)
      atTop (𝓝 (latVel hΛ hm e hL P μ ψ)) := by
  have hψ_Hf : ψ.1 ∈ (latHf Λ L).toPMap.domain := latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2
  have hHf_tend : Tendsto (fun N : ℕ =>
      (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩)) := by
    refine (sectorCutoffCLM_tendsto_self ((latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩)).congr fun N => ?_
    apply lp.ext; funext n
    rw [sectorCutoffCLM_apply_sector]
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply, dGamma_ofCLM_apply, sectorCutoffCLM_apply_sector]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have hPf_tend : Tendsto (fun N : ℕ =>
      (latPf Λ L μ).toPMap ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ψ.2⟩)) := by
    refine (sectorCutoffCLM_tendsto_self ((latPf Λ L μ).toPMap
      ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ψ.2⟩)).congr fun N => ?_
    apply lp.ext; funext n
    rw [sectorCutoffCLM_apply_sector]
    dsimp only [latPf, latMomOp]
    rw [dGamma_ofCLM_apply, dGamma_ofCLM_apply, sectorCutoffCLM_apply_sector]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have hA_tend : Tendsto (fun N : ℕ =>
      fieldOp (latCouplingVec Λ L μ)
        ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 (fieldOp (latCouplingVec Λ L μ)
        ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom_zero : Tendsto (fun N : ℕ =>
        Real.sqrt ((4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) *
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re +
          2 * ‖latCouplingVec Λ L μ‖ ^ 2 * ‖sectorCutoffCLM N ψ.1 - ψ.1‖ ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => sectorCutoffCLM N ψ.1 - ψ.1) atTop (𝓝 0) := by
        simpa using (sectorCutoffCLM_tendsto_self ψ.1).sub (tendsto_const_nhds (x := ψ.1))
      have h2 : Tendsto (fun N : ℕ =>
          (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩) atTop (𝓝 0) := by
        simpa using hHf_tend.sub (tendsto_const_nhds (x := (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩))
      have hin : Tendsto (fun N : ℕ =>
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re) atTop (𝓝 0) := by
        have hcomp := (Complex.continuous_re.tendsto (⟪(0 : FockSpace (LatSpace Λ L)), 0⟫_ℂ)).comp
          (h1.inner h2)
        simpa [Function.comp_def] using hcomp
      have harg : Tendsto (fun N : ℕ =>
          (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) *
            (⟪sectorCutoffCLM N ψ.1 - ψ.1,
              (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
                finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
              (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re +
          2 * ‖latCouplingVec Λ L μ‖ ^ 2 * ‖sectorCutoffCLM N ψ.1 - ψ.1‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hin).add (tendsto_const_nhds.mul (h1.norm.pow 2))
      have hsqt := (Real.continuous_sqrt.tendsto 0).comp harg
      simpa [Function.comp_def] using hsqt
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hdom_zero
    let d : (latHf Λ L).toPMap.domain :=
      ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
      ⟨ψ.1, hψ_Hf⟩
    have hbd := norm_fieldOp_sq_le_latHf Λ hL (latCouplingVec Λ L μ) d
    have hd_A : fieldOp (latCouplingVec Λ L μ) ⟨d.1, latHf_domain_le_createDomain Λ hL _ d.2⟩ =
        fieldOp (latCouplingVec Λ L μ)
          ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        fieldOp (latCouplingVec Λ L μ)
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩ := by
      have hsub : (⟨d.1, latHf_domain_le_createDomain Λ hL _ d.2⟩ :
          (fieldOp (latCouplingVec Λ L μ)).domain) =
          ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩ := Subtype.ext rfl
      rw [hsub, (fieldOp (latCouplingVec Λ L μ)).map_sub]
    have hd_Hf : (latHf Λ L).toPMap d =
        (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩ := (latHf Λ L).toPMap.map_sub _ _
    rw [hd_A, hd_Hf] at hbd
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hbd)).mpr hbd
  have hcomb := (((sectorCutoffCLM_tendsto_self ψ.1).const_smul (P μ : ℂ)).sub hPf_tend).sub
    (hA_tend.const_smul (e : ℂ))
  refine hcomb.congr fun N => ?_
  exact latVel_apply_finiteParticle hΛ hm e hL P μ
    ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩

lemma latVel_sym {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) (μ : Fin 3) (φ ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    ⟪latVel hΛ hm e hL P μ φ, ψ.1⟫_ℂ = ⟪φ.1, latVel hΛ hm e hL P μ ψ⟫_ℂ := by
  have htL : Tendsto (fun N : ℕ =>
      ⟪(latPi1Fin Λ e L P μ ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩).1,
        sectorCutoffCLM N ψ.1⟫_ℂ) atTop (𝓝 ⟪latVel hΛ hm e hL P μ φ, ψ.1⟫_ℂ) :=
    (latVel_tendsto_sectorCutoffCLM hΛ hm e hL P μ φ).inner (sectorCutoffCLM_tendsto_self ψ.1)
  have htR : Tendsto (fun N : ℕ =>
      ⟪sectorCutoffCLM N φ.1,
        (latPi1Fin Λ e L P μ ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ)
      atTop (𝓝 ⟪φ.1, latVel hΛ hm e hL P μ ψ⟫_ℂ) :=
    (sectorCutoffCLM_tendsto_self φ.1).inner (latVel_tendsto_sectorCutoffCLM hΛ hm e hL P μ ψ)
  have htL' : Tendsto (fun N : ℕ =>
      ⟪sectorCutoffCLM N φ.1,
        (latPi1Fin Λ e L P μ ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ)
      atTop (𝓝 ⟪latVel hΛ hm e hL P μ φ, ψ.1⟫_ℂ) :=
    htL.congr fun N => latPi1Fin_sym Λ e L P μ
      ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩
      ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩
  exact tendsto_nhds_unique htL' htR

private lemma latFiberHam_apply_finiteParticle_shift (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (φ : finiteParticle (LatSpace Λ L)) :
    (latFiberHam Λ hm e hL P).toPMap
        ⟨φ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1 φ.2⟩ =
      (latFiberHam Λ hm e hL 0).toPMap
          ⟨φ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 φ.2⟩ +
        ((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, (P μ : ℂ) • (latPi1Fin Λ e L 0 μ φ).1 +
        (((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m) : ℝ) : ℂ) • φ.1 := by
  rw [latFiberHam_apply_finiteParticle Λ hm e hL P φ,
    latFiberHam_apply_finiteParticle Λ hm e hL 0 φ]
  have hshift : ∀ μ : Fin 3, ∀ w : finiteParticle (LatSpace Λ L),
      (latPi1Fin Λ e L P μ w).1 = (latPi1Fin Λ e L 0 μ w).1 + (P μ : ℂ) • w.1 := fun μ w => by
    change (((P μ : ℂ) • w.1 - (latPfFin Λ L μ w).1) - (e : ℂ) • (latFieldFin Λ L μ w).1) =
      (((0 : ℂ) • w.1 - (latPfFin Λ L μ w).1) - (e : ℂ) • (latFieldFin Λ L μ w).1) + (P μ : ℂ) • w.1
    rw [zero_smul]; abel
  have hsq : ∀ μ : Fin 3,
      (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ φ)).1 =
        (latPi1Fin Λ e L 0 μ (latPi1Fin Λ e L 0 μ φ)).1 +
          ((2 * P μ : ℝ) : ℂ) • (latPi1Fin Λ e L 0 μ φ).1 +
          (((P μ) ^ 2 : ℝ) : ℂ) • φ.1 := fun μ => by
    have harg : latPi1Fin Λ e L P μ φ = latPi1Fin Λ e L 0 μ φ + (P μ : ℂ) • φ :=
      Subtype.ext (hshift μ φ)
    rw [hshift μ (latPi1Fin Λ e L P μ φ), harg, map_add, map_smul]
    change (latPi1Fin Λ e L 0 μ (latPi1Fin Λ e L 0 μ φ)).1 +
        (P μ : ℂ) • (latPi1Fin Λ e L 0 μ φ).1 +
        (P μ : ℂ) • ((latPi1Fin Λ e L 0 μ φ).1 + (P μ : ℂ) • φ.1) = _
    rw [smul_add, smul_smul]
    have h2 : ((2 * P μ : ℝ) : ℂ) = (P μ : ℂ) + (P μ : ℂ) := by push_cast; ring
    have hsqc : (((P μ) ^ 2 : ℝ) : ℂ) = (P μ : ℂ) * (P μ : ℂ) := by push_cast; ring
    rw [h2, hsqc, add_smul]
    abel
  have hK_val : ∀ Q : Fin 3 → ℝ, (latK1Fin Λ m e L Q φ).1 =
      ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi1Fin Λ e L Q μ (latPi1Fin Λ e L Q μ φ)).1 :=
    fun Q => by
      dsimp only [latK1Fin]
      rw [LinearMap.smul_apply, Submodule.coe_smul, LinearMap.sum_apply,
        AddSubmonoidClass.coe_finsetSum]
      rfl
  have hK : (latK1Fin Λ m e L P φ).1 =
      (latK1Fin Λ m e L 0 φ).1 +
        ((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, (P μ : ℂ) • (latPi1Fin Λ e L 0 μ φ).1 +
        (((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m) : ℝ) : ℂ) • φ.1 := by
    rw [hK_val P, hK_val 0]
    simp_rw [hsq, Finset.sum_add_distrib, smul_add]
    congr 1
    · congr 1
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 2; field_simp [hm.ne']
    · rw [← Finset.sum_smul, smul_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
      congr 2; ring
  rw [hK]; abel

/-- Exact quadratic momentum-shift formula on `D(H_L(0))`:
`H_L(P) ψ = H_L(0) ψ + (1 / m) ∑_μ P_μ π_{1,μ}(0) ψ + ((∑_μ P_μ²) / (2 m)) ψ`. -/
theorem latFiberHam_apply_eq_zero_add {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    (latFiberHam Λ hm e hL P).toPMap
        ⟨ψ.1, mem_latFiberHam_domain_of_zero hm e hL P ψ.2⟩ =
      (latFiberHam Λ hm e hL 0).toPMap ψ +
        ((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, (P μ : ℂ) • latVel hΛ hm e hL 0 μ ψ +
        (((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m) : ℝ) : ℂ) • ψ.1 := by
  let seq : ℕ → FockSpace (LatSpace Λ L) := fun N =>
    (latFiberHam Λ hm e hL 0).toPMap
        ⟨sectorCutoffCLM N ψ.1,
          (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1
            (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ +
      ((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3,
        (P μ : ℂ) • (latPi1Fin Λ e L 0 μ
          ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1 +
      (((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m) : ℝ) : ℂ) • sectorCutoffCLM N ψ.1
  have htL : Tendsto seq atTop
      (𝓝 ((latFiberHam Λ hm e hL P).toPMap
        ⟨ψ.1, mem_latFiberHam_domain_of_zero hm e hL P ψ.2⟩)) :=
    (latFiberHam_tendsto_sectorCutoffCLM Λ hm e hL P
      ⟨ψ.1, mem_latFiberHam_domain_of_zero hm e hL P ψ.2⟩).congr fun N =>
      latFiberHam_apply_finiteParticle_shift Λ hm e hL P
        ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩
  have htR : Tendsto seq atTop
      (𝓝 ((latFiberHam Λ hm e hL 0).toPMap ψ +
        ((1 / m : ℝ) : ℂ) • ∑ μ : Fin 3, (P μ : ℂ) • latVel hΛ hm e hL 0 μ ψ +
        (((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m) : ℝ) : ℂ) • ψ.1)) := by
    refine ((latFiberHam_tendsto_sectorCutoffCLM Λ hm e hL 0 ψ).add
      ((tendsto_finsetSum Finset.univ fun μ _ =>
        (latVel_tendsto_sectorCutoffCLM hΛ hm e hL 0 μ ψ).const_smul (P μ : ℂ)).const_smul
        ((1 / m : ℝ) : ℂ))).add
      ((sectorCutoffCLM_tendsto_self ψ.1).const_smul
        (((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m) : ℝ) : ℂ))
  exact tendsto_nhds_unique htL htR

lemma latFiberHam_re_inner_shift {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    (⟪ψ.1, (latFiberHam Λ hm e hL P).toPMap
        ⟨ψ.1, mem_latFiberHam_domain_of_zero hm e hL P ψ.2⟩⟫_ℂ).re =
      (⟪ψ.1, (latFiberHam Λ hm e hL 0).toPMap ψ⟫_ℂ).re +
        (1 / m) * ∑ μ : Fin 3, P μ * (⟪ψ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re +
        ((∑ μ : Fin 3, (P μ) ^ 2) / (2 * m)) * ‖ψ.1‖ ^ 2 := by
  rw [latFiberHam_apply_eq_zero_add hΛ hm e hL P ψ,
    inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    inner_sum, Complex.re_sum]
  have hnorm : (⟪ψ.1, ψ.1⟫_ℂ).re = ‖ψ.1‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [hnorm]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun μ _ => by
    rw [inner_smul_right, Complex.re_ofReal_mul]

end UniformEnergyAndShift

/-! ### Section 3: Exact Lattice Pull-Through Formula -/

section LatticePullThrough

/-- Single-mode lattice 1-photon vector supported exclusively at mode `n` with fiber vector `w`. -/
def latModeVec (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (w : LatFiber L n.1) : LatSpace Λ L :=
  WithLp.toLp 2 fun k : latModes Λ L =>
    if h : k = n then h ▸ w else 0

@[simp]
lemma latModeVec_apply_same (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (w : LatFiber L n.1) :
    (latModeVec Λ L n w).ofLp n = w := by
  change (if h : n = n then h ▸ w else 0) = w
  simp

lemma latModeVec_apply_ne (Λ : ℝ) (L : ℕ) {n k : latModes Λ L} (hne : k ≠ n)
    (w : LatFiber L n.1) :
    (latModeVec Λ L n w).ofLp k = 0 := by
  change (if h : k = n then h ▸ w else 0) = 0
  simp [hne]

lemma latOmegaCLM_latModeVec (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (w : LatFiber L n.1) :
    latOmegaCLM Λ L (latModeVec Λ L n w) = (‖latMom L n.1‖ : ℂ) • latModeVec Λ L n w := by
  apply latSpace_ext; intro k μ
  by_cases hkn : k = n
  · subst hkn
    change (‖latMom L k.1‖ : ℂ) * ((latModeVec Λ L k w).ofLp k).1 μ =
      (‖latMom L k.1‖ : ℂ) * ((latModeVec Λ L k w).ofLp k).1 μ
    rfl
  · change (‖latMom L k.1‖ : ℂ) * ((latModeVec Λ L n w).ofLp k).1 μ =
      (‖latMom L n.1‖ : ℂ) * ((latModeVec Λ L n w).ofLp k).1 μ
    rw [latModeVec_apply_ne Λ L hkn w]
    change (‖latMom L k.1‖ : ℂ) * (0 : Vec3C) μ = (‖latMom L n.1‖ : ℂ) * (0 : Vec3C) μ
    simp

lemma latMomCLM_latModeVec (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (w : LatFiber L n.1) (μ : Fin 3) :
    latMomCLM Λ L μ (latModeVec Λ L n w) = (latMom L n.1 μ : ℂ) • latModeVec Λ L n w := by
  apply latSpace_ext; intro k ν
  by_cases hkn : k = n
  · subst hkn
    change (latMom L k.1 μ : ℂ) * ((latModeVec Λ L k w).ofLp k).1 ν =
      (latMom L k.1 μ : ℂ) * ((latModeVec Λ L k w).ofLp k).1 ν
    rfl
  · change (latMom L k.1 μ : ℂ) * ((latModeVec Λ L n w).ofLp k).1 ν =
      (latMom L n.1 μ : ℂ) * ((latModeVec Λ L n w).ofLp k).1 ν
    rw [latModeVec_apply_ne Λ L hkn w]
    change (latMom L k.1 μ : ℂ) * (0 : Vec3C) ν = (latMom L n.1 μ : ℂ) * (0 : Vec3C) ν
    simp

lemma inner_latModeVec_left (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (w : LatFiber L n.1)
    (ϕ : LatSpace Λ L) :
    ⟪latModeVec Λ L n w, ϕ⟫_ℂ = ⟪w, ϕ.ofLp n⟫_ℂ := by
  rw [latSpace_inner, Finset.sum_eq_single n]
  · rw [latModeVec_apply_same]
  · intro k _ hkn; rw [latModeVec_apply_ne Λ L hkn w, inner_zero_left]
  · intro h; exact (h (Finset.mem_univ n)).elim

lemma norm_latModeVec (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (w : LatFiber L n.1) :
    ‖latModeVec Λ L n w‖ = ‖w‖ := by
  have hsq : ‖latModeVec Λ L n w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [latSpace_norm_sq, Finset.sum_eq_single n]
    · rw [latModeVec_apply_same]
    · intro k _ hkn; rw [latModeVec_apply_ne Λ L hkn w, norm_zero, zero_pow two_ne_zero]
    · intro h; exact (h (Finset.mem_univ n)).elim
  nlinarith [norm_nonneg (latModeVec Λ L n w), norm_nonneg w]

lemma sum_latMom_mul_inner_latModeVec_latCouplingVec_eq_zero (Λ : ℝ) (L : ℕ)
    (n : latModes Λ L) (w : LatFiber L n.1) :
    ∑ μ : Fin 3, (latMom L n.1 μ : ℂ) * ⟪latModeVec Λ L n w, latCouplingVec Λ L μ⟫_ℂ = 0 := by
  have h1 : ∀ μ : Fin 3,
      (latMom L n.1 μ : ℂ) * ⟪latModeVec Λ L n w, latCouplingVec Λ L μ⟫_ℂ =
        ⟪latModeVec Λ L n w, latMomCLM Λ L μ (latCouplingVec Λ L μ)⟫_ℂ := fun μ => by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (latMomCLM_isSelfAdjoint Λ L μ) (latModeVec Λ L n w) (latCouplingVec Λ L μ)
    simp only [ContinuousLinearMap.coe_coe] at hsym
    rw [← hsym, latMomCLM_latModeVec, inner_smul_left, Complex.conj_ofReal]
  simp_rw [h1, ← inner_sum, latCouplingVec_coulomb, inner_zero_right]

/-- Commutativity of sector annihilation operators `[a_m(f), a_{m+1}(g)] = 0`. -/
private lemma annihilateSector_comm {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (m : ℕ) (f g : ℌ) (u : SymHilbert (m + 2) ℌ) :
    annihilateSector m f (annihilateSector (m + 1) g u) =
      annihilateSector m g (annihilateSector (m + 1) f u) := by
  refine ext_inner_left ℂ fun v => ?_
  rw [← inner_createSector_left, ← inner_createSector_left,
    ← inner_createSector_left, ← inner_createSector_left, createSector_comm m g f v]

/-- Commutativity `[a(f), a(g)] = 0` on `finiteParticle ℌ`. -/
private lemma annihilate_comm_finiteParticle {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (f g : ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticle ℌ) :
    annihilate f ⟨annihilate g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
        finiteParticle_le_createDomain f (annihilate_mem_finiteParticle g hψ)⟩ =
      annihilate g ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_createDomain g (annihilate_mem_finiteParticle f hψ)⟩ := by
  apply lp.ext; funext m
  rw [annihilate_apply, annihilate_apply, annihilate_apply, annihilate_apply]
  exact annihilateSector_comm m f g (ψ (m + 2))

/-- Commutator `[a(f), Φ(g)] = ⟪f, g⟫_ℂ • I` on `finiteParticle ℌ`. -/
private lemma annihilate_fieldOp_comm_finiteParticle {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (f g : ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticle ℌ) :
    annihilate f ⟨fieldOp g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
        finiteParticle_le_createDomain f (fieldOp_mem_finiteParticle g hψ)⟩ -
      fieldOp g ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_createDomain g (annihilate_mem_finiteParticle f hψ)⟩ =
      ⟪f, g⟫_ℂ • ψ := by
  have h1 : annihilate f ⟨fieldOp g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
      finiteParticle_le_createDomain f (fieldOp_mem_finiteParticle g hψ)⟩ =
      annihilate f ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
        finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩ +
      annihilate f ⟨annihilate g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
        finiteParticle_le_createDomain f (annihilate_mem_finiteParticle g hψ)⟩ := by
    have hadd : (⟨fieldOp g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
          finiteParticle_le_createDomain f (fieldOp_mem_finiteParticle g hψ)⟩ :
            (annihilate f).domain) =
        ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
          finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩ +
        ⟨annihilate g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
          finiteParticle_le_createDomain f (annihilate_mem_finiteParticle g hψ)⟩ :=
      Subtype.ext (fieldOp_apply g _)
    rw [hadd, (annihilate f).map_add]
  have h2 : fieldOp g ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_createDomain g (annihilate_mem_finiteParticle f hψ)⟩ =
      create g ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_createDomain g (annihilate_mem_finiteParticle f hψ)⟩ +
      annihilate g ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_createDomain g (annihilate_mem_finiteParticle f hψ)⟩ :=
    fieldOp_apply g _
  rw [h1, h2, annihilate_comm_finiteParticle f g hψ, add_sub_add_right_eq_sub]
  exact ccr_finiteParticle f g hψ

/-- Shorthand `a(φ)` acting on `finiteParticle (LatSpace Λ L)`. -/
private def latAnnFin (Λ : ℝ) (L : ℕ) (φ : LatSpace Λ L)
    (ψ : finiteParticle (LatSpace Λ L)) : finiteParticle (LatSpace Λ L) :=
  ⟨annihilate φ ⟨ψ.1, finiteParticle_le_createDomain φ ψ.2⟩,
    annihilate_mem_finiteParticle φ ψ.2⟩

private lemma latAnnFin_add (Λ : ℝ) (L : ℕ) (φ : LatSpace Λ L)
    (ψ₁ ψ₂ : finiteParticle (LatSpace Λ L)) :
    (latAnnFin Λ L φ (ψ₁ + ψ₂)).1 = (latAnnFin Λ L φ ψ₁).1 + (latAnnFin Λ L φ ψ₂).1 := by
  change annihilate φ (⟨ψ₁.1, finiteParticle_le_createDomain φ ψ₁.2⟩ +
      ⟨ψ₂.1, finiteParticle_le_createDomain φ ψ₂.2⟩) = _
  rw [(annihilate φ).map_add]; rfl

private lemma latAnnFin_sub (Λ : ℝ) (L : ℕ) (φ : LatSpace Λ L)
    (ψ₁ ψ₂ : finiteParticle (LatSpace Λ L)) :
    (latAnnFin Λ L φ (ψ₁ - ψ₂)).1 = (latAnnFin Λ L φ ψ₁).1 - (latAnnFin Λ L φ ψ₂).1 := by
  change annihilate φ (⟨ψ₁.1, finiteParticle_le_createDomain φ ψ₁.2⟩ -
      ⟨ψ₂.1, finiteParticle_le_createDomain φ ψ₂.2⟩) = _
  rw [(annihilate φ).map_sub]; rfl

private lemma latAnnFin_smul (Λ : ℝ) (L : ℕ) (φ : LatSpace Λ L) (c : ℂ)
    (ψ : finiteParticle (LatSpace Λ L)) :
    (latAnnFin Λ L φ (c • ψ)).1 = c • (latAnnFin Λ L φ ψ).1 := by
  change annihilate φ (c • ⟨ψ.1, finiteParticle_le_createDomain φ ψ.2⟩) = _
  rw [(annihilate φ).map_smul]; rfl

private lemma latAnnFin_sum {ι : Type*} (Λ : ℝ) (L : ℕ) (φ : LatSpace Λ L)
    (s : Finset ι) (f : ι → finiteParticle (LatSpace Λ L)) :
    (latAnnFin Λ L φ (∑ i ∈ s, f i)).1 = ∑ i ∈ s, (latAnnFin Λ L φ (f i)).1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change annihilate φ (0 : (annihilate φ).domain) = 0
    exact (annihilate φ).map_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, latAnnFin_add, ih]

private lemma annihilate_smul_real {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (r : ℝ) (f : ℌ) (ψ : finiteParticle ℌ) :
    annihilate ((r : ℂ) • f) ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ =
      (r : ℂ) • annihilate f ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ := by
  apply lp.ext; funext n
  rw [lp.coeFn_smul, Pi.smul_apply, annihilate_apply, annihilate_apply,
    annihilateSector_smul, smul_apply, Complex.conj_ofReal]

/-- Algebraic lattice pull-through identity on `finiteParticle (LatSpace Λ L)`:
`a(φ) H_L(0) ψ = (H_L(-κ) + ‖κ‖) a(φ) ψ - (e / m) ∑_μ ⟪φ, u_{L,μ}⟫ π_{1,μ}(0) ψ`. -/
theorem lat_pullthrough_finiteParticle (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (n : latModes Λ L) (w : LatFiber L n.1)
    (ψ : finiteParticle (LatSpace Λ L)) :
    let φ := latModeVec Λ L n w
    let κ := latMom L n.1
    annihilate φ
        ⟨(latFiberHam Λ hm e hL 0).toPMap
            ⟨ψ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψ.2⟩,
          finiteParticle_le_createDomain φ (by
            rw [latFiberHam_apply_finiteParticle Λ hm e hL 0 ψ]
            exact Submodule.add_mem _ (latK1Fin Λ m e L 0 ψ).2 (latHfFin Λ L ψ).2)⟩ =
      (latFiberHam Λ hm e hL (-κ)).toPMap
          ⟨(latAnnFin Λ L φ ψ).1,
            (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 (latAnnFin Λ L φ ψ).2⟩ +
        (‖κ‖ : ℂ) • (latAnnFin Λ L φ ψ).1 -
        ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
          ⟪φ, latCouplingVec Λ L μ⟫_ℂ • (latPi1Fin Λ e L 0 μ ψ).1 := by
  intro φ κ
  -- Step 1: `[a(φ), H_f] = ‖κ‖ a(φ)`.
  have hHf_comm : ∀ χ : finiteParticle (LatSpace Λ L),
      (latAnnFin Λ L φ (latHfFin Λ L χ)).1 =
        (latHfFin Λ L (latAnnFin Λ L φ χ)).1 + (‖κ‖ : ℂ) • (latAnnFin Λ L φ χ).1 := fun χ => by
    have hcore : χ.1 ∈ finiteParticleCore (latOmegaOp Λ L).toPMap.domain := by
      change χ.1 ∈ finiteParticleCore (⊤ : Submodule ℂ (LatSpace Λ L))
      rw [finiteParticleCore_top_eq_finiteParticle]
      exact χ.2
    have hcomm := commutator_dGamma_annihilate_finiteParticleCore (latOmegaOp Λ L) ⟨φ, trivial⟩ hcore
    dsimp only at hcomm
    have hTφ : (latOmegaOp Λ L).toPMap ⟨φ, trivial⟩ = (‖κ‖ : ℂ) • φ :=
      latOmegaCLM_latModeVec Λ L n w
    have hTann : annihilate ((latOmegaOp Λ L).toPMap ⟨φ, trivial⟩)
        ⟨χ.1, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hcore)⟩ =
        (‖κ‖ : ℂ) • (latAnnFin Λ L φ χ).1 := by
      apply lp.ext; funext k
      rw [lp.coeFn_smul, Pi.smul_apply, annihilate_apply, hTφ,
        annihilateSector_smul, smul_apply, Complex.conj_ofReal]
      rfl
    rw [hTann] at hcomm
    change (latHfFin Λ L (latAnnFin Λ L φ χ)).1 - (latAnnFin Λ L φ (latHfFin Λ L χ)).1 =
      -((‖κ‖ : ℂ) • (latAnnFin Λ L φ χ).1) at hcomm
    exact eq_add_of_sub_eq' (by rw [← neg_sub, hcomm, neg_neg])
  -- Step 2: `[a(φ), P_{f,μ}] = κ_μ a(φ)`.
  have hPf_comm : ∀ (μ : Fin 3) (χ : finiteParticle (LatSpace Λ L)),
      (latAnnFin Λ L φ (latPfFin Λ L μ χ)).1 =
        (latPfFin Λ L μ (latAnnFin Λ L φ χ)).1 + (κ μ : ℂ) • (latAnnFin Λ L φ χ).1 := fun μ χ => by
    have hcore : χ.1 ∈ finiteParticleCore (latMomOp Λ L μ).toPMap.domain := by
      change χ.1 ∈ finiteParticleCore (⊤ : Submodule ℂ (LatSpace Λ L))
      rw [finiteParticleCore_top_eq_finiteParticle]
      exact χ.2
    have hcomm := commutator_dGamma_annihilate_finiteParticleCore (latMomOp Λ L μ) ⟨φ, trivial⟩ hcore
    dsimp only at hcomm
    have hTφ : (latMomOp Λ L μ).toPMap ⟨φ, trivial⟩ = (κ μ : ℂ) • φ :=
      latMomCLM_latModeVec Λ L n w μ
    have hTann : annihilate ((latMomOp Λ L μ).toPMap ⟨φ, trivial⟩)
        ⟨χ.1, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hcore)⟩ =
        (κ μ : ℂ) • (latAnnFin Λ L φ χ).1 := by
      apply lp.ext; funext k
      rw [lp.coeFn_smul, Pi.smul_apply, annihilate_apply, hTφ,
        annihilateSector_smul, smul_apply, Complex.conj_ofReal]
      rfl
    rw [hTann] at hcomm
    change (latPfFin Λ L μ (latAnnFin Λ L φ χ)).1 - (latAnnFin Λ L φ (latPfFin Λ L μ χ)).1 =
      -((κ μ : ℂ) • (latAnnFin Λ L φ χ).1) at hcomm
    exact eq_add_of_sub_eq' (by rw [← neg_sub, hcomm, neg_neg])
  -- Step 3: `a(φ) π_{1,μ}(0) χ = π_{1,μ}(-κ) (a(φ) χ) - (e ⟪φ, u_{L,μ}⟫) • χ`.
  have hPi1_comm : ∀ (μ : Fin 3) (χ : finiteParticle (LatSpace Λ L)),
      (latAnnFin Λ L φ (latPi1Fin Λ e L 0 μ χ)).1 =
        (latPi1Fin Λ e L (-κ) μ (latAnnFin Λ L φ χ)).1 -
          ((e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ) • χ.1 := fun μ χ => by
    have hdef : latPi1Fin Λ e L 0 μ χ =
        -(latPfFin Λ L μ χ) - (e : ℂ) • latFieldFin Λ L μ χ := by
      apply Subtype.ext
      change (((0 : ℂ) • χ.1 - (latPfFin Λ L μ χ).1) - (e : ℂ) • (latFieldFin Λ L μ χ).1) =
        -(latPfFin Λ L μ χ).1 - (e : ℂ) • (latFieldFin Λ L μ χ).1
      rw [zero_smul, zero_sub]
    have hA_comm : (latAnnFin Λ L φ (latFieldFin Λ L μ χ)).1 -
        (latFieldFin Λ L μ (latAnnFin Λ L φ χ)).1 = ⟪φ, latCouplingVec Λ L μ⟫_ℂ • χ.1 :=
      annihilate_fieldOp_comm_finiteParticle φ (latCouplingVec Λ L μ) χ.2
    have hA_eq : (latAnnFin Λ L φ (latFieldFin Λ L μ χ)).1 =
        (latFieldFin Λ L μ (latAnnFin Λ L φ χ)).1 + ⟪φ, latCouplingVec Λ L μ⟫_ℂ • χ.1 :=
      eq_add_of_sub_eq' (by simpa [add_comm] using hA_comm)
    have hneg : (latAnnFin Λ L φ (-(latPfFin Λ L μ χ))).1 =
        -((latAnnFin Λ L φ (latPfFin Λ L μ χ)).1) := by
      have hneg1 : -(latPfFin Λ L μ χ) = (-1 : ℂ) • latPfFin Λ L μ χ :=
        (neg_one_smul ℂ (latPfFin Λ L μ χ)).symm
      rw [hneg1, latAnnFin_smul, neg_one_smul]
    rw [hdef, latAnnFin_sub, hneg, latAnnFin_smul, hPf_comm μ χ, hA_eq]
    change -((latPfFin Λ L μ (latAnnFin Λ L φ χ)).1 + (κ μ : ℂ) • (latAnnFin Λ L φ χ).1) -
        (e : ℂ) • ((latFieldFin Λ L μ (latAnnFin Λ L φ χ)).1 + ⟪φ, latCouplingVec Λ L μ⟫_ℂ • χ.1) =
      ((((-κ) μ : ℂ) • (latAnnFin Λ L φ χ).1 - (latPfFin Λ L μ (latAnnFin Λ L φ χ)).1) -
        (e : ℂ) • (latFieldFin Λ L μ (latAnnFin Λ L φ χ)).1) -
      ((e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ) • χ.1
    rw [PiLp.neg_apply, Complex.ofReal_neg, neg_smul, smul_add, smul_smul]
    abel
  -- Step 4: `a(φ) π_{1,μ}(0)² ψ = π_{1,μ}(-κ)² a(φ) ψ - 2 e ⟪φ, u_{L,μ}⟫ π_{1,μ}(0) ψ + e κ_μ ⟪φ, u_{L,μ}⟫ ψ`.
  have hPi1_sq : ∀ μ : Fin 3,
      (latAnnFin Λ L φ (latPi1Fin Λ e L 0 μ (latPi1Fin Λ e L 0 μ ψ))).1 =
        (latPi1Fin Λ e L (-κ) μ (latPi1Fin Λ e L (-κ) μ (latAnnFin Λ L φ ψ))).1 -
          ((2 * e : ℝ) : ℂ) • (⟪φ, latCouplingVec Λ L μ⟫_ℂ • (latPi1Fin Λ e L 0 μ ψ).1) +
          ((e : ℂ) * ((κ μ : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ)) • ψ.1 := fun μ => by
    rw [hPi1_comm μ (latPi1Fin Λ e L 0 μ ψ)]
    have hinner : latAnnFin Λ L φ (latPi1Fin Λ e L 0 μ ψ) =
        latPi1Fin Λ e L (-κ) μ (latAnnFin Λ L φ ψ) -
          ((e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ) • ψ :=
      Subtype.ext (hPi1_comm μ ψ)
    rw [hinner, map_sub, map_smul]
    have hshift : (latPi1Fin Λ e L (-κ) μ ψ).1 =
        (latPi1Fin Λ e L 0 μ ψ).1 - (κ μ : ℂ) • ψ.1 := by
      change ((((-κ) μ : ℂ) • ψ.1 - (latPfFin Λ L μ ψ).1) - (e : ℂ) • (latFieldFin Λ L μ ψ).1) =
        ((((0 : ℂ) • ψ.1 - (latPfFin Λ L μ ψ).1) - (e : ℂ) • (latFieldFin Λ L μ ψ).1)) -
          (κ μ : ℂ) • ψ.1
      rw [PiLp.neg_apply, Complex.ofReal_neg, neg_smul, zero_smul]; abel
    change ((latPi1Fin Λ e L (-κ) μ (latPi1Fin Λ e L (-κ) μ (latAnnFin Λ L φ ψ))).1 -
        ((e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ) • (latPi1Fin Λ e L (-κ) μ ψ).1) -
      ((e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ) • (latPi1Fin Λ e L 0 μ ψ).1 = _
    rw [hshift, smul_sub, smul_smul, smul_smul]
    have h2 : ((2 * e : ℝ) : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ =
        (e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ + (e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ := by
      push_cast; ring
    have hc : (e : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ * (κ μ : ℂ) =
        (e : ℂ) * ((κ μ : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ) := by ring
    rw [h2, hc, add_smul]
    abel
  -- Step 5: Assemble `H_L(0) = K_1(0) + H_f` and cancel `∑_μ κ_μ ⟪φ, u_{L,μ}⟫ = 0` by Coulomb gauge.
  have hH0_fin : (⟨(latFiberHam Λ hm e hL 0).toPMap
        ⟨ψ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψ.2⟩,
      by rw [latFiberHam_apply_finiteParticle Λ hm e hL 0 ψ]
         exact Submodule.add_mem _ (latK1Fin Λ m e L 0 ψ).2 (latHfFin Λ L ψ).2⟩ :
      finiteParticle (LatSpace Λ L)) =
      latK1Fin Λ m e L 0 ψ + latHfFin Λ L ψ :=
    Subtype.ext (latFiberHam_apply_finiteParticle Λ hm e hL 0 ψ)
  have hlhs : annihilate φ
      ⟨(latFiberHam Λ hm e hL 0).toPMap
          ⟨ψ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψ.2⟩,
        finiteParticle_le_createDomain φ (by
          rw [latFiberHam_apply_finiteParticle Λ hm e hL 0 ψ]
          exact Submodule.add_mem _ (latK1Fin Λ m e L 0 ψ).2 (latHfFin Λ L ψ).2)⟩ =
      (latAnnFin Λ L φ (latK1Fin Λ m e L 0 ψ)).1 + (latAnnFin Λ L φ (latHfFin Λ L ψ)).1 := by
    have h := congrArg (fun ξ : finiteParticle (LatSpace Λ L) => (latAnnFin Λ L φ ξ).1) hH0_fin
    rw [latAnnFin_add] at h
    exact h
  have hK_ann : (latAnnFin Λ L φ (latK1Fin Λ m e L 0 ψ)).1 =
      (latK1Fin Λ m e L (-κ) (latAnnFin Λ L φ ψ)).1 -
        ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, ⟪φ, latCouplingVec Λ L μ⟫_ℂ • (latPi1Fin Λ e L 0 μ ψ).1 := by
    have hK_def : latK1Fin Λ m e L 0 ψ =
        ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, latPi1Fin Λ e L 0 μ (latPi1Fin Λ e L 0 μ ψ) := rfl
    rw [hK_def, latAnnFin_smul, latAnnFin_sum]
    simp_rw [hPi1_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
    have hcoul : ∑ μ : Fin 3, ((e : ℂ) * ((κ μ : ℂ) * ⟪φ, latCouplingVec Λ L μ⟫_ℂ)) • ψ.1 = 0 := by
      rw [← Finset.sum_smul, ← Finset.mul_sum,
        sum_latMom_mul_inner_latModeVec_latCouplingVec_eq_zero Λ L n w, mul_zero, zero_smul]
    rw [hcoul, smul_zero, add_zero]
    congr 1
    rw [← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
    congr 2; field_simp [hm.ne']
  rw [hlhs, hK_ann, hHf_comm ψ, latFiberHam_apply_finiteParticle Λ hm e hL (-κ) (latAnnFin Λ L φ ψ)]
  abel

/-- Lattice resolvent `R_L(κ) := (H_L(-κ) - E_L + ‖κ‖)⁻¹` for a momentum shift `κ : Vec3`. -/
def latRes (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (κ : Vec3) : FockSpace (LatSpace Λ L) →L[ℂ] FockSpace (LatSpace Λ L) :=
  resolvent (latFiberHam Λ hm e hL (-κ)).toPMap
    (((infSpectrum (latFiberHam Λ hm e hL 0).toPMap - ‖κ‖ : ℝ)) : ℂ)

lemma latRes_mem_resolventSet_and_norm_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) {κ : Vec3} (hκ : κ ≠ 0) :
    (((infSpectrum (latFiberHam Λ hm e hL 0).toPMap - ‖κ‖ : ℝ)) : ℂ) ∈
        operatorResolventSet (latFiberHam Λ hm e hL (-κ)).toPMap ∧
      ‖latRes Λ hm e hL κ‖ ≤ ‖κ‖⁻¹ := by
  have : Nontrivial (FockSpace (LatSpace Λ L)) := nontrivial_fockSpace
  have hH_sb : (latFiberHam Λ hm e hL (-κ)).toPMap.IsSemiboundedBelow
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap) := by
    have hinf := isSemiboundedBelow_infSpectrum (latFiberHam Λ hm e hL (-κ)).isSelfAdjoint
      ⟨0, latFiberHam_isSemiboundedBelow_zero hΛ hm e hL (-κ)⟩
    have hdiam := lat_diamagnetic_inequality hΛ hm e hL (-κ)
    refine ⟨(latFiberHam Λ hm e hL (-κ)).isSymmetric, fun x => ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right hdiam (sq_nonneg _)) (hinf.2 x)
  have hlt : infSpectrum (latFiberHam Λ hm e hL 0).toPMap - ‖κ‖ <
      infSpectrum (latFiberHam Λ hm e hL 0).toPMap := by
    linarith [norm_pos_iff.mpr hκ]
  have h := mem_operatorResolventSet_of_lt_lowerBound
    (latFiberHam Λ hm e hL (-κ)).isSelfAdjoint hH_sb hlt
  have hsub : infSpectrum (latFiberHam Λ hm e hL 0).toPMap -
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap - ‖κ‖) = ‖κ‖ := by ring
  rw [hsub] at h
  exact h

lemma latRes_isSelfAdjoint {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) {κ : Vec3} (hκ : κ ≠ 0) :
    IsSelfAdjoint (latRes Λ hm e hL κ) :=
  resolvent_real_isSelfAdjoint (latFiberHam Λ hm e hL (-κ)).isSelfAdjoint
    (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ).1

lemma latRes_mem_domain_zero {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) {κ : Vec3} (hκ : κ ≠ 0) (y : FockSpace (LatSpace Λ L)) :
    latRes Λ hm e hL κ y ∈ (latFiberHam Λ hm e hL 0).toPMap.domain := by
  rw [← latFiberHam_domain_eq_zero Λ hm e hL (-κ)]
  exact resolvent_mem_domain (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ).1 y

lemma latRes_apply_spec {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) {κ : Vec3} (hκ : κ ≠ 0) (y : FockSpace (LatSpace Λ L)) :
    (latFiberHam Λ hm e hL (-κ)).toPMap
        ⟨latRes Λ hm e hL κ y,
          resolvent_mem_domain (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ).1 y⟩ -
      (((infSpectrum (latFiberHam Λ hm e hL 0).toPMap - ‖κ‖ : ℝ)) : ℂ) •
        latRes Λ hm e hL κ y = y :=
  subScalar_resolvent_apply (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ).1 y

/-- **Exact Lattice Pull-Through Formula**: for any ground state `ψ_L ∈ D(H_L(0))` with
`H_L(0) ψ_L = E_L(0) ψ_L`, any mode `n ∈ latModes Λ L` (`κ = κ_L(n)`), and any transverse fiber
vector `w ∈ LatFiber L n`,
`a(latModeVec n w) ψ_L = (e / m) ∑_μ ⟪latModeVec n w, u_{L,μ}⟫ R_L(κ) (π_{1,μ}(0) ψ_L)`. -/
theorem lat_pullthrough {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    (n : latModes Λ L) (w : LatFiber L n.1) :
    let φ := latModeVec Λ L n w
    let κ := latMom L n.1
    annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩ =
      ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
        ⟪φ, latCouplingVec Λ L μ⟫_ℂ • latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ) := by
  intro φ κ
  set E := infSpectrum (latFiberHam Λ hm e hL 0).toPMap
  have hκ_ne : κ ≠ 0 := latMom_ne_zero hL ((mem_latModes_iff hL).mp n.2).1
  set y : FockSpace (LatSpace Λ L) :=
    ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, ⟪φ, latCouplingVec Λ L μ⟫_ℂ • latVel hΛ hm e hL 0 μ ψ
  have hrhs_eq : ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
      ⟪φ, latCouplingVec Λ L μ⟫_ℂ • latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ) =
      latRes Λ hm e hL κ y := by
    dsimp only [y]
    rw [map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun μ _ => (map_smul _ _ _).symm
  rw [hrhs_eq]
  -- Step 1: `a(φ) (sectorCutoffCLM N ψ) → a(φ) ψ` strongly via the `H_f`-relative bound.
  have hψ_Hf : ψ.1 ∈ (latHf Λ L).toPMap.domain := latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2
  have hHf_tend : Tendsto (fun N : ℕ =>
      (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩)) := by
    refine (sectorCutoffCLM_tendsto_self ((latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩)).congr fun N => ?_
    apply lp.ext; funext k
    rw [sectorCutoffCLM_apply_sector]
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply, dGamma_ofCLM_apply, sectorCutoffCLM_apply_sector]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have hann_tend : Tendsto (fun N : ℕ =>
      annihilate φ ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_createDomain φ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 (annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom_zero : Tendsto (fun N : ℕ =>
        Real.sqrt ((‖φ‖ ^ 2 / latSpacing L) *
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => sectorCutoffCLM N ψ.1 - ψ.1) atTop (𝓝 0) := by
        simpa using (sectorCutoffCLM_tendsto_self ψ.1).sub (tendsto_const_nhds (x := ψ.1))
      have h2 : Tendsto (fun N : ℕ =>
          (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩) atTop (𝓝 0) := by
        simpa using hHf_tend.sub (tendsto_const_nhds (x := (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩))
      have hin : Tendsto (fun N : ℕ =>
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re) atTop (𝓝 0) := by
        have hcomp := (Complex.continuous_re.tendsto (⟪(0 : FockSpace (LatSpace Λ L)), 0⟫_ℂ)).comp
          (h1.inner h2)
        simpa [Function.comp_def] using hcomp
      have harg : Tendsto (fun N : ℕ =>
          (‖φ‖ ^ 2 / latSpacing L) *
            (⟪sectorCutoffCLM N ψ.1 - ψ.1,
              (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
                finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
              (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hin)
      have hsqt := (Real.continuous_sqrt.tendsto 0).comp harg
      simpa [Function.comp_def] using hsqt
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hdom_zero
    let d : (latHf Λ L).toPMap.domain :=
      ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
      ⟨ψ.1, hψ_Hf⟩
    have hφ_dom : ∀ x : (latOmegaOp Λ L).toPMap.domain,
        ‖⟪φ, x.1⟫_ℂ‖ ^ 2 ≤ (‖φ‖ / Real.sqrt (latSpacing L)) ^ 2 *
          (⟪x.1, (latOmegaOp Λ L).toPMap x⟫_ℂ).re := fun x => by
      have h1 : ‖⟪φ, x.1⟫_ℂ‖ ^ 2 ≤ ‖φ‖ ^ 2 * ‖x.1‖ ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg ⟪φ, x.1⟫_ℂ)
          (mul_nonneg (norm_nonneg φ) (norm_nonneg x.1))).mpr (norm_inner_le_norm φ x.1)
        rwa [mul_pow] at this
      have h2 := (latOmegaOp_isSemiboundedBelow_spacing Λ hL).2 x
      rw [div_pow, Real.sq_sqrt (latSpacing_pos hL).le]
      have hδ := latSpacing_pos hL
      have h3 : ‖x.1‖ ^ 2 ≤ (⟪x.1, (latOmegaOp Λ L).toPMap x⟫_ℂ).re / latSpacing L :=
        (le_div_iff₀' hδ).mpr h2
      calc ‖⟪φ, x.1⟫_ℂ‖ ^ 2 ≤ ‖φ‖ ^ 2 * ‖x.1‖ ^ 2 := h1
        _ ≤ ‖φ‖ ^ 2 * ((⟪x.1, (latOmegaOp Λ L).toPMap x⟫_ℂ).re / latSpacing L) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = ‖φ‖ ^ 2 / latSpacing L * (⟪x.1, (latOmegaOp Λ L).toPMap x⟫_ℂ).re := by ring
    have hbd := norm_annihilate_sq_le_dGamma (latOmegaOp Λ L)
      (latOmegaOp_isSemiboundedBelow_zero Λ hL) φ hφ_dom d
    have hCsq : (‖φ‖ / Real.sqrt (latSpacing L)) ^ 2 = ‖φ‖ ^ 2 / latSpacing L := by
      rw [div_pow, Real.sq_sqrt (latSpacing_pos hL).le]
    have hd_a : annihilate φ ⟨d.1, dGamma_domain_le_createDomain (latOmegaOp Λ L)
        (latOmegaOp_isSemiboundedBelow_zero Λ hL) φ hφ_dom d.2⟩ =
        annihilate φ ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_createDomain φ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩ := by
      have hsub : (⟨d.1, dGamma_domain_le_createDomain (latOmegaOp Λ L)
          (latOmegaOp_isSemiboundedBelow_zero Λ hL) φ hφ_dom d.2⟩ : (annihilate φ).domain) =
          ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain φ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩ := Subtype.ext rfl
      rw [hsub, (annihilate φ).map_sub]
    have hd_Hf : (latHf Λ L).toPMap d =
        (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩ := (latHf Λ L).toPMap.map_sub _ _
    have hbd' : ‖annihilate φ ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_createDomain φ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩‖ ^ 2 ≤
        (‖φ‖ ^ 2 / latSpacing L) *
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re := by
      rw [← hd_a, ← hCsq, ← hd_Hf]
      exact hbd
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hbd')).mpr hbd'
  -- Step 2: Weak pull-through identity against every `χ ∈ finiteParticle (LatSpace Λ L)`.
  have hweak : ∀ χ : finiteParticle (LatSpace Λ L),
      ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
            ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩ -
          ((E - ‖κ‖ : ℝ) : ℂ) • χ.1,
        annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩⟫_ℂ =
      ⟪χ.1, y⟫_ℂ := fun χ => by
    have htL : Tendsto (fun N : ℕ =>
        ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩ -
            ((E - ‖κ‖ : ℝ) : ℂ) • χ.1,
          annihilate φ ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_createDomain φ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩⟫_ℂ)
        atTop (𝓝 ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩ -
            ((E - ‖κ‖ : ℝ) : ℂ) • χ.1,
          annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩⟫_ℂ) :=
      tendsto_const_nhds.inner hann_tend
    have htR : Tendsto (fun N : ℕ =>
        ⟪create φ ⟨χ.1, finiteParticle_le_createDomain φ χ.2⟩,
          (latFiberHam Λ hm e hL 0).toPMap
              ⟨sectorCutoffCLM N ψ.1,
                (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1
                  (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (E : ℂ) • sectorCutoffCLM N ψ.1⟫_ℂ +
        ⟪χ.1, ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
          ⟪φ, latCouplingVec Λ L μ⟫_ℂ •
            (latPi1Fin Λ e L 0 μ
              ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ)
        atTop (𝓝 ⟪χ.1, y⟫_ℂ) := by
      have h1 : Tendsto (fun N : ℕ =>
          ⟪create φ ⟨χ.1, finiteParticle_le_createDomain φ χ.2⟩,
            (latFiberHam Λ hm e hL 0).toPMap
                ⟨sectorCutoffCLM N ψ.1,
                  (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1
                    (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
              (E : ℂ) • sectorCutoffCLM N ψ.1⟫_ℂ) atTop (𝓝 0) := by
        have hres : Tendsto (fun N : ℕ =>
            (latFiberHam Λ hm e hL 0).toPMap
                ⟨sectorCutoffCLM N ψ.1,
                  (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1
                    (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
              (E : ℂ) • sectorCutoffCLM N ψ.1) atTop (𝓝 0) := by
          have h := (latFiberHam_tendsto_sectorCutoffCLM Λ hm e hL 0 ψ).sub
            ((sectorCutoffCLM_tendsto_self ψ.1).const_smul (E : ℂ))
          rwa [heig, sub_self] at h
        simpa using (tendsto_const_nhds.inner hres)
      have h2 : Tendsto (fun N : ℕ =>
          ⟪χ.1, ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
            ⟪φ, latCouplingVec Λ L μ⟫_ℂ •
              (latPi1Fin Λ e L 0 μ
                ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ)
          atTop (𝓝 ⟪χ.1, y⟫_ℂ) :=
        tendsto_const_nhds.inner
          ((tendsto_finsetSum Finset.univ fun μ _ =>
            (latVel_tendsto_sectorCutoffCLM hΛ hm e hL 0 μ ψ).const_smul
              ⟪φ, latCouplingVec Λ L μ⟫_ℂ).const_smul _)
      simpa using h1.add h2
    have heq_N : ∀ N : ℕ,
        ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩ -
            ((E - ‖κ‖ : ℝ) : ℂ) • χ.1,
          annihilate φ ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_createDomain φ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩⟫_ℂ =
        ⟪create φ ⟨χ.1, finiteParticle_le_createDomain φ χ.2⟩,
          (latFiberHam Λ hm e hL 0).toPMap
              ⟨sectorCutoffCLM N ψ.1,
                (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1
                  (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (E : ℂ) • sectorCutoffCLM N ψ.1⟫_ℂ +
        ⟪χ.1, ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
          ⟪φ, latCouplingVec Λ L μ⟫_ℂ •
            (latPi1Fin Λ e L 0 μ
              ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ := fun N => by
      let ψN : finiteParticle (LatSpace Λ L) :=
        ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩
      have hpt := lat_pullthrough_finiteParticle Λ hm e hL n w ψN
      dsimp only at hpt
      have hsym := (latFiberHam Λ hm e hL (-κ)).isSymmetric
        ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩
        ⟨(latAnnFin Λ L φ ψN).1,
          (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 (latAnnFin Λ L φ ψN).2⟩
      have hL1 : ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩ -
            ((E - ‖κ‖ : ℝ) : ℂ) • χ.1, (latAnnFin Λ L φ ψN).1⟫_ℂ =
          ⟪χ.1, (latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨(latAnnFin Λ L φ ψN).1,
                (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 (latAnnFin Λ L φ ψN).2⟩ +
            (‖κ‖ : ℂ) • (latAnnFin Λ L φ ψN).1 - (E : ℂ) • (latAnnFin Λ L φ ψN).1⟫_ℂ := by
        rw [inner_sub_left, hsym, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub,
          inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hH0_fin_mem : (latFiberHam Λ hm e hL 0).toPMap
          ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩ ∈ finiteParticle (LatSpace Λ L) := by
        rw [latFiberHam_apply_finiteParticle Λ hm e hL 0 ψN]
        exact Submodule.add_mem _ (latK1Fin Λ m e L 0 ψN).2 (latHfFin Λ L ψN).2
      have hsub_pt : (latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨(latAnnFin Λ L φ ψN).1,
                (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 (latAnnFin Λ L φ ψN).2⟩ +
            (‖κ‖ : ℂ) • (latAnnFin Λ L φ ψN).1 - (E : ℂ) • (latAnnFin Λ L φ ψN).1 =
          annihilate φ ⟨(latFiberHam Λ hm e hL 0).toPMap
                ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩ -
              (E : ℂ) • ψN.1,
            finiteParticle_le_createDomain φ (Submodule.sub_mem _ hH0_fin_mem
              (Submodule.smul_mem _ _ ψN.2))⟩ +
          ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3,
            ⟪φ, latCouplingVec Λ L μ⟫_ℂ • (latPi1Fin Λ e L 0 μ ψN).1 := by
        have hann_sub : annihilate φ ⟨(latFiberHam Λ hm e hL 0).toPMap
                ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩ -
              (E : ℂ) • ψN.1,
            finiteParticle_le_createDomain φ (Submodule.sub_mem _ hH0_fin_mem
              (Submodule.smul_mem _ _ ψN.2))⟩ =
            annihilate φ ⟨(latFiberHam Λ hm e hL 0).toPMap
                ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩,
              finiteParticle_le_createDomain φ hH0_fin_mem⟩ -
            (E : ℂ) • (latAnnFin Λ L φ ψN).1 := by
          have hs : (⟨(latFiberHam Λ hm e hL 0).toPMap
                  ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩ -
                (E : ℂ) • ψN.1,
              finiteParticle_le_createDomain φ (Submodule.sub_mem _ hH0_fin_mem
                (Submodule.smul_mem _ _ ψN.2))⟩ : (annihilate φ).domain) =
              ⟨(latFiberHam Λ hm e hL 0).toPMap
                  ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩,
                finiteParticle_le_createDomain φ hH0_fin_mem⟩ -
              (E : ℂ) • ⟨ψN.1, finiteParticle_le_createDomain φ ψN.2⟩ := Subtype.ext rfl
          rw [hs, (annihilate φ).map_sub, (annihilate φ).map_smul]; rfl
        rw [hann_sub, hpt]; abel
      change ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
              ⟨χ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1 χ.2⟩ -
            ((E - ‖κ‖ : ℝ) : ℂ) • χ.1, (latAnnFin Λ L φ ψN).1⟫_ℂ = _
      rw [hL1, hsub_pt, inner_add_right]
      congr 1
      exact (inner_create_eq_inner_annihilate φ
        ⟨χ.1, finiteParticle_le_createDomain φ χ.2⟩
        ⟨(latFiberHam Λ hm e hL 0).toPMap
              ⟨ψN.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 ψN.2⟩ -
            (E : ℂ) • ψN.1,
          finiteParticle_le_createDomain φ (Submodule.sub_mem _ hH0_fin_mem
            (Submodule.smul_mem _ _ ψN.2))⟩).symm
    rw [funext heq_N] at htL
    exact tendsto_nhds_unique htL htR
  -- Step 3: Test `hweak` on `χ_N = sectorCutoffCLM N (R_L(κ) z)` for arbitrary `z`.
  refine ext_inner_left ℂ fun z => ?_
  set Rz : (latFiberHam Λ hm e hL (-κ)).toPMap.domain :=
    ⟨latRes Λ hm e hL κ z,
      resolvent_mem_domain (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ_ne).1 z⟩
  have hRz_spec : (latFiberHam Λ hm e hL (-κ)).toPMap Rz - ((E - ‖κ‖ : ℝ) : ℂ) • Rz.1 = z :=
    latRes_apply_spec hΛ hm e hL hκ_ne z
  have htL : Tendsto (fun N : ℕ =>
      ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
            ⟨sectorCutoffCLM N Rz.1,
              (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1
                (sectorCutoffCLM_mem_finiteParticle N Rz.1)⟩ -
          ((E - ‖κ‖ : ℝ) : ℂ) • sectorCutoffCLM N Rz.1,
        annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩⟫_ℂ)
      atTop (𝓝 ⟪z, annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩⟫_ℂ) := by
    have harg := (latFiberHam_tendsto_sectorCutoffCLM Λ hm e hL (-κ) Rz).sub
      ((sectorCutoffCLM_tendsto_self Rz.1).const_smul ((E - ‖κ‖ : ℝ) : ℂ))
    rw [hRz_spec] at harg
    exact harg.inner tendsto_const_nhds
  have htR : Tendsto (fun N : ℕ => ⟪sectorCutoffCLM N Rz.1, y⟫_ℂ)
      atTop (𝓝 ⟪Rz.1, y⟫_ℂ) :=
    (sectorCutoffCLM_tendsto_self Rz.1).inner tendsto_const_nhds
  have heq_N : ∀ N : ℕ,
      ⟪(latFiberHam Λ hm e hL (-κ)).toPMap
            ⟨sectorCutoffCLM N Rz.1,
              (latFiberHam_hasCore_finiteParticle Λ hm e hL (-κ)).1
                (sectorCutoffCLM_mem_finiteParticle N Rz.1)⟩ -
          ((E - ‖κ‖ : ℝ) : ℂ) • sectorCutoffCLM N Rz.1,
        annihilate φ ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 φ ψ.2⟩⟫_ℂ =
      ⟪sectorCutoffCLM N Rz.1, y⟫_ℂ := fun N =>
    hweak ⟨sectorCutoffCLM N Rz.1, sectorCutoffCLM_mem_finiteParticle N Rz.1⟩
  rw [funext heq_N] at htL
  have h1 := tendsto_nhds_unique htL htR
  have h2 : ⟪Rz.1, y⟫_ℂ = ⟪z, latRes Λ hm e hL κ y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (latRes_isSelfAdjoint hΛ hm e hL hκ_ne) z y
  exact h1.trans h2

end LatticePullThrough

/-! ### Section 4: Sum Rule, Shift Inequality, Uniform Resolvent Bounds, and Lipschitz Estimate -/

section UniformResolventBounds

/-- Lattice diamagnetic lower bound in expectation form: `E_L(0) ‖φ‖² ≤ Re ⟪φ, H_L(P) φ⟫`
for every `P : Fin 3 → ℝ` and `φ ∈ D(H_L(0))`. -/
lemma latFiberHam_re_inner_ge_infSpectrum_zero {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (φ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    infSpectrum (latFiberHam Λ hm e hL 0).toPMap * ‖φ.1‖ ^ 2 ≤
      (⟪φ.1, (latFiberHam Λ hm e hL P).toPMap
        ⟨φ.1, mem_latFiberHam_domain_of_zero hm e hL P φ.2⟩⟫_ℂ).re := by
  have : Nontrivial (FockSpace (LatSpace Λ L)) := nontrivial_fockSpace
  have hsb := (isSemiboundedBelow_infSpectrum (latFiberHam Λ hm e hL P).isSelfAdjoint
    ⟨0, latFiberHam_isSemiboundedBelow_zero hΛ hm e hL P⟩).2
    ⟨φ.1, mem_latFiberHam_domain_of_zero hm e hL P φ.2⟩
  have hdiam := lat_diamagnetic_inequality hΛ hm e hL P
  exact le_trans (mul_le_mul_of_nonneg_right hdiam (sq_nonneg _)) hsb

/-- **Lattice Hellmann–Feynman**: every unit ground state `ψ_L` of `H_L(0)` has vanishing
expected velocity `Re ⟪ψ_L, π_{1,μ}(0) ψ_L⟫ = 0`. -/
theorem latGroundState_re_inner_vel_eq_zero {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    (μ : Fin 3) :
    (⟪ψ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re = 0 := by
  set E := infSpectrum (latFiberHam Λ hm e hL 0).toPMap
  set v := (⟪ψ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re
  let P : Fin 3 → ℝ := fun ν => if ν = μ then -v else 0
  have hge := latFiberHam_re_inner_ge_infSpectrum_zero hΛ hm e hL P ψ
  rw [latFiberHam_re_inner_shift hΛ hm e hL P ψ, heig, inner_smul_right,
    Complex.re_ofReal_mul] at hge
  have hψsq : (⟪ψ.1, ψ.1⟫_ℂ).re = 1 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), hnorm]; norm_num
  have hsum1 : ∑ ν : Fin 3, P ν * (⟪ψ.1, latVel hΛ hm e hL 0 ν ψ⟫_ℂ).re = -(v ^ 2) := by
    rw [Finset.sum_eq_single μ]
    · simp only [P, ↓reduceIte, neg_mul]; dsimp only [v]; ring
    · intro ν _ hν; simp [P, hν]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  have hsum2 : ∑ ν : Fin 3, (P ν) ^ 2 = v ^ 2 := by
    rw [Finset.sum_eq_single μ]
    · simp [P]
    · intro ν _ hν; simp [P, hν]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  rw [hψsq, hnorm, hsum1, hsum2] at hge
  have hneg : 0 ≤ -(v ^ 2) / (2 * m) := by
    have hsimp : (1 / m) * -(v ^ 2) + v ^ 2 / (2 * m) * 1 ^ 2 = -(v ^ 2) / (2 * m) := by
      field_simp [hm.ne']; ring
    linarith
  have hvsq : v ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hneg (show 0 ≤ 2 * m by positivity)
    rw [mul_zero, mul_div_cancel₀ _ (by positivity)] at hmul
    linarith
  exact sq_eq_zero_iff.mp (le_antisymm hvsq (sq_nonneg v))

/-- **Lattice Sum Rule**: for every unit ground state `ψ_L` of `H_L(0)`, every `μ : Fin 3`, and
every `φ ∈ D(H_L(0))`,
`0 ≤ 1 / (2 m) + (2 / m) Re ⟪φ, π_{1,μ}(0) ψ_L⟫ + Re ⟪φ, (H_L(0) - E_L) φ⟫`. -/
theorem lat_sum_rule {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    (μ : Fin 3) (φ : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    0 ≤ 1 / (2 * m) + (2 / m) * (⟪φ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re +
      ((⟪φ.1, (latFiberHam Λ hm e hL 0).toPMap φ⟫_ℂ).re -
        infSpectrum (latFiberHam Λ hm e hL 0).toPMap * ‖φ.1‖ ^ 2) := by
  set E := infSpectrum (latFiberHam Λ hm e hL 0).toPMap
  set A : ℝ := 1 / (2 * m) + (2 / m) * (⟪φ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re +
    ((⟪φ.1, (latFiberHam Λ hm e hL 0).toPMap φ⟫_ℂ).re - E * ‖φ.1‖ ^ 2)
  set B : ℝ := (1 / m) * (⟪φ.1, latVel hΛ hm e hL 0 μ φ⟫_ℂ).re +
    (1 / m) * (⟪ψ.1, φ.1⟫_ℂ).re
  set C : ℝ := (1 / (2 * m)) * ‖φ.1‖ ^ 2
  have hpoly : ∀ t : ℝ, 0 < t → 0 ≤ A + t * B + t ^ 2 * C := fun t ht => by
    let P : Fin 3 → ℝ := fun ν => if ν = μ then t else 0
    let ξ : (latFiberHam Λ hm e hL 0).toPMap.domain := ψ + (t : ℂ) • φ
    have hge := latFiberHam_re_inner_ge_infSpectrum_zero hΛ hm e hL P ξ
    rw [latFiberHam_re_inner_shift hΛ hm e hL P ξ] at hge
    have hξ_H0 : (⟪ξ.1, (latFiberHam Λ hm e hL 0).toPMap ξ⟫_ℂ).re - E * ‖ξ.1‖ ^ 2 =
        t ^ 2 * ((⟪φ.1, (latFiberHam Λ hm e hL 0).toPMap φ⟫_ℂ).re - E * ‖φ.1‖ ^ 2) := by
      have hH0_ξ : (latFiberHam Λ hm e hL 0).toPMap ξ =
          (E : ℂ) • ψ.1 + (t : ℂ) • (latFiberHam Λ hm e hL 0).toPMap φ := by
        change (latFiberHam Λ hm e hL 0).toPMap (ψ + (t : ℂ) • φ) = _
        rw [(latFiberHam Λ hm e hL 0).toPMap.map_add, (latFiberHam Λ hm e hL 0).toPMap.map_smul, heig]
      have hsym_φ : ⟪φ.1, (E : ℂ) • ψ.1⟫_ℂ = ⟪(E : ℂ) • φ.1, ψ.1⟫_ℂ := by
        rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal]
      have hsym_Hφ : ⟪ψ.1, (latFiberHam Λ hm e hL 0).toPMap φ⟫_ℂ = (E : ℂ) * ⟪ψ.1, φ.1⟫_ℂ := by
        rw [← (latFiberHam Λ hm e hL 0).isSymmetric ψ φ, heig, inner_smul_left, Complex.conj_ofReal]
      have hξ_val : ξ.1 = ψ.1 + (t : ℂ) • φ.1 := rfl
      have hinner_H : (⟪ξ.1, (latFiberHam Λ hm e hL 0).toPMap ξ⟫_ℂ).re =
          E * ‖ψ.1‖ ^ 2 + 2 * t * E * (⟪ψ.1, φ.1⟫_ℂ).re +
            t ^ 2 * (⟪φ.1, (latFiberHam Λ hm e hL 0).toPMap φ⟫_ℂ).re := by
        rw [hH0_ξ, hξ_val, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_smul_right, Complex.conj_ofReal, hsym_Hφ,
          Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        have hnψ : (⟪ψ.1, ψ.1⟫_ℂ).re = ‖ψ.1‖ ^ 2 := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
        have hconj : (⟪φ.1, ψ.1⟫_ℂ).re = (⟪ψ.1, φ.1⟫_ℂ).re := by
          rw [← inner_conj_symm ψ.1 φ.1, Complex.conj_re]
        rw [hnψ, hconj]; ring
      have hnorm_ξ : ‖ξ.1‖ ^ 2 = ‖ψ.1‖ ^ 2 + 2 * t * (⟪ψ.1, φ.1⟫_ℂ).re + t ^ 2 * ‖φ.1‖ ^ 2 := by
        rw [hξ_val, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        change (⟪ψ.1 + (t : ℂ) • φ.1, ψ.1 + (t : ℂ) • φ.1⟫_ℂ).re = _
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, Complex.conj_ofReal,
          Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        have hnψ : (⟪ψ.1, ψ.1⟫_ℂ).re = ‖ψ.1‖ ^ 2 := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
        have hnφ : (⟪φ.1, φ.1⟫_ℂ).re = ‖φ.1‖ ^ 2 := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
        have hconj : (⟪φ.1, ψ.1⟫_ℂ).re = (⟪ψ.1, φ.1⟫_ℂ).re := by
          rw [← inner_conj_symm ψ.1 φ.1, Complex.conj_re]
        rw [hnψ, hnφ, hconj]; ring
      rw [hinner_H, hnorm_ξ]; ring
    have hξ_vel : ∑ ν : Fin 3, P ν * (⟪ξ.1, latVel hΛ hm e hL 0 ν ξ⟫_ℂ).re =
        2 * t ^ 2 * (⟪φ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re +
          t ^ 3 * (⟪φ.1, latVel hΛ hm e hL 0 μ φ⟫_ℂ).re := by
      rw [Finset.sum_eq_single μ]
      · simp only [P, ↓reduceIte]
        have hvel_ξ : latVel hΛ hm e hL 0 μ ξ =
            latVel hΛ hm e hL 0 μ ψ + (t : ℂ) • latVel hΛ hm e hL 0 μ φ := by
          unfold latVel
          have hPf_add : (latPf Λ L μ).toPMap ⟨ξ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ξ.2⟩ =
              (latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ψ.2⟩ +
              (t : ℂ) • (latPf Λ L μ).toPMap ⟨φ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ φ.2⟩ := by
            have hs : (⟨ξ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ξ.2⟩ : (latPf Λ L μ).toPMap.domain) =
                ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ ψ.2⟩ +
                (t : ℂ) • ⟨φ.1, latFiberHam_domain_le_latPf hΛ hm e hL 0 μ φ.2⟩ := Subtype.ext rfl
            rw [hs, (latPf Λ L μ).toPMap.map_add, (latPf Λ L μ).toPMap.map_smul]
          have hA_add : fieldOp (latCouplingVec Λ L μ)
                ⟨ξ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ξ.2⟩ =
              fieldOp (latCouplingVec Λ L μ)
                ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩ +
              (t : ℂ) • fieldOp (latCouplingVec Λ L μ)
                ⟨φ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ φ.2⟩ := by
            have hs : (⟨ξ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ξ.2⟩ :
                  (fieldOp (latCouplingVec Λ L μ)).domain) =
                ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩ +
                (t : ℂ) • ⟨φ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ φ.2⟩ := Subtype.ext rfl
            rw [hs, (fieldOp (latCouplingVec Λ L μ)).map_add, (fieldOp (latCouplingVec Λ L μ)).map_smul]
          rw [hPf_add, hA_add]
          simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, zero_sub]
          module
        have hξ_val : ξ.1 = ψ.1 + (t : ℂ) • φ.1 := rfl
        have hcross : (⟪ψ.1, latVel hΛ hm e hL 0 μ φ⟫_ℂ).re =
            (⟪φ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re := by
          rw [← latVel_sym hΛ hm e hL 0 μ ψ φ, ← inner_conj_symm φ.1 (latVel hΛ hm e hL 0 μ ψ),
            Complex.conj_re]
        have hdiag0 := latGroundState_re_inner_vel_eq_zero hΛ hm e hL ψ hnorm heig μ
        rw [hvel_ξ, hξ_val, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          Complex.conj_ofReal, Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, hdiag0, hcross]
        ring
      · intro ν _ hν; simp [P, hν]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    have hsumP2 : ∑ ν : Fin 3, (P ν) ^ 2 = t ^ 2 := by
      rw [Finset.sum_eq_single μ]
      · simp [P]
      · intro ν _ hν; simp [P, hν]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    have hnorm_ξ : ‖ξ.1‖ ^ 2 = 1 + 2 * t * (⟪ψ.1, φ.1⟫_ℂ).re + t ^ 2 * ‖φ.1‖ ^ 2 := by
      have hξ_val : ξ.1 = ψ.1 + (t : ℂ) • φ.1 := rfl
      rw [hξ_val, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (⟪ψ.1 + (t : ℂ) • φ.1, ψ.1 + (t : ℂ) • φ.1⟫_ℂ).re = _
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, Complex.conj_ofReal,
        Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      have hnψ : (⟪ψ.1, ψ.1⟫_ℂ).re = 1 := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), hnorm]; norm_num
      have hnφ : (⟪φ.1, φ.1⟫_ℂ).re = ‖φ.1‖ ^ 2 := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hconj : (⟪φ.1, ψ.1⟫_ℂ).re = (⟪ψ.1, φ.1⟫_ℂ).re := by
        rw [← inner_conj_symm ψ.1 φ.1, Complex.conj_re]
      rw [hnψ, hnφ, hconj]; ring
    have h0 : 0 ≤ t ^ 2 * (A + t * B + t ^ 2 * C) := by
      have hdiff : 0 ≤ ((⟪ξ.1, (latFiberHam Λ hm e hL 0).toPMap ξ⟫_ℂ).re - E * ‖ξ.1‖ ^ 2) +
          (1 / m) * ∑ ν : Fin 3, P ν * (⟪ξ.1, latVel hΛ hm e hL 0 ν ξ⟫_ℂ).re +
          ((∑ ν : Fin 3, (P ν) ^ 2) / (2 * m)) * ‖ξ.1‖ ^ 2 := by linarith
      rw [hξ_H0, hξ_vel, hsumP2, hnorm_ξ] at hdiff
      have hrew : t ^ 2 * ((⟪φ.1, (latFiberHam Λ hm e hL 0).toPMap φ⟫_ℂ).re - E * ‖φ.1‖ ^ 2) +
            1 / m * (2 * t ^ 2 * (⟪φ.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re +
              t ^ 3 * (⟪φ.1, latVel hΛ hm e hL 0 μ φ⟫_ℂ).re) +
            t ^ 2 / (2 * m) * (1 + 2 * t * (⟪ψ.1, φ.1⟫_ℂ).re + t ^ 2 * ‖φ.1‖ ^ 2) =
          t ^ 2 * (A + t * B + t ^ 2 * C) := by
        dsimp only [A, B, C]; ring
      rwa [hrew] at hdiff
    exact nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos ht)
  -- Take `t → 0⁺` via elementary contradiction.
  by_contra hA
  push Not at hA
  set M : ℝ := |B| + |C| + 1
  have hM : 0 < M := by positivity
  set t : ℝ := min 1 ((-A) / (2 * M))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hA) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (-A) / (2 * M) := min_le_right _ _
  have hbound : t * B + t ^ 2 * C ≤ (-A) / 2 := by
    have hB : t * B ≤ t * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) ht_pos.le
    have hC : t ^ 2 * C ≤ t * |C| := by
      have htsq : t ^ 2 ≤ t := by nlinarith
      calc t ^ 2 * C ≤ t ^ 2 * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg t)
        _ ≤ t * |C| := mul_le_mul_of_nonneg_right htsq (abs_nonneg C)
    have hsum : t * |B| + t * |C| ≤ t * M := by dsimp only [M]; nlinarith
    have htM : t * M ≤ (-A) / 2 := by
      have := mul_le_mul_of_nonneg_right ht2 hM.le
      have heq : (-A) / (2 * M) * M = (-A) / 2 := by field_simp [hM.ne']
      linarith
    linarith
  linarith [hpoly t ht_pos]

/-- **Lattice Shift Inequality**: for every `κ ≠ 0` and every `η ∈ D(H_L(0))`,
`Re ⟪η, (H_L(0) - E_L) η⟫ ≤ (1 + ‖κ‖ / (2 m)) Re ⟪η, (H_L(-κ) - E_L + ‖κ‖) η⟫`. -/
theorem lat_shift_bound {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    {κ : Vec3} (hκ : κ ≠ 0) (η : (latFiberHam Λ hm e hL 0).toPMap.domain) :
    ((⟪η.1, (latFiberHam Λ hm e hL 0).toPMap η⟫_ℂ).re -
        infSpectrum (latFiberHam Λ hm e hL 0).toPMap * ‖η.1‖ ^ 2) ≤
      (1 + ‖κ‖ / (2 * m)) *
        (((⟪η.1, (latFiberHam Λ hm e hL (-κ.ofLp)).toPMap
            ⟨η.1, mem_latFiberHam_domain_of_zero hm e hL (-κ.ofLp) η.2⟩⟫_ℂ).re -
          infSpectrum (latFiberHam Λ hm e hL 0).toPMap * ‖η.1‖ ^ 2) +
          ‖κ‖ * ‖η.1‖ ^ 2) := by
  set E := infSpectrum (latFiberHam Λ hm e hL 0).toPMap
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  set t : ℝ := ‖κ‖ / (‖κ‖ + 2 * m)
  have hden_pos : 0 < ‖κ‖ + 2 * m := by positivity
  have ht_pos : 0 < t := div_pos hκ_pos hden_pos
  have h1mt_pos : 0 < 1 - t := by
    have : 1 - t = 2 * m / (‖κ‖ + 2 * m) := by dsimp only [t]; field_simp [hden_pos.ne']; ring
    rw [this]; positivity
  set P_t : Fin 3 → ℝ := fun μ => -(t⁻¹) * κ μ
  have hge_t := latFiberHam_re_inner_ge_infSpectrum_zero hΛ hm e hL P_t η
  rw [latFiberHam_re_inner_shift hΛ hm e hL P_t η] at hge_t
  have hshift_m1 := latFiberHam_re_inner_shift hΛ hm e hL (-κ.ofLp) η
  set A : ℝ := (⟪η.1, (latFiberHam Λ hm e hL 0).toPMap η⟫_ℂ).re - E * ‖η.1‖ ^ 2
  set B : ℝ := (1 / m) * ∑ μ : Fin 3, κ μ * (⟪η.1, latVel hΛ hm e hL 0 μ η⟫_ℂ).re
  set C : ℝ := (‖κ‖ ^ 2 / (2 * m)) * ‖η.1‖ ^ 2
  have hκsq : ∑ μ : Fin 3, (κ μ) ^ 2 = ‖κ‖ ^ 2 := (norm_sq_vec κ).symm
  have hg_m1 : ((⟪η.1, (latFiberHam Λ hm e hL (-κ.ofLp)).toPMap
      ⟨η.1, mem_latFiberHam_domain_of_zero hm e hL (-κ.ofLp) η.2⟩⟫_ℂ).re - E * ‖η.1‖ ^ 2) =
      A - B + C := by
    have hsum1 : ∑ μ : Fin 3, (-κ.ofLp) μ * (⟪η.1, latVel hΛ hm e hL 0 μ η⟫_ℂ).re =
        -(∑ μ : Fin 3, κ μ * (⟪η.1, latVel hΛ hm e hL 0 μ η⟫_ℂ).re) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => by simp [Pi.neg_apply]
    have hsum2 : ∑ μ : Fin 3, ((-κ.ofLp) μ) ^ 2 = ‖κ‖ ^ 2 := by
      rw [← hκsq]; refine Finset.sum_congr rfl fun μ _ => by simp [Pi.neg_apply]
    rw [hshift_m1, hsum1, hsum2]
    dsimp only [A, B, C]; ring
  have hg_t : 0 ≤ A - t⁻¹ * B + t⁻¹ ^ 2 * C := by
    have hsum1 : ∑ μ : Fin 3, P_t μ * (⟪η.1, latVel hΛ hm e hL 0 μ η⟫_ℂ).re =
        -(t⁻¹) * ∑ μ : Fin 3, κ μ * (⟪η.1, latVel hΛ hm e hL 0 μ η⟫_ℂ).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by dsimp only [P_t]; ring
    have hsum2 : ∑ μ : Fin 3, (P_t μ) ^ 2 = t⁻¹ ^ 2 * ‖κ‖ ^ 2 := by
      rw [← hκsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by dsimp only [P_t]; ring
    rw [hsum1, hsum2] at hge_t
    have hrew : (⟪η.1, (latFiberHam Λ hm e hL 0).toPMap η⟫_ℂ).re +
          1 / m * (-t⁻¹ * ∑ μ : Fin 3, κ μ * (⟪η.1, latVel hΛ hm e hL 0 μ η⟫_ℂ).re) +
          t⁻¹ ^ 2 * ‖κ‖ ^ 2 / (2 * m) * ‖η.1‖ ^ 2 - E * ‖η.1‖ ^ 2 =
        A - t⁻¹ * B + t⁻¹ ^ 2 * C := by
      dsimp only [A, B, C]; ring
    linarith
  have hid : A = (A - B + C) / (1 - t) + C / t - (t / (1 - t)) * (A - t⁻¹ * B + t⁻¹ ^ 2 * C) := by
    field_simp [ht_pos.ne', h1mt_pos.ne']; ring
  have hcoeff1 : (1 - t)⁻¹ = 1 + ‖κ‖ / (2 * m) := by
    dsimp only [t]; field_simp [hm.ne', hden_pos.ne']; ring
  have hcoeff2 : C / t = (1 + ‖κ‖ / (2 * m)) * (‖κ‖ * ‖η.1‖ ^ 2) := by
    dsimp only [C, t]; field_simp [hm.ne', hκ_pos.ne', hden_pos.ne']; ring
  have hdrop : (t / (1 - t)) * (A - t⁻¹ * B + t⁻¹ ^ 2 * C) ≥ 0 :=
    mul_nonneg (div_nonneg ht_pos.le h1mt_pos.le) hg_t
  rw [hg_m1]
  have hle : A ≤ (A - B + C) / (1 - t) + C / t := by linarith
  rw [div_eq_mul_inv, hcoeff1, hcoeff2] at hle
  linarith

/-- **Uniform Resolvent and Shifted-Velocity Bounds**: for every unit ground state `ψ_L` of
`H_L(0)`, every `κ ≠ 0`, and every `μ : Fin 3`, letting `η = R_L(κ) (π_{1,μ}(0) ψ_L)`:
1. `‖η‖² ≤ (m / (2 ‖κ‖)) (1 + ‖κ‖ / (2 m))`,
2. `∑_ρ ‖π_{1,ρ}(-κ) η‖² ≤ m² (1 + ‖κ‖ / (2 m)) (1 + E_L(0) / ‖κ‖)`. -/
theorem lat_resolvent_vel_bounds {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {κ : Vec3} (hκ : κ ≠ 0) (μ : Fin 3) :
    ‖latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ)‖ ^ 2 ≤
        (m / (2 * ‖κ‖)) * (1 + ‖κ‖ / (2 * m)) ∧
    ∑ ρ : Fin 3,
        ‖latVel hΛ hm e hL (-κ.ofLp) ρ
          ⟨latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ),
            latRes_mem_domain_zero hΛ hm e hL hκ _⟩‖ ^ 2 ≤
      m ^ 2 * (1 + ‖κ‖ / (2 * m)) *
        (1 + infSpectrum (latFiberHam Λ hm e hL 0).toPMap / ‖κ‖) := by
  set η : (latFiberHam Λ hm e hL 0).toPMap.domain :=
    ⟨latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ), latRes_mem_domain_zero hΛ hm e hL hκ _⟩
  set Pneg : Fin 3 → ℝ := -κ.ofLp
  set E := infSpectrum (latFiberHam Λ hm e hL 0).toPMap
  have : Nontrivial (FockSpace (LatSpace Λ L)) := nontrivial_fockSpace
  have hE0 : 0 ≤ E := (le_infSpectrum_iff (latFiberHam Λ hm e hL 0).isSelfAdjoint
    ⟨0, latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0⟩ 0).mpr
    (latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0)
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  set α : ℝ := 1 + ‖κ‖ / (2 * m)
  have hα_pos : 0 < α := by positivity
  -- Compute `Q := Re ⟪η, π_{1,μ}(0) ψ⟫ = Re ⟪η, (H_L(-κ) - E + ‖κ‖) η⟫`.
  have hspec := latRes_apply_spec hΛ hm e hL hκ (latVel hΛ hm e hL 0 μ ψ)
  have hQ_eq : (⟪η.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re =
      ((⟪η.1, (latFiberHam Λ hm e hL Pneg).toPMap
        ⟨η.1, mem_latFiberHam_domain_of_zero hm e hL Pneg η.2⟩⟫_ℂ).re - E * ‖η.1‖ ^ 2) +
        ‖κ‖ * ‖η.1‖ ^ 2 := by
    have h1 := congrArg (fun v => (⟪η.1, v⟫_ℂ).re) hspec
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul] at h1
    have hηsq : (⟪η.1, η.1⟫_ℂ).re = ‖η.1‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪η.1, (latFiberHam Λ hm e hL Pneg).toPMap
        ⟨η.1, mem_latFiberHam_domain_of_zero hm e hL Pneg η.2⟩⟫_ℂ).re -
        (E - ‖κ‖) * (⟪η.1, η.1⟫_ℂ).re = (⟪η.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re at h1
    rw [hηsq] at h1
    linarith
  set Q : ℝ := (⟪η.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re
  -- Apply `lat_sum_rule` to `φ = s • η` with `s = -1 / (m * α)` and bound by `lat_shift_bound`.
  set s : ℝ := -(1 / (m * α))
  have hsr := lat_sum_rule hΛ hm e hL ψ hnorm heig μ ((s : ℂ) • η)
  have hshift := lat_shift_bound hΛ hm e hL hκ η
  have hφ_vel : (⟪((s : ℂ) • η).1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re = s * Q := by
    change (⟪(s : ℂ) • η.1, latVel hΛ hm e hL 0 μ ψ⟫_ℂ).re = _
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hφ_H0 : (⟪((s : ℂ) • η).1, (latFiberHam Λ hm e hL 0).toPMap ((s : ℂ) • η)⟫_ℂ).re -
      E * ‖((s : ℂ) • η).1‖ ^ 2 =
      s ^ 2 * ((⟪η.1, (latFiberHam Λ hm e hL 0).toPMap η⟫_ℂ).re - E * ‖η.1‖ ^ 2) := by
    rw [(latFiberHam Λ hm e hL 0).toPMap.map_smul]
    change (⟪(s : ℂ) • η.1, (s : ℂ) • (latFiberHam Λ hm e hL 0).toPMap η⟫_ℂ).re -
        E * ‖(s : ℂ) • η.1‖ ^ 2 = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hφ_vel, hφ_H0] at hsr
  have hQ_le : Q ≤ (m / 2) * α := by
    have hcomb : 0 ≤ 1 / (2 * m) + (2 / m) * (s * Q) + s ^ 2 * (α * Q) := by
      have h1 : s ^ 2 * ((⟪η.1, (latFiberHam Λ hm e hL 0).toPMap η⟫_ℂ).re - E * ‖η.1‖ ^ 2) ≤
          s ^ 2 * (α * Q) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        rwa [← hQ_eq] at hshift
      linarith
    have hsimp : (2 / m) * (s * Q) + s ^ 2 * (α * Q) = -(Q / (m ^ 2 * α)) := by
      dsimp only [s]; field_simp [hm.ne', hα_pos.ne']; ring
    rw [add_assoc, hsimp] at hcomb
    have hmul := mul_le_mul_of_nonneg_left (show Q / (m ^ 2 * α) ≤ 1 / (2 * m) by linarith)
      (show 0 ≤ m ^ 2 * α by positivity)
    have hlhs : m ^ 2 * α * (Q / (m ^ 2 * α)) = Q := by field_simp [hm.ne', hα_pos.ne']
    have hrhs : m ^ 2 * α * (1 / (2 * m)) = (m / 2) * α := by field_simp [hm.ne']
    linarith
  -- Part 1: `‖κ‖ ‖η‖² ≤ Q ≤ (m / 2) α`.
  have hH_neg_ge := latFiberHam_re_inner_ge_infSpectrum_zero hΛ hm e hL Pneg η
  have hη_sq_le : ‖η.1‖ ^ 2 ≤ (m / (2 * ‖κ‖)) * α := by
    have h1 : ‖κ‖ * ‖η.1‖ ^ 2 ≤ (m / 2) * α := by linarith
    have h2 : ‖η.1‖ ^ 2 ≤ ((m / 2) * α) / ‖κ‖ := (le_div_iff₀' hκ_pos).mpr h1
    have h3 : ((m / 2) * α) / ‖κ‖ = (m / (2 * ‖κ‖)) * α := by field_simp [hκ_pos.ne']
    linarith
  -- Part 2: `(1/(2m)) ∑_ρ ‖π_{1,ρ}(-κ) η‖² ≤ Re ⟪η, H_L(-κ) η⟫ ≤ Q + E ‖η‖²`.
  have hvel_le : ∑ ρ : Fin 3, ‖latVel hΛ hm e hL Pneg ρ η‖ ^ 2 ≤
      m ^ 2 * α * (1 + E / ‖κ‖) := by
    have hη_domP : η.1 ∈ (latFiberHam Λ hm e hL Pneg).toPMap.domain :=
      mem_latFiberHam_domain_of_zero hm e hL Pneg η.2
    have hre_eq := latFiberHam_re_inner_eq hΛ hm e hL Pneg ⟨η.1, hη_domP⟩
    have hHf_nn := latHf_re_inner_nonneg Λ hL
      ⟨η.1, latFiberHam_domain_le_latHf Λ hm e hL Pneg hη_domP⟩
    have hkin_le : (1 / (2 * m)) * ∑ ρ : Fin 3, ‖latVel hΛ hm e hL Pneg ρ η‖ ^ 2 ≤
        Q + E * ‖η.1‖ ^ 2 := by
      have hsum_eq : ∑ ρ : Fin 3, ‖latVel hΛ hm e hL Pneg ρ η‖ ^ 2 =
          ∑ ρ : Fin 3, ‖(Pneg ρ : ℂ) • η.1 -
            (latPf Λ L ρ).toPMap ⟨η.1, latFiberHam_domain_le_latPf hΛ hm e hL Pneg ρ hη_domP⟩ -
            (e : ℂ) • fieldOp (latCouplingVec Λ L ρ)
              ⟨η.1, latFiberHam_domain_le_createDomain Λ hm e hL Pneg _ hη_domP⟩‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => rfl
      have h1 : (1 / (2 * m)) * ∑ ρ : Fin 3, ‖latVel hΛ hm e hL Pneg ρ η‖ ^ 2 ≤
          (⟪η.1, (latFiberHam Λ hm e hL Pneg).toPMap ⟨η.1, hη_domP⟩⟫_ℂ).re := by
        rw [hsum_eq]; linarith
      have h2 : (⟪η.1, (latFiberHam Λ hm e hL Pneg).toPMap ⟨η.1, hη_domP⟩⟫_ℂ).re ≤
          Q + E * ‖η.1‖ ^ 2 := by
        have hnn : 0 ≤ ‖κ‖ * ‖η.1‖ ^ 2 := by positivity
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left
      (hkin_le.trans (add_le_add hQ_le (mul_le_mul_of_nonneg_left hη_sq_le hE0)))
      (show 0 ≤ 2 * m by positivity)
    have hlhs : 2 * m * (1 / (2 * m) * ∑ ρ : Fin 3, ‖latVel hΛ hm e hL Pneg ρ η‖ ^ 2) =
        ∑ ρ : Fin 3, ‖latVel hΛ hm e hL Pneg ρ η‖ ^ 2 := by field_simp [hm.ne']
    have hrhs : 2 * m * ((m / 2) * α + E * ((m / (2 * ‖κ‖)) * α)) =
        m ^ 2 * α * (1 + E / ‖κ‖) := by field_simp [hm.ne', hκ_pos.ne']
    linarith
  exact ⟨hη_sq_le, hvel_le⟩

/-- **Exact Resolvent-Difference Identity** for `R_L(κ') - R_L(κ)`. -/
theorem latRes_sub_latRes {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    {κ κ' : Vec3} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (y : FockSpace (LatSpace Λ L)) :
    latRes Λ hm e hL κ' y - latRes Λ hm e hL κ y =
      latRes Λ hm e hL κ'
        (((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3,
            ((κ' ρ - κ ρ : ℝ) : ℂ) •
              latVel hΛ hm e hL (-κ.ofLp) ρ
                ⟨latRes Λ hm e hL κ y, latRes_mem_domain_zero hΛ hm e hL hκ y⟩ +
          (((‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • latRes Λ hm e hL κ y) := by
  set Pκ : Fin 3 → ℝ := -κ.ofLp
  set Pκ' : Fin 3 → ℝ := -κ'.ofLp
  set η : (latFiberHam Λ hm e hL 0).toPMap.domain :=
    ⟨latRes Λ hm e hL κ y, latRes_mem_domain_zero hΛ hm e hL hκ y⟩
  set η' : (latFiberHam Λ hm e hL 0).toPMap.domain :=
    ⟨latRes Λ hm e hL κ' y, latRes_mem_domain_zero hΛ hm e hL hκ' y⟩
  set E := infSpectrum (latFiberHam Λ hm e hL 0).toPMap
  have hres' := (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ').1
  have hη_Pκ : η.1 ∈ (latFiberHam Λ hm e hL Pκ).toPMap.domain :=
    mem_latFiberHam_domain_of_zero hm e hL Pκ η.2
  have hη_Pκ' : η.1 ∈ (latFiberHam Λ hm e hL Pκ').toPMap.domain :=
    mem_latFiberHam_domain_of_zero hm e hL Pκ' η.2
  have hη'_Pκ' : η'.1 ∈ (latFiberHam Λ hm e hL Pκ').toPMap.domain :=
    mem_latFiberHam_domain_of_zero hm e hL Pκ' η'.2
  let d : (latFiberHam Λ hm e hL Pκ').toPMap.domain :=
    ⟨η'.1 - η.1, Submodule.sub_mem _ hη'_Pκ' hη_Pκ'⟩
  have hinv := resolvent_subScalar_apply hres' d
  have hact : (latFiberHam Λ hm e hL Pκ').toPMap d - ((E - ‖κ'‖ : ℝ) : ℂ) • d.1 =
      ((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL Pκ ρ η +
        (((‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • η.1 := by
    have hd_sub : d = ⟨η'.1, hη'_Pκ'⟩ - ⟨η.1, hη_Pκ'⟩ := Subtype.ext rfl
    rw [hd_sub, (latFiberHam Λ hm e hL Pκ').toPMap.map_sub]
    have hsp' : (latFiberHam Λ hm e hL Pκ').toPMap ⟨η'.1, hη'_Pκ'⟩ -
        ((E - ‖κ'‖ : ℝ) : ℂ) • η'.1 = y := latRes_apply_spec hΛ hm e hL hκ' y
    have hsp : (latFiberHam Λ hm e hL Pκ).toPMap ⟨η.1, hη_Pκ⟩ -
        ((E - ‖κ‖ : ℝ) : ℂ) • η.1 = y := latRes_apply_spec hΛ hm e hL hκ y
    have hH_diff : (latFiberHam Λ hm e hL Pκ).toPMap ⟨η.1, hη_Pκ⟩ -
        (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩ =
        ((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL Pκ ρ η -
          ((‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • η.1 := by
      rw [latFiberHam_apply_eq_zero_add hΛ hm e hL Pκ η,
        latFiberHam_apply_eq_zero_add hΛ hm e hL Pκ' η]
      have hv0 : ∀ ρ : Fin 3, latVel hΛ hm e hL 0 ρ η =
          latVel hΛ hm e hL Pκ ρ η + (κ ρ : ℂ) • η.1 := fun ρ => by
        have h := latVel_shift hΛ hm e hL 0 Pκ ρ η
        simpa [Pκ, Pi.neg_apply] using h
      have hsum_v : ∑ ρ : Fin 3, (Pκ ρ : ℂ) • latVel hΛ hm e hL 0 ρ η -
          ∑ ρ : Fin 3, (Pκ' ρ : ℂ) • latVel hΛ hm e hL 0 ρ η =
          (∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL Pκ ρ η) +
          (((∑ ρ : Fin 3, (κ' ρ - κ ρ) * κ ρ : ℝ)) : ℂ) • η.1 := by
        rw [← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [hv0 ρ, smul_add, smul_add, smul_smul, smul_smul]
        simp only [Pκ, Pκ', Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul]
        module
      have hnorm_diff : (∑ ρ : Fin 3, (Pκ ρ) ^ 2) / (2 * m) -
          (∑ ρ : Fin 3, (Pκ' ρ) ^ 2) / (2 * m) +
          (1 / m) * (∑ ρ : Fin 3, (κ' ρ - κ ρ) * κ ρ) = -(‖κ - κ'‖ ^ 2 / (2 * m)) := by
        rw [norm_sq_vec (κ - κ')]
        have hsum_eq : ∑ ρ : Fin 3, ((Pκ ρ) ^ 2 - (Pκ' ρ) ^ 2 + 2 * ((κ' ρ - κ ρ) * κ ρ)) =
            -(∑ ρ : Fin 3, ((κ - κ') ρ) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ρ _ => by
            simp only [Pκ, Pκ', Pi.neg_apply, PiLp.sub_apply]; ring
        have h1 : (∑ ρ : Fin 3, (Pκ ρ) ^ 2) / (2 * m) -
            (∑ ρ : Fin 3, (Pκ' ρ) ^ 2) / (2 * m) +
            (1 / m) * (∑ ρ : Fin 3, (κ' ρ - κ ρ) * κ ρ) =
            (∑ ρ : Fin 3, ((Pκ ρ) ^ 2 - (Pκ' ρ) ^ 2 + 2 * ((κ' ρ - κ ρ) * κ ρ))) / (2 * m) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          field_simp [hm.ne']
        rw [h1, hsum_eq, neg_div]
      have hLHS_simp :
          ((latFiberHam Λ hm e hL 0).toPMap η +
              ((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, (Pκ ρ : ℂ) • latVel hΛ hm e hL 0 ρ η +
              (((∑ ρ : Fin 3, (Pκ ρ) ^ 2) / (2 * m) : ℝ) : ℂ) • η.1) -
            ((latFiberHam Λ hm e hL 0).toPMap η +
              ((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, (Pκ' ρ : ℂ) • latVel hΛ hm e hL 0 ρ η +
              (((∑ ρ : Fin 3, (Pκ' ρ) ^ 2) / (2 * m) : ℝ) : ℂ) • η.1) =
          ((1 / m : ℝ) : ℂ) • (∑ ρ : Fin 3, (Pκ ρ : ℂ) • latVel hΛ hm e hL 0 ρ η -
              ∑ ρ : Fin 3, (Pκ' ρ : ℂ) • latVel hΛ hm e hL 0 ρ η) +
            (((∑ ρ : Fin 3, (Pκ ρ) ^ 2) / (2 * m) -
              (∑ ρ : Fin 3, (Pκ' ρ) ^ 2) / (2 * m) : ℝ) : ℂ) • η.1 := by
        rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
      rw [hLHS_simp, hsum_v, smul_add, smul_smul, ← Complex.ofReal_mul, add_assoc, ← add_smul,
        ← Complex.ofReal_add]
      have hsc : ((1 / m) * (∑ ρ : Fin 3, (κ' ρ - κ ρ) * κ ρ) +
          ((∑ ρ : Fin 3, (Pκ ρ) ^ 2) / (2 * m) -
            (∑ ρ : Fin 3, (Pκ' ρ) ^ 2) / (2 * m))) = -(‖κ - κ'‖ ^ 2 / (2 * m)) := by
        linarith
      rw [hsc, Complex.ofReal_neg, neg_smul]; abel
    have hstep1 :
        ((latFiberHam Λ hm e hL Pκ').toPMap ⟨η'.1, hη'_Pκ'⟩ -
          (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩) -
          ((E - ‖κ'‖ : ℝ) : ℂ) • (η'.1 - η.1) =
        ((latFiberHam Λ hm e hL Pκ).toPMap ⟨η.1, hη_Pκ⟩ -
          (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩) +
          ((‖κ‖ - ‖κ'‖ : ℝ) : ℂ) • η.1 := by
      have hEq1 : (latFiberHam Λ hm e hL Pκ').toPMap ⟨η'.1, hη'_Pκ'⟩ -
          ((E - ‖κ'‖ : ℝ) : ℂ) • η'.1 =
          (latFiberHam Λ hm e hL Pκ).toPMap ⟨η.1, hη_Pκ⟩ -
          ((E - ‖κ‖ : ℝ) : ℂ) • η.1 := hsp'.trans hsp.symm
      rw [Complex.ofReal_sub, Complex.ofReal_sub] at hEq1
      rw [smul_sub, Complex.ofReal_sub, Complex.ofReal_sub]
      calc ((latFiberHam Λ hm e hL Pκ').toPMap ⟨η'.1, hη'_Pκ'⟩ -
              (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩) -
            (((E : ℂ) - (‖κ'‖ : ℂ)) • η'.1 - ((E : ℂ) - (‖κ'‖ : ℂ)) • η.1)
          = ((latFiberHam Λ hm e hL Pκ').toPMap ⟨η'.1, hη'_Pκ'⟩ -
              ((E : ℂ) - (‖κ'‖ : ℂ)) • η'.1) -
            (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩ +
            ((E : ℂ) - (‖κ'‖ : ℂ)) • η.1 := by abel
        _ = ((latFiberHam Λ hm e hL Pκ).toPMap ⟨η.1, hη_Pκ⟩ -
              ((E : ℂ) - (‖κ‖ : ℂ)) • η.1) -
            (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩ +
            ((E : ℂ) - (‖κ'‖ : ℂ)) • η.1 := by rw [hEq1]
        _ = ((latFiberHam Λ hm e hL Pκ).toPMap ⟨η.1, hη_Pκ⟩ -
            (latFiberHam Λ hm e hL Pκ').toPMap ⟨η.1, hη_Pκ'⟩) +
            ((‖κ‖ : ℂ) - (‖κ'‖ : ℂ)) • η.1 := by module
    have hd_coe : ((⟨η'.1, hη'_Pκ'⟩ - ⟨η.1, hη_Pκ'⟩ : (latFiberHam Λ hm e hL Pκ').toPMap.domain) :
        FockSpace (LatSpace Λ L)) = η'.1 - η.1 := rfl
    rw [hd_coe, hstep1, hH_diff, Complex.ofReal_sub, Complex.ofReal_sub]; module
  rw [← hact]
  exact hinv.symm

/-- **Uniform Lipschitz Bound** for `κ ↦ R_L(κ) (π_{1,μ}(0) ψ_L)` on `{ε / 2 ≤ ‖κ‖ ≤ Λ}`,
with explicit `L`-independent Lipschitz constant. -/
theorem lat_resolvent_vel_lipschitz {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ε : ℝ} (hε : 0 < ε) {κ κ' : Vec3}
    (hκ_lo : ε / 2 ≤ ‖κ‖) (hκ_hi : ‖κ‖ ≤ Λ) (hκ'_lo : ε / 2 ≤ ‖κ'‖) (hκ'_hi : ‖κ'‖ ≤ Λ)
    (μ : Fin 3) :
    ‖latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
      latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ)‖ ≤
      ((2 / ε) *
        (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2))) +
          (1 + Λ / m) * Real.sqrt ((m / ε) * (1 + Λ / (2 * m))))) * ‖κ' - κ‖ := by
  have hκ_pos : 0 < ‖κ‖ := lt_of_lt_of_le (by positivity) hκ_lo
  have hκ'_pos : 0 < ‖κ'‖ := lt_of_lt_of_le (by positivity) hκ'_lo
  have hκ : κ ≠ 0 := norm_pos_iff.mp hκ_pos
  have hκ' : κ' ≠ 0 := norm_pos_iff.mp hκ'_pos
  set η : (latFiberHam Λ hm e hL 0).toPMap.domain :=
    ⟨latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ), latRes_mem_domain_zero hΛ hm e hL hκ _⟩
  have ⟨hη_sq, hvel_sq⟩ := lat_resolvent_vel_bounds hΛ hm e hL ψ hnorm heig hκ μ
  have hE_le := latFiberHam_infSpectrum_le_latEnergyBound hΛ hm e hL
  have hE_nn : 0 ≤ infSpectrum (latFiberHam Λ hm e hL 0).toPMap := by
    have : Nontrivial (FockSpace (LatSpace Λ L)) := nontrivial_fockSpace
    exact (le_infSpectrum_iff (latFiberHam Λ hm e hL 0).isSelfAdjoint
      ⟨0, latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0⟩ 0).mpr
      (latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0)
  have hα_le : 1 + ‖κ‖ / (2 * m) ≤ 1 + Λ / (2 * m) := by gcongr
  have hη_bd : ‖η.1‖ ≤ Real.sqrt ((m / ε) * (1 + Λ / (2 * m))) := by
    have h1 : m / (2 * ‖κ‖) ≤ m / ε := by
      have h2κ : ε ≤ 2 * ‖κ‖ := by linarith
      exact div_le_div_of_nonneg_left hm.le hε h2κ
    have hsq : ‖η.1‖ ^ 2 ≤ (m / ε) * (1 + Λ / (2 * m)) :=
      hη_sq.trans (mul_le_mul h1 hα_le (by positivity) (by positivity))
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
  have hvel_bd : ∀ ρ : Fin 3,
      ‖latVel hΛ hm e hL (-κ.ofLp) ρ η‖ ≤
        m * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2))) := fun ρ => by
    have hsingle : ‖latVel hΛ hm e hL (-κ.ofLp) ρ η‖ ^ 2 ≤
        ∑ ν : Fin 3, ‖latVel hΛ hm e hL (-κ.ofLp) ν η‖ ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 3 => ‖latVel hΛ hm e hL (-κ.ofLp) ν η‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ρ)
    have hEb := latEnergyBound_nonneg (Λ := Λ) hm e
    have hE_div : infSpectrum (latFiberHam Λ hm e hL 0).toPMap / ‖κ‖ ≤
        latEnergyBound Λ m e / (ε / 2) :=
      div_le_div₀ hEb hE_le (by positivity) hκ_lo
    have hsq : ‖latVel hΛ hm e hL (-κ.ofLp) ρ η‖ ^ 2 ≤
        (m * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul hα_le (add_le_add_left hE_div 1) (by positivity) (by positivity))
        (sq_nonneg m)
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hR_norm : ‖latRes Λ hm e hL κ'‖ ≤ 2 / ε := by
    have h1 := (latRes_mem_resolventSet_and_norm_le hΛ hm e hL hκ').2
    have h2 : ‖κ'‖⁻¹ ≤ 2 / ε := by
      rw [inv_le_iff_one_le_mul₀ hκ'_pos, div_mul_eq_mul_div, one_le_div hε]; linarith
    exact h1.trans h2
  rw [latRes_sub_latRes hΛ hm e hL hκ hκ']
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have harg_le :
      ‖((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL (-κ.ofLp) ρ η +
          (((‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • η.1‖ ≤
        (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2))) +
          (1 + Λ / m) * Real.sqrt ((m / ε) * (1 + Λ / (2 * m)))) * ‖κ' - κ‖ := by
    have hterm1 : ‖((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL (-κ.ofLp) ρ η‖ ≤
        3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2))) * ‖κ' - κ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 / m) * ‖∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL (-κ.ofLp) ρ η‖
          ≤ (1 / m) * ∑ ρ : Fin 3, ‖((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL (-κ.ofLp) ρ η‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (1 / m) * ∑ ρ : Fin 3, |κ' ρ - κ ρ| * ‖latVel hΛ hm e hL (-κ.ofLp) ρ η‖ := by
            congr 1; refine Finset.sum_congr rfl fun ρ _ => by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (1 / m) * ∑ _ρ : Fin 3, ‖κ' - κ‖ *
              (m * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2)))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => ?_) (by positivity)
            have hc : |κ' ρ - κ ρ| ≤ ‖κ' - κ‖ := by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (κ' - κ) ρ
            exact mul_le_mul hc (hvel_bd ρ) (norm_nonneg _) (norm_nonneg _)
        _ = 3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2))) * ‖κ' - κ‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm.ne']; ring
    have hterm2 : ‖(((‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • η.1‖ ≤
        (1 + Λ / m) * Real.sqrt ((m / ε) * (1 + Λ / (2 * m))) * ‖κ' - κ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |(‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m)| ≤ (1 + Λ / m) * ‖κ' - κ‖ := by
        have h1 : |‖κ‖ - ‖κ'‖| ≤ ‖κ' - κ‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le κ' κ
        have h2 : ‖κ - κ'‖ ≤ 2 * Λ := by
          calc ‖κ - κ'‖ ≤ ‖κ‖ + ‖κ'‖ := norm_sub_le κ κ'
            _ ≤ 2 * Λ := by linarith
        have h3 : |‖κ - κ'‖ ^ 2 / (2 * m)| ≤ (Λ / m) * ‖κ' - κ‖ := by
          rw [abs_of_nonneg (by positivity), norm_sub_rev κ κ']
          have hsq : ‖κ' - κ‖ ^ 2 ≤ (2 * Λ) * ‖κ' - κ‖ := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (by rwa [norm_sub_rev] at h2) (norm_nonneg _)
          have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * m by positivity)
          have heq : 2 * Λ * ‖κ' - κ‖ / (2 * m) = (Λ / m) * ‖κ' - κ‖ := by field_simp [hm.ne']
          linarith
        calc |(‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m)|
            ≤ |‖κ‖ - ‖κ'‖| + |‖κ - κ'‖ ^ 2 / (2 * m)| := abs_sub _ _
          _ ≤ ‖κ' - κ‖ + (Λ / m) * ‖κ' - κ‖ := add_le_add h1 h3
          _ = (1 + Λ / m) * ‖κ' - κ‖ := by ring
      calc |(‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m)| * ‖η.1‖
          ≤ ((1 + Λ / m) * ‖κ' - κ‖) * Real.sqrt ((m / ε) * (1 + Λ / (2 * m))) :=
            mul_le_mul habs hη_bd (norm_nonneg _) (by positivity)
        _ = (1 + Λ / m) * Real.sqrt ((m / ε) * (1 + Λ / (2 * m))) * ‖κ' - κ‖ := by ring
    calc ‖((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL (-κ.ofLp) ρ η +
            (((‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • η.1‖
        ≤ ‖((1 / m : ℝ) : ℂ) • ∑ ρ : Fin 3, ((κ' ρ - κ ρ : ℝ) : ℂ) • latVel hΛ hm e hL (-κ.ofLp) ρ η‖ +
          ‖(((‖κ‖ - ‖κ'‖) - ‖κ - κ'‖ ^ 2 / (2 * m) : ℝ) : ℂ) • η.1‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  calc ‖latRes Λ hm e hL κ'‖ * _
      ≤ (2 / ε) * ((3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε / 2))) +
            (1 + Λ / m) * Real.sqrt ((m / ε) * (1 + Λ / (2 * m)))) * ‖κ' - κ‖) :=
        mul_le_mul hR_norm harg_le (norm_nonneg _) (by positivity)
    _ = _ := by ring

end UniformResolventBounds

/-! ### Section 5: Isometric Cube Embedding, Exact `dΓ` Representation, and Uniform Bounds -/

section LatticeEmbeddingAndBounds

/-- Ambient 3D complex vector-field photon space `L²(ℝ³; ℂ³)`. -/
abbrev AmbientPhotonSpace := Lp Vec3C 2 (volume : Measure Vec3)

lemma volume_latCube_ne_top {L : ℕ} (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    (volume : Measure Vec3) (latCube L n) ≠ ∞ := by
  rw [volume_latCube hL n]
  exact ENNReal.ofReal_ne_top

lemma volume_real_latCube {L : ℕ} (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    (volume : Measure Vec3).real (latCube L n) = (latSpacing L) ^ 3 := by
  rw [Measure.real, volume_latCube_toReal hL n]

/-- Scale factor `δ_L^{-3/2} = (√(δ_L³))⁻¹` making piecewise-constant cube embedding isometric. -/
def latCubeScale (L : ℕ) : ℝ := (Real.sqrt ((latSpacing L) ^ 3))⁻¹

lemma latCubeScale_pos {L : ℕ} (hL : 1 ≤ L) : 0 < latCubeScale L := by
  unfold latCubeScale
  have hδ := latSpacing_pos hL
  positivity

lemma latCubeScale_sq_mul_vol {L : ℕ} (hL : 1 ≤ L) :
    (latSpacing L) ^ 3 * (latCubeScale L) ^ 2 = 1 := by
  unfold latCubeScale
  have hδ := latSpacing_pos hL
  rw [inv_pow, Real.sq_sqrt (pow_nonneg hδ.le 3)]
  exact mul_inv_cancel₀ (pow_ne_zero 3 hδ.ne')

private lemma indicatorConstLp_zero' {s : Set Vec3} (hs : MeasurableSet s)
    (hμs : (volume : Measure Vec3) s ≠ ∞) :
    indicatorConstLp 2 hs hμs (0 : Vec3C) = 0 := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3)) (hs := hs)
    (hμs := hμs) (c := (0 : Vec3C)), Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k h1 h2
  rw [h1, h2]; simp

private lemma indicatorConstLp_smul' {s : Set Vec3} (hs : MeasurableSet s)
    (hμs : (volume : Measure Vec3) s ≠ ∞) (c : ℂ) (v : Vec3C) :
    indicatorConstLp 2 hs hμs (c • v) = c • indicatorConstLp 2 hs hμs v := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3)) (hs := hs)
    (hμs := hμs) (c := c • v),
    Lp.coeFn_smul c (indicatorConstLp 2 hs hμs v),
    indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3)) (hs := hs)
    (hμs := hμs) (c := v)] with k h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hks : k ∈ s <;> simp [hks]

/-- Underlying linear map of the isometric cube embedding `ι_L : LatSpace Λ L → L²(ℝ³; ℂ³)`. -/
def latEmbedLinear (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    LatSpace Λ L →ₗ[ℂ] AmbientPhotonSpace where
  toFun ϕ :=
    ∑ n : latModes Λ L,
      indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
        ((latCubeScale L : ℂ) • (ϕ.ofLp n).1)
  map_add' ϕ ψ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [indicatorConstLp_add, ← smul_add]
    rfl
  map_smul' c ϕ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← indicatorConstLp_smul']
    congr 1
    change (latCubeScale L : ℂ) • (c • (ϕ.ofLp n).1) = c • ((latCubeScale L : ℂ) • (ϕ.ofLp n).1)
    rw [smul_comm]

/-- Isometric piecewise-constant momentum-cube embedding `ι_L : LatSpace Λ L →ₗᵢ[ℂ] L²(ℝ³; ℂ³)`. -/
def latEmbed (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    LatSpace Λ L →ₗᵢ[ℂ] AmbientPhotonSpace where
  toLinearMap := latEmbedLinear Λ hL
  norm_map' ϕ := by
    have hsq : ‖latEmbedLinear Λ hL ϕ‖ ^ 2 = ‖ϕ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), latSpace_norm_sq]
      change (⟪∑ n : latModes Λ L,
          indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
            ((latCubeScale L : ℂ) • (ϕ.ofLp n).1),
        ∑ m : latModes Λ L,
          indicatorConstLp 2 (measurableSet_latCube L m.1) (volume_latCube_ne_top hL m.1)
            ((latCubeScale L : ℂ) • (ϕ.ofLp m).1)⟫_ℂ).re = _
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_sum, Finset.sum_eq_single n]
      · rw [L2.inner_indicatorConstLp_indicatorConstLp (measurableSet_latCube L n.1)
            (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
            (volume_latCube_ne_top hL n.1),
          Set.inter_self, volume_real_latCube hL n.1, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, Complex.real_smul, ← mul_assoc, ← mul_assoc,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        have hre : (⟪(ϕ.ofLp n).1, (ϕ.ofLp n).1⟫_ℂ).re = ‖ϕ.ofLp n‖ ^ 2 := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
        rw [hre]
        have h1 : (latSpacing L) ^ 3 * latCubeScale L * latCubeScale L = 1 := by
          have := latCubeScale_sq_mul_vol hL; rw [sq] at this; linarith
        rw [h1, one_mul]
      · intro m _ hmn
        rw [L2.inner_indicatorConstLp_indicatorConstLp (measurableSet_latCube L n.1)
            (measurableSet_latCube L m.1) (volume_latCube_ne_top hL n.1)
            (volume_latCube_ne_top hL m.1)]
        have hdisj : latCube L n.1 ∩ latCube L m.1 = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp (disjoint_latCube hL (Subtype.coe_ne_coe.mpr hmn.symm))
        rw [hdisj, measureReal_empty, zero_smul]
      · intro h; exact (h (Finset.mem_univ n)).elim
    nlinarith [norm_nonneg (latEmbedLinear Λ hL ϕ), norm_nonneg ϕ]

lemma latEmbed_apply_latModeVec (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (n : latModes Λ L)
    (w : LatFiber L n.1) :
    latEmbed Λ hL (latModeVec Λ L n w) =
      indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
        ((latCubeScale L : ℂ) • w.1) := by
  change ∑ m : latModes Λ L,
      indicatorConstLp 2 (measurableSet_latCube L m.1) (volume_latCube_ne_top hL m.1)
        ((latCubeScale L : ℂ) • ((latModeVec Λ L n w).ofLp m).1) = _
  rw [Finset.sum_eq_single n]
  · simp [latModeVec]
  · intro m _ hmn
    have h0 : ((latModeVec Λ L n w).ofLp m).1 = 0 := by
      simp [latModeVec, hmn]; rfl
    rw [h0, smul_zero, indicatorConstLp_zero']
  · intro h; exact (h (Finset.mem_univ n)).elim

lemma latEmbed_coeFn_ae (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ϕ : LatSpace Λ L) :
    (latEmbed Λ hL ϕ : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ∑ n : latModes Λ L,
        Set.indicator (latCube L n.1) (fun _ => (latCubeScale L : ℂ) • (ϕ.ofLp n).1) k := by
  have hsum_ae :
      ∀ s : Finset (latModes Λ L),
        ((∑ n ∈ s, indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
            ((latCubeScale L : ℂ) • (ϕ.ofLp n).1) : AmbientPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume]
        fun k => ∑ n ∈ s,
          Set.indicator (latCube L n.1) (fun _ => (latCubeScale L : ℂ) • (ϕ.ofLp n).1) k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero Vec3C 2 volume
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
          (indicatorConstLp 2 (measurableSet_latCube L a.1) (volume_latCube_ne_top hL a.1)
            ((latCubeScale L : ℂ) • (ϕ.ofLp a).1))
          (∑ n ∈ s, indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
            ((latCubeScale L : ℂ) • (ϕ.ofLp n).1)),
        indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
          (hs := measurableSet_latCube L a.1) (hμs := volume_latCube_ne_top hL a.1)
          (c := (latCubeScale L : ℂ) • (ϕ.ofLp a).1), ih] with k hadd ha_eq hs_eq
      simp only [Pi.add_apply] at hadd ⊢
      rw [hadd, ha_eq, hs_eq]
  exact hsum_ae Finset.univ

lemma latCubeScale_mul_couplingCoeff {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) :
    latCubeScale L * (2 * r * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (2 * (2 * Real.pi) ^ 3 * r))⁻¹ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  have hδ := latSpacing_pos hL
  have hrpow : (2 * r * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * r * (L : ℝ) ^ 3))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [hrpow, latCubeScale, ← mul_inv, ← Real.sqrt_mul (pow_nonneg hδ.le 3)]
  congr 2
  unfold latSpacing
  field_simp [hL_pos.ne']

lemma latEmbed_latCouplingVec_ae (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (μ : Fin 3) :
    (latEmbed Λ hL (latCouplingVec Λ L μ) : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ∑ n : latModes Λ L,
        Set.indicator (latCube L n.1)
          (fun _ => (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖))⁻¹ : ℝ) : ℂ) •
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ))) k := by
  filter_upwards [latEmbed_coeFn_ae Λ hL (latCouplingVec Λ L μ)] with k hk
  rw [hk]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hkn : k ∈ latCube L n.1
  · rw [Set.indicator_of_mem hkn, Set.indicator_of_mem hkn]
    have hkn_pos : 0 < ‖latMom L n.1‖ := norm_latMom_pos hL ((mem_latModes_iff hL).mp n.2).1
    change (latCubeScale L : ℂ) •
        ((((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
          vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ))) = _
    rw [smul_smul, ← Complex.ofReal_mul, latCubeScale_mul_couplingCoeff hL hkn_pos]
  · rw [Set.indicator_of_notMem hkn, Set.indicator_of_notMem hkn]

/-! #### Polarization-Free Parseval Frame and Exact `dΓ(ι_L† Q ι_L)` Formula -/

/-- Transverse polarization fiber vector `P_⊥(κ_L(n)) e_α ∈ LatFiber L n`. -/
def latTransverseFiber (L : ℕ) (n : Fin 3 → ℤ) (α : Fin 3) : LatFiber L n :=
  ⟨vecToComplex 3 (transverseProj (latMom L n) (stdBasis α)), by
    change ∑ ν : Fin 3, (latMom L n ν : ℂ) *
        vecToComplex 3 (transverseProj (latMom L n) (stdBasis α)) ν = 0
    rw [vecToComplex_transverseProj]
    exact transverseProjC_ortho (latMom L n) (vecToComplex 3 (stdBasis α))⟩

/-- Transverse Parseval-frame vector at lattice mode `n` and Cartesian coordinate `α : Fin 3`:
`e_{n,α} = latModeVec n (P_⊥(κ_L(n)) e_α)`. -/
def latTransverseVec (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (α : Fin 3) : LatSpace Λ L :=
  latModeVec Λ L n (latTransverseFiber L n.1 α)

lemma latTransverseVec_apply_same (Λ : ℝ) (L : ℕ) (n : latModes Λ L) (α β : Fin 3) :
    ((latTransverseVec Λ L n α).ofLp n).1 β =
      (transverseProj (latMom L n.1) (stdBasis α) β : ℂ) := by
  unfold latTransverseVec latModeVec latTransverseFiber
  simp [vecToComplex]

lemma latTransverseVec_apply_ne (Λ : ℝ) (L : ℕ) {n m : latModes Λ L} (h : m ≠ n) (α β : Fin 3) :
    ((latTransverseVec Λ L n α).ofLp m).1 β = 0 := by
  unfold latTransverseVec latModeVec
  simp [h]; rfl

lemma inner_latTransverseVec_left (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (n : latModes Λ L) (α : Fin 3)
    (ϕ : LatSpace Λ L) :
    ⟪latTransverseVec Λ L n α, ϕ⟫_ℂ = (ϕ.ofLp n).1 α := by
  unfold latTransverseVec
  rw [inner_latModeVec_left]
  change ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)), (ϕ.ofLp n).1⟫_ℂ = _
  rw [vecToComplex_transverseProj]
  have hκ : latMom L n.1 ≠ 0 := latMom_ne_zero hL ((mem_latModes_iff hL).mp n.2).1
  simp only [transverseProjC, hκ, ↓reduceIte, inner_sub_left, inner_smul_left]
  have hortho : ⟪vecToComplex 3 (latMom L n.1), (ϕ.ofLp n).1⟫_ℂ = 0 := by
    rw [inner_vecToComplex_left]; exact (ϕ.ofLp n).2
  rw [hortho, mul_zero, sub_zero]
  rw [PiLp.inner_apply, Finset.sum_eq_single α]
  · simp [vecToComplex, stdBasis]
  · intro β _ hβα; simp [vecToComplex, stdBasis, hβα]
  · intro h; exact (h (Finset.mem_univ α)).elim

private lemma latSpace_sum_apply {Λ : ℝ} {L : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LatSpace Λ L) (m : latModes Λ L) (β : Fin 3) :
    (((∑ i ∈ s, f i).ofLp m).1 : Vec3C) β = ∑ i ∈ s, (((f i).ofLp m).1 : Vec3C) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (((f a).ofLp m).1 : Vec3C) β + (((∑ i ∈ s, f i).ofLp m).1 : Vec3C) β = _
    rw [ih]

/-- Exact Parseval-frame resolution of the identity on `LatSpace Λ L` (no polarization choice). -/
lemma latTransverseVec_parseval (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ϕ : LatSpace Λ L) :
    ∑ n : latModes Λ L, ∑ α : Fin 3,
      ⟪latTransverseVec Λ L n α, ϕ⟫_ℂ • latTransverseVec Λ L n α = ϕ := by
  apply latSpace_ext
  intro m β
  rw [latSpace_sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [latSpace_sum_apply]
    simp_rw [inner_latTransverseVec_left Λ hL m _ ϕ]
    have hterm : ∀ α : Fin 3,
        (((ϕ.ofLp m).1 α • latTransverseVec Λ L m α).ofLp m).1 β =
          (ϕ.ofLp m).1 α * (transverseProj (latMom L m.1) (stdBasis α) β : ℂ) := fun α => by
      change (ϕ.ofLp m).1 α * ((latTransverseVec Λ L m α).ofLp m).1 β = _
      rw [latTransverseVec_apply_same]
    simp_rw [hterm]
    have hproj_eq : transverseProjC (latMom L m.1) ((ϕ.ofLp m).1) = (ϕ.ofLp m).1 :=
      transverseProjC_eq_self_of_ortho (latMom_ne_zero hL ((mem_latModes_iff hL).mp m.2).1)
        (ϕ.ofLp m).2
    have hvec_sum : ∀ (s : Finset (Fin 3)) (v : Fin 3 → Vec3C) (ν : Fin 3),
        (∑ α ∈ s, v α) ν = ∑ α ∈ s, v α ν := fun s v ν => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    have hv_decomp : (ϕ.ofLp m).1 = ∑ α : Fin 3, (ϕ.ofLp m).1 α • vecToComplex 3 (stdBasis α) := by
      ext ν
      rw [hvec_sum, Finset.sum_eq_single ν]
      · simp [vecToComplex, stdBasis]
      · intro α _ hαν; simp [vecToComplex, stdBasis, hαν.symm]
      · intro h; exact (h (Finset.mem_univ ν)).elim
    have hP_sum : ∀ s : Finset (Fin 3),
        transverseProjC (latMom L m.1)
          (∑ α ∈ s, (ϕ.ofLp m).1 α • vecToComplex 3 (stdBasis α)) =
        ∑ α ∈ s, (ϕ.ofLp m).1 α • transverseProjC (latMom L m.1) (vecToComplex 3 (stdBasis α)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, transverseProjC_add, transverseProjC_smul, ih]
    have hβ := congrArg (fun v : Vec3C => v β) (hproj_eq.symm.trans (by
      rw [hv_decomp, hP_sum Finset.univ]))
    rw [hvec_sum] at hβ
    rw [hβ]
    refine Finset.sum_congr rfl fun α _ => ?_
    change (ϕ.ofLp m).1 α * (transverseProj (latMom L m.1) (stdBasis α) β : ℂ) =
      (ϕ.ofLp m).1 α * transverseProjC (latMom L m.1) (vecToComplex 3 (stdBasis α)) β
    rw [← vecToComplex_transverseProj]; rfl
  · intro n _ hnm
    rw [latSpace_sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    change ⟪latTransverseVec Λ L n α, ϕ⟫_ℂ * ((latTransverseVec Λ L n α).ofLp m).1 β = 0
    rw [latTransverseVec_apply_ne Λ L hnm.symm α β, mul_zero]
  · intro h; exact (h (Finset.mem_univ m)).elim

/-- Exact operator representation of `dGammaSectorBounded (k + 1) B` in any finite Parseval frame
`{e_i}` (`∑ i, ⟪e_i, f⟫ • e_i = f`). -/
theorem dGammaSectorBounded_eq_sum_create_annihilate
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {ι : Type*} [Fintype ι] (e : ι → ℌ)
    (hparseval : ∀ f : ℌ, ∑ i : ι, ⟪e i, f⟫_ℂ • e i = f)
    (k : ℕ) (B : ℌ →L[ℂ] ℌ) :
    dGammaSectorBounded (k + 1) B =
      ∑ i : ι, ∑ j : ι,
        ⟪e i, B (e j)⟫_ℂ • ((createSector k (e i)).comp (annihilateSector k (e j))) := by
  classical
  refine ext_symPow fun g => ?_
  have hcr_sum : ∀ (s : Finset ι) (c : ι → ℂ),
      ∑ i ∈ s, c i • createSector k (e i) (SymHilbert.symPow k g) =
        createSector k (∑ i ∈ s, c i • e i) (SymHilbert.symPow k g) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : createSector k (0 : ℌ) = 0 := by
        have := createSector_smul k (0 : ℂ) (0 : ℌ); simpa using this
      simp [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, createSector_add, createSector_smul,
        add_apply, smul_apply, ih]
  have hLHS : dGammaSectorBounded (k + 1) B (SymHilbert.symPow (k + 1) g) =
      (Real.sqrt (k + 1 : ℝ) : ℂ) • createSector k (B g) (SymHilbert.symPow k g) := by
    rw [← SymHilbert.symTprod_const (k + 1) g, dGammaSectorBounded_symTprod,
      ← SymHilbert.symTprod_const k g, createSector_symTprod, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hterm : ∀ j : Fin (k + 1),
        SymHilbert.symTprod (Function.update (fun _ : Fin (k + 1) => g) j (B g)) =
          SymHilbert.symTprod (Fin.cons (B g) (fun _ : Fin k => g)) := fun j => by
      let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
      have hcomp : Function.update (fun _ : Fin (k + 1) => g) j (B g) =
          (Fin.cons (B g) (fun _ : Fin k => g)) ∘ σ := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [σ]
        · have h0 : σ i ≠ 0 := by
            intro h
            have := congrArg σ h
            simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
            exact hij this
          obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero h0
          simp only [Function.comp_apply, Function.update_of_ne hij, ← hr, Fin.cons_succ]
      rw [hcomp]
      exact SymHilbert.symTprod_perm σ _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast; rfl
  rw [hLHS]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    annihilateSector_symPow, map_smul, smul_smul]
  have hpull :
      ∑ i : ι, ∑ j : ι,
        (⟪e i, B (e j)⟫_ℂ * ((Real.sqrt (k + 1 : ℝ) : ℂ) * ⟪e j, g⟫_ℂ)) •
          createSector k (e i) (SymHilbert.symPow k g) =
      (Real.sqrt (k + 1 : ℝ) : ℂ) •
        ∑ i : ι, (∑ j : ι, ⟪e i, B (e j)⟫_ℂ * ⟪e j, g⟫_ℂ) •
          createSector k (e i) (SymHilbert.symPow k g) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]; congr 1; ring
  rw [hpull, hcr_sum]
  have hBg : ∀ i : ι, ∑ j : ι, ⟪e i, B (e j)⟫_ℂ * ⟪e j, g⟫_ℂ = ⟪e i, B g⟫_ℂ := fun i => by
    conv_rhs => rw [← hparseval g]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  simp_rw [hBg]
  rw [hparseval (B g)]

/-- Exact pullback of `dGammaSectorBounded` by a linear isometry `U : ℌ₁ →ₗᵢ[ℂ] ℌ₂`. -/
theorem map_adjoint_comp_dGammaSectorBounded_comp_map
    {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (k : ℕ) (Q : ℌ₂ →L[ℂ] ℌ₂) :
    (SymHilbert.map k (ContinuousLinearMap.adjoint U.toContinuousLinearMap)).comp
      ((dGammaSectorBounded k Q).comp (SymHilbert.map k U.toContinuousLinearMap)) =
    dGammaSectorBounded k
      (((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp Q).comp
        U.toContinuousLinearMap) := by
  have hU_left : ∀ v : ℌ₁, ContinuousLinearMap.adjoint U.toContinuousLinearMap (U v) = v := fun v => by
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_map w v
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod, dGammaSectorBounded_symTprod,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; funext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij, hU_left]

lemma latHf_domain_le_numberOp (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    (latHf Λ L).toPMap.domain ≤ (numberOp (LatSpace Λ L)).toPMap.domain := by
  intro ψ hψ
  rw [numberOp_mem_domain_iff]
  have hδ := latSpacing_pos hL
  have hsum_Hf : Summable fun n : ℕ => ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ ^ 2 := by
    have h1 := hψ.2
    refine h1.congr fun n => ?_
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap)
      (dGammaSector_ofCLM n (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))
    have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
    have heq := @hfun (ψ n) (hψ.1 n) trivial
    exact congrArg (fun v => ‖v‖ ^ 2) heq
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (hsum_Hf.mul_left ((latSpacing L) ^ 2)⁻¹)
  have hlower : (latSpacing L) * (n : ℝ) * ‖ψ n‖ ^ 2 ≤
      (⟪ψ n, dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)⟫_ℂ).re := by
    have hge := (dGammaSector_isSemiboundedBelow n (latOmegaOp Λ L)
      (latOmegaOp_isSemiboundedBelow_spacing Λ hL)).2
      ⟨ψ n, hψ.1 n⟩
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap)
      (dGammaSector_ofCLM n (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))
    have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
    have heq := @hfun (ψ n) (hψ.1 n) trivial
    dsimp only [latOmegaOp] at hge
    rw [heq] at hge
    change (n : ℝ) * latSpacing L * ‖ψ n‖ ^ 2 ≤
      (⟪ψ n, dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)⟫_ℂ).re at hge
    linarith
  have hcs : (⟪ψ n, dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)⟫_ℂ).re ≤
      ‖ψ n‖ * ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases h0 : ‖ψ n‖ = 0
  · simp [h0]; positivity
  · have hpos : 0 < ‖ψ n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hlin : latSpacing L * (n : ℝ) * ‖ψ n‖ ≤ ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ := by
      nlinarith
    have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hlin
    rw [mul_pow, mul_pow] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg (latSpacing L)))
    have hcancel : (latSpacing L ^ 2)⁻¹ * (latSpacing L ^ 2 * (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) =
        (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2 := by field_simp [hδ.ne']
    linarith

lemma secondQuantIsometry_mem_dGamma_ofCLM
    {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (Q : ℌ₂ →L[ℂ] ℌ₂) (hQ : IsSelfAdjoint Q)
    {ψ : FockSpace ℌ₁} (hψ : ψ ∈ (numberOp ℌ₁).toPMap.domain) :
    secondQuantIsometry U ψ ∈ (dGamma (SelfAdjointOperator.ofCLM Q hQ)).toPMap.domain := by
  have hnum : Summable fun n : ℕ => ((n : ℝ) ^ 2) * ‖ψ n‖ ^ 2 :=
    (numberOp_mem_domain_iff ψ).mp hψ
  have hdom_n : ∀ n : ℕ,
      secondQuantIsometry U ψ n ∈ (dGammaSector n (SelfAdjointOperator.ofCLM Q hQ)).toPMap.domain := fun n => by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ₂) => S.toPMap.domain)
      (dGammaSector_ofCLM n Q hQ)
    rw [h]; trivial
  refine ⟨hdom_n, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (hnum.mul_left (‖Q‖ ^ 2))
  have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ₂) => S.toPMap)
    (dGammaSector_ofCLM n Q hQ)
  have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
  have heq : (dGammaSector n (SelfAdjointOperator.ofCLM Q hQ)).toPMap
      ⟨secondQuantIsometry U ψ n, hdom_n n⟩ =
      dGammaSectorBounded n Q (SymHilbert.map n U.toContinuousLinearMap (ψ n)) :=
    @hfun (secondQuantIsometry U ψ n) (hdom_n n) trivial
  rw [heq]
  set u : SymHilbert n ℌ₂ := SymHilbert.map n U.toContinuousLinearMap (ψ n)
  have hu_norm : ‖u‖ = ‖ψ n‖ := (SymHilbert.mapIsometry n U).norm_map (ψ n)
  have hnorm : ‖dGammaSectorBounded n Q u‖ ≤ (n : ℝ) * ‖Q‖ * ‖ψ n‖ := by
    calc ‖dGammaSectorBounded n Q u‖
        ≤ ‖dGammaSectorBounded n Q‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (dGammaSectorBounded n Q) u
      _ ≤ ((n : ℝ) * ‖Q‖) * ‖ψ n‖ := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_right (norm_dGammaSectorBounded_le n Q) (norm_nonneg _)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  calc ‖dGammaSectorBounded n Q u‖ ^ 2
      ≤ ((n : ℝ) * ‖Q‖ * ‖ψ n‖) ^ 2 := hsq
    _ = ‖Q‖ ^ 2 * ((n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) := by ring

lemma secondQuantIsometry_latEmbed_mem_dGamma_ofCLM {Λ : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (Q : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace) (hQ : IsSelfAdjoint Q)
    {ψ : FockSpace (LatSpace Λ L)} (hψ : ψ ∈ (latHf Λ L).toPMap.domain) :
    secondQuantIsometry (latEmbed Λ hL) ψ ∈
      (dGamma (SelfAdjointOperator.ofCLM Q hQ)).toPMap.domain :=
  secondQuantIsometry_mem_dGamma_ofCLM (latEmbed Λ hL) Q hQ (latHf_domain_le_numberOp Λ hL hψ)

private lemma tsum_finsetSum_complex {α : Type*} (s : Finset α) (f : α → ℕ → ℂ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    (∑' k : ℕ, ∑ a ∈ s, f a k) = ∑ a ∈ s, ∑' k : ℕ, f a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Summable.tsum_add (hf a (Finset.mem_insert_self _ _))
      (summable_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

private lemma inner_map_dGammaSectorBounded_parseval
    {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    {ι : Type*} [Fintype ι] (e : ι → ℌ₁)
    (hparseval : ∀ f : ℌ₁, ∑ i : ι, ⟪e i, f⟫_ℂ • e i = f)
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (Q : ℌ₂ →L[ℂ] ℌ₂) (k : ℕ) (u : SymHilbert (k + 1) ℌ₁) :
    ⟪SymHilbert.map (k + 1) U.toContinuousLinearMap u,
      dGammaSectorBounded (k + 1) Q (SymHilbert.map (k + 1) U.toContinuousLinearMap u)⟫_ℂ =
    ∑ p : ι, ∑ q : ι,
      ⟪U (e p), Q (U (e q))⟫_ℂ *
        ⟪annihilateSector k (e p) u, annihilateSector k (e q) u⟫_ℂ := by
  let B : ℌ₁ →L[ℂ] ℌ₁ :=
    ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp Q).comp U.toContinuousLinearMap
  have hB_inner : ∀ p q : ι, ⟪e p, B (e q)⟫_ℂ = ⟪U (e p), Q (U (e q))⟫_ℂ := fun p q => by
    dsimp only [B, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_right U.toContinuousLinearMap (e p) (Q (U (e q)))
  have hpull : ⟪SymHilbert.map (k + 1) U.toContinuousLinearMap u,
        dGammaSectorBounded (k + 1) Q (SymHilbert.map (k + 1) U.toContinuousLinearMap u)⟫_ℂ =
      ⟪u, dGammaSectorBounded (k + 1) B u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, SymHilbert.map_adjoint]
    have hcomp := congrArg (fun T => T u)
      (map_adjoint_comp_dGammaSectorBounded_comp_map U (k + 1) Q)
    simpa only [ContinuousLinearMap.comp_apply, B] using congrArg (inner ℂ u) hcomp
  rw [hpull, dGammaSectorBounded_eq_sum_create_annihilate e hparseval k B]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hB_inner p q, inner_createSector_right]

/-- Abstract Parseval-frame formula for `⟪Γ(U) ψ, dΓ(Q) Γ(U) ψ⟫`. -/
theorem inner_secondQuantIsometry_dGamma_ofCLM_parseval
    {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    {ι : Type*} [Fintype ι] (e : ι → ℌ₁)
    (hparseval : ∀ f : ℌ₁, ∑ i : ι, ⟪e i, f⟫_ℂ • e i = f)
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (Q : ℌ₂ →L[ℂ] ℌ₂) (hQ : IsSelfAdjoint Q)
    (ψ : (numberOp ℌ₁).toPMap.domain) (hcr : ∀ i : ι, ψ.1 ∈ createDomain (e i)) :
    ⟪secondQuantIsometry U ψ.1,
      (dGamma (SelfAdjointOperator.ofCLM Q hQ)).toPMap
        ⟨secondQuantIsometry U ψ.1,
          secondQuantIsometry_mem_dGamma_ofCLM U Q hQ ψ.2⟩⟫_ℂ =
    ∑ p : ι, ∑ q : ι,
      ⟪U (e p), Q (U (e q))⟫_ℂ *
      ⟪annihilate (e p) ⟨ψ.1, hcr p⟩, annihilate (e q) ⟨ψ.1, hcr q⟩⟫_ℂ := by
  set Φ : FockSpace ℌ₂ := secondQuantIsometry U ψ.1
  set Ψ : FockSpace ℌ₂ := (dGamma (SelfAdjointOperator.ofCLM Q hQ)).toPMap
    ⟨Φ, secondQuantIsometry_mem_dGamma_ofCLM U Q hQ ψ.2⟩
  rw [lp.inner_eq_tsum]
  have hsumm_lhs : Summable fun k : ℕ => ⟪Φ k, Ψ k⟫_ℂ := lp.summable_inner (𝕜 := ℂ) Φ Ψ
  have hterm0 : ⟪Φ 0, Ψ 0⟫_ℂ = 0 := by
    have hΨ0 : Ψ 0 = dGammaSectorBounded 0 Q (Φ 0) :=
      dGamma_ofCLM_apply Q hQ ⟨Φ, secondQuantIsometry_mem_dGamma_ofCLM U Q hQ ψ.2⟩ 0
    rw [hΨ0]
    have h0 : dGammaSectorBounded 0 Q (Φ 0) = 0 := by
      apply (SymHilbert.toTensor 0).injective
      rw [toTensor_dGammaSectorBounded, map_zero]
      simp [TensorPowerHilbert.dGammaBounded]
    rw [h0, inner_zero_right]
  rw [← hsumm_lhs.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0, zero_add]
  have hterm_succ : ∀ k : ℕ, ⟪Φ (k + 1), Ψ (k + 1)⟫_ℂ =
      ∑ p : ι, ∑ q : ι,
        ⟪U (e p), Q (U (e q))⟫_ℂ *
          ⟪annihilate (e p) ⟨ψ.1, hcr p⟩ k, annihilate (e q) ⟨ψ.1, hcr q⟩ k⟫_ℂ := fun k => by
    have hΨk : Ψ (k + 1) = dGammaSectorBounded (k + 1) Q (Φ (k + 1)) :=
      dGamma_ofCLM_apply Q hQ ⟨Φ, secondQuantIsometry_mem_dGamma_ofCLM U Q hQ ψ.2⟩ (k + 1)
    rw [hΨk]
    change ⟪SymHilbert.map (k + 1) U.toContinuousLinearMap (ψ.1 (k + 1)),
        dGammaSectorBounded (k + 1) Q
          (SymHilbert.map (k + 1) U.toContinuousLinearMap (ψ.1 (k + 1)))⟫_ℂ = _
    exact inner_map_dGammaSectorBounded_parseval e hparseval U Q k (ψ.1 (k + 1))
  simp_rw [hterm_succ]
  have hsumm_pq : ∀ p q : ι,
      Summable fun k : ℕ =>
        ⟪U (e p), Q (U (e q))⟫_ℂ *
          ⟪annihilate (e p) ⟨ψ.1, hcr p⟩ k, annihilate (e q) ⟨ψ.1, hcr q⟩ k⟫_ℂ := fun p q =>
    (lp.summable_inner (𝕜 := ℂ)
      (annihilate (e p) ⟨ψ.1, hcr p⟩) (annihilate (e q) ⟨ψ.1, hcr q⟩)).mul_left _
  rw [tsum_finsetSum_complex Finset.univ _ fun p _ => summable_sum fun q _ => hsumm_pq p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [tsum_finsetSum_complex Finset.univ _ fun q _ => hsumm_pq p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tsum_mul_left, ← lp.inner_eq_tsum (𝕜 := ℂ)]

/-- **Master Exact `dΓ` Formula**: for any bounded self-adjoint `Q` on `AmbientPhotonSpace` and
any `ψ ∈ D(latHf Λ L)`, the expectation `⟪Γ(ι_L) ψ, dΓ(Q) Γ(ι_L) ψ⟫` is an exact finite bilinear
sum over the polarization-free Parseval frame `{latTransverseVec Λ L n α}`. -/
theorem inner_secondQuantIsometry_dGamma_ofCLM {Λ : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (Q : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace) (hQ : IsSelfAdjoint Q)
    (ψ : (latHf Λ L).toPMap.domain) :
    ⟪secondQuantIsometry (latEmbed Λ hL) ψ.1,
      (dGamma (SelfAdjointOperator.ofCLM Q hQ)).toPMap
        ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1,
          secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL Q hQ ψ.2⟩⟫_ℂ =
    ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
      ⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2),
        Q (latEmbed Λ hL (latTransverseVec Λ L q.1 q.2))⟫_ℂ *
      ⟪annihilate (latTransverseVec Λ L p.1 p.2)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩,
        annihilate (latTransverseVec Λ L q.1 q.2)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩⟫_ℂ :=
  inner_secondQuantIsometry_dGamma_ofCLM_parseval
    (fun p : latModes Λ L × Fin 3 => latTransverseVec Λ L p.1 p.2)
    (fun f => by rw [Fintype.sum_prod_type]; exact latTransverseVec_parseval Λ hL f)
    (latEmbed Λ hL) Q hQ
    ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩
    (fun p => latHf_domain_le_createDomain Λ hL (latTransverseVec Λ L p.1 p.2) ψ.2)

/-! #### Vector Annihilation Field `latAnnField` and Integral Identities -/

/-- Piecewise-constant Fock-valued annihilation field `F_L(k, α)` on `ℝ³ × Fin 3`. -/
def latAnnField (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ψ : (latHf Λ L).toPMap.domain)
    (k : Vec3) (α : Fin 3) : FockSpace (LatSpace Λ L) :=
  ∑ n : latModes Λ L,
    Set.indicator (latCube L n.1)
      (fun _ => (latCubeScale L : ℂ) •
        annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩)
      k

lemma latAnnField_of_mem_latCube (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ψ : (latHf Λ L).toPMap.domain)
    {n : latModes Λ L} {k : Vec3} (hk : k ∈ latCube L n.1) (α : Fin 3) :
    latAnnField Λ hL ψ k α =
      (latCubeScale L : ℂ) •
        annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩ := by
  unfold latAnnField
  rw [Finset.sum_eq_single n]
  · rw [Set.indicator_of_mem hk]
  · intro m _ hmn
    have hnot : k ∉ latCube L m.1 :=
      Set.disjoint_left.mp (disjoint_latCube hL (Subtype.coe_ne_coe.mpr hmn.symm)) hk
    rw [Set.indicator_of_notMem hnot]
  · intro h; exact (h (Finset.mem_univ n)).elim

lemma latAnnField_eq_zero_of_notMem (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ψ : (latHf Λ L).toPMap.domain)
    {k : Vec3} (hk : ∀ n : latModes Λ L, k ∉ latCube L n.1) (α : Fin 3) :
    latAnnField Λ hL ψ k α = 0 := by
  unfold latAnnField
  exact Finset.sum_eq_zero fun n _ => Set.indicator_of_notMem (hk n) _

/-- Self-consistency of `P_⊥(κ_L(n))` acting on `a(latTransverseVec Λ L n ·) ψ`:
since `P_⊥(κ_L(n))` is real symmetric idempotent,
`∑_ν (P_⊥(κ_L(n)) e_ν)_α • a(e_{n,ν}) ψ = a(e_{n,α}) ψ`. -/
lemma sum_transverseProj_smul_annihilate_latTransverseVec (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) (n : latModes Λ L) (α : Fin 3) :
    ∑ ν : Fin 3,
      ((transverseProj (latMom L n.1) (stdBasis ν) α : ℝ) : ℂ) •
        annihilate (latTransverseVec Λ L n ν)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩ =
      annihilate (latTransverseVec Λ L n α)
        ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩ := by
  have hvec : ∑ ν : Fin 3,
      ((transverseProj (latMom L n.1) (stdBasis ν) α : ℝ) : ℂ) • latTransverseVec Λ L n ν =
      latTransverseVec Λ L n α := by
    apply latSpace_ext; intro m β
    rw [latSpace_sum_apply]
    by_cases hmn : m = n
    · subst hmn
      have hterm : ∀ ν : Fin 3,
          ((((transverseProj (latMom L m.1) (stdBasis ν) α : ℝ) : ℂ) •
              latTransverseVec Λ L m ν).ofLp m).1 β =
            ((transverseProj (latMom L m.1) (stdBasis ν) α *
              transverseProj (latMom L m.1) (stdBasis ν) β : ℝ) : ℂ) := fun ν => by
        change ((transverseProj (latMom L m.1) (stdBasis ν) α : ℝ) : ℂ) *
            ((latTransverseVec Λ L m ν).ofLp m).1 β = _
        rw [latTransverseVec_apply_same, Complex.ofReal_mul]
      rw [latTransverseVec_apply_same]
      simp_rw [hterm, ← Complex.ofReal_sum]
      congr 1
      have hsymm : ∀ ν : Fin 3,
          transverseProj (latMom L m.1) (stdBasis ν) α =
            transverseProj (latMom L m.1) (stdBasis α) ν := fun ν => by
        have h1 : transverseProj (latMom L m.1) (stdBasis ν) α =
            ⟪stdBasis α, transverseProj (latMom L m.1) (stdBasis ν)⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single α]
          · simp [stdBasis]
          · intro j _ hj; simp [stdBasis, hj.symm]
          · intro h; exact (h (Finset.mem_univ α)).elim
        have h2 : transverseProj (latMom L m.1) (stdBasis α) ν =
            ⟪stdBasis ν, transverseProj (latMom L m.1) (stdBasis α)⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single ν]
          · simp [stdBasis]
          · intro j _ hj; simp [stdBasis, hj.symm]
          · intro h; exact (h (Finset.mem_univ ν)).elim
        rw [h1, inner_transverseProj_symm, real_inner_comm, ← h2]
      have hreal : ∑ ν : Fin 3,
            transverseProj (latMom L m.1) (stdBasis α) ν *
              transverseProj (latMom L m.1) (stdBasis β) ν =
          ⟪transverseProj (latMom L m.1) (stdBasis α),
            transverseProj (latMom L m.1) (stdBasis β)⟫_ℝ := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun ν _ => mul_comm _ _
      simp_rw [hsymm]
      have hsymm2 : ∀ ν : Fin 3,
          transverseProj (latMom L m.1) (stdBasis ν) β =
            transverseProj (latMom L m.1) (stdBasis β) ν := fun ν => by
        have h1 : transverseProj (latMom L m.1) (stdBasis ν) β =
            ⟪stdBasis β, transverseProj (latMom L m.1) (stdBasis ν)⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single β]
          · simp [stdBasis]
          · intro j _ hj; simp [stdBasis, hj.symm]
          · intro h; exact (h (Finset.mem_univ β)).elim
        have h2 : transverseProj (latMom L m.1) (stdBasis β) ν =
            ⟪stdBasis ν, transverseProj (latMom L m.1) (stdBasis β)⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single ν]
          · simp [stdBasis]
          · intro j _ hj; simp [stdBasis, hj.symm]
          · intro h; exact (h (Finset.mem_univ ν)).elim
        rw [h1, inner_transverseProj_symm, real_inner_comm, ← h2]
      simp_rw [hsymm2, hreal, inner_transverseProj_symm, transverseProj_idempotent]
      rw [real_inner_comm, PiLp.inner_apply, Finset.sum_eq_single β]
      · simp [stdBasis]; exact (hsymm β).symm
      · intro j _ hj; simp [stdBasis, hj.symm]
      · intro h; exact (h (Finset.mem_univ β)).elim
    · rw [latTransverseVec_apply_ne Λ L hmn α β]
      refine Finset.sum_eq_zero fun ν _ => ?_
      change ((transverseProj (latMom L n.1) (stdBasis ν) α : ℝ) : ℂ) *
          ((latTransverseVec Λ L n ν).ofLp m).1 β = 0
      rw [latTransverseVec_apply_ne Λ L hmn ν β, mul_zero]
  apply lp.ext; funext k
  rw [lp.coeFn_sum, Finset.sum_apply]
  change ∑ ν : Fin 3,
      ((transverseProj (latMom L n.1) (stdBasis ν) α : ℝ) : ℂ) •
        annihilateSector k (latTransverseVec Λ L n ν) (ψ.1 (k + 1)) =
      annihilateSector k (latTransverseVec Λ L n α) (ψ.1 (k + 1))
  conv_rhs => rw [← hvec]
  have hsum_ann : ∀ (s : Finset (Fin 3)) (c : Fin 3 → ℝ),
      annihilateSector k (∑ ν ∈ s, (c ν : ℂ) • latTransverseVec Λ L n ν) (ψ.1 (k + 1)) =
        ∑ ν ∈ s, (c ν : ℂ) • annihilateSector k (latTransverseVec Λ L n ν) (ψ.1 (k + 1)) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : annihilateSector k (0 : LatSpace Λ L) = 0 := by
        have := annihilateSector_smul k (0 : ℂ) (0 : LatSpace Λ L); simpa using this
      simp [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, annihilateSector_add, annihilateSector_smul,
        Complex.conj_ofReal, add_apply, smul_apply, ih]
  exact (hsum_ann Finset.univ _).symm

/-- Exact lattice transversality of `latAnnField` on every cube `latCube L n`:
`∑_α κ_L(n)_α • F_L(k, α) = 0`. -/
lemma sum_latMom_smul_latAnnField_eq_zero (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) {n : latModes Λ L} {k : Vec3} (hk : k ∈ latCube L n.1) :
    ∑ α : Fin 3, (latMom L n.1 α : ℂ) • latAnnField Λ hL ψ k α = 0 := by
  simp_rw [latAnnField_of_mem_latCube Λ hL ψ hk, smul_comm (latMom L n.1 _ : ℂ) (latCubeScale L : ℂ),
    ← Finset.smul_sum]
  suffices h0 : ∑ α : Fin 3, (latMom L n.1 α : ℂ) •
      annihilate (latTransverseVec Λ L n α)
        ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩ = 0 by
    rw [h0, smul_zero]
  have hvec0 : ∑ α : Fin 3, (latMom L n.1 α : ℂ) • latTransverseVec Λ L n α = 0 := by
    apply latSpace_ext; intro m β
    rw [latSpace_sum_apply]
    change ∑ α : Fin 3, (((latMom L n.1 α : ℂ) • latTransverseVec Λ L n α).ofLp m).1 β = 0
    by_cases hmn : m = n
    · subst hmn
      have hterm : ∀ α : Fin 3,
          (((latMom L m.1 α : ℂ) • latTransverseVec Λ L m α).ofLp m).1 β =
            ((latMom L m.1 α * transverseProj (latMom L m.1) (stdBasis β) α : ℝ) : ℂ) := fun α => by
        change (latMom L m.1 α : ℂ) * ((latTransverseVec Λ L m α).ofLp m).1 β = _
        rw [latTransverseVec_apply_same, Complex.ofReal_mul]
        congr 2
        have h1 : transverseProj (latMom L m.1) (stdBasis α) β =
            ⟪stdBasis β, transverseProj (latMom L m.1) (stdBasis α)⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single β]
          · simp [stdBasis]
          · intro j _ hj; simp [stdBasis, hj.symm]
          · intro h; exact (h (Finset.mem_univ β)).elim
        have h2 : transverseProj (latMom L m.1) (stdBasis β) α =
            ⟪stdBasis α, transverseProj (latMom L m.1) (stdBasis β)⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single α]
          · simp [stdBasis]
          · intro j _ hj; simp [stdBasis, hj.symm]
          · intro h; exact (h (Finset.mem_univ α)).elim
        rw [h1, inner_transverseProj_symm, real_inner_comm, ← h2]
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hortho : ∑ α : Fin 3, latMom L m.1 α * transverseProj (latMom L m.1) (stdBasis β) α = 0 := by
        have h := inner_left_transverseProj (latMom L m.1) (stdBasis β)
        rw [PiLp.inner_apply] at h
        simpa [mul_comm] using h
      rw [hortho, Complex.ofReal_zero]
    · refine Finset.sum_eq_zero fun α _ => ?_
      change (latMom L n.1 α : ℂ) * ((latTransverseVec Λ L n α).ofLp m).1 β = 0
      rw [latTransverseVec_apply_ne Λ L hmn α β, mul_zero]
  apply lp.ext; funext j
  rw [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply]
  change ∑ α : Fin 3, (latMom L n.1 α : ℂ) •
      annihilateSector j (latTransverseVec Λ L n α) (ψ.1 (j + 1)) = 0
  have hsum_ann : ∀ (s : Finset (Fin 3)) (c : Fin 3 → ℝ),
      annihilateSector j (∑ α ∈ s, (c α : ℂ) • latTransverseVec Λ L n α) (ψ.1 (j + 1)) =
        ∑ α ∈ s, (c α : ℂ) • annihilateSector j (latTransverseVec Λ L n α) (ψ.1 (j + 1)) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : annihilateSector j (0 : LatSpace Λ L) = 0 := by
        have := annihilateSector_smul j (0 : ℂ) (0 : LatSpace Λ L); simpa using this
      simp [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, annihilateSector_add, annihilateSector_smul,
        Complex.conj_ofReal, add_apply, smul_apply, ih]
  rw [← hsum_ann Finset.univ _, hvec0]
  have h0 : annihilateSector j (0 : LatSpace Λ L) = 0 := by
    have := annihilateSector_smul j (0 : ℂ) (0 : LatSpace Λ L); simpa using this
  simp [h0]

lemma sum_norm_sq_latAnnField_eq_indicator (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) (k : Vec3) :
    ∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2 =
      ∑ n : latModes Λ L,
        Set.indicator (latCube L n.1)
          (fun _ => (latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2)
          k := by
  by_cases hex : ∃ n : latModes Λ L, k ∈ latCube L n.1
  · obtain ⟨n, hn⟩ := hex
    rw [Finset.sum_eq_single n]
    · rw [Set.indicator_of_mem hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [latAnnField_of_mem_latCube Λ hL ψ hn α, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (latCubeScale_pos hL).le, mul_pow]
    · intro m _ hmn
      have hnot : k ∉ latCube L m.1 :=
        Set.disjoint_left.mp (disjoint_latCube hL (Subtype.coe_ne_coe.mpr hmn.symm)) hn
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact (h (Finset.mem_univ n)).elim
  · push Not at hex
    have hL0 : ∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [latAnnField_eq_zero_of_notMem Λ hL ψ hex α]; simp
    have hR0 : ∑ n : latModes Λ L,
        Set.indicator (latCube L n.1)
          (fun _ => (latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2)
          k = 0 :=
      Finset.sum_eq_zero fun n _ => Set.indicator_of_notMem (hex n) _
    rw [hL0, hR0]

lemma integrableOn_sum_norm_sq_latAnnField (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) (S : Set Vec3) :
    IntegrableOn (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2) S volume := by
  have heq : (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2) =
      fun k => ∑ n : latModes Λ L,
        Set.indicator (latCube L n.1)
          (fun _ => (latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2) k :=
    funext (sum_norm_sq_latAnnField_eq_indicator Λ hL ψ)
  rw [heq]
  exact integrable_finsetSum _ fun n _ =>
    ((integrableOn_const (hs := volume_latCube_ne_top hL n.1)).integrable_indicator
      (measurableSet_latCube L n.1)).integrableOn

lemma setIntegral_sum_norm_sq_latAnnField (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) {S : Set Vec3} (_hS : MeasurableSet S) :
    ∫ k in S, (∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2) =
      ∑ n : latModes Λ L,
        (volume : Measure Vec3).real (S ∩ latCube L n.1) *
          ((latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2) := by
  simp_rw [sum_norm_sq_latAnnField_eq_indicator Λ hL ψ]
  have hint_n : ∀ n : latModes Λ L,
      Integrable (Set.indicator (latCube L n.1)
          (fun _ => (latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2))
        (volume.restrict S) := fun n =>
    ((integrableOn_const (hs := volume_latCube_ne_top hL n.1)).integrable_indicator
      (measurableSet_latCube L n.1)).integrableOn
  rw [integral_finsetSum _ fun n _ => hint_n n]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [setIntegral_indicator (measurableSet_latCube L n.1), setIntegral_const, smul_eq_mul,
    Set.inter_comm]

/-- Exact total photon-number expectation identity in terms of `latAnnField`:
`Re ⟪ψ, N_L ψ⟫ = ∑_{n, α} ‖a(e_{n,α}) ψ‖² = ∫_{ℝ³} ∑_α ‖latAnnField ψ k α‖² dk`. -/
theorem re_inner_numberOp_eq_integral_latAnnField (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) :
    (⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩⟫_ℂ).re =
      ∑ n : latModes Λ L, ∑ α : Fin 3,
        ‖annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 ∧
    (⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩⟫_ℂ).re =
      ∫ k : Vec3, (∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2) := by
  have hQ_id : IsSelfAdjoint (ContinuousLinearMap.id ℂ AmbientPhotonSpace) :=
    ContinuousLinearMap.adjoint_id
  have hmaster := inner_secondQuantIsometry_dGamma_ofCLM hL
    (ContinuousLinearMap.id ℂ AmbientPhotonSpace) hQ_id ψ
  have hlhs_eq :
      ⟪secondQuantIsometry (latEmbed Λ hL) ψ.1,
        (dGamma (SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ AmbientPhotonSpace) hQ_id)).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL _ hQ_id ψ.2⟩⟫_ℂ =
      ⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [dGamma_ofCLM_apply, secondQuantIsometry_apply, numberOp_apply]
    have hId : dGammaSectorBounded k (ContinuousLinearMap.id ℂ AmbientPhotonSpace) =
        (k : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert k AmbientPhotonSpace) := by
      refine SymHilbert.ext_symTprod fun x => ?_
      rw [dGammaSectorBounded_symTprod, smul_apply, ContinuousLinearMap.id_apply]
      have hupd : ∀ j : Fin k, Function.update x j (x j) = x := fun j => Function.update_eq_self j x
      simp_rw [ContinuousLinearMap.id_apply, hupd, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hId, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, inner_smul_right]
    congr 1
    exact (SymHilbert.mapIsometry k (latEmbed Λ hL)).inner_map_map (ψ.1 k) (ψ.1 k)
  rw [hlhs_eq] at hmaster
  have hrhs_eq :
      (∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
        ⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2),
          (ContinuousLinearMap.id ℂ AmbientPhotonSpace)
            (latEmbed Λ hL (latTransverseVec Λ L q.1 q.2))⟫_ℂ *
        ⟪annihilate (latTransverseVec Λ L p.1 p.2)
            ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩,
          annihilate (latTransverseVec Λ L q.1 q.2)
            ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩⟫_ℂ).re =
      ∑ n : latModes Λ L, ∑ α : Fin 3,
        ‖annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ContinuousLinearMap.id_apply, (latEmbed Λ hL).inner_map_map]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    -- For fixed `n`, only `n' = n` survives because modes are orthogonal.
    have hinner_mode : ∀ (α : Fin 3) (m : latModes Λ L) (β : Fin 3),
        ⟪latTransverseVec Λ L n α, latTransverseVec Λ L m β⟫_ℂ =
          if m = n then ((transverseProj (latMom L n.1) (stdBasis β) α : ℝ) : ℂ) else 0 := fun α m β => by
      rw [inner_latTransverseVec_left Λ hL n α]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; exact latTransverseVec_apply_same Λ L m β α
      · simp only [hmn, ↓reduceIte]; exact latTransverseVec_apply_ne Λ L (Ne.symm hmn) β α
    have hcollapse : ∀ α : Fin 3,
        ∑ m : latModes Λ L, ∑ β : Fin 3,
          ⟪latTransverseVec Λ L n α, latTransverseVec Λ L m β⟫_ℂ *
            ⟪annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩,
              annihilate (latTransverseVec Λ L m β)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩⟫_ℂ =
        ⟪annihilate (latTransverseVec Λ L n α)
            ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩,
          annihilate (latTransverseVec Λ L n α)
            ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩⟫_ℂ := fun α => by
      simp_rw [hinner_mode]
      rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte]
        have hpull : ∑ β : Fin 3,
            ((transverseProj (latMom L n.1) (stdBasis β) α : ℝ) : ℂ) *
              ⟪annihilate (latTransverseVec Λ L n α)
                  ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩,
                annihilate (latTransverseVec Λ L n β)
                  ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩⟫_ℂ =
            ⟪annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩,
              ∑ β : Fin 3, ((transverseProj (latMom L n.1) (stdBasis β) α : ℝ) : ℂ) •
                annihilate (latTransverseVec Λ L n β)
                  ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩⟫_ℂ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun β _ => (inner_smul_right _ _ _).symm
        rw [hpull, sum_transverseProj_smul_annihilate_latTransverseVec Λ hL ψ n α]
      · intro m _ hmn; simp [hmn]
      · intro h; exact (h (Finset.mem_univ n)).elim
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcollapse α, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have h1 : (⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩⟫_ℂ).re =
      ∑ n : latModes Λ L, ∑ α : Fin 3,
        ‖annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 := by
    rw [hmaster]; exact hrhs_eq
  have h2 : ∫ k : Vec3, (∑ α : Fin 3, ‖latAnnField Λ hL ψ k α‖ ^ 2) =
      ∑ n : latModes Λ L, ∑ α : Fin 3,
        ‖annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 := by
    rw [← setIntegral_univ, setIntegral_sum_norm_sq_latAnnField Λ hL ψ MeasurableSet.univ]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Set.univ_inter, volume_real_latCube hL n.1, ← mul_assoc, latCubeScale_sq_mul_vol hL, one_mul]
  exact ⟨h1, h1.trans h2.symm⟩

/-- Pointwise pull-through formula for `latAnnField` on every cube `latCube L n` (`n : latModes Λ L`). -/
theorem latAnnField_pullthrough {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {n : latModes Λ L} {k : Vec3} (hk : k ∈ latCube L n.1) (α : Fin 3) :
    latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α =
      (((e / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖))⁻¹ : ℝ) : ℂ) •
        ∑ μ : Fin 3, ((transverseProj (latMom L n.1) (stdBasis μ) α : ℝ) : ℂ) •
          latRes Λ hm e hL (latMom L n.1) (latVel hΛ hm e hL 0 μ ψ) := by
  rw [latAnnField_of_mem_latCube Λ hL _ hk α]
  have hpt := lat_pullthrough hΛ hm e hL ψ heig n (latTransverseFiber L n.1 α)
  dsimp only at hpt
  change (latCubeScale L : ℂ) •
      annihilate (latTransverseVec Λ L n α)
        ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL 0 _ ψ.2⟩ = _
  rw [latTransverseVec, hpt, smul_smul, ← Complex.ofReal_mul]
  have hinner : ∀ μ : Fin 3,
      ⟪latModeVec Λ L n (latTransverseFiber L n.1 α), latCouplingVec Λ L μ⟫_ℂ =
      (((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((transverseProj (latMom L n.1) (stdBasis μ) α : ℝ) : ℂ) := fun μ => by
    have h := inner_latTransverseVec_left Λ hL n α (latCouplingVec Λ L μ)
    change ⟪latTransverseVec Λ L n α, latCouplingVec Λ L μ⟫_ℂ = _
    rw [h]
    change (((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ)) α = _
    rfl
  simp_rw [hinner, ← smul_smul, ← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
  congr 1
  have hkn_pos : 0 < ‖latMom L n.1‖ := norm_latMom_pos hL ((mem_latModes_iff hL).mp n.2).1
  have hsc := latCubeScale_mul_couplingCoeff hL hkn_pos
  congr 1
  calc latCubeScale L * (e / m) * (2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ))
      = (e / m) * (latCubeScale L * (2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ))) := by ring
    _ = (e / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖))⁻¹ := by rw [hsc]

/-- Uniform pull-through constant `C_pt(Λ, m, e)` dominating `‖κ_L(n)‖² ∑_α ‖F_L(k, α)‖²`. -/
def latPullthroughConst (Λ m e : ℝ) : ℝ :=
  27 * (e / m) ^ 2 * ((m / 2) * (1 + Λ / (2 * m))) / (2 * (2 * Real.pi) ^ 3)

lemma latPullthroughConst_nonneg {Λ m : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (e : ℝ) :
    0 ≤ latPullthroughConst Λ m e := by
  unfold latPullthroughConst; positivity

/-- Pointwise uniform `‖κ_L(n)‖⁻²` upper bound on `∑_α ‖latAnnField ψ_L k α‖²`. -/
theorem sum_norm_sq_latAnnField_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {n : latModes Λ L} {k : Vec3} (hk : k ∈ latCube L n.1) :
    ∑ α : Fin 3,
      ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α‖ ^ 2 ≤
      latPullthroughConst Λ m e * (‖latMom L n.1‖ ^ 2)⁻¹ := by
  have hkn_ne : latMom L n.1 ≠ 0 := latMom_ne_zero hL ((mem_latModes_iff hL).mp n.2).1
  have hkn_pos : 0 < ‖latMom L n.1‖ := norm_pos_iff.mpr hkn_ne
  have hkn_le : ‖latMom L n.1‖ ≤ Λ := ((mem_latModes_iff hL).mp n.2).2
  have hres_bd : ∀ μ : Fin 3,
      ‖latRes Λ hm e hL (latMom L n.1) (latVel hΛ hm e hL 0 μ ψ)‖ ^ 2 ≤
        (m / (2 * ‖latMom L n.1‖)) * (1 + Λ / (2 * m)) := fun μ => by
    have h1 := (lat_resolvent_vel_bounds hΛ hm e hL ψ hnorm heig hkn_ne μ).1
    have h2 : 1 + ‖latMom L n.1‖ / (2 * m) ≤ 1 + Λ / (2 * m) := by gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hcoord : ∀ α : Fin 3,
      ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α‖ ^ 2 ≤
        ((e / m) ^ 2 / (2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖)) *
          (3 * ∑ μ : Fin 3,
            ‖latRes Λ hm e hL (latMom L n.1) (latVel hΛ hm e hL 0 μ ψ)‖ ^ 2) := fun α => by
    rw [latAnnField_pullthrough hΛ hm e hL ψ heig hk α, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖),
      ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : ‖∑ μ : Fin 3, ((transverseProj (latMom L n.1) (stdBasis μ) α : ℝ) : ℂ) •
          latRes Λ hm e hL (latMom L n.1) (latVel hΛ hm e hL 0 μ ψ)‖ ≤
        ∑ μ : Fin 3, ‖latRes Λ hm e hL (latMom L n.1) (latVel hΛ hm e hL 0 μ ψ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hp1 : |transverseProj (latMom L n.1) (stdBasis μ) α| ≤ 1 := by
        have h1 : |transverseProj (latMom L n.1) (stdBasis μ) α| ≤
            ‖transverseProj (latMom L n.1) (stdBasis μ)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (transverseProj (latMom L n.1) (stdBasis μ)) α
        have h2 := norm_transverseProj_le (latMom L n.1) (stdBasis μ)
        have h3 : ‖stdBasis μ‖ = 1 := norm_stdBasis μ
        linarith
      exact mul_le_of_le_one_left (norm_nonneg _) hp1
    have hcs3 : ∀ f : Fin 3 → ℝ, (∑ μ : Fin 3, f μ) ^ 2 ≤ 3 * ∑ μ : Fin 3, (f μ) ^ 2 := fun f => by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 1 - f 2), sq_nonneg (f 2 - f 0)]
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr htri).trans
      (hcs3 _)
  calc ∑ α : Fin 3,
        ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α‖ ^ 2
      ≤ ∑ _α : Fin 3,
          ((e / m) ^ 2 / (2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖)) *
            (3 * ∑ μ : Fin 3,
              ‖latRes Λ hm e hL (latMom L n.1) (latVel hΛ hm e hL 0 μ ψ)‖ ^ 2) :=
        Finset.sum_le_sum fun α _ => hcoord α
    _ ≤ ∑ _α : Fin 3,
          ((e / m) ^ 2 / (2 * (2 * Real.pi) ^ 3 * ‖latMom L n.1‖)) *
            (3 * ∑ _μ : Fin 3, (m / (2 * ‖latMom L n.1‖)) * (1 + Λ / (2 * m))) := by
        refine Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hres_bd μ) (by norm_num))
          (by positivity)
    _ = latPullthroughConst Λ m e * (‖latMom L n.1‖ ^ 2)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold latPullthroughConst
        field_simp [hkn_pos.ne', Real.pi_ne_zero]
        ring

/-- Uniform `L`-independent photon-number bound constant `C_N(Λ, m, e)`. -/
def latNumberBound (Λ m e : ℝ) : ℝ :=
  latPullthroughConst Λ m e * (864 * (Λ + 2 * Real.pi))

lemma latNumberBound_nonneg {Λ m : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (e : ℝ) :
    0 ≤ latNumberBound Λ m e := by
  unfold latNumberBound
  have h1 := latPullthroughConst_nonneg hΛ hm e
  positivity

/-- Mode-level pull-through norm-squared bound:
`∑_α ‖a(latTransverseVec Λ L n α) ψ_L‖² ≤ latPullthroughConst Λ m e * δ_L³ * ‖κ_L(n)‖⁻²`. -/
lemma sum_norm_sq_annihilate_latTransverseVec_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    (n : latModes Λ L) :
    ∑ α : Fin 3,
      ‖annihilate (latTransverseVec Λ L n α)
        ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2 ≤
      latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹) := by
  have hk_mem : latMom L n.1 ∈ latCube L n.1 := by
    rw [mem_latCube_iff]; intro μ; have hδ := latSpacing_pos hL; constructor <;> linarith
  have hpt := sum_norm_sq_latAnnField_le hΛ hm e hL ψ hnorm heig hk_mem
  have hlhs : ∑ α : Fin 3,
      ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ (latMom L n.1) α‖ ^ 2 =
      (latCubeScale L) ^ 2 * ∑ α : Fin 3,
        ‖annihilate (latTransverseVec Λ L n α)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
            (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [latAnnField_of_mem_latCube Λ hL _ hk_mem α, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (latCubeScale_pos hL).le, mul_pow]
  rw [hlhs] at hpt
  have hmul := mul_le_mul_of_nonneg_left hpt (pow_nonneg (latSpacing_pos hL).le 3)
  rw [← mul_assoc, latCubeScale_sq_mul_vol hL, one_mul] at hmul
  calc _ ≤ (latSpacing L) ^ 3 * (latPullthroughConst Λ m e * (‖latMom L n.1‖ ^ 2)⁻¹) := hmul
    _ = latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹) := by ring

/-- **Uniform Photon-Number Bound**: for every `L ≥ 1` and every unit ground state `ψ_L` of
`H_L(0)`, `Re ⟪ψ_L, N_L ψ_L⟫ ≤ latNumberBound Λ m e`. -/
theorem latGroundState_numberOp_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1) :
    (⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap
        ⟨ψ.1, latHf_domain_le_numberOp Λ hL (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩⟫_ℂ).re ≤
      latNumberBound Λ m e := by
  rw [(re_inner_numberOp_eq_integral_latAnnField Λ hL
    ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩).1]
  have hsum : ∑ n : latModes Λ L, ∑ α : Fin 3,
      ‖annihilate (latTransverseVec Λ L n α)
        ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
          (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2 ≤
      latPullthroughConst Λ m e *
        ∑ n ∈ latModes Λ L, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ := by
    calc _ ≤ ∑ n : latModes Λ L,
          latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹) :=
          Finset.sum_le_sum fun n _ => sum_norm_sq_annihilate_latTransverseVec_le hΛ hm e hL ψ hnorm heig n
      _ = latPullthroughConst Λ m e *
            ∑ n : latModes Λ L, (latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ = latPullthroughConst Λ m e *
            ∑ n ∈ latModes Λ L, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ := by
          congr 1
          exact Finset.sum_coe_sort (latModes Λ L)
            (fun n => (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹)
  have hriem := latSum_inv_norm_sq_le hL (latModes Λ L)
    (fun n hn => ((mem_latModes_iff hL).mp hn).1) hΛ.le
    (fun n hn => ((mem_latModes_iff hL).mp hn).2)
  have hsp := latSpacing_le_two_pi hL
  refine hsum.trans ?_
  unfold latNumberBound
  refine mul_le_mul_of_nonneg_left ?_ (latPullthroughConst_nonneg hΛ hm e)
  linarith

/-- **Uniform IR Tail Bound**: for every `r > 0`, `L ≥ 1`, and unit ground state `ψ_L`,
`∫_{‖k‖ < r} ∑_α ‖F_L(k, α)‖² dk ≤ latPullthroughConst Λ m e * 864 * (r + 2 δ_L)`. -/
theorem latGroundState_ir_tail_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {r : ℝ} (hr : 0 < r) :
    ∫ k in {k : Vec3 | ‖k‖ < r},
        (∑ α : Fin 3,
          ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α‖ ^ 2) ≤
      latPullthroughConst Λ m e * (864 * (r + 2 * latSpacing L)) := by
  have hδ := latSpacing_pos hL
  have hmeas : MeasurableSet {k : Vec3 | ‖k‖ < r} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [setIntegral_sum_norm_sq_latAnnField Λ hL _ hmeas]
  let S_ir : Finset (Fin 3 → ℤ) :=
    (latModes Λ L).filter fun n => ‖latMom L n‖ ≤ r + latSpacing L
  have hterm_le : ∀ n : latModes Λ L,
      (volume : Measure Vec3).real ({k : Vec3 | ‖k‖ < r} ∩ latCube L n.1) *
          ((latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
                  (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2) ≤
        if n.1 ∈ S_ir then
          latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹)
        else 0 := fun n => by
    by_cases hne : ({k : Vec3 | ‖k‖ < r} ∩ latCube L n.1).Nonempty
    · obtain ⟨k, hkr, hkc⟩ := hne
      have hκ_le : ‖latMom L n.1‖ ≤ r + latSpacing L := by
        have hdist := norm_sub_latMom_le_latSpacing hL hkc
        have htri : ‖latMom L n.1‖ ≤ ‖k‖ + ‖k - latMom L n.1‖ := by
          have := norm_add_le k (latMom L n.1 - k)
          rw [add_sub_cancel, norm_sub_rev] at this; exact this
        have hkr' : ‖k‖ < r := hkr
        linarith
      have hmem : n.1 ∈ S_ir := Finset.mem_filter.mpr ⟨n.2, hκ_le⟩
      simp only [hmem, ↓reduceIte]
      have hvol_le : (volume : Measure Vec3).real ({k : Vec3 | ‖k‖ < r} ∩ latCube L n.1) ≤
          (latSpacing L) ^ 3 := by
        rw [← volume_real_latCube hL n.1]
        exact measureReal_mono Set.inter_subset_right (volume_latCube_ne_top hL n.1)
      calc _ ≤ (latSpacing L) ^ 3 * ((latCubeScale L) ^ 2 *
              ∑ α : Fin 3,
                ‖annihilate (latTransverseVec Λ L n α)
                  ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
                    (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hvol_le (by positivity)
        _ = ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
                  (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2 := by
            rw [← mul_assoc, latCubeScale_sq_mul_vol hL, one_mul]
        _ ≤ latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹) :=
            sum_norm_sq_annihilate_latTransverseVec_le hΛ hm e hL ψ hnorm heig n
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, zero_mul]
      split_ifs
      · exact mul_nonneg (latPullthroughConst_nonneg hΛ hm e) (by positivity)
      · exact le_rfl
  let g_ir : (Fin 3 → ℤ) → ℝ := fun n =>
    if n ∈ S_ir then latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹) else 0
  have hstep1 : _ ≤ ∑ n : latModes Λ L, g_ir n.1 := Finset.sum_le_sum fun n _ => hterm_le n
  have hstep2 : ∑ n : latModes Λ L, g_ir n.1 = ∑ n ∈ latModes Λ L, g_ir n :=
    Finset.sum_coe_sort (latModes Λ L) g_ir
  have hstep3 : ∑ n ∈ latModes Λ L, g_ir n =
      latPullthroughConst Λ m e * ∑ n ∈ S_ir, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ := by
    dsimp only [g_ir]
    rw [← Finset.sum_filter]
    have hfilt : (latModes Λ L).filter (fun n => n ∈ S_ir) = S_ir :=
      Finset.ext fun n => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfilt, Finset.mul_sum]
  have hstep4 : latPullthroughConst Λ m e * ∑ n ∈ S_ir, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ ≤
      latPullthroughConst Λ m e * (864 * (r + 2 * latSpacing L)) := by
    refine mul_le_mul_of_nonneg_left ?_ (latPullthroughConst_nonneg hΛ hm e)
    have hriem := latSum_inv_norm_sq_le hL S_ir
      (fun n hn => ((mem_latModes_iff hL).mp (Finset.mem_filter.mp hn).1).1)
      (by linarith : 0 ≤ r + latSpacing L)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    linarith
  linarith

/-- **Uniform UV-Boundary Tail Bound**: for every `0 ≤ ρ` and `L ≥ 1` with `ρ + 2 δ_L ≤ Λ / 2`,
`∫_{Λ - ρ < ‖k‖} ∑_α ‖F_L(k, α)‖² dk ≤ latPullthroughConst Λ m e * (64 π * (ρ + 3 δ_L))`.
At `ρ = 0`, this yields the exact exterior UV tail `∫_{Λ < ‖k‖} ∑_α ‖F_L‖² ≤ C δ_L → 0`. -/
theorem latGroundState_uv_tail_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ + 2 * latSpacing L ≤ Λ / 2) :
    ∫ k in {k : Vec3 | Λ - ρ < ‖k‖},
        (∑ α : Fin 3,
          ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α‖ ^ 2) ≤
      latPullthroughConst Λ m e * (64 * Real.pi * (ρ + 3 * latSpacing L)) := by
  have hδ := latSpacing_pos hL
  have hmeas : MeasurableSet {k : Vec3 | Λ - ρ < ‖k‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [setIntegral_sum_norm_sq_latAnnField Λ hL _ hmeas]
  set r₁ : ℝ := Λ - ρ - latSpacing L
  have hr₁_ge : Λ / 2 ≤ r₁ := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hδ_lt : latSpacing L < r₁ := by dsimp only [r₁]; linarith
  have hr12 : r₁ ≤ Λ := by dsimp only [r₁]; linarith
  let S_uv : Finset (Fin 3 → ℤ) :=
    (latModes Λ L).filter fun n => r₁ ≤ ‖latMom L n‖
  have hterm_le : ∀ n : latModes Λ L,
      (volume : Measure Vec3).real ({k : Vec3 | Λ - ρ < ‖k‖} ∩ latCube L n.1) *
          ((latCubeScale L) ^ 2 *
            ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
                  (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2) ≤
        if n.1 ∈ S_uv then
          latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹)
        else 0 := fun n => by
    by_cases hne : ({k : Vec3 | Λ - ρ < ‖k‖} ∩ latCube L n.1).Nonempty
    · obtain ⟨k, hkuv, hkc⟩ := hne
      have hκ_ge : r₁ ≤ ‖latMom L n.1‖ := by
        have hdist := norm_sub_latMom_le_latSpacing hL hkc
        have htri : ‖k‖ - ‖k - latMom L n.1‖ ≤ ‖latMom L n.1‖ := by
          have := norm_sub_norm_le k (latMom L n.1); linarith
        have hkuv' : Λ - ρ < ‖k‖ := hkuv
        dsimp only [r₁]; linarith
      have hmem : n.1 ∈ S_uv := Finset.mem_filter.mpr ⟨n.2, hκ_ge⟩
      simp only [hmem, ↓reduceIte]
      have hvol_le : (volume : Measure Vec3).real ({k : Vec3 | Λ - ρ < ‖k‖} ∩ latCube L n.1) ≤
          (latSpacing L) ^ 3 := by
        rw [← volume_real_latCube hL n.1]
        exact measureReal_mono Set.inter_subset_right (volume_latCube_ne_top hL n.1)
      calc _ ≤ (latSpacing L) ^ 3 * ((latCubeScale L) ^ 2 *
              ∑ α : Fin 3,
                ‖annihilate (latTransverseVec Λ L n α)
                  ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
                    (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hvol_le (by positivity)
        _ = ∑ α : Fin 3,
              ‖annihilate (latTransverseVec Λ L n α)
                ⟨ψ.1, latHf_domain_le_createDomain Λ hL _
                  (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩‖ ^ 2 := by
            rw [← mul_assoc, latCubeScale_sq_mul_vol hL, one_mul]
        _ ≤ latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n.1‖ ^ 2)⁻¹) :=
            sum_norm_sq_annihilate_latTransverseVec_le hΛ hm e hL ψ hnorm heig n
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, zero_mul]
      split_ifs
      · exact mul_nonneg (latPullthroughConst_nonneg hΛ hm e) (by positivity)
      · exact le_rfl
  let g_uv : (Fin 3 → ℤ) → ℝ := fun n =>
    if n ∈ S_uv then latPullthroughConst Λ m e * ((latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹) else 0
  have hstep1 : _ ≤ ∑ n : latModes Λ L, g_uv n.1 := Finset.sum_le_sum fun n _ => hterm_le n
  have hstep2 : ∑ n : latModes Λ L, g_uv n.1 = ∑ n ∈ latModes Λ L, g_uv n :=
    Finset.sum_coe_sort (latModes Λ L) g_uv
  have hstep3 : ∑ n ∈ latModes Λ L, g_uv n =
      latPullthroughConst Λ m e * ∑ n ∈ S_uv, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ := by
    dsimp only [g_uv]
    rw [← Finset.sum_filter]
    have hfilt : (latModes Λ L).filter (fun n => n ∈ S_uv) = S_uv :=
      Finset.ext fun n => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfilt, Finset.mul_sum]
  have hstep4 : latPullthroughConst Λ m e * ∑ n ∈ S_uv, (latSpacing L) ^ 3 * (‖latMom L n‖ ^ 2)⁻¹ ≤
      latPullthroughConst Λ m e * (64 * Real.pi * (ρ + 3 * latSpacing L)) := by
    refine mul_le_mul_of_nonneg_left ?_ (latPullthroughConst_nonneg hΛ hm e)
    have hshell := latSum_shell_inv_norm_sq_le hL S_uv hr₁_pos hr12 hδ_lt
      (fun n hn => (Finset.mem_filter.mp hn).2)
      (fun n hn => ((mem_latModes_iff hL).mp (Finset.mem_filter.mp hn).1).2)
    have hinv_le : (r₁ ^ 2)⁻¹ ≤ 4 / Λ ^ 2 := by
      have h1 : (Λ / 2) ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (by positivity) hr₁_pos.le).mpr hr₁_ge
      have h2 : (r₁ ^ 2)⁻¹ ≤ ((Λ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
      have h3 : ((Λ / 2) ^ 2)⁻¹ = 4 / Λ ^ 2 := by field_simp [hΛ.ne']; ring
      linarith
    have hdiff_le : (Λ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3 ≤
        12 * Λ ^ 2 * (ρ + 3 * latSpacing L) := by
      set a := Λ + latSpacing L
      set b := r₁ - latSpacing L
      have ha_le : a ≤ 2 * Λ := by dsimp only [a]; linarith
      have hb_nn : 0 ≤ b := by dsimp only [b, r₁]; linarith
      have hb_le : b ≤ 2 * Λ := by dsimp only [b, r₁]; linarith
      have hsub : a - b = ρ + 3 * latSpacing L := by dsimp only [a, b, r₁]; ring
      have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
      have hquad : a ^ 2 + a * b + b ^ 2 ≤ 12 * Λ ^ 2 := by
        have h1 : a ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith
        have h2 : a * b ≤ 4 * Λ ^ 2 := by nlinarith
        have h3 : b ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith
        linarith
      rw [hfac, hsub]
      have hmul := mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ ρ + 3 * latSpacing L)
      linarith
    have hprod : (r₁ ^ 2)⁻¹ * (((Λ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3)) ≤
        64 * Real.pi * (ρ + 3 * latSpacing L) := by
      have hnn1 : 0 ≤ ((Λ + latSpacing L) ^ 3 - (r₁ - latSpacing L) ^ 3) * (Real.pi * 4 / 3) := by
        have hlt : r₁ - latSpacing L ≤ Λ + latSpacing L := by dsimp only [r₁]; linarith
        have hpow : (r₁ - latSpacing L) ^ 3 ≤ (Λ + latSpacing L) ^ 3 :=
          pow_le_pow_left₀ (by dsimp only [r₁]; linarith) hlt 3
        exact mul_nonneg (sub_nonneg.mpr hpow) (by positivity)
      have h1 := mul_le_mul hinv_le
        (mul_le_mul_of_nonneg_right hdiff_le (by positivity : 0 ≤ Real.pi * 4 / 3))
        hnn1 (by positivity)
      have heq : 4 / Λ ^ 2 * (12 * Λ ^ 2 * (ρ + 3 * latSpacing L) * (Real.pi * 4 / 3)) =
          64 * Real.pi * (ρ + 3 * latSpacing L) := by
        field_simp [hΛ.ne']; ring
      linarith
    exact hshell.trans hprod
  linarith

/-- Ambient transverse orthogonal projection `P_⊥_amb = incl ∘ transverseProjLp` on `L²(ℝ³; ℂ³)`. -/
def ambientTransverseProj : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace :=
  (TransversePhotonSpace.incl 3).toContinuousLinearMap.comp (transverseProjLp 3)

lemma ambientTransverseProj_coeFn_ae (f : AmbientPhotonSpace) :
    (ambientTransverseProj f : Vec3 → Vec3C) =ᵐ[volume] fun k => transverseProjC k (f k) :=
  transverseProjLp_coeFn_ae f

lemma ambientTransverseProj_isSelfAdjoint : IsSelfAdjoint ambientTransverseProj := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ambientTransverseProj_coeFn_ae f, ambientTransverseProj_coeFn_ae g] with k hfk hgk
  change ⟪ambientTransverseProj f k, g k⟫_ℂ = ⟪f k, ambientTransverseProj g k⟫_ℂ
  rw [hfk, hgk]
  by_cases hk : k = 0
  · simp [transverseProjC, hk]
  · simp only [transverseProjC, hk, ↓reduceIte, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, map_div₀, Complex.conj_ofReal]
    rw [inner_conj_symm (f k) (vecToComplex 3 k)]
    ring

lemma ambientTransverseProj_idem :
    ambientTransverseProj.comp ambientTransverseProj = ambientTransverseProj := by
  ext1 f
  apply Lp.ext
  filter_upwards [ambientTransverseProj_coeFn_ae (ambientTransverseProj f),
    ambientTransverseProj_coeFn_ae f] with k h1 h2
  change ambientTransverseProj (ambientTransverseProj f) k = ambientTransverseProj f k
  rw [h1, h2]
  by_cases hk : k = 0
  · simp [transverseProjC, hk]
  · exact transverseProjC_eq_self_of_ortho hk (transverseProjC_ortho k (f k))

lemma norm_ambientTransverseProj_le : ‖ambientTransverseProj‖ ≤ 1 := by
  unfold ambientTransverseProj
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖(TransversePhotonSpace.incl 3).toContinuousLinearMap‖ ≤ 1 :=
    (TransversePhotonSpace.incl 3).norm_toContinuousLinearMap_le
  have h2 : ‖transverseProjLp 3‖ ≤ 1 := norm_transverseProjLp_le 3
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)

private lemma re_inner_transverse_defect_eq_sum_int (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψHf : (latHf Λ L).toPMap.domain) :
    let Q_perp : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace :=
      ContinuousLinearMap.id ℂ AmbientPhotonSpace - ambientTransverseProj
    have hQ_sa : IsSelfAdjoint Q_perp := by
      change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _ - ambientTransverseProj) = _
      rw [map_sub, ContinuousLinearMap.adjoint_id]
      have hP : ContinuousLinearMap.adjoint ambientTransverseProj = ambientTransverseProj :=
        ambientTransverseProj_isSelfAdjoint
      rw [hP]
    (⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
        (dGamma (SelfAdjointOperator.ofCLM Q_perp hQ_sa)).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL Q_perp hQ_sa ψHf.2⟩⟫_ℂ).re =
      ∑ n : latModes Λ L,
        ∫ k in latCube L n.1,
          if k = 0 then (0 : ℝ)
          else (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2 := by
  classical
  intro Q_perp hQ_sa
  rw [inner_secondQuantIsometry_dGamma_ofCLM hL Q_perp hQ_sa ψHf]
  have hQ_inner : ∀ (n m : latModes Λ L) (α β : Fin 3),
      ⟪latEmbed Λ hL (latTransverseVec Λ L n α),
        Q_perp (latEmbed Λ hL (latTransverseVec Λ L m β))⟫_ℂ =
      if m = n then
        ∫ k in latCube L n.1,
          ((latCubeScale L : ℂ) ^ 2) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ
      else 0 := fun n m α β => by
    rw [L2.inner_def]
    have hL_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
      (hs := measurableSet_latCube L n.1) (hμs := volume_latCube_ne_top hL n.1)
      (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)))
    have hR_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
      (hs := measurableSet_latCube L m.1) (hμs := volume_latCube_ne_top hL m.1)
      (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)))
    have hemb_n : latEmbed Λ hL (latTransverseVec Λ L n α) =
        indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
          ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α))) :=
      latEmbed_apply_latModeVec Λ hL n _
    have hemb_m : latEmbed Λ hL (latTransverseVec Λ L m β) =
        indicatorConstLp 2 (measurableSet_latCube L m.1) (volume_latCube_ne_top hL m.1)
          ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))) :=
      latEmbed_apply_latModeVec Λ hL m _
    have hQ_ae : (Q_perp (latEmbed Λ hL (latTransverseVec Λ L m β)) : Vec3 → Vec3C) =ᵐ[volume]
        fun k => (latEmbed Λ hL (latTransverseVec Λ L m β) k) -
          transverseProjC k (latEmbed Λ hL (latTransverseVec Λ L m β) k) := by
      filter_upwards [Lp.coeFn_sub (latEmbed Λ hL (latTransverseVec Λ L m β))
          (ambientTransverseProj (latEmbed Λ hL (latTransverseVec Λ L m β))),
        ambientTransverseProj_coeFn_ae (latEmbed Λ hL (latTransverseVec Λ L m β))] with k h1 h2
      change (latEmbed Λ hL (latTransverseVec Λ L m β) -
          ambientTransverseProj (latEmbed Λ hL (latTransverseVec Λ L m β))) k = _
      rw [h1, Pi.sub_apply, h2]
    have hint_eq : ∫ k : Vec3,
          ⟪(latEmbed Λ hL (latTransverseVec Λ L n α)) k,
            (Q_perp (latEmbed Λ hL (latTransverseVec Λ L m β))) k⟫_ℂ =
        ∫ k : Vec3,
          (latCube L n.1).indicator
            (fun k =>
              if k ∈ latCube L m.1 then
                ((latCubeScale L : ℂ) ^ 2) *
                  ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
                    vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)) -
                      transverseProjC k (vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)))⟫_ℂ
              else 0) k := by
      refine integral_congr_ae ?_
      filter_upwards [hemb_n ▸ hL_ae, hemb_m ▸ hR_ae, hQ_ae] with k hkn hkm hqk
      rw [hqk, hkn, hkm]
      by_cases h1 : k ∈ latCube L n.1
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
        by_cases h2 : k ∈ latCube L m.1
        · simp only [h2, ↓reduceIte, Set.indicator_of_mem h2, transverseProjC_smul, ← smul_sub,
            inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          ring
        · simp [h2]
      · simp [h1]
    rw [hint_eq, integral_indicator (measurableSet_latCube L n.1)]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      exact setIntegral_congr_fun (measurableSet_latCube L m.1) fun k hk => by simp [hk]
    · simp only [hmn, ↓reduceIte]
      have h0 : ∀ k ∈ latCube L n.1,
          (if k ∈ latCube L m.1 then
              ((latCubeScale L : ℂ) ^ 2) *
                ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
                  vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)) -
                    transverseProjC k (vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)))⟫_ℂ
            else 0) = 0 := fun k hk => by
        have hnot : k ∉ latCube L m.1 :=
          Set.disjoint_left.mp (disjoint_latCube hL (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hk
        simp [hnot]
      rw [setIntegral_congr_fun (measurableSet_latCube L n.1) h0, integral_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hQ_inner]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hm_collapse : ∀ α : Fin 3,
      ∑ m : latModes Λ L, ∑ β : Fin 3,
        (if m = n then
            ∫ k in latCube L n.1,
              ((latCubeScale L : ℂ) ^ 2) *
                ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
                  vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                    transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ
          else 0) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L m β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
      ∑ β : Fin 3,
        (∫ k in latCube L n.1,
          ((latCubeScale L : ℂ) ^ 2) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := fun α => by
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro h; exact (h (Finset.mem_univ n)).elim
  simp_rw [hm_collapse]
  have hint_αβ : ∀ α β : Fin 3,
      IntegrableOn (fun k : Vec3 =>
        ((latCubeScale L : ℂ) ^ 2) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
              transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ)
        (latCube L n.1) volume := fun α β => by
    have hmeas_f : Measurable (fun k : Vec3 =>
        ((latCubeScale L : ℂ) ^ 2) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
              transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) := by
      have hm1 : Measurable (fun k : Vec3 =>
          transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))) :=
        (measurable_transverseProjC 3).comp (measurable_id.prodMk measurable_const)
      exact measurable_const.mul
        (continuous_inner.measurable.comp (measurable_const.prodMk (measurable_const.sub hm1)))
    have hbd : ∀ k : Vec3,
        ‖((latCubeScale L : ℂ) ^ 2) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
              transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ‖ ≤
          (latCubeScale L) ^ 2 * 2 := fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (latCubeScale_pos hL).le]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hna : ‖vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α))‖ ≤ 1 := by
        rw [(vecToComplex 3).norm_map]
        exact (norm_transverseProj_le _ _).trans (by rw [norm_stdBasis])
      have hnb : ‖vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))‖ ≤ 1 := by
        rw [(vecToComplex 3).norm_map]
        exact (norm_transverseProj_le _ _).trans (by rw [norm_stdBasis])
      have hsub : ‖vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
          transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))‖ ≤ 2 := by
        have := norm_sub_le (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))
          (transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))))
        have htr := norm_transverseProjC_le k
          (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))
        linarith
      exact (norm_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)))])
    exact Integrable.mono' (integrableOn_const (hs := volume_latCube_ne_top hL n.1))
      hmeas_f.aestronglyMeasurable (Eventually.of_forall hbd)
  have hsum_int :
      ∑ α : Fin 3, ∑ β : Fin 3,
        (∫ k in latCube L n.1,
          ((latCubeScale L : ℂ) ^ 2) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
      ∫ k in latCube L n.1,
        ∑ α : Fin 3, ∑ β : Fin 3,
          (((latCubeScale L : ℂ) ^ 2) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := by
    have h1 : ∀ α β : Fin 3,
        (∫ k in latCube L n.1,
            ((latCubeScale L : ℂ) ^ 2) *
              ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
                vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                  transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
        ∫ k in latCube L n.1,
          (((latCubeScale L : ℂ) ^ 2) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ :=
      fun α β => (integral_mul_const _ _).symm
    simp_rw [h1]
    have hinner : ∀ α : Fin 3,
        ∑ β : Fin 3, ∫ k in latCube L n.1,
            (((latCubeScale L : ℂ) ^ 2) *
              ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
                vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                  transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
            ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
        ∫ k in latCube L n.1, ∑ β : Fin 3,
            (((latCubeScale L : ℂ) ^ 2) *
              ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
                vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                  transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
            ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ :=
      fun α => (integral_finsetSum _ fun β _ => (hint_αβ α β).mul_const _).symm
    simp_rw [hinner]
    exact (integral_finsetSum _ fun α _ =>
      integrable_finsetSum _ fun β _ => (hint_αβ α β).mul_const _).symm
  rw [hsum_int]
  have hint_tot : IntegrableOn (fun k : Vec3 =>
        ∑ α : Fin 3, ∑ β : Fin 3,
          (((latCubeScale L : ℂ) ^ 2) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
                transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ)
      (latCube L n.1) volume :=
    integrable_finsetSum _ fun α _ =>
      integrable_finsetSum _ fun β _ => (hint_αβ α β).mul_const _
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_tot]
  have hae_ne0 : ∀ᵐ k ∂(volume.restrict (latCube L n.1)), k ≠ (0 : Vec3) := by
    rw [ae_iff]
    have hsub : {k : Vec3 | ¬ k ≠ 0} ⊆ ({(0 : Vec3)} : Set Vec3) := fun k hk => by simpa using hk
    have h0 : (volume.restrict (latCube L n.1)) ({(0 : Vec3)} : Set Vec3) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
    exact measure_mono_null hsub h0
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_latCube L n.1), hae_ne0] with k hkc hk0
  simp only [Complex.reCLM_apply, hk0, ↓reduceIte]
  have hinner_k : ∀ α β : Fin 3,
      ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
        vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)) -
          transverseProjC k (vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β)))⟫_ℂ =
      (((‖k‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) *
        (∑ δ : Fin 3, ((k δ * transverseProj (latMom L n.1) (stdBasis β) δ : ℝ) : ℂ)) := fun α β => by
    simp only [transverseProjC, hk0, ↓reduceIte, sub_sub_cancel, inner_smul_right]
    have h1 : ⟪vecToComplex 3 k, vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ =
        ∑ δ : Fin 3, ((k δ * transverseProj (latMom L n.1) (stdBasis β) δ : ℝ) : ℂ) := by
      rw [inner_vecToComplex_left]
      refine Finset.sum_congr rfl fun δ _ => by simp [vecToComplex, Complex.ofReal_mul]
    have h2 : ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)), vecToComplex 3 k⟫_ℂ =
        ∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, inner_vecToComplex_left, map_sum]
      refine Finset.sum_congr rfl fun γ _ => by
        simp [vecToComplex, Complex.ofReal_mul, Complex.conj_ofReal]
    rw [h1, h2, div_eq_inv_mul, Complex.ofReal_inv]
    ring
  simp_rw [hinner_k]
  have hvec_k : ∑ α : Fin 3,
        ((∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) *
          (latCubeScale L : ℂ)) •
        annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩ =
      ∑ γ : Fin 3, (k γ : ℂ) • latAnnField Λ hL ψHf k γ := by
    simp_rw [latAnnField_of_mem_latCube Λ hL ψHf hkc]
    have h1 : ∑ α : Fin 3,
          ((∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) *
            (latCubeScale L : ℂ)) •
          annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩ =
        ∑ γ : Fin 3, (k γ : ℂ) • (latCubeScale L : ℂ) •
          ∑ α : Fin 3, ((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) •
            annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩ := by
      simp_rw [Finset.sum_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [smul_smul, smul_smul, Complex.ofReal_mul]
      congr 1; ring
    rw [h1]
    refine Finset.sum_congr rfl fun γ _ => by
      rw [sum_transverseProj_smul_annihilate_latTransverseVec Λ hL ψHf n γ]
  have hbilin :
      ∑ α : Fin 3, ∑ β : Fin 3,
        (((latCubeScale L : ℂ) ^ 2) *
          ((((‖k‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
            (∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) *
            (∑ δ : Fin 3, ((k δ * transverseProj (latMom L n.1) (stdBasis β) δ : ℝ) : ℂ)))) *
        ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
      (((‖k‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ⟪∑ γ : Fin 3, (k γ : ℂ) • latAnnField Λ hL ψHf k γ,
          ∑ γ : Fin 3, (k γ : ℂ) • latAnnField Λ hL ψHf k γ⟫_ℂ := by
    conv_rhs => rw [← hvec_k, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    conv_rhs => rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [inner_smul_left, inner_smul_right]
    have hconj : starRingEnd ℂ
        ((∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) *
          (latCubeScale L : ℂ)) =
        (∑ γ : Fin 3, ((k γ * transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) *
          (latCubeScale L : ℂ) := by
      rw [map_mul, map_sum, Complex.conj_ofReal]
      congr 1; refine Finset.sum_congr rfl fun γ _ => Complex.conj_ofReal _
    rw [hconj]; ring
  rw [hbilin, Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- **Uniform Transversality-Defect Bound**: for any `ε₀ > 0`, `L ≥ 1`, and unit ground state `ψ_L`,
`Re ⟪Γ(ι_L) ψ_L, dΓ(1 - P_⊥) Γ(ι_L) ψ_L⟫ ≤ C_pt · 864 (ε₀ + 2 δ_L) + (δ_L / ε₀)² C_N`. -/
theorem latGroundState_transverse_defect_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let Q_perp : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace :=
      ContinuousLinearMap.id ℂ AmbientPhotonSpace - ambientTransverseProj
    have hQ_sa : IsSelfAdjoint Q_perp := by
      change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _ - ambientTransverseProj) = _
      rw [map_sub, ContinuousLinearMap.adjoint_id]
      have hP : ContinuousLinearMap.adjoint ambientTransverseProj = ambientTransverseProj :=
        ambientTransverseProj_isSelfAdjoint
      rw [hP]
    (⟪secondQuantIsometry (latEmbed Λ hL) ψ.1,
        (dGamma (SelfAdjointOperator.ofCLM Q_perp hQ_sa)).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL Q_perp hQ_sa
              (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩⟫_ℂ).re ≤
      latPullthroughConst Λ m e * (864 * (ε₀ + 2 * latSpacing L)) +
        (latSpacing L / ε₀) ^ 2 * latNumberBound Λ m e := by
  intro Q_perp hQ_sa
  let ψHf : (latHf Λ L).toPMap.domain := ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩
  rw [re_inner_transverse_defect_eq_sum_int Λ hL ψHf]
  -- Pointwise bound on each cube `latCube L n.1`: split into `{‖k‖ < ε₀}` and `{‖k‖ ≥ ε₀}`.
  have hcs3 : ∀ (a : Fin 3 → ℝ) (v : Fin 3 → FockSpace (LatSpace Λ L)),
      ‖∑ α : Fin 3, (a α : ℂ) • v α‖ ^ 2 ≤
        (∑ α : Fin 3, (a α) ^ 2) * (∑ α : Fin 3, ‖v α‖ ^ 2) := fun a v => by
    have htri : ‖∑ α : Fin 3, (a α : ℂ) • v α‖ ≤ ∑ α : Fin 3, |a α| * ‖v α‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hsq1 := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)).mpr htri
    have hcs : (∑ α : Fin 3, |a α| * ‖v α‖) ^ 2 ≤
        (∑ α : Fin 3, (a α) ^ 2) * (∑ α : Fin 3, ‖v α‖ ^ 2) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 := sq_abs (a 0); have h1 := sq_abs (a 1); have h2 := sq_abs (a 2)
      nlinarith [sq_nonneg (|a 0| * ‖v 1‖ - |a 1| * ‖v 0‖),
        sq_nonneg (|a 0| * ‖v 2‖ - |a 2| * ‖v 0‖),
        sq_nonneg (|a 1| * ‖v 2‖ - |a 2| * ‖v 1‖)]
    exact hsq1.trans hcs
  have hcube_le : ∀ n : latModes Λ L,
      ∫ k in latCube L n.1,
          (if k = 0 then (0 : ℝ)
           else (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2) ≤
      ∫ k in latCube L n.1,
          (Set.indicator {k : Vec3 | ‖k‖ < ε₀}
              (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) k +
            (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) := fun n => by
    have hint_rhs : IntegrableOn
        (fun k => Set.indicator {k : Vec3 | ‖k‖ < ε₀}
              (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) k +
            (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2)
        (latCube L n.1) volume := by
      have h1 := integrableOn_sum_norm_sq_latAnnField Λ hL ψHf (latCube L n.1)
      have hmeas_ir : MeasurableSet {k : Vec3 | ‖k‖ < ε₀} :=
        (isOpen_lt continuous_norm continuous_const).measurableSet
      exact (h1.indicator hmeas_ir).add (h1.const_mul _)
    have hint_lhs : IntegrableOn (fun k : Vec3 =>
          if k = 0 then (0 : ℝ)
          else (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2)
        (latCube L n.1) volume := by
      let Fn : Fin 3 → FockSpace (LatSpace Λ L) := fun α =>
        (latCubeScale L : ℂ) •
          annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩
      have hcont_norm : Continuous (fun k : Vec3 => ‖∑ α : Fin 3, (k α : ℂ) • Fn α‖ ^ 2) :=
        ((continuous_finsetSum Finset.univ fun α _ =>
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ α)).smul continuous_const).norm).pow 2
      have hmeas_g : Measurable (fun k : Vec3 =>
          if k = 0 then (0 : ℝ) else (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • Fn α‖ ^ 2) :=
        Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet
          measurable_const (((continuous_norm.pow 2).measurable.inv).mul hcont_norm.measurable)
      have hae_eq : (fun k : Vec3 =>
            if k = 0 then (0 : ℝ)
            else (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2) =ᵐ[volume.restrict (latCube L n.1)]
          (fun k : Vec3 =>
            if k = 0 then (0 : ℝ) else (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • Fn α‖ ^ 2) := by
        filter_upwards [ae_restrict_mem (measurableSet_latCube L n.1)] with k hkc
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte]
          have hsum_eq : ∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α =
              ∑ α : Fin 3, (k α : ℂ) • Fn α :=
            Finset.sum_congr rfl fun α _ => by rw [latAnnField_of_mem_latCube Λ hL ψHf hkc α]
          rw [hsum_eq]
      refine Integrable.mono' (integrableOn_sum_norm_sq_latAnnField Λ hL ψHf (latCube L n.1))
        (hmeas_g.aestronglyMeasurable.congr hae_eq.symm) ?_
      filter_upwards with k
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · simp only [hk0, ↓reduceIte]
        have hbd := hcs3 (fun α => k α) (fun α => latAnnField Λ hL ψHf k α)
        rw [← norm_sq_vec k] at hbd
        have hkn : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk0)
        calc (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2
            ≤ (‖k‖ ^ 2)⁻¹ * (‖k‖ ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hkn.le)
          _ = ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 := inv_mul_cancel_left₀ hkn.ne' _
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_latCube L n.1) fun k hk => ?_
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      have h1 : 0 ≤ Set.indicator {k : Vec3 | ‖k‖ < ε₀}
          (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) 0 := by
        by_cases h0 : (0 : Vec3) ∈ {k : Vec3 | ‖k‖ < ε₀}
        · rw [Set.indicator_of_mem h0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · rw [Set.indicator_of_notMem h0]
      exact add_nonneg h1 (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · simp only [hk0, ↓reduceIte]
      have hkn : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk0)
      by_cases hlt : ‖k‖ < ε₀
      · have hmem : k ∈ {k : Vec3 | ‖k‖ < ε₀} := hlt
        rw [Set.indicator_of_mem hmem]
        have hbd := hcs3 (fun α => k α) (fun α => latAnnField Λ hL ψHf k α)
        rw [← norm_sq_vec k] at hbd
        have h1 : (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2 ≤
            ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 := by
          calc _ ≤ (‖k‖ ^ 2)⁻¹ * (‖k‖ ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hkn.le)
            _ = _ := inv_mul_cancel_left₀ hkn.ne' _
        have h2 : 0 ≤ (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · push Not at hlt
        have hnot : k ∉ {k : Vec3 | ‖k‖ < ε₀} := by simpa [not_lt] using hlt
        rw [Set.indicator_of_notMem hnot, zero_add]
        have hsub : ∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α =
            ∑ α : Fin 3, ((k α - latMom L n.1 α : ℝ) : ℂ) • latAnnField Λ hL ψHf k α := by
          have h0 := sum_latMom_smul_latAnnField_eq_zero Λ hL ψHf hk
          rw [← sub_zero (∑ α : Fin 3, (k α : ℂ) • latAnnField Λ hL ψHf k α), ← h0,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => by rw [Complex.ofReal_sub, sub_smul]
        rw [hsub]
        have hbd := hcs3 (fun α => k α - latMom L n.1 α) (fun α => latAnnField Λ hL ψHf k α)
        have hdiff_sq : ∑ α : Fin 3, (k α - latMom L n.1 α) ^ 2 ≤ (latSpacing L) ^ 2 := by
          have hnorm := norm_sub_latMom_le_latSpacing hL hk
          have hsq := (sq_le_sq₀ (norm_nonneg _) (latSpacing_pos hL).le).mpr hnorm
          rwa [norm_sq_vec (k - latMom L n.1)] at hsq
        have hinv_le : (‖k‖ ^ 2)⁻¹ ≤ (ε₀ ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hε₀) ((sq_le_sq₀ hε₀.le (norm_nonneg k)).mpr hlt)
        calc (‖k‖ ^ 2)⁻¹ * ‖∑ α : Fin 3, ((k α - latMom L n.1 α : ℝ) : ℂ) • latAnnField Λ hL ψHf k α‖ ^ 2
            ≤ (‖k‖ ^ 2)⁻¹ * ((∑ α : Fin 3, (k α - latMom L n.1 α) ^ 2) *
                ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hkn.le)
          _ ≤ (ε₀ ^ 2)⁻¹ * ((latSpacing L) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) := by
              refine mul_le_mul hinv_le
                (mul_le_mul_of_nonneg_right hdiff_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (inv_nonneg.mpr (sq_nonneg ε₀))
          _ = (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 := by
              rw [div_pow, div_eq_inv_mul]; ring
  have hsum_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => hcube_le n
  have hmeas_ir : MeasurableSet {k : Vec3 | ‖k‖ < ε₀} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hdisj : ((Finset.univ : Finset (latModes Λ L)) : Set (latModes Λ L)).PairwiseDisjoint
      (fun n => latCube L n.1) := fun a _ b _ hab =>
    disjoint_latCube hL (Subtype.coe_ne_coe.mpr hab)
  have hint_all : Integrable (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) volume :=
    integrableOn_univ.mp (integrableOn_sum_norm_sq_latAnnField Λ hL ψHf Set.univ)
  have hint_ir_all : Integrable (Set.indicator {k : Vec3 | ‖k‖ < ε₀}
      (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2)) volume :=
    hint_all.indicator hmeas_ir
  have hcomb_eq :
      ∑ n : latModes Λ L,
        ∫ k in latCube L n.1,
          (Set.indicator {k : Vec3 | ‖k‖ < ε₀}
              (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) k +
            (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) =
      ∫ k in ⋃ n : latModes Λ L, latCube L n.1,
          (Set.indicator {k : Vec3 | ‖k‖ < ε₀}
              (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) k +
            (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) := by
    have h := integral_biUnion_finset (Finset.univ : Finset (latModes Λ L))
      (fun n _ => measurableSet_latCube L n.1) hdisj
      (fun n _ => (hint_ir_all.add (hint_all.const_mul ((latSpacing L / ε₀) ^ 2))).integrableOn)
    simpa only [Finset.mem_univ, Set.iUnion_true, Pi.add_apply] using h.symm
  have huniv_le :
      ∫ k in ⋃ n : latModes Λ L, latCube L n.1,
          (Set.indicator {k : Vec3 | ‖k‖ < ε₀}
              (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) k +
            (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) ≤
      (∫ k in {k : Vec3 | ‖k‖ < ε₀}, ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) +
        (latSpacing L / ε₀) ^ 2 * ∫ k : Vec3, ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 := by
    let F : Vec3 → ℝ := fun k =>
      Set.indicator {k : Vec3 | ‖k‖ < ε₀}
        (fun k => ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) k +
      (latSpacing L / ε₀) ^ 2 * ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2
    have hF_int : Integrable F volume :=
      hint_ir_all.add (hint_all.const_mul ((latSpacing L / ε₀) ^ 2))
    have hU_meas : MeasurableSet (⋃ n : latModes Λ L, latCube L n.1) :=
      MeasurableSet.iUnion fun n => measurableSet_latCube L n.1
    have hle : ∫ k in ⋃ n : latModes Λ L, latCube L n.1, F k ≤ ∫ k : Vec3, F k := by
      rw [← integral_indicator hU_meas]
      refine integral_mono (hF_int.indicator hU_meas) hF_int fun k => ?_
      have hF_nn : 0 ≤ F k := add_nonneg
        (Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) k)
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      by_cases hk : k ∈ ⋃ n : latModes Λ L, latCube L n.1
      · rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; exact hF_nn
    have hF_eq : ∫ k : Vec3, F k =
        (∫ k in {k : Vec3 | ‖k‖ < ε₀}, ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2) +
          (latSpacing L / ε₀) ^ 2 * ∫ k : Vec3, ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 := by
      dsimp only [F]
      rw [integral_add hint_ir_all (hint_all.const_mul ((latSpacing L / ε₀) ^ 2)),
        integral_indicator hmeas_ir, integral_const_mul]
    linarith
  have hir := latGroundState_ir_tail_le hΛ hm e hL ψ hnorm heig hε₀
  have hnum_eq := (re_inner_numberOp_eq_integral_latAnnField Λ hL ψHf).2
  have hnum_bd := latGroundState_numberOp_le hΛ hm e hL ψ hnorm heig
  have hnum_int : ∫ k : Vec3, ∑ α : Fin 3, ‖latAnnField Λ hL ψHf k α‖ ^ 2 ≤
      latNumberBound Λ m e := by linarith
  have hmul_num := mul_le_mul_of_nonneg_left hnum_int (sq_nonneg (latSpacing L / ε₀))
  linarith

/-! #### Uniform Lipschitz Continuity of `latAnnField` on `{ε₀ ≤ ‖k‖ ≤ Λ - ε₀}` -/

lemma abs_inv_sqrt_norm_sub_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) {κ κ' : Vec3}
    (hκ : ε₀ / 2 ≤ ‖κ‖) (hκ' : ε₀ / 2 ≤ ‖κ'‖) :
    |(Real.sqrt ‖κ'‖)⁻¹ - (Real.sqrt ‖κ‖)⁻¹| ≤
      (ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * ‖κ' - κ‖ := by
  have h1 : 0 < ‖κ‖ := lt_of_lt_of_le (by positivity) hκ
  have h2 : 0 < ‖κ'‖ := lt_of_lt_of_le (by positivity) hκ'
  have hs1 : 0 < Real.sqrt ‖κ‖ := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt ‖κ'‖ := Real.sqrt_pos.mpr h2
  have hdiff : (Real.sqrt ‖κ'‖)⁻¹ - (Real.sqrt ‖κ‖)⁻¹ =
      (‖κ‖ - ‖κ'‖) / (Real.sqrt ‖κ'‖ * Real.sqrt ‖κ‖ * (Real.sqrt ‖κ‖ + Real.sqrt ‖κ'‖)) := by
    have hsq1 : Real.sqrt ‖κ‖ ^ 2 = ‖κ‖ := Real.sq_sqrt h1.le
    have hsq2 : Real.sqrt ‖κ'‖ ^ 2 = ‖κ'‖ := Real.sq_sqrt h2.le
    have hsum_pos : 0 < Real.sqrt ‖κ‖ + Real.sqrt ‖κ'‖ := by positivity
    field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
    nlinarith
  rw [hdiff, abs_div, abs_of_pos (mul_pos (mul_pos hs2 hs1) (add_pos hs1 hs2))]
  have hnum : |‖κ‖ - ‖κ'‖| ≤ ‖κ' - κ‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le κ' κ
  have hden_ge : ε₀ * Real.sqrt (ε₀ / 2) ≤
      Real.sqrt ‖κ'‖ * Real.sqrt ‖κ‖ * (Real.sqrt ‖κ‖ + Real.sqrt ‖κ'‖) := by
    have ha : Real.sqrt (ε₀ / 2) ≤ Real.sqrt ‖κ‖ := Real.sqrt_le_sqrt hκ
    have hb : Real.sqrt (ε₀ / 2) ≤ Real.sqrt ‖κ'‖ := Real.sqrt_le_sqrt hκ'
    have hprod : ε₀ / 2 ≤ Real.sqrt ‖κ'‖ * Real.sqrt ‖κ‖ := by
      calc ε₀ / 2 = Real.sqrt (ε₀ / 2) * Real.sqrt (ε₀ / 2) := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt ‖κ'‖ * Real.sqrt ‖κ‖ := mul_le_mul hb ha (by positivity) (by positivity)
    have hsum : 2 * Real.sqrt (ε₀ / 2) ≤ Real.sqrt ‖κ‖ + Real.sqrt ‖κ'‖ := by linarith
    calc ε₀ * Real.sqrt (ε₀ / 2)
        = (ε₀ / 2) * (2 * Real.sqrt (ε₀ / 2)) := by ring
      _ ≤ (Real.sqrt ‖κ'‖ * Real.sqrt ‖κ‖) * (Real.sqrt ‖κ‖ + Real.sqrt ‖κ'‖) :=
          mul_le_mul hprod hsum (by positivity) (by positivity)
  rw [div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (by positivity) hden_ge) hnum (abs_nonneg _) (by positivity)

lemma abs_transverseProj_sub_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) {κ κ' : Vec3}
    (hκ : ε₀ / 2 ≤ ‖κ‖) (hκ' : ε₀ / 2 ≤ ‖κ'‖) (μ α : Fin 3) :
    |transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α| ≤
      (8 / ε₀) * ‖κ' - κ‖ := by
  have hκ_pos : 0 < ‖κ‖ := lt_of_lt_of_le (by positivity) hκ
  have hκ'_pos : 0 < ‖κ'‖ := lt_of_lt_of_le (by positivity) hκ'
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp hκ_pos
  have hκ'_ne : κ' ≠ 0 := norm_pos_iff.mp hκ'_pos
  set v : Vec3 := ‖κ‖⁻¹ • κ
  set v' : Vec3 := ‖κ'‖⁻¹ • κ'
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le), inv_mul_cancel₀ hκ_pos.ne']
  have hv'_norm : ‖v'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ'_pos.le), inv_mul_cancel₀ hκ'_pos.ne']
  have hv_diff : ‖v' - v‖ ≤ (4 / ε₀) * ‖κ' - κ‖ := by
    have hrew : v' - v = (‖κ'‖⁻¹) • ((κ' - κ) + (‖κ‖ - ‖κ'‖) • v) := by
      dsimp only [v', v]
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have hcoeff : ‖κ'‖⁻¹ * (‖κ‖ - ‖κ'‖) * ‖κ‖⁻¹ = ‖κ'‖⁻¹ - ‖κ‖⁻¹ := by
        field_simp [hκ_pos.ne', hκ'_pos.ne']
      rw [hcoeff, sub_smul]
      abel
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ'_pos.le)]
    have htri : ‖(κ' - κ) + (‖κ‖ - ‖κ'‖) • v‖ ≤ 2 * ‖κ' - κ‖ := by
      have h1 := norm_add_le (κ' - κ) ((‖κ‖ - ‖κ'‖) • v)
      rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at h1
      have h2 : |‖κ‖ - ‖κ'‖| ≤ ‖κ' - κ‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le κ' κ
      linarith
    have hinv : ‖κ'‖⁻¹ ≤ 2 / ε₀ := by
      rw [inv_le_iff_one_le_mul₀ hκ'_pos, div_mul_eq_mul_div, one_le_div hε₀]; linarith
    calc ‖κ'‖⁻¹ * ‖(κ' - κ) + (‖κ‖ - ‖κ'‖) • v‖
        ≤ (2 / ε₀) * (2 * ‖κ' - κ‖) := mul_le_mul hinv htri (norm_nonneg _) (by positivity)
      _ = (4 / ε₀) * ‖κ' - κ‖ := by ring
  have hval : ∀ (x : Vec3), x ≠ 0 →
      transverseProj x (stdBasis μ) α =
        stdBasis μ α - (‖x‖⁻¹ * x μ) * (‖x‖⁻¹ * x α) := fun x hx => by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [transverseProj, hx, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hinner : ⟪x, stdBasis μ⟫_ℝ = x μ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single μ]
      · simp [stdBasis]
      · intro j _ hj; simp [stdBasis, hj]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    rw [hinner]; field_simp [hx_pos.ne']
  rw [hval κ' hκ'_ne, hval κ hκ_ne]
  have hdiff_eq : (stdBasis μ α - (‖κ'‖⁻¹ * κ' μ) * (‖κ'‖⁻¹ * κ' α)) -
      (stdBasis μ α - (‖κ‖⁻¹ * κ μ) * (‖κ‖⁻¹ * κ α)) =
      -((v' μ - v μ) * v' α + v μ * (v' α - v α)) := by
    change _ = -(((‖κ'‖⁻¹ * κ' μ) - (‖κ‖⁻¹ * κ μ)) * (‖κ'‖⁻¹ * κ' α) +
      (‖κ‖⁻¹ * κ μ) * ((‖κ'‖⁻¹ * κ' α) - (‖κ‖⁻¹ * κ α)))
    ring
  rw [hdiff_eq, abs_neg]
  have hc1 : |v' μ - v μ| ≤ ‖v' - v‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v' - v) μ
  have hc2 : |v' α - v α| ≤ ‖v' - v‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v' - v) α
  have hb1 : |v' α| ≤ 1 := by
    have := PiLp.norm_apply_le v' α; simpa [Real.norm_eq_abs, hv'_norm] using this
  have hb2 : |v μ| ≤ 1 := by
    have := PiLp.norm_apply_le v μ; simpa [Real.norm_eq_abs, hv_norm] using this
  calc |(v' μ - v μ) * v' α + v μ * (v' α - v α)|
      ≤ |(v' μ - v μ) * v' α| + |v μ * (v' α - v α)| := abs_add_le _ _
    _ = |v' μ - v μ| * |v' α| + |v μ| * |v' α - v α| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v' - v‖ * 1 + 1 * ‖v' - v‖ :=
        add_le_add (mul_le_mul hc1 hb1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hb2 hc2 (abs_nonneg _) zero_le_one)
    _ = 2 * ‖v' - v‖ := by ring
    _ ≤ 2 * ((4 / ε₀) * ‖κ' - κ‖) := mul_le_mul_of_nonneg_left hv_diff (by norm_num)
    _ = (8 / ε₀) * ‖κ' - κ‖ := by ring

/-- Explicit `L`-independent Lipschitz constant for `latAnnField` on `{ε₀ ≤ ‖k‖ ≤ Λ - ε₀}`. -/
def latAnnLipConst (Λ m e ε₀ : ℝ) : ℝ :=
  (|e| / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ *
    (3 * (ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
     3 * (Real.sqrt (ε₀ / 2))⁻¹ * (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
     3 * (Real.sqrt (ε₀ / 2))⁻¹ *
       ((2 / ε₀) *
         (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
           (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))))))

lemma latAnnLipConst_nonneg {Λ m ε₀ : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (e : ℝ) (hε₀ : 0 < ε₀) :
    0 ≤ latAnnLipConst Λ m e ε₀ := by
  unfold latAnnLipConst
  have hEb := latEnergyBound_nonneg (Λ := Λ) hm e
  positivity

/-- **Uniform Equicontinuity / Lipschitz Oscillation Bound** for `latAnnField` on the interior
annulus `{ε₀ ≤ ‖k‖ ≤ Λ - ε₀}`: for every `L ≥ 1` with `δ_L ≤ ε₀ / 2`, every unit ground state
`ψ_L`, every `k, k'` in the annulus, and every `α : Fin 3`,
`‖F_L(k', α) - F_L(k, α)‖ ≤ latAnnLipConst Λ m e ε₀ * (‖k' - k‖ + 2 δ_L)`. -/
theorem latAnnField_lipschitz {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hδ : latSpacing L ≤ ε₀ / 2)
    {k k' : Vec3} (hk_lo : ε₀ ≤ ‖k‖) (hk_hi : ‖k‖ ≤ Λ - ε₀)
    (hk'_lo : ε₀ ≤ ‖k'‖) (hk'_hi : ‖k'‖ ≤ Λ - ε₀) (α : Fin 3) :
    ‖latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k' α -
      latAnnField Λ hL ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩ k α‖ ≤
      latAnnLipConst Λ m e ε₀ * (‖k' - k‖ + 2 * latSpacing L) := by
  -- Locate the unique lattice modes `n, n'` whose cubes contain `k, k'`, and verify `n, n' ∈ latModes Λ L`.
  obtain ⟨n₀, hk_n₀, _⟩ := latCube_exists_unique hL k
  obtain ⟨n₀', hk'_n₀', _⟩ := latCube_exists_unique hL k'
  have hκ_lo : ε₀ / 2 ≤ ‖latMom L n₀‖ := by
    have hd := norm_sub_latMom_le_latSpacing hL hk_n₀
    have htri : ‖k‖ - ‖k - latMom L n₀‖ ≤ ‖latMom L n₀‖ := by
      have := norm_sub_norm_le k (latMom L n₀); linarith
    linarith
  have hκ_hi : ‖latMom L n₀‖ ≤ Λ := by
    have hd := norm_sub_latMom_le_latSpacing hL hk_n₀
    have htri : ‖latMom L n₀‖ ≤ ‖k‖ + ‖k - latMom L n₀‖ := by
      have := norm_add_le k (latMom L n₀ - k); rw [add_sub_cancel, norm_sub_rev] at this; exact this
    linarith
  have hκ'_lo : ε₀ / 2 ≤ ‖latMom L n₀'‖ := by
    have hd := norm_sub_latMom_le_latSpacing hL hk'_n₀'
    have htri : ‖k'‖ - ‖k' - latMom L n₀'‖ ≤ ‖latMom L n₀'‖ := by
      have := norm_sub_norm_le k' (latMom L n₀'); linarith
    linarith
  have hκ'_hi : ‖latMom L n₀'‖ ≤ Λ := by
    have hd := norm_sub_latMom_le_latSpacing hL hk'_n₀'
    have htri : ‖latMom L n₀'‖ ≤ ‖k'‖ + ‖k' - latMom L n₀'‖ := by
      have := norm_add_le k' (latMom L n₀' - k'); rw [add_sub_cancel, norm_sub_rev] at this; exact this
    linarith
  have hn₀_mem : n₀ ∈ latModes Λ L := (mem_latModes_iff hL).mpr
    ⟨fun h0 => by
      have hz : latMom L n₀ = 0 := by ext μ; simp [h0, latMom]
      rw [hz, norm_zero] at hκ_lo; linarith, hκ_hi⟩
  have hn₀'_mem : n₀' ∈ latModes Λ L := (mem_latModes_iff hL).mpr
    ⟨fun h0 => by
      have hz : latMom L n₀' = 0 := by ext μ; simp [h0, latMom]
      rw [hz, norm_zero] at hκ'_lo; linarith, hκ'_hi⟩
  let n : latModes Λ L := ⟨n₀, hn₀_mem⟩
  let n' : latModes Λ L := ⟨n₀', hn₀'_mem⟩
  set κ : Vec3 := latMom L n.1
  set κ' : Vec3 := latMom L n'.1
  have hκ_ne : κ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hκ_lo)
  have hκ'_ne : κ' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hκ'_lo)
  have hκ_diff : ‖κ' - κ‖ ≤ ‖k' - k‖ + 2 * latSpacing L := by
    have h1 := norm_sub_latMom_le_latSpacing hL hk_n₀
    have h2 := norm_sub_latMom_le_latSpacing hL hk'_n₀'
    have hrew : κ' - κ = (κ' - k') + (k' - k) + (k - κ) := by abel
    rw [hrew]
    calc ‖(κ' - k') + (k' - k) + (k - κ)‖
        ≤ ‖(κ' - k') + (k' - k)‖ + ‖k - κ‖ := norm_add_le _ _
      _ ≤ ‖κ' - k'‖ + ‖k' - k‖ + ‖k - κ‖ := by gcongr; exact norm_add_le _ _
      _ = ‖k' - κ'‖ + ‖k' - k‖ + ‖k - κ‖ := by rw [norm_sub_rev κ' k']
      _ ≤ latSpacing L + ‖k' - k‖ + latSpacing L := by linarith
      _ = ‖k' - k‖ + 2 * latSpacing L := by ring
  -- Rewrite both `latAnnField` values using `latAnnField_pullthrough` and factor out `(e/m) (2(2π)³)^{-1/2}`.
  rw [latAnnField_pullthrough hΛ hm e hL ψ heig (n := n') hk'_n₀' α,
    latAnnField_pullthrough hΛ hm e hL ψ heig (n := n) hk_n₀ α]
  have hsplit_sqrt : ∀ r : ℝ, 0 < r →
      (Real.sqrt (2 * (2 * Real.pi) ^ 3 * r))⁻¹ =
        (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ * (Real.sqrt r)⁻¹ := fun r hr => by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (2 * Real.pi) ^ 3), mul_inv]
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ_ne
  have hκ'_pos : 0 < ‖κ'‖ := norm_pos_iff.mpr hκ'_ne
  rw [hsplit_sqrt ‖κ'‖ hκ'_pos, hsplit_sqrt ‖κ‖ hκ_pos]
  set c0 : ℝ := (e / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹
  have hfac :
      (((e / m) * ((Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ * (Real.sqrt ‖κ'‖)⁻¹) : ℝ) : ℂ) •
          (∑ μ : Fin 3, ((transverseProj κ' (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) -
      (((e / m) * ((Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ * (Real.sqrt ‖κ‖)⁻¹) : ℝ) : ℂ) •
          (∑ μ : Fin 3, ((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ)) =
      (c0 : ℂ) • ∑ μ : Fin 3,
        ((((Real.sqrt ‖κ'‖)⁻¹ - (Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
            (((transverseProj κ' (stdBasis μ) α : ℝ) : ℂ) •
              latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
          (((Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
            ((((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
                latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
              (((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
                (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
                  latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ))))) := by
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp only [c0]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub]
    module
  rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hc0_abs : |c0| = (|e| / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ := by
    dsimp only [c0]
    have hpi := Real.pi_pos
    have hpos : 0 < (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ := by positivity
    rw [abs_mul, abs_div, abs_of_pos hm, abs_of_pos hpos]
  rw [hc0_abs]
  -- Bound each of the 3 summands for every `μ : Fin 3`.
  have hη'_bd : ∀ μ : Fin 3,
      ‖latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)‖ ≤
        Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) := fun μ => by
    have h1 := (lat_resolvent_vel_bounds hΛ hm e hL ψ hnorm heig hκ'_ne μ).1
    have h2 : m / (2 * ‖κ'‖) ≤ m / ε₀ :=
      div_le_div_of_nonneg_left hm.le hε₀ (by linarith)
    have h3 : 1 + ‖κ'‖ / (2 * m) ≤ 1 + Λ / (2 * m) := by gcongr
    have hsq := h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
  have hP_bd : ∀ (x : Vec3) (μ : Fin 3), |transverseProj x (stdBasis μ) α| ≤ 1 := fun x μ => by
    have h1 : |transverseProj x (stdBasis μ) α| ≤ ‖transverseProj x (stdBasis μ)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (transverseProj x (stdBasis μ)) α
    have h2 := norm_transverseProj_le x (stdBasis μ)
    have h3 : ‖stdBasis μ‖ = 1 := norm_stdBasis μ
    linarith
  have hinv_sκ : (Real.sqrt ‖κ‖)⁻¹ ≤ (Real.sqrt (ε₀ / 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hκ_lo)
  have hterm : ∀ μ : Fin 3,
      ‖(((Real.sqrt ‖κ'‖)⁻¹ - (Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
          (((transverseProj κ' (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
        (((Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
          ((((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
              latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
            (((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
              (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
                latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ))))‖ ≤
      ((ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
       (Real.sqrt (ε₀ / 2))⁻¹ * (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
       (Real.sqrt (ε₀ / 2))⁻¹ *
         ((2 / ε₀) *
           (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
             (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m)))))) * ‖κ' - κ‖ := fun μ => by
    have hA : ‖(((Real.sqrt ‖κ'‖)⁻¹ - (Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
          (((transverseProj κ' (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ))‖ ≤
        (ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) * ‖κ' - κ‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := abs_inv_sqrt_norm_sub_le hε₀ hκ_lo hκ'_lo
      have h2 := mul_le_of_le_one_left
        (norm_nonneg (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ))) (hP_bd κ' μ)
      have h3 := h2.trans (hη'_bd μ)
      calc _ ≤ ((ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * ‖κ' - κ‖) *
            Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = _ := by ring
    have hB : ‖(((Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
          ((((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
              latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
            (((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
              (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
                latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ))))‖ ≤
        ((Real.sqrt (ε₀ / 2))⁻¹ * (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
         (Real.sqrt (ε₀ / 2))⁻¹ *
           ((2 / ε₀) *
             (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
               (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m)))))) * ‖κ' - κ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hB1 : ‖((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)‖ ≤
          (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) * ‖κ' - κ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := abs_transverseProj_sub_le hε₀ hκ_lo hκ'_lo μ α
        calc _ ≤ ((8 / ε₀) * ‖κ' - κ‖) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) :=
            mul_le_mul h1 (hη'_bd μ) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hB2 : ‖((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
              latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ))‖ ≤
          ((2 / ε₀) *
            (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
              (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))))) * ‖κ' - κ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hP_bd κ μ)).trans
          (lat_resolvent_vel_lipschitz hΛ hm e hL ψ hnorm heig hε₀ hκ_lo hκ_hi hκ'_lo hκ'_hi μ)
      have hsum_B :
          ‖(((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
              latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
            (((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
              (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
                latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ)))‖ ≤
          ((8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
            (2 / ε₀) *
              (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
                (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))))) * ‖κ' - κ‖ := by
        have := norm_add_le
          (((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ))
          (((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
              latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ)))
        linarith
      have hEb := latEnergyBound_nonneg (Λ := Λ) hm e
      calc (Real.sqrt ‖κ‖)⁻¹ * _
          ≤ (Real.sqrt (ε₀ / 2))⁻¹ * _ := mul_le_mul hinv_sκ hsum_B (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  let term : Fin 3 → FockSpace (LatSpace Λ L) := fun μ =>
    (((Real.sqrt ‖κ'‖)⁻¹ - (Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
        (((transverseProj κ' (stdBasis μ) α : ℝ) : ℂ) •
          latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
      (((Real.sqrt ‖κ‖)⁻¹ : ℝ) : ℂ) •
        ((((transverseProj κ' (stdBasis μ) α - transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ)) +
          (((transverseProj κ (stdBasis μ) α : ℝ) : ℂ) •
            (latRes Λ hm e hL κ' (latVel hΛ hm e hL 0 μ ψ) -
              latRes Λ hm e hL κ (latVel hΛ hm e hL 0 μ ψ))))
  have hsum_all : ‖∑ μ : Fin 3, term μ‖ ≤
      (3 * (ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
       3 * (Real.sqrt (ε₀ / 2))⁻¹ * (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
       3 * (Real.sqrt (ε₀ / 2))⁻¹ *
         ((2 / ε₀) *
           (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
             (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m)))))) * ‖κ' - κ‖ := by
    calc ‖∑ μ : Fin 3, term μ‖
        ≤ ∑ μ : Fin 3, ‖term μ‖ := norm_sum_le _ _
      _ ≤ ∑ _μ : Fin 3,
            ((ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
             (Real.sqrt (ε₀ / 2))⁻¹ * (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
             (Real.sqrt (ε₀ / 2))⁻¹ *
               ((2 / ε₀) *
                 (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
                   (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m)))))) * ‖κ' - κ‖ :=
          Finset.sum_le_sum fun μ _ => hterm μ
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc (|e| / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ * ‖∑ μ : Fin 3, term μ‖
      ≤ (|e| / m) * (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ *
          ((3 * (ε₀ * Real.sqrt (ε₀ / 2))⁻¹ * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
            3 * (Real.sqrt (ε₀ / 2))⁻¹ * (8 / ε₀) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m))) +
            3 * (Real.sqrt (ε₀ / 2))⁻¹ *
              ((2 / ε₀) *
                (3 * Real.sqrt ((1 + Λ / (2 * m)) * (1 + latEnergyBound Λ m e / (ε₀ / 2))) +
                  (1 + Λ / m) * Real.sqrt ((m / ε₀) * (1 + Λ / (2 * m)))))) * ‖κ' - κ‖) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = latAnnLipConst Λ m e ε₀ * ‖κ' - κ‖ := by unfold latAnnLipConst; ring
    _ ≤ latAnnLipConst Λ m e ε₀ * (‖k' - k‖ + 2 * latSpacing L) :=
        mul_le_mul_of_nonneg_left hκ_diff (latAnnLipConst_nonneg hΛ hm e hε₀)

end LatticeEmbeddingAndBounds

/-! ### Section 6: Finite-Rank Grid Projections and Strong Compactness of Lattice Ground States -/

section GridProjectionAndCompactness

/-! #### Uniform Cubic Momentum Grid & Active Interior Annulus -/

/-- Half-open uniform momentum grid cube `∏_μ [h * m_μ, h * (m_μ + 1))`. -/
def gridCube (h : ℝ) (m : Fin 3 → ℤ) : Set Vec3 :=
  { k : Vec3 | ∀ μ : Fin 3, h * (m μ : ℝ) ≤ k μ ∧ k μ < h * ((m μ : ℝ) + 1) }

/-- Center of `gridCube h m`. -/
def gridCenter (h : ℝ) (m : Fin 3 → ℤ) : Vec3 :=
  WithLp.toLp 2 (fun μ : Fin 3 => h * ((m μ : ℝ) + 1 / 2))

lemma gridCube_eq_preimage_pi (h : ℝ) (m : Fin 3 → ℤ) :
    gridCube h m = (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹'
      Set.univ.pi (fun μ => Set.Ico (h * (m μ : ℝ)) (h * ((m μ : ℝ) + 1))) := by
  ext k; simp [gridCube, Set.mem_Ico]

lemma measurableSet_gridCube (h : ℝ) (m : Fin 3 → ℤ) : MeasurableSet (gridCube h m) := by
  rw [gridCube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable

lemma volume_gridCube {h : ℝ} (hh : 0 < h) (m : Fin 3 → ℤ) :
    (volume : Measure Vec3) (gridCube h m) = ENNReal.ofReal (h ^ 3) := by
  rw [gridCube_eq_preimage_pi]
  have hmeas : MeasurableSet (Set.univ.pi fun μ : Fin 3 =>
      Set.Ico (h * (m μ : ℝ)) (h * ((m μ : ℝ) + 1))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  have hterm : ∀ μ : Fin 3,
      volume (Set.Ico (h * (m μ : ℝ)) (h * ((m μ : ℝ) + 1))) = ENNReal.ofReal h := fun μ => by
    rw [Real.volume_Ico]; congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hh.le]

lemma volume_gridCube_ne_top {h : ℝ} (hh : 0 < h) (m : Fin 3 → ℤ) :
    (volume : Measure Vec3) (gridCube h m) ≠ ⊤ := by
  rw [volume_gridCube hh m]; exact ENNReal.ofReal_ne_top

lemma volume_real_gridCube {h : ℝ} (hh : 0 < h) (m : Fin 3 → ℤ) :
    (volume : Measure Vec3).real (gridCube h m) = h ^ 3 := by
  rw [Measure.real, volume_gridCube hh m, ENNReal.toReal_ofReal (pow_nonneg hh.le 3)]

lemma disjoint_gridCube {h : ℝ} (hh : 0 < h) {m₁ m₂ : Fin 3 → ℤ} (hne : m₁ ≠ m₂) :
    Disjoint (gridCube h m₁) (gridCube h m₂) := by
  rw [Set.disjoint_left]
  intro k hk₁ hk₂
  have hex : ∃ μ : Fin 3, m₁ μ ≠ m₂ μ := by
    by_contra h0; push Not at h0; exact hne (funext h0)
  obtain ⟨μ, hμ⟩ := hex
  have h1 := hk₁ μ
  have h2 := hk₂ μ
  have hge1 : (1 : ℝ) ≤ |((m₁ μ - m₂ μ : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |m₁ μ - m₂ μ| := Int.one_le_abs (sub_ne_zero.mpr hμ)
    exact_mod_cast this
  have hdiff : h ≤ |h * (m₁ μ : ℝ) - h * (m₂ μ : ℝ)| := by
    have heq : h * (m₁ μ : ℝ) - h * (m₂ μ : ℝ) = h * ((m₁ μ - m₂ μ : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, abs_mul, abs_of_pos hh]; nlinarith
  have hlt : |h * (m₁ μ : ℝ) - h * (m₂ μ : ℝ)| < h := by
    rw [abs_lt]; constructor <;> linarith
  linarith

lemma gridCube_exists {h : ℝ} (hh : 0 < h) (k : Vec3) :
    ∃ m : Fin 3 → ℤ, k ∈ gridCube h m := by
  refine ⟨fun μ => Int.floor (k μ / h), fun μ => ?_⟩
  have hle : (Int.floor (k μ / h) : ℝ) ≤ k μ / h := Int.floor_le _
  have hlt : k μ / h < (Int.floor (k μ / h) : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hle hh.le
    rwa [mul_div_cancel₀ _ hh.ne'] at h1
  · have h2 := mul_lt_mul_of_pos_left hlt hh
    rwa [mul_div_cancel₀ _ hh.ne'] at h2

lemma norm_sub_gridCenter_le {h : ℝ} (hh : 0 < h) {m : Fin 3 → ℤ} {k : Vec3}
    (hk : k ∈ gridCube h m) :
    ‖k - gridCenter h m‖ ≤ h := by
  have hsq : ‖k - gridCenter h m‖ ^ 2 ≤ h ^ 2 := by
    rw [norm_sq_vec]
    have hcoord : ∀ μ : Fin 3, (k μ - gridCenter h m μ) ^ 2 ≤ (h / 2) ^ 2 := fun μ => by
      have hμ := hk μ
      have hgc : gridCenter h m μ = h * ((m μ : ℝ) + 1 / 2) := rfl
      rw [hgc]
      have hlo : -(h / 2) ≤ k μ - h * ((m μ : ℝ) + 1 / 2) := by linarith
      have hhi : k μ - h * ((m μ : ℝ) + 1 / 2) ≤ h / 2 := by linarith
      nlinarith
    calc ∑ μ : Fin 3, ((k - gridCenter h m).ofLp μ) ^ 2
        = ∑ μ : Fin 3, (k μ - gridCenter h m μ) ^ 2 := rfl
      _ ≤ ∑ _μ : Fin 3, (h / 2) ^ 2 := Finset.sum_le_sum fun μ _ => hcoord μ
      _ = 3 * (h / 2) ^ 2 := by simp
      _ ≤ h ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) hh.le).mp hsq

lemma norm_sub_le_two_mul_of_mem_gridCube {h : ℝ} (hh : 0 < h) {m : Fin 3 → ℤ}
    {k k' : Vec3} (hk : k ∈ gridCube h m) (hk' : k' ∈ gridCube h m) :
    ‖k' - k‖ ≤ 2 * h := by
  have h1 := norm_sub_gridCenter_le hh hk
  have h2 := norm_sub_gridCenter_le hh hk'
  have hrew : k' - k = (k' - gridCenter h m) + (gridCenter h m - k) := by abel
  rw [hrew]
  calc ‖(k' - gridCenter h m) + (gridCenter h m - k)‖
      ≤ ‖k' - gridCenter h m‖ + ‖gridCenter h m - k‖ := norm_add_le _ _
    _ = ‖k' - gridCenter h m‖ + ‖k - gridCenter h m‖ := by rw [norm_sub_rev (gridCenter h m) k]
    _ ≤ h + h := by linarith
    _ = 2 * h := by ring

/-- Bounding integer grid box `[-K - 1, K + 1]³` covering `{‖k‖ ≤ Λ}` at step `h = 2 Λ / K`. -/
def gridBox (K : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) + 1)

/-- Active interior grid cells whose centers lie in `[ε₀ + h, Λ - ε₀ - h]`. -/
def activeGrid (Λ ε₀ : ℝ) (K : ℕ) : Finset (Fin 3 → ℤ) :=
  (gridBox K).filter fun m =>
    ε₀ + (2 * Λ / (K : ℝ)) ≤ ‖gridCenter (2 * Λ / (K : ℝ)) m‖ ∧
    ‖gridCenter (2 * Λ / (K : ℝ)) m‖ ≤ Λ - ε₀ - (2 * Λ / (K : ℝ))

lemma mem_activeGrid_norm_bounds {Λ ε₀ : ℝ} {K : ℕ} (hΛ : 0 < Λ) (hK : 1 ≤ K)
    {m : Fin 3 → ℤ} (hm : m ∈ activeGrid Λ ε₀ K) {k : Vec3}
    (hk : k ∈ gridCube (2 * Λ / (K : ℝ)) m) :
    ε₀ ≤ ‖k‖ ∧ ‖k‖ ≤ Λ - ε₀ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  have hh : 0 < 2 * Λ / (K : ℝ) := div_pos (by linarith) hKpos
  have hdist := norm_sub_gridCenter_le hh hk
  have hfilt := (Finset.mem_filter.mp hm).2
  constructor
  · have htri : ‖gridCenter (2 * Λ / (K : ℝ)) m‖ - ‖k - gridCenter (2 * Λ / (K : ℝ)) m‖ ≤ ‖k‖ := by
      have := norm_sub_norm_le (gridCenter (2 * Λ / (K : ℝ)) m) k
      rw [norm_sub_rev] at this; linarith
    linarith
  · have htri : ‖k‖ ≤ ‖gridCenter (2 * Λ / (K : ℝ)) m‖ + ‖k - gridCenter (2 * Λ / (K : ℝ)) m‖ := by
      have := norm_add_le (gridCenter (2 * Λ / (K : ℝ)) m) (k - gridCenter (2 * Λ / (K : ℝ)) m)
      rwa [add_sub_cancel] at this
    linarith

lemma notMem_activeGrid_union_norm {Λ ε₀ : ℝ} {K : ℕ} (hΛ : 0 < Λ) (hK : 1 ≤ K) (hε₀ : 0 < ε₀)
    {k : Vec3} (hk : k ∉ ⋃ m ∈ activeGrid Λ ε₀ K, gridCube (2 * Λ / (K : ℝ)) m) :
    ‖k‖ < ε₀ + 2 * (2 * Λ / (K : ℝ)) ∨ Λ - ε₀ - 2 * (2 * Λ / (K : ℝ)) < ‖k‖ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hlo, hhi⟩ := hnot
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  have hh : 0 < 2 * Λ / (K : ℝ) := div_pos (by linarith) hKpos
  have hk_le : ‖k‖ ≤ Λ := by linarith
  obtain ⟨m, hm_cube⟩ := gridCube_exists hh k
  have hm_box : m ∈ gridBox K := by
    rw [gridBox, Fintype.mem_piFinset]
    intro μ
    rw [Finset.mem_Icc]
    have hcoord : |k μ| ≤ Λ := (PiLp.norm_apply_le k μ).trans hk_le
    have hμ := hm_cube μ
    have hk_div_le : k μ / (2 * Λ / (K : ℝ)) ≤ (K : ℝ) / 2 := by
      have h1 : k μ ≤ Λ := (le_abs_self _).trans hcoord
      have heq : k μ / (2 * Λ / (K : ℝ)) = (K : ℝ) * k μ / (2 * Λ) := by field_simp [hΛ.ne', hKpos.ne']
      rw [heq]
      have h2 : (K : ℝ) * k μ ≤ (K : ℝ) * Λ := mul_le_mul_of_nonneg_left h1 hKpos.le
      have h3 : (K : ℝ) * k μ / (2 * Λ) ≤ (K : ℝ) * Λ / (2 * Λ) :=
        div_le_div_of_nonneg_right h2 (by linarith)
      have h4 : (K : ℝ) * Λ / (2 * Λ) = (K : ℝ) / 2 := by field_simp [hΛ.ne']
      linarith
    have hk_div_ge : -((K : ℝ) / 2) ≤ k μ / (2 * Λ / (K : ℝ)) := by
      have h1 : -Λ ≤ k μ := neg_le_of_abs_le hcoord
      have heq : k μ / (2 * Λ / (K : ℝ)) = (K : ℝ) * k μ / (2 * Λ) := by field_simp [hΛ.ne', hKpos.ne']
      rw [heq]
      have h2 : (K : ℝ) * (-Λ) ≤ (K : ℝ) * k μ := mul_le_mul_of_nonneg_left h1 hKpos.le
      have h3 : (K : ℝ) * (-Λ) / (2 * Λ) ≤ (K : ℝ) * k μ / (2 * Λ) :=
        div_le_div_of_nonneg_right h2 (by linarith)
      have h4 : (K : ℝ) * (-Λ) / (2 * Λ) = -((K : ℝ) / 2) := by field_simp [hΛ.ne']
      linarith
    have hm_le_r : (m μ : ℝ) ≤ (K : ℝ) + 1 := by
      have h1 : (m μ : ℝ) ≤ k μ / (2 * Λ / (K : ℝ)) := (le_div_iff₀' hh).mpr hμ.1
      linarith
    have hm_ge_r : -(K : ℝ) - 1 < (m μ : ℝ) + 1 := by
      have h1 : k μ / (2 * Λ / (K : ℝ)) < (m μ : ℝ) + 1 := (div_lt_iff₀' hh).mpr hμ.2
      linarith
    constructor
    · have : (-(K : ℤ) - 2 : ℤ) < m μ := by
        exact_mod_cast (show ((-(K : ℤ) - 2 : ℤ) : ℝ) < (m μ : ℝ) by push_cast; linarith)
      omega
    · exact_mod_cast hm_le_r
  have hdist := norm_sub_gridCenter_le hh hm_cube
  have hm_act : m ∈ activeGrid Λ ε₀ K := by
    rw [activeGrid, Finset.mem_filter]
    refine ⟨hm_box, ?_, ?_⟩
    · have htri : ‖k‖ - ‖k - gridCenter (2 * Λ / (K : ℝ)) m‖ ≤ ‖gridCenter (2 * Λ / (K : ℝ)) m‖ := by
        have := norm_sub_norm_le k (gridCenter (2 * Λ / (K : ℝ)) m); linarith
      linarith
    · have htri : ‖gridCenter (2 * Λ / (K : ℝ)) m‖ ≤ ‖k‖ + ‖k - gridCenter (2 * Λ / (K : ℝ)) m‖ := by
        have := norm_add_le k (gridCenter (2 * Λ / (K : ℝ)) m - k)
        rw [add_sub_cancel, norm_sub_rev] at this; exact this
      linarith
  exact hk (Set.mem_biUnion hm_act hm_cube)

lemma sum_activeGrid_volume_le {Λ ε₀ : ℝ} {K : ℕ} (hΛ : 0 < Λ) (hK : 1 ≤ K) (hε₀ : 0 < ε₀) :
    ∑ _m ∈ activeGrid Λ ε₀ K, (2 * Λ / (K : ℝ)) ^ 3 ≤ (2 * Λ) ^ 3 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  have hh : 0 < 2 * Λ / (K : ℝ) := div_pos (by linarith) hKpos
  let box : Set Vec3 := (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹'
    Set.univ.pi (fun _ : Fin 3 => Set.Icc (-Λ) Λ)
  have hsub : (⋃ m ∈ activeGrid Λ ε₀ K, gridCube (2 * Λ / (K : ℝ)) m) ⊆ box := by
    intro k hk
    rw [Set.mem_iUnion₂] at hk
    obtain ⟨m, hm, hkm⟩ := hk
    have hhi := (mem_activeGrid_norm_bounds hΛ hK hm hkm).2
    intro μ _
    have hcoord : |k μ| ≤ Λ := (PiLp.norm_apply_le k μ).trans (by linarith)
    exact abs_le.mp hcoord
  have hdisj : (activeGrid Λ ε₀ K : Set (Fin 3 → ℤ)).PairwiseDisjoint
      (fun m => gridCube (2 * Λ / (K : ℝ)) m) := fun m₁ _ m₂ _ hne => disjoint_gridCube hh hne
  have hvol_union : (volume : Measure Vec3) (⋃ m ∈ activeGrid Λ ε₀ K, gridCube (2 * Λ / (K : ℝ)) m) =
      ENNReal.ofReal (∑ _m ∈ activeGrid Λ ε₀ K, (2 * Λ / (K : ℝ)) ^ 3) := by
    rw [measure_biUnion_finset hdisj (fun m _ => measurableSet_gridCube _ m)]
    simp_rw [volume_gridCube hh]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hh.le 3)]
  have hvol_box : (volume : Measure Vec3) box = ENNReal.ofReal ((2 * Λ) ^ 3) := by
    have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin 3 => Set.Icc (-Λ) Λ) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmeas.nullMeasurableSet,
      volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
    have h2 : Λ - -Λ = 2 * Λ := by ring
    rw [h2, ENNReal.ofReal_pow (by linarith)]
  have hle := measure_mono (μ := (volume : Measure Vec3)) hsub
  rw [hvol_union, hvol_box] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-! #### Finite-Rank Orthogonal Grid Projection `gridProj` -/

/-- Cube normalization `h^{-3/2}` for piecewise-constant grid basis functions. -/
def gridScale (h : ℝ) : ℝ := (Real.sqrt (h ^ 3))⁻¹

lemma gridScale_sq_mul_vol {h : ℝ} (hh : 0 < h) : (gridScale h) ^ 2 * h ^ 3 = 1 := by
  unfold gridScale
  rw [inv_pow, Real.sq_sqrt (pow_nonneg hh.le 3)]
  exact inv_mul_cancel₀ (pow_pos hh 3).ne'

/-- Orthonormal basis vector `h^{-3/2} 1_{gridCube h m} e_α ∈ AmbientPhotonSpace`. -/
def gridBasisVec {h : ℝ} (hh : 0 < h) (m : Fin 3 → ℤ) (α : Fin 3) : AmbientPhotonSpace :=
  indicatorConstLp 2 (measurableSet_gridCube h m) (volume_gridCube_ne_top hh m)
    ((gridScale h : ℂ) • vecToComplex 3 (stdBasis α))

lemma inner_vecToComplex_stdBasis (α β : Fin 3) :
    ⟪vecToComplex 3 (stdBasis α), vecToComplex 3 (stdBasis β)⟫_ℂ =
      if α = β then (1 : ℂ) else 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single α]
  · by_cases h : α = β
    · subst h; simp [vecToComplex, stdBasis]
    · simp [vecToComplex, stdBasis, h]
  · intro j _ hj; simp [vecToComplex, stdBasis]; exact Or.inr hj
  · intro h; exact (h (Finset.mem_univ α)).elim

lemma inner_gridBasisVec {h : ℝ} (hh : 0 < h) (m₁ m₂ : Fin 3 → ℤ) (α₁ α₂ : Fin 3) :
    ⟪gridBasisVec hh m₁ α₁, gridBasisVec hh m₂ α₂⟫_ℂ =
      if m₁ = m₂ ∧ α₁ = α₂ then (1 : ℂ) else 0 := by
  rw [L2.inner_def]
  have h1 := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
    (hs := measurableSet_gridCube h m₁) (hμs := volume_gridCube_ne_top hh m₁)
    (c := (gridScale h : ℂ) • vecToComplex 3 (stdBasis α₁))
  have h2 := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
    (hs := measurableSet_gridCube h m₂) (hμs := volume_gridCube_ne_top hh m₂)
    (c := (gridScale h : ℂ) • vecToComplex 3 (stdBasis α₂))
  by_cases hm : m₁ = m₂
  · subst hm
    have hint : ∫ k : Vec3, ⟪gridBasisVec hh m₁ α₁ k, gridBasisVec hh m₁ α₂ k⟫_ℂ =
        ∫ k : Vec3, (gridCube h m₁).indicator
          (fun _ => ((gridScale h : ℂ) ^ 2) * (if α₁ = α₂ then (1 : ℂ) else 0)) k := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with k hk1 hk2
      change ⟪(indicatorConstLp 2 _ _ _ : AmbientPhotonSpace) k,
        (indicatorConstLp 2 _ _ _ : AmbientPhotonSpace) k⟫_ℂ = _
      rw [hk1, hk2]
      by_cases hmem : k ∈ gridCube h m₁
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_vecToComplex_stdBasis]
        ring
      · simp [hmem]
    rw [hint, integral_indicator (measurableSet_gridCube h m₁), setIntegral_const,
      volume_real_gridCube hh m₁, Complex.real_smul]
    have hsc : ((h ^ 3 : ℝ) : ℂ) * ((gridScale h : ℂ) ^ 2) = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm, gridScale_sq_mul_vol hh,
        Complex.ofReal_one]
    simp only [true_and]
    rw [← mul_assoc, hsc, one_mul]
  · have hzero : ∫ k : Vec3, ⟪gridBasisVec hh m₁ α₁ k, gridBasisVec hh m₂ α₂ k⟫_ℂ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1, h2] with k hk1 hk2
      change ⟪(indicatorConstLp 2 _ _ _ : AmbientPhotonSpace) k,
        (indicatorConstLp 2 _ _ _ : AmbientPhotonSpace) k⟫_ℂ = 0
      rw [hk1, hk2]
      by_cases hmem : k ∈ gridCube h m₁
      · have hnot : k ∉ gridCube h m₂ := Set.disjoint_left.mp (disjoint_gridCube hh hm) hmem
        simp [hmem, hnot]
      · simp [hmem]
    rw [hzero, eq_comm, ite_eq_right_iff]
    intro h; exact (hm h.1).elim

/-- Finite-dimensional coefficient Hilbert space `ℓ²(S × Fin 3; ℂ)`. -/
abbrev GridSpace (S : Finset (Fin 3 → ℤ)) : Type := PiLp 2 (fun _ : S × Fin 3 => ℂ)

/-- Isometric synthesis operator `GridSpace S →ₗᵢ[ℂ] AmbientPhotonSpace`. -/
def gridSynth (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    GridSpace S →ₗᵢ[ℂ] AmbientPhotonSpace where
  toLinearMap :=
    { toFun := fun c => ∑ p : S × Fin 3, c.ofLp p • gridBasisVec hh p.1.1 p.2
      map_add' := fun c d => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  norm_map' c := by
    have hre_norm : ∀ v : AmbientPhotonSpace, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
      fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
    have hsq : ‖∑ p : S × Fin 3, c.ofLp p • gridBasisVec hh p.1.1 p.2‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [← hre_norm, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_gridBasisVec]
      rw [Complex.re_sum, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp only [and_self, ↓reduceIte, mul_one]
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · intro q _ hqp
        have hneg : ¬ (p.1.1 = q.1.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ =>
          hqp (Prod.ext (Subtype.ext h1).symm h2.symm)
        rw [ite_eq_right_iff.mpr fun h => (hneg h).elim, mul_zero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ p)).elim
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Analysis operator `gridSynth† : AmbientPhotonSpace →L[ℂ] GridSpace S`. -/
def gridAnalysis (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    AmbientPhotonSpace →L[ℂ] GridSpace S :=
  ContinuousLinearMap.adjoint (gridSynth S hh).toContinuousLinearMap

/-- Finite-rank orthogonal grid projection `gridSynth ∘ gridAnalysis` on `AmbientPhotonSpace`. -/
def gridProj (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace :=
  (gridSynth S hh).toContinuousLinearMap.comp (gridAnalysis S hh)

lemma gridAnalysis_comp_gridSynth (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    (gridAnalysis S hh).comp (gridSynth S hh).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (GridSpace S) := by
  ext1 c
  apply ext_inner_left ℂ
  intro d
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, gridAnalysis,
    ContinuousLinearMap.adjoint_inner_right]
  exact (gridSynth S hh).inner_map_map d c

lemma gridProj_isSelfAdjoint (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    IsSelfAdjoint (gridProj S hh) := by
  change ContinuousLinearMap.adjoint ((gridSynth S hh).toContinuousLinearMap.comp (gridAnalysis S hh)) = _
  rw [ContinuousLinearMap.adjoint_comp, gridAnalysis, ContinuousLinearMap.adjoint_adjoint]
  rfl

lemma gridProj_idem (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    (gridProj S hh).comp (gridProj S hh) = gridProj S hh := by
  unfold gridProj
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (gridAnalysis S hh),
    gridAnalysis_comp_gridSynth, ContinuousLinearMap.id_comp]

lemma norm_gridAnalysis_le (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    ‖gridAnalysis S hh‖ ≤ 1 := by
  rw [gridAnalysis, LinearIsometryEquiv.norm_map]
  exact (gridSynth S hh).norm_toContinuousLinearMap_le

lemma norm_gridProj_le (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    ‖gridProj S hh‖ ≤ 1 := by
  unfold gridProj
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul (gridSynth S hh).norm_toContinuousLinearMap_le
    (norm_gridAnalysis_le S hh) (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma gridAnalysis_apply (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h)
    (f : AmbientPhotonSpace) (p : S × Fin 3) :
    (gridAnalysis S hh f).ofLp p = ⟪gridBasisVec hh p.1.1 p.2, f⟫_ℂ := by
  let δp : GridSpace S := WithLp.toLp 2 (fun q => if q = p then (1 : ℂ) else 0)
  have hinner : ⟪δp, gridAnalysis S hh f⟫_ℂ = (gridAnalysis S hh f).ofLp p := by
    rw [PiLp.inner_apply, Finset.sum_eq_single p]
    · simp [δp]
    · intro q _ hqp; simp [δp, hqp]
    · intro hnot; exact (hnot (Finset.mem_univ p)).elim
  have hsynth : gridSynth S hh δp = gridBasisVec hh p.1.1 p.2 := by
    change ∑ q : S × Fin 3, δp.ofLp q • gridBasisVec hh q.1.1 q.2 = _
    rw [Finset.sum_eq_single p]
    · simp [δp]
    · intro q _ hqp; simp [δp, hqp]
    · intro hnot; exact (hnot (Finset.mem_univ p)).elim
  rw [← hinner, gridAnalysis, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, hsynth]

lemma inner_gridProj_apply (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h)
    (f g : AmbientPhotonSpace) :
    ⟪f, gridProj S hh g⟫_ℂ =
      ∑ m : S, ∑ α : Fin 3,
        ⟪f, gridBasisVec hh m.1 α⟫_ℂ * ⟪gridBasisVec hh m.1 α, g⟫_ℂ := by
  rw [gridProj, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left (gridSynth S hh).toContinuousLinearMap]
  change ⟪gridAnalysis S hh f, gridAnalysis S hh g⟫_ℂ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
  rw [gridAnalysis_apply, gridAnalysis_apply, RCLike.inner_apply, inner_conj_symm, mul_comm]

/-- The composition `sectorCutoffCLM M ∘ Γ(gridProj S hh)` has finite-dimensional range. -/
lemma finiteDimensional_range_sectorCutoff_gridProj (S : Finset (Fin 3 → ℤ))
    {h : ℝ} (hh : 0 < h) (M : ℕ) :
    FiniteDimensional ℂ
      (LinearMap.range
        ((sectorCutoffCLM (ℌ := AmbientPhotonSpace) M).comp
          (secondQuantContraction (gridProj S hh) (norm_gridProj_le S hh))).toLinearMap) := by
  have hfact :
      (sectorCutoffCLM (ℌ := AmbientPhotonSpace) M).comp
        (secondQuantContraction (gridProj S hh) (norm_gridProj_le S hh)) =
      (secondQuantIsometry (gridSynth S hh)).toContinuousLinearMap.comp
        ((sectorCutoffCLM (ℌ := GridSpace S) M).comp
          (secondQuantContraction (gridAnalysis S hh) (norm_gridAnalysis_le S hh))) := by
    ext ψ k
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      sectorCutoffCLM_apply_sector, secondQuantContraction_apply, secondQuantIsometry_apply]
    by_cases hk : k ≤ M
    · simp only [hk, ↓reduceIte, gridProj, SymHilbert.map_comp, ContinuousLinearMap.comp_apply]
    · simp only [hk, ↓reduceIte, map_zero]
  have hfin_G : FiniteDimensional ℂ
      (LinearMap.range (sectorCutoffCLM (ℌ := GridSpace S) M).toLinearMap) :=
    finiteDimensional_range_sectorCutoffCLM M
  have hfin_img : FiniteDimensional ℂ
      (Submodule.map (secondQuantIsometry (gridSynth S hh)).toLinearMap
        (LinearMap.range (sectorCutoffCLM (ℌ := GridSpace S) M).toLinearMap)) :=
    Module.Finite.map _ _
  have hle :
      LinearMap.range
        ((sectorCutoffCLM (ℌ := AmbientPhotonSpace) M).comp
          (secondQuantContraction (gridProj S hh) (norm_gridProj_le S hh))).toLinearMap ≤
      Submodule.map (secondQuantIsometry (gridSynth S hh)).toLinearMap
        (LinearMap.range (sectorCutoffCLM (ℌ := GridSpace S) M).toLinearMap) := by
    rintro _ ⟨ψ, rfl⟩
    change ((sectorCutoffCLM M).comp (secondQuantContraction (gridProj S hh) (norm_gridProj_le S hh))) ψ ∈ _
    rw [hfact]
    exact ⟨sectorCutoffCLM M (secondQuantContraction (gridAnalysis S hh) (norm_gridAnalysis_le S hh) ψ),
      ⟨secondQuantContraction (gridAnalysis S hh) (norm_gridAnalysis_le S hh) ψ, rfl⟩, rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-! #### Pure Finite-Sum Hilbert Variance Identity and `dΓ(1 - gridProj)` Bound -/

/-- Pure finite-sum Hilbert-space variance identity:
`(∑ w_i)(∑ w_i ‖F_i‖²) - ‖∑ w_i F_i‖² = (1/2) ∑_i ∑_j w_i w_j ‖F_i - F_j‖²`. -/
lemma finset_variance_eq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (w : ι → ℝ) (F : ι → H) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * ‖F i‖ ^ 2) - ‖∑ i ∈ s, (w i : ℂ) • F i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖F i - F j‖ ^ 2 := by
  have hre_norm : ∀ v : H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hexp : ∀ i j : ι,
      w i * w j * ‖F i - F j‖ ^ 2 =
        w i * w j * ‖F i‖ ^ 2 - 2 * (w i * w j * (⟪F i, F j⟫_ℂ).re) + w i * w j * ‖F j‖ ^ 2 := by
    intro i j
    have hnorm_sub : ‖F i - F j‖ ^ 2 = ‖F i‖ ^ 2 - 2 * (⟪F i, F j⟫_ℂ).re + ‖F j‖ ^ 2 := by
      rw [← hre_norm (F i - F j), ← hre_norm (F i), ← hre_norm (F j),
        inner_sub_left, inner_sub_right, inner_sub_right,
        Complex.sub_re, Complex.sub_re, Complex.sub_re,
        ← inner_conj_symm (F i) (F j), Complex.conj_re]
      ring
    rw [hnorm_sub]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖F i‖ ^ 2 =
      (∑ j ∈ s, w j) * (∑ i ∈ s, w i * ‖F i‖ ^ 2) := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖F i‖ ^ 2
        = ∑ i ∈ s, (∑ j ∈ s, w j) * (w i * ‖F i‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ s, w j * ∑ i ∈ s, w i * ‖F i‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_mul]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖F j‖ ^ 2 =
      (∑ i ∈ s, w i) * (∑ j ∈ s, w j * ‖F j‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (w i * w j * (⟪F i, F j⟫_ℂ).re) =
      2 * ‖∑ i ∈ s, (w i : ℂ) • F i‖ ^ 2 := by
    rw [← hre_norm, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_sum, Complex.re_ofReal_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]; ring

lemma inner_gridBasisVec_latEmbed (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) {h : ℝ} (hh : 0 < h)
    (m : Fin 3 → ℤ) (γ : Fin 3) (n : latModes Λ L) (α : Fin 3) :
    ⟪gridBasisVec hh m γ, latEmbed Λ hL (latTransverseVec Λ L n α)⟫_ℂ =
      (((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) *
        gridScale h * latCubeScale L *
        transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have h1 := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
    (hs := measurableSet_gridCube h m) (hμs := volume_gridCube_ne_top hh m)
    (c := (gridScale h : ℂ) • vecToComplex 3 (stdBasis γ))
  have h2 := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
    (hs := measurableSet_latCube L n.1) (hμs := volume_latCube_ne_top hL n.1)
    (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)))
  have hemb : latEmbed Λ hL (latTransverseVec Λ L n α) =
      indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
        ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α))) :=
    latEmbed_apply_latModeVec Λ hL n _
  have hvec : ⟪vecToComplex 3 (stdBasis γ),
      vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α))⟫_ℂ =
      ((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single γ]
    · simp [vecToComplex, stdBasis]
    · intro j _ hj; simp [vecToComplex, stdBasis]; exact Or.inr hj
    · intro hnot; exact (hnot (Finset.mem_univ γ)).elim
  have hint : ∫ k : Vec3, ⟪gridBasisVec hh m γ k, latEmbed Λ hL (latTransverseVec Λ L n α) k⟫_ℂ =
      ∫ k : Vec3, (gridCube h m ∩ latCube L n.1).indicator
        (fun _ => ((gridScale h * latCubeScale L *
          transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ)) k := by
    refine integral_congr_ae ?_
    filter_upwards [h1, hemb ▸ h2] with k hk1 hk2
    change ⟪(indicatorConstLp 2 _ _ _ : AmbientPhotonSpace) k,
      (latEmbed Λ hL (latTransverseVec Λ L n α) : AmbientPhotonSpace) k⟫_ℂ = _
    rw [hk1, hk2]
    by_cases hmem : k ∈ gridCube h m ∩ latCube L n.1
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, hvec]
      push_cast; ring
    · rw [Set.indicator_of_notMem hmem]
      by_cases hA : k ∈ gridCube h m
      · have hB : k ∉ latCube L n.1 := fun hB => hmem ⟨hA, hB⟩
        simp [hA, hB]
      · simp [hA]
  rw [hint, integral_indicator ((measurableSet_gridCube h m).inter (measurableSet_latCube L n.1)),
    setIntegral_const, Complex.real_smul]
  push_cast; ring

private lemma sum_swap4_complex {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d
      = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, f a b c d := Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ d : δ, ∑ b : β, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Exact cell-average representation of `Re ⟪Γ(ι_L) ψ, dΓ(gridProj S hh) Γ(ι_L) ψ⟫`. -/
lemma re_inner_gridProj_eq (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin 3 → ℤ))
    {h : ℝ} (hh : 0 < h) (ψHf : (latHf Λ L).toPMap.domain) :
    (⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
        (dGamma (SelfAdjointOperator.ofCLM (gridProj S hh) (gridProj_isSelfAdjoint S hh))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL (gridProj S hh)
              (gridProj_isSelfAdjoint S hh) ψHf.2⟩⟫_ℂ).re =
      ∑ m ∈ S, ∑ γ : Fin 3,
        h ^ 3 *
          ‖∑ n : latModes Λ L,
            ((((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
              ((latCubeScale L : ℂ) •
                annihilate (latTransverseVec Λ L n γ)
                  ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩))‖ ^ 2 := by
  rw [inner_secondQuantIsometry_dGamma_ofCLM hL (gridProj S hh) (gridProj_isSelfAdjoint S hh) ψHf]
  have hsplit :
      ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
        ⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2),
          gridProj S hh (latEmbed Λ hL (latTransverseVec Λ L q.1 q.2))⟫_ℂ *
        ⟪annihilate (latTransverseVec Λ L p.1 p.2)
            ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          annihilate (latTransverseVec Λ L q.1 q.2)
            ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
      ∑ m : S, ∑ γ : Fin 3,
        ⟪∑ p : latModes Λ L × Fin 3,
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L p.1 p.2)⟫_ℂ •
              annihilate (latTransverseVec Λ L p.1 p.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          ∑ q : latModes Λ L × Fin 3,
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ •
              annihilate (latTransverseVec Λ L q.1 q.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := by
    have hinner_m : ∀ (m : S) (γ : Fin 3),
        ⟪∑ p : latModes Λ L × Fin 3,
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L p.1 p.2)⟫_ℂ •
              annihilate (latTransverseVec Λ L p.1 p.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          ∑ q : latModes Λ L × Fin 3,
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ •
              annihilate (latTransverseVec Λ L q.1 q.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
        ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
          (⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2), gridBasisVec hh m.1 γ⟫_ℂ *
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ) *
          ⟪annihilate (latTransverseVec Λ L p.1 p.2)
              ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L q.1 q.2)
              ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := fun m γ => by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    simp_rw [hinner_m, inner_gridProj_apply]
    calc ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
            (∑ m : S, ∑ γ : Fin 3,
              ⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2), gridBasisVec hh m.1 γ⟫_ℂ *
                ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ) *
            ⟪annihilate (latTransverseVec Λ L p.1 p.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L q.1 q.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ
        = ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3, ∑ m : S, ∑ γ : Fin 3,
            (⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2), gridBasisVec hh m.1 γ⟫_ℂ *
              ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ) *
            ⟪annihilate (latTransverseVec Λ L p.1 p.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L q.1 q.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
      _ = ∑ m : S, ∑ γ : Fin 3, ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
            (⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2), gridBasisVec hh m.1 γ⟫_ℂ *
              ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ) *
            ⟪annihilate (latTransverseVec Λ L p.1 p.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L q.1 q.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ :=
          sum_swap4_complex _
  rw [hsplit, Complex.re_sum]
  have hvec_eq : ∀ (m : Fin 3 → ℤ) (γ : Fin 3),
      ∑ p : latModes Λ L × Fin 3,
        ⟪gridBasisVec hh m γ, latEmbed Λ hL (latTransverseVec Λ L p.1 p.2)⟫_ℂ •
          annihilate (latTransverseVec Λ L p.1 p.2)
            ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩ =
      ((Real.sqrt (h ^ 3) : ℝ) : ℂ) •
        ∑ n : latModes Λ L,
          ((((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
            ((latCubeScale L : ℂ) •
              annihilate (latTransverseVec Λ L n γ)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩)) := fun m γ => by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcoeff_sum :
        ∑ α : Fin 3,
          ⟪gridBasisVec hh m γ, latEmbed Λ hL (latTransverseVec Λ L n α)⟫_ℂ •
            annihilate (latTransverseVec Λ L n α)
              ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩ =
        (((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) *
          gridScale h * latCubeScale L : ℝ) : ℂ) •
          ∑ α : Fin 3,
            (((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) •
              annihilate (latTransverseVec Λ L n α)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [inner_gridBasisVec_latEmbed, smul_smul, ← Complex.ofReal_mul]
    rw [hcoeff_sum]
    have htr :
        (∑ α : Fin 3,
          (((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) •
            annihilate (latTransverseVec Λ L n α)
              ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩)) =
        annihilate (latTransverseVec Λ L n γ)
          ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩ :=
      sum_transverseProj_smul_annihilate_latTransverseVec Λ hL ψHf n γ
    rw [htr, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hmul : (volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) * gridScale h =
        Real.sqrt (h ^ 3) * ((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) / h ^ 3) := by
      unfold gridScale
      have hspos : 0 < Real.sqrt (h ^ 3) := Real.sqrt_pos.mpr (pow_pos hh 3)
      field_simp [hspos.ne', (pow_pos hh 3).ne']
      rw [Real.sq_sqrt (pow_nonneg hh.le 3)]
    exact_mod_cast (show (volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) *
        gridScale h * latCubeScale L =
      Real.sqrt (h ^ 3) * ((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) / h ^ 3) *
        latCubeScale L by rw [hmul])
  have hterm : ∀ m : S,
      (∑ γ : Fin 3,
        ⟪∑ p : latModes Λ L × Fin 3,
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L p.1 p.2)⟫_ℂ •
              annihilate (latTransverseVec Λ L p.1 p.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          ∑ q : latModes Λ L × Fin 3,
            ⟪gridBasisVec hh m.1 γ, latEmbed Λ hL (latTransverseVec Λ L q.1 q.2)⟫_ℂ •
              annihilate (latTransverseVec Λ L q.1 q.2)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ).re =
      ∑ γ : Fin 3,
        h ^ 3 *
          ‖∑ n : latModes Λ L,
            ((((volume : Measure Vec3).real (gridCube h m.1 ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
              ((latCubeScale L : ℂ) •
                annihilate (latTransverseVec Λ L n γ)
                  ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩))‖ ^ 2 := fun m => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hvec_eq m.1 γ]
    have hre_sq : ∀ v : FockSpace (LatSpace Λ L), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
      fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hre_sq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg hh.le 3)]
  simp_rw [hterm]
  exact Finset.sum_coe_sort S fun m =>
    ∑ γ : Fin 3,
      h ^ 3 *
        ‖∑ n : latModes Λ L,
          ((((volume : Measure Vec3).real (gridCube h m ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
            ((latCubeScale L : ℂ) •
              annihilate (latTransverseVec Λ L n γ)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩))‖ ^ 2

/-- Identity `Re ⟪Γ(ι_L) ψ, dΓ(1) Γ(ι_L) ψ⟫ = Re ⟪ψ, N_L ψ⟫`. -/
lemma re_inner_secondQuantIsometry_dGamma_id (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψHf : (latHf Λ L).toPMap.domain) :
    have hid_sa : IsSelfAdjoint (ContinuousLinearMap.id ℂ AmbientPhotonSpace) := by
      change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ AmbientPhotonSpace) = _
      exact ContinuousLinearMap.adjoint_id
    (⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
        (dGamma (SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ AmbientPhotonSpace) hid_sa)).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL _ hid_sa ψHf.2⟩⟫_ℂ).re =
      (⟪ψHf.1, (numberOp (LatSpace Λ L)).toPMap
        ⟨ψHf.1, latHf_domain_le_numberOp Λ hL ψHf.2⟩⟫_ℂ).re := by
  intro hid_sa
  have hid_lat : IsSelfAdjoint (ContinuousLinearMap.id ℂ (LatSpace Λ L)) := by
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (LatSpace Λ L)) = _
    exact ContinuousLinearMap.adjoint_id
  let idIso : LatSpace Λ L →ₗᵢ[ℂ] LatSpace Λ L := LinearIsometry.id
  rw [inner_secondQuantIsometry_dGamma_ofCLM hL _ hid_sa ψHf]
  have h1 : ∑ p : latModes Λ L × Fin 3, ∑ q : latModes Λ L × Fin 3,
      ⟪latEmbed Λ hL (latTransverseVec Λ L p.1 p.2),
        (ContinuousLinearMap.id ℂ AmbientPhotonSpace)
          (latEmbed Λ hL (latTransverseVec Λ L q.1 q.2))⟫_ℂ *
      ⟪annihilate (latTransverseVec Λ L p.1 p.2)
          ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
        annihilate (latTransverseVec Λ L q.1 q.2)
          ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
    ⟪secondQuantIsometry idIso ψHf.1,
        (dGamma (SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ (LatSpace Λ L)) hid_lat)).toPMap
          ⟨secondQuantIsometry idIso ψHf.1,
            secondQuantIsometry_mem_dGamma_ofCLM idIso _ hid_lat (latHf_domain_le_numberOp Λ hL ψHf.2)⟩⟫_ℂ := by
    have hparse := inner_secondQuantIsometry_dGamma_ofCLM_parseval
      (fun p : latModes Λ L × Fin 3 => latTransverseVec Λ L p.1 p.2)
      (fun f => by rw [Fintype.sum_prod_type]; exact latTransverseVec_parseval Λ hL f)
      idIso (ContinuousLinearMap.id ℂ (LatSpace Λ L)) hid_lat
      ⟨ψHf.1, latHf_domain_le_numberOp Λ hL ψHf.2⟩
      (fun p => latHf_domain_le_createDomain Λ hL _ ψHf.2)
    refine Eq.trans ?_ hparse.symm
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1
    simp only [ContinuousLinearMap.id_apply, idIso, LinearIsometry.id_apply]
    exact (latEmbed Λ hL).inner_map_map _ _
  rw [h1]
  congr 1
  have h2 : ∀ k : ℕ, (secondQuantIsometry idIso ψHf.1) k = ψHf.1 k := fun k => by
    rw [secondQuantIsometry_apply]
    have hclm : idIso.toContinuousLinearMap = ContinuousLinearMap.id ℂ (LatSpace Λ L) := rfl
    rw [hclm, SymHilbert.map_id, ContinuousLinearMap.id_apply]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [dGamma_ofCLM_apply, numberOp_apply]
  change ⟪(secondQuantIsometry idIso ψHf.1) k,
      dGammaSectorBounded k (ContinuousLinearMap.id ℂ (LatSpace Λ L))
        ((secondQuantIsometry idIso ψHf.1) k)⟫_ℂ =
    ⟪ψHf.1 k, (k : ℂ) • ψHf.1 k⟫_ℂ
  rw [h2 k]
  congr 1
  rw [dGammaSectorBounded_id, smul_apply, ContinuousLinearMap.id_apply]

/-- Complement projection `1 - gridProj S hh` on `AmbientPhotonSpace`. -/
def oneSubGridProj (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace :=
  ContinuousLinearMap.id ℂ AmbientPhotonSpace - gridProj S hh

lemma oneSubGridProj_isSelfAdjoint (S : Finset (Fin 3 → ℤ)) {h : ℝ} (hh : 0 < h) :
    IsSelfAdjoint (oneSubGridProj S hh) := by
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _ - gridProj S hh) = _
  rw [map_sub, ContinuousLinearMap.adjoint_id]
  have hP : ContinuousLinearMap.adjoint (gridProj S hh) = gridProj S hh :=
    gridProj_isSelfAdjoint S hh
  rw [hP]; rfl

private lemma gridCell_variance_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {K : ℕ} (hK : 1 ≤ K)
    (hδ_half : latSpacing L ≤ ε₀ / 2)
    {hh : 0 < 2 * Λ / (K : ℝ)}
    {mc : Fin 3 → ℤ} (hmc : mc ∈ activeGrid Λ ε₀ K) :
    let h : ℝ := 2 * Λ / (K : ℝ)
    let ψHf : (latHf Λ L).toPMap.domain := ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩
    (∫ k in gridCube h mc, ∑ γ : Fin 3, ‖latAnnField Λ hL ψHf k γ‖ ^ 2) -
      ∑ γ : Fin 3,
        h ^ 3 *
          ‖∑ n : latModes Λ L,
            ((((volume : Measure Vec3).real (gridCube h mc ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
              ((latCubeScale L : ℂ) •
                annihilate (latTransverseVec Λ L n γ)
                  ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩))‖ ^ 2 ≤
      (3 / 2 : ℝ) * h ^ 3 * (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
  intro h ψHf
  let w : latModes Λ L → ℝ := fun n =>
    (volume : Measure Vec3).real (gridCube h mc ∩ latCube L n.1) / h ^ 3
  let F : Fin 3 → latModes Λ L → FockSpace (LatSpace Λ L) := fun γ n =>
    (latCubeScale L : ℂ) •
      annihilate (latTransverseVec Λ L n γ)
        ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩
  have hw_nn : ∀ n : latModes Λ L, 0 ≤ w n := fun n =>
    div_nonneg ENNReal.toReal_nonneg (pow_nonneg hh.le 3)
  have hcov : gridCube h mc = ⋃ n : latModes Λ L, (gridCube h mc ∩ latCube L n.1) := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hk
      obtain ⟨hlo, hhi⟩ := mem_activeGrid_norm_bounds hΛ hK hmc hk
      obtain ⟨n₀, hk_n₀, _⟩ := latCube_exists_unique hL k
      have hd := norm_sub_latMom_le_latSpacing hL hk_n₀
      have hκ_lo : ε₀ / 2 ≤ ‖latMom L n₀‖ := by
        have := norm_sub_norm_le k (latMom L n₀); linarith
      have hκ_hi : ‖latMom L n₀‖ ≤ Λ := by
        have := norm_add_le k (latMom L n₀ - k); rw [add_sub_cancel, norm_sub_rev] at this; linarith
      have hn₀_mem : n₀ ∈ latModes Λ L := (mem_latModes_iff hL).mpr
        ⟨fun h0 => by
          have hz : latMom L n₀ = 0 := by ext μ; simp [h0, latMom]
          rw [hz, norm_zero] at hκ_lo; linarith, hκ_hi⟩
      exact ⟨⟨n₀, hn₀_mem⟩, hk, hk_n₀⟩
    · rintro ⟨_, hk, _⟩; exact hk
  have hw_sum : ∑ n : latModes Λ L, w n = 1 := by
    have hdisj_lat : ((Finset.univ : Finset (latModes Λ L)) : Set (latModes Λ L)).PairwiseDisjoint
        (fun n => gridCube h mc ∩ latCube L n.1) := fun a _ b _ hab =>
      (disjoint_latCube hL (Subtype.coe_ne_coe.mpr hab)).mono
        Set.inter_subset_right Set.inter_subset_right
    have hvol_eq : (volume : Measure Vec3) (gridCube h mc) =
        ∑ n : latModes Λ L, (volume : Measure Vec3) (gridCube h mc ∩ latCube L n.1) := by
      conv_lhs => rw [hcov]
      have hbi := measure_biUnion_finset (μ := (volume : Measure Vec3)) hdisj_lat
        (fun (n : latModes Λ L) _ => (measurableSet_gridCube h mc).inter (measurableSet_latCube L n.1))
      simpa only [Finset.mem_univ, Set.iUnion_true] using hbi
    have hreal_eq : h ^ 3 = ∑ n : latModes Λ L,
        (volume : Measure Vec3).real (gridCube h mc ∩ latCube L n.1) := by
      rw [← volume_real_gridCube hh mc, Measure.real, hvol_eq, ENNReal.toReal_sum]
      · rfl
      · intro n _
        exact ne_top_of_le_ne_top (volume_gridCube_ne_top hh mc) (measure_mono Set.inter_subset_left)
    dsimp only [w]
    rw [← Finset.sum_div, ← hreal_eq, div_self (pow_pos hh 3).ne']
  have hcell_int : ∫ k in gridCube h mc, ∑ γ : Fin 3, ‖latAnnField Λ hL ψHf k γ‖ ^ 2 =
      ∑ γ : Fin 3, h ^ 3 * ∑ n : latModes Λ L, w n * ‖F γ n‖ ^ 2 := by
    rw [setIntegral_sum_norm_sq_latAnnField Λ hL ψHf (measurableSet_gridCube h mc)]
    have hcs_nn : 0 ≤ latCubeScale L := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hF_norm : ∀ (n : latModes Λ L) (γ : Fin 3),
        ‖F γ n‖ ^ 2 = (latCubeScale L) ^ 2 *
          ‖annihilate (latTransverseVec Λ L n γ)
            ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩‖ ^ 2 := fun n γ => by
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcs_nn, mul_pow]
    simp_rw [hF_norm]
    calc ∑ n : latModes Λ L,
          (volume : Measure Vec3).real (gridCube h mc ∩ latCube L n.1) *
            ((latCubeScale L) ^ 2 *
              ∑ γ : Fin 3, ‖annihilate (latTransverseVec Λ L n γ)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩‖ ^ 2)
        = ∑ n : latModes Λ L, ∑ γ : Fin 3,
            h ^ 3 * (w n * ((latCubeScale L) ^ 2 *
              ‖annihilate (latTransverseVec Λ L n γ)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩‖ ^ 2)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            dsimp only [w]
            have hh_ne : h ≠ 0 := hh.ne'
            field_simp [hh_ne]
      _ = ∑ γ : Fin 3, ∑ n : latModes Λ L,
            h ^ 3 * (w n * ((latCubeScale L) ^ 2 *
              ‖annihilate (latTransverseVec Λ L n γ)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩‖ ^ 2)) := Finset.sum_comm
      _ = ∑ γ : Fin 3, h ^ 3 * ∑ n : latModes Λ L,
            w n * ((latCubeScale L) ^ 2 *
              ‖annihilate (latTransverseVec Λ L n γ)
                ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩‖ ^ 2) := by
            refine Finset.sum_congr rfl fun γ _ => (Finset.mul_sum _ _ _).symm
  rw [hcell_int, ← Finset.sum_sub_distrib]
  have hγ_le : ∀ γ : Fin 3,
      h ^ 3 * (∑ n : latModes Λ L, w n * ‖F γ n‖ ^ 2) -
        h ^ 3 * ‖∑ n : latModes Λ L, (w n : ℂ) • F γ n‖ ^ 2 ≤
      (1 / 2 : ℝ) * h ^ 3 * (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := fun γ => by
    have hvar := finset_variance_eq (Finset.univ : Finset (latModes Λ L)) w (F γ)
    rw [hw_sum, one_mul] at hvar
    have hrew : h ^ 3 * (∑ n : latModes Λ L, w n * ‖F γ n‖ ^ 2) -
          h ^ 3 * ‖∑ n : latModes Λ L, (w n : ℂ) • F γ n‖ ^ 2 =
        h ^ 3 * ((1 / 2 : ℝ) * ∑ n : latModes Λ L, ∑ n' : latModes Λ L,
          w n * w n' * ‖F γ n - F γ n'‖ ^ 2) := by
      rw [← mul_sub, hvar]
    rw [hrew]
    have hpair : ∀ n n' : latModes Λ L,
        w n * w n' * ‖F γ n - F γ n'‖ ^ 2 ≤
          w n * w n' * (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := fun n n' => by
      by_cases hwn : w n = 0
      · simp [hwn]
      · by_cases hwn' : w n' = 0
        · simp [hwn']
        · have hne1 : (gridCube h mc ∩ latCube L n.1).Nonempty := by
            by_contra hempty
            have he := Set.not_nonempty_iff_eq_empty.mp hempty
            dsimp only [w] at hwn
            rw [he, measureReal_empty, zero_div] at hwn
            exact hwn rfl
          have hne2 : (gridCube h mc ∩ latCube L n'.1).Nonempty := by
            by_contra hempty
            have he := Set.not_nonempty_iff_eq_empty.mp hempty
            dsimp only [w] at hwn'
            rw [he, measureReal_empty, zero_div] at hwn'
            exact hwn' rfl
          obtain ⟨k, hk_g, hk_l⟩ := hne1
          obtain ⟨k', hk'_g, hk'_l⟩ := hne2
          obtain ⟨hk_lo, hk_hi⟩ := mem_activeGrid_norm_bounds hΛ hK hmc hk_g
          obtain ⟨hk'_lo, hk'_hi⟩ := mem_activeGrid_norm_bounds hΛ hK hmc hk'_g
          have hFk : latAnnField Λ hL ψHf k γ = F γ n :=
            latAnnField_of_mem_latCube Λ hL ψHf hk_l γ
          have hFk' : latAnnField Λ hL ψHf k' γ = F γ n' :=
            latAnnField_of_mem_latCube Λ hL ψHf hk'_l γ
          have hlip := latAnnField_lipschitz hΛ hm e hL ψ hnorm heig hε₀ hδ_half
            hk_lo hk_hi hk'_lo hk'_hi γ
          have hkk' := norm_sub_le_two_mul_of_mem_gridCube hh hk_g hk'_g
          have hnorm_diff : ‖F γ n - F γ n'‖ ≤
              latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L) := by
            rw [norm_sub_rev, ← hFk, ← hFk']
            exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith)
              (latAnnLipConst_nonneg hΛ hm e hε₀))
          have hsq_diff : ‖F γ n - F γ n'‖ ^ 2 ≤
              (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (latAnnLipConst_nonneg hΛ hm e hε₀)
              (by linarith [latSpacing_pos hL]))).mpr hnorm_diff
          exact mul_le_mul_of_nonneg_left hsq_diff (mul_nonneg (hw_nn n) (hw_nn n'))
    have hsum_pair : ∑ n : latModes Λ L, ∑ n' : latModes Λ L,
          w n * w n' * ‖F γ n - F γ n'‖ ^ 2 ≤
        (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
      calc ∑ n : latModes Λ L, ∑ n' : latModes Λ L, w n * w n' * ‖F γ n - F γ n'‖ ^ 2
          ≤ ∑ n : latModes Λ L, ∑ n' : latModes Λ L,
              w n * w n' * (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 :=
            Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun n' _ => hpair n n'
        _ = (∑ n : latModes Λ L, w n) * (∑ n' : latModes Λ L, w n') *
              (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
            rw [hw_sum]; ring
    nlinarith [pow_pos hh 3]
  calc ∑ γ : Fin 3, (h ^ 3 * (∑ n : latModes Λ L, w n * ‖F γ n‖ ^ 2) -
          h ^ 3 * ‖∑ n : latModes Λ L, (w n : ℂ) • F γ n‖ ^ 2)
      ≤ ∑ _γ : Fin 3, (1 / 2 : ℝ) * h ^ 3 *
          (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 :=
        Finset.sum_le_sum fun γ _ => hγ_le γ
    _ = (3 / 2 : ℝ) * h ^ 3 *
          (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Uniform `dΓ(1 - gridProj)` Decay Bound** for lattice ground states: combining the IR tail,
UV-boundary tail, and cell-average Lipschitz variance bound. -/
theorem re_inner_one_sub_gridProj_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {K : ℕ} (hK : 1 ≤ K)
    (hδ_half : latSpacing L ≤ ε₀ / 2)
    (huv_small : (ε₀ + 2 * (2 * Λ / (K : ℝ))) + 2 * latSpacing L ≤ Λ / 2)
    {hh : 0 < 2 * Λ / (K : ℝ)} :
    (⟪secondQuantIsometry (latEmbed Λ hL) ψ.1,
        (dGamma (SelfAdjointOperator.ofCLM
            (oneSubGridProj (activeGrid Λ ε₀ K) hh)
            (oneSubGridProj_isSelfAdjoint (activeGrid Λ ε₀ K) hh))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL _
              (oneSubGridProj_isSelfAdjoint (activeGrid Λ ε₀ K) hh)
              (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)⟩⟫_ℂ).re ≤
      latPullthroughConst Λ m e * (864 * (ε₀ + 2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) +
      latPullthroughConst Λ m e * (64 * Real.pi * (ε₀ + 2 * (2 * Λ / (K : ℝ)) + 3 * latSpacing L)) +
      (3 / 2 : ℝ) * (2 * Λ) ^ 3 *
        (latAnnLipConst Λ m e ε₀ * (2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) ^ 2 := by
  set h : ℝ := 2 * Λ / (K : ℝ)
  set S : Finset (Fin 3 → ℤ) := activeGrid Λ ε₀ K
  set Q := oneSubGridProj S hh
  have hQ_sa := oneSubGridProj_isSelfAdjoint S hh
  let ψHf : (latHf Λ L).toPMap.domain := ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2⟩
  have hdiff_eq :
      (⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
          (dGamma (SelfAdjointOperator.ofCLM Q hQ_sa)).toPMap
            ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
              secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL Q hQ_sa ψHf.2⟩⟫_ℂ).re =
        (∫ k : Vec3, ∑ γ : Fin 3, ‖latAnnField Λ hL ψHf k γ‖ ^ 2) -
        ∑ mc ∈ S, ∑ γ : Fin 3,
          h ^ 3 *
            ‖∑ n : latModes Λ L,
              ((((volume : Measure Vec3).real (gridCube h mc ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
                ((latCubeScale L : ℂ) •
                  annihilate (latTransverseVec Λ L n γ)
                    ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩))‖ ^ 2 := by
    have hid_sa : IsSelfAdjoint (ContinuousLinearMap.id ℂ AmbientPhotonSpace) := by
      change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ AmbientPhotonSpace) = _
      exact ContinuousLinearMap.adjoint_id
    have hQ_sub :
        ⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            (dGamma (SelfAdjointOperator.ofCLM Q hQ_sa)).toPMap
              ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
                secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL Q hQ_sa ψHf.2⟩⟫_ℂ =
        ⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            (dGamma (SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ AmbientPhotonSpace) hid_sa)).toPMap
              ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
                secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL _ hid_sa ψHf.2⟩⟫_ℂ -
        ⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            (dGamma (SelfAdjointOperator.ofCLM (gridProj S hh) (gridProj_isSelfAdjoint S hh))).toPMap
              ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
                secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL (gridProj S hh)
                  (gridProj_isSelfAdjoint S hh) ψHf.2⟩⟫_ℂ := by
      rw [inner_secondQuantIsometry_dGamma_ofCLM hL Q hQ_sa ψHf,
        inner_secondQuantIsometry_dGamma_ofCLM hL _ hid_sa ψHf,
        inner_secondQuantIsometry_dGamma_ofCLM hL (gridProj S hh) (gridProj_isSelfAdjoint S hh) ψHf]
      simp_rw [← Finset.sum_sub_distrib, Q, oneSubGridProj, sub_apply,
        inner_sub_right, sub_mul]
    rw [hQ_sub, Complex.sub_re, re_inner_gridProj_eq Λ hL S hh ψHf,
      re_inner_secondQuantIsometry_dGamma_id Λ hL ψHf,
      (re_inner_numberOp_eq_integral_latAnnField Λ hL ψHf).2]
  rw [hdiff_eq]
  let G : Vec3 → ℝ := fun k => ∑ γ : Fin 3, ‖latAnnField Λ hL ψHf k γ‖ ^ 2
  have hG_int : Integrable G volume :=
    integrableOn_univ.mp (integrableOn_sum_norm_sq_latAnnField Λ hL ψHf Set.univ)
  let A : Set Vec3 := ⋃ mc ∈ S, gridCube h mc
  have hA_meas : MeasurableSet A :=
    MeasurableSet.biUnion S.countable_toSet fun mc _ => measurableSet_gridCube h mc
  have hsplit_int : ∫ k : Vec3, G k = (∫ k in A, G k) + ∫ k in Aᶜ, G k := by
    rw [← integral_add_compl hA_meas hG_int]
  have hdisj_S : (S : Set (Fin 3 → ℤ)).PairwiseDisjoint (fun mc => gridCube h mc) :=
    fun m₁ _ m₂ _ hne => disjoint_gridCube hh hne
  have hA_sum : ∫ k in A, G k = ∑ mc ∈ S, ∫ k in gridCube h mc, G k :=
    integral_biUnion_finset S (fun mc _ => measurableSet_gridCube h mc) hdisj_S
      (fun mc _ => hG_int.integrableOn)
  have hAc_le : ∫ k in Aᶜ, G k ≤
      latPullthroughConst Λ m e * (864 * (ε₀ + 2 * h + 2 * latSpacing L)) +
      latPullthroughConst Λ m e * (64 * Real.pi * (ε₀ + 2 * h + 3 * latSpacing L)) := by
    let B_ir : Set Vec3 := {k : Vec3 | ‖k‖ < ε₀ + 2 * h}
    let B_uv : Set Vec3 := {k : Vec3 | Λ - (ε₀ + 2 * h) < ‖k‖}
    have hBir_meas : MeasurableSet B_ir := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hBuv_meas : MeasurableSet B_uv := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hpt : ∀ k : Vec3, Aᶜ.indicator G k ≤ B_ir.indicator G k + B_uv.indicator G k := fun k => by
      have hGnn : ∀ x : Vec3, 0 ≤ G x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hBir_nn : 0 ≤ B_ir.indicator G k := Set.indicator_nonneg (fun x _ => hGnn x) k
      have hBuv_nn : 0 ≤ B_uv.indicator G k := Set.indicator_nonneg (fun x _ => hGnn x) k
      by_cases hk : k ∈ Aᶜ
      · rw [Set.indicator_of_mem hk]
        rcases notMem_activeGrid_union_norm hΛ hK hε₀ hk with hir | huv
        · rw [Set.indicator_of_mem (show k ∈ B_ir from hir)]; linarith
        · have huv' : k ∈ B_uv := by change Λ - (ε₀ + 2 * h) < ‖k‖; linarith
          rw [Set.indicator_of_mem huv']; linarith
      · rw [Set.indicator_of_notMem hk]; linarith
    have hle_ind : ∫ k in Aᶜ, G k ≤ (∫ k in B_ir, G k) + ∫ k in B_uv, G k := by
      rw [← integral_indicator hA_meas.compl, ← integral_indicator hBir_meas,
        ← integral_indicator hBuv_meas,
        ← integral_add (hG_int.indicator hBir_meas) (hG_int.indicator hBuv_meas)]
      exact integral_mono (hG_int.indicator hA_meas.compl)
        ((hG_int.indicator hBir_meas).add (hG_int.indicator hBuv_meas)) hpt
    have hir := latGroundState_ir_tail_le hΛ hm e hL ψ hnorm heig (r := ε₀ + 2 * h) (by positivity)
    have huv := latGroundState_uv_tail_le hΛ hm e hL ψ hnorm heig (ρ := ε₀ + 2 * h)
      (by positivity) huv_small
    linarith
  have hsum_cells :
      (∑ mc ∈ S, ∫ k in gridCube h mc, G k) -
        ∑ mc ∈ S, ∑ γ : Fin 3,
          h ^ 3 *
            ‖∑ n : latModes Λ L,
              ((((volume : Measure Vec3).real (gridCube h mc ∩ latCube L n.1) / h ^ 3 : ℝ) : ℂ) •
                ((latCubeScale L : ℂ) •
                  annihilate (latTransverseVec Λ L n γ)
                    ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩))‖ ^ 2 ≤
        (3 / 2 : ℝ) * (2 * Λ) ^ 3 *
          (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ mc ∈ S, _
        ≤ ∑ _mc ∈ S, (3 / 2 : ℝ) * h ^ 3 *
            (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 :=
          Finset.sum_le_sum fun mc hmc =>
            gridCell_variance_le hΛ hm e hL ψ hnorm heig hε₀ hK hδ_half (hh := hh) hmc
      _ = (3 / 2 : ℝ) * (∑ _mc ∈ S, h ^ 3) *
            (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (3 / 2 : ℝ) * (2 * Λ) ^ 3 *
            (latAnnLipConst Λ m e ε₀ * (2 * h + 2 * latSpacing L)) ^ 2 := by
          have hvol : ∑ _mc ∈ S, h ^ 3 ≤ (2 * Λ) ^ 3 := sum_activeGrid_volume_le hΛ hK hε₀
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvol (by norm_num)) (sq_nonneg _)
  have hG_eq : ∫ k : Vec3, G k = (∑ mc ∈ S, ∫ k in gridCube h mc, G k) + ∫ k in Aᶜ, G k := by
    rw [hsplit_int, hA_sum]
  change (∫ k : Vec3, G k) - _ ≤ _
  linarith

/-! #### Main Theorem: Strong Compactness of Embedded Lattice Ground States -/

lemma norm_sub_secondQuant_proj_sq_le_dGamma
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (P Q : ℌ →L[ℂ] ℌ) (hQ_eq : Q = ContinuousLinearMap.id ℂ ℌ - P)
    (hP_sa : IsSelfAdjoint P) (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    (hQ_sa : IsSelfAdjoint Q)
    (ψ : (dGamma (SelfAdjointOperator.ofCLM Q hQ_sa)).toPMap.domain) :
    ‖ψ.1 - secondQuantContraction P hP_norm ψ.1‖ ^ 2 ≤
      (⟪ψ.1, (dGamma (SelfAdjointOperator.ofCLM Q hQ_sa)).toPMap ψ⟫_ℂ).re := by
  subst hQ_eq
  have hΓ_adj : ContinuousLinearMap.adjoint (secondQuantContraction P hP_norm) =
      secondQuantContraction P hP_norm := by
    rw [secondQuantContraction_adjoint]
    congr 1
  have hΓ_idem : (secondQuantContraction P hP_norm).comp (secondQuantContraction P hP_norm) =
      secondQuantContraction P hP_norm := by
    rw [← secondQuantContraction_comp]
    congr 1
  have hnorm_eq : ‖ψ.1 - secondQuantContraction P hP_norm ψ.1‖ ^ 2 =
      (⟪ψ.1, ψ.1 - secondQuantContraction P hP_norm ψ.1⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left]
    have horth : ⟪secondQuantContraction P hP_norm ψ.1,
        ψ.1 - secondQuantContraction P hP_norm ψ.1⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hΓ_adj, map_sub]
      have h2 : secondQuantContraction P hP_norm (secondQuantContraction P hP_norm ψ.1) =
          secondQuantContraction P hP_norm ψ.1 :=
        congrArg (fun T => T ψ.1) hΓ_idem
      rw [h2, sub_self, inner_zero_right]
    rw [horth, sub_zero]
    rfl
  rw [hnorm_eq]
  exact one_sub_secondQuant_proj_le_dGamma P hP_sa hP_idem hP_norm ψ

private lemma norm_sub_sectorCutoff_secondQuant_sq_le
    {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (P : ℌ₂ →L[ℂ] ℌ₂) (hP : ‖P‖ ≤ 1) (M : ℕ)
    (ψ : (numberOp ℌ₁).toPMap.domain) :
    ‖secondQuantContraction P hP (secondQuantIsometry U ψ.1) -
      sectorCutoffCLM M (secondQuantContraction P hP (secondQuantIsometry U ψ.1))‖ ^ 2 ≤
      (⟪ψ.1, (numberOp ℌ₁).toPMap ψ⟫_ℂ).re / ((M : ℝ) + 1) := by
  set v : FockSpace ℌ₂ := secondQuantContraction P hP (secondQuantIsometry U ψ.1)
  have hnum_tsum : (⟪ψ.1, (numberOp ℌ₁).toPMap ψ⟫_ℂ).re = ∑' n : ℕ, (n : ℝ) * ‖ψ.1 n‖ ^ 2 := by
    rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 _)]
    refine tsum_congr fun n => ?_
    rw [numberOp_apply ψ n, inner_smul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    exact congrArg ((n : ℝ) * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ.1 n))
  have hsumm_n : Summable fun n : ℕ => (n : ℝ) * ‖ψ.1 n‖ ^ 2 := by
    have h2 := (numberOp_mem_domain_iff ψ.1).mp ψ.2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
    cases n with
    | zero => simp
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hn1 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
  have hsumm_tail : Summable fun n : ℕ => if n ≤ M then (0 : ℝ) else ‖v n‖ ^ 2 := by
    have h0 : Summable fun n : ℕ => ‖v n‖ ^ 2 := by
      simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h0
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  rw [norm_sub_sectorCutoffCLM_sq, hnum_tsum, le_div_iff₀' (by positivity : (0 : ℝ) < (M : ℝ) + 1),
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) (hsumm_tail.mul_left _) hsumm_n
  by_cases hn : n ≤ M
  · simp only [hn, ↓reduceIte, mul_zero]; positivity
  · simp only [hn, ↓reduceIte]
    have hM_le_n : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hn
    have hnorm_n : ‖v n‖ ≤ ‖ψ.1 n‖ := by
      dsimp only [v]
      rw [secondQuantContraction_apply]
      calc ‖SymHilbert.map n P (secondQuantIsometry U ψ.1 n)‖
          ≤ ‖SymHilbert.map n P‖ * ‖secondQuantIsometry U ψ.1 n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖P‖ ^ n) * ‖secondQuantIsometry U ψ.1 n‖ :=
            mul_le_mul_of_nonneg_right (SymHilbert.norm_map_le n P) (norm_nonneg _)
        _ ≤ 1 * ‖secondQuantIsometry U ψ.1 n‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hP) (norm_nonneg _)
        _ = ‖ψ.1 n‖ := by
            rw [one_mul]; exact (SymHilbert.mapIsometry n U).norm_map _
    have hsq_n : ‖v n‖ ^ 2 ≤ ‖ψ.1 n‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_n
    exact mul_le_mul hM_le_n hsq_n (sq_nonneg _) (by positivity)

private structure GridParams (Λ m e ε : ℝ) (L : ℕ → ℕ) where
  M : ℕ
  ε₀ : ℝ
  K : ℕ
  N₀ : ℕ
  hε₀ : 0 < ε₀
  hK : 1 ≤ K
  hM_bound : latNumberBound Λ m e / ((M : ℝ) + 1) ≤ (ε / 2) ^ 2
  hε₀_Λ : ε₀ ≤ Λ / 8
  hh_half : 2 * Λ / (K : ℝ) ≤ ε₀ / 2
  hε₀_tail : latPullthroughConst Λ m e * (864 + 64 * Real.pi) * (4 * ε₀) ≤ (ε / 2) ^ 2 / 2
  hh_lip : (3 / 2 : ℝ) * (2 * Λ) ^ 3 * (4 * (latAnnLipConst Λ m e ε₀ + 1)) ^ 2 *
    (2 * Λ / (K : ℝ)) ^ 2 ≤ (ε / 2) ^ 2 / 2
  hN₀ : ∀ j ≥ N₀, 2 * Real.pi / (2 * Λ / (K : ℝ)) ≤ (L j : ℝ)

private lemma exists_grid_params {Λ m ε : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (e : ℝ) (hε : 0 < ε)
    (L : ℕ → ℕ) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop) :
    Nonempty (GridParams Λ m e ε L) := by
  set η : ℝ := (ε / 2) ^ 2
  have hη : 0 < η := sq_pos_of_pos (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (latNumberBound Λ m e / η)
  have hM_bound : latNumberBound Λ m e / ((M : ℝ) + 1) ≤ η := by
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hM1]
    have h1 := (div_lt_iff₀ hη).mp hM
    nlinarith [hη]
  set C_pt : ℝ := latPullthroughConst Λ m e
  have hC_pt_nn : 0 ≤ C_pt := latPullthroughConst_nonneg hΛ hm e
  set ε₀ : ℝ := min (Λ / 8) (η / (8 * (C_pt + 1) * (864 + 64 * Real.pi)))
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε₀_Λ : ε₀ ≤ Λ / 8 := min_le_left _ _
  have hε₀_tail : C_pt * (864 + 64 * Real.pi) * (4 * ε₀) ≤ η / 2 := by
    have h1 : ε₀ ≤ η / (8 * (C_pt + 1) * (864 + 64 * Real.pi)) := min_le_right _ _
    have hden : 0 < 8 * (C_pt + 1) * (864 + 64 * Real.pi) := by positivity
    calc C_pt * (864 + 64 * Real.pi) * (4 * ε₀)
        ≤ (C_pt + 1) * (864 + 64 * Real.pi) *
            (4 * (η / (8 * (C_pt + 1) * (864 + 64 * Real.pi)))) := by
          have hmul1 : C_pt * (864 + 64 * Real.pi) ≤ (C_pt + 1) * (864 + 64 * Real.pi) := by
            nlinarith [Real.pi_pos]
          have hmul2 : 4 * ε₀ ≤ 4 * (η / (8 * (C_pt + 1) * (864 + 64 * Real.pi))) := by linarith
          exact mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
      _ = η / 2 := by field_simp [hden.ne']; ring
  set L_lip : ℝ := latAnnLipConst Λ m e ε₀
  have hL_lip_nn : 0 ≤ L_lip := latAnnLipConst_nonneg hΛ hm e hε₀
  set A_lip : ℝ := (3 / 2 : ℝ) * (2 * Λ) ^ 3 * (4 * (L_lip + 1)) ^ 2
  have hA_lip : 0 < A_lip := by positivity
  set h_target : ℝ := min (ε₀ / 2) (Real.sqrt (η / (2 * A_lip)))
  have hh_target : 0 < h_target := lt_min (half_pos hε₀) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * Λ / h_target)
  let K : ℕ := K₀ + 1
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  have hh : 0 < 2 * Λ / (K : ℝ) := div_pos (by linarith) hKpos
  have hh_le_target : 2 * Λ / (K : ℝ) ≤ h_target := by
    have h1 : 2 * Λ / h_target < (K : ℝ) := lt_trans hK₀ (by push_cast [K]; linarith)
    have h2 := (div_lt_iff₀ hh_target).mp h1
    exact (div_le_iff₀ hKpos).mpr (by linarith)
  have hh_half : 2 * Λ / (K : ℝ) ≤ ε₀ / 2 := hh_le_target.trans (min_le_left _ _)
  have hh_lip : A_lip * (2 * Λ / (K : ℝ)) ^ 2 ≤ η / 2 := by
    have h1 : 2 * Λ / (K : ℝ) ≤ Real.sqrt (η / (2 * A_lip)) := hh_le_target.trans (min_le_right _ _)
    have h2 : (2 * Λ / (K : ℝ)) ^ 2 ≤ η / (2 * A_lip) := by
      have := (sq_le_sq₀ hh.le (Real.sqrt_nonneg _)).mpr h1
      rwa [Real.sq_sqrt (by positivity)] at this
    have h3 := mul_le_mul_of_nonneg_left h2 hA_lip.le
    have heq : A_lip * (η / (2 * A_lip)) = η / 2 := by field_simp [hA_lip.ne']
    linarith
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hL_top) (2 * Real.pi / (2 * Λ / (K : ℝ)))
  exact ⟨⟨M, ε₀, K, N₀, hε₀, hK, hM_bound, hε₀_Λ, hh_half, hε₀_tail, hh_lip, hN₀⟩⟩

private lemma norm_sub_gridProj_le_of_params {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latFiberHam Λ hm e hL 0).toPMap.domain) (hnorm : ‖ψ.1‖ = 1)
    (heig : (latFiberHam Λ hm e hL 0).toPMap ψ =
      (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • ψ.1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {K : ℕ} (hK : 1 ≤ K) {hh : 0 < 2 * Λ / (K : ℝ)}
    {η : ℝ}
    (hδ_le_h : latSpacing L ≤ 2 * Λ / (K : ℝ))
    (hh_half : 2 * Λ / (K : ℝ) ≤ ε₀ / 2)
    (hε₀_Λ : ε₀ ≤ Λ / 8)
    (hε₀_tail : latPullthroughConst Λ m e * (864 + 64 * Real.pi) * (4 * ε₀) ≤ η / 2)
    (hh_lip : (3 / 2 : ℝ) * (2 * Λ) ^ 3 * (4 * (latAnnLipConst Λ m e ε₀ + 1)) ^ 2 *
        (2 * Λ / (K : ℝ)) ^ 2 ≤ η / 2) :
    ‖secondQuantIsometry (latEmbed Λ hL) ψ.1 -
      secondQuantContraction (gridProj (activeGrid Λ ε₀ K) hh)
        (norm_gridProj_le (activeGrid Λ ε₀ K) hh)
        (secondQuantIsometry (latEmbed Λ hL) ψ.1)‖ ^ 2 ≤ η := by
  have hδ_half : latSpacing L ≤ ε₀ / 2 := hδ_le_h.trans hh_half
  have huv_small : (ε₀ + 2 * (2 * Λ / (K : ℝ))) + 2 * latSpacing L ≤ Λ / 2 := by linarith
  have hmemQ := secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL
    (oneSubGridProj (activeGrid Λ ε₀ K) hh)
    (oneSubGridProj_isSelfAdjoint (activeGrid Λ ε₀ K) hh)
    (latFiberHam_domain_le_latHf Λ hm e hL 0 ψ.2)
  have hsq1 := norm_sub_secondQuant_proj_sq_le_dGamma
    (gridProj (activeGrid Λ ε₀ K) hh) (oneSubGridProj (activeGrid Λ ε₀ K) hh) rfl
    (gridProj_isSelfAdjoint (activeGrid Λ ε₀ K) hh) (gridProj_idem (activeGrid Λ ε₀ K) hh)
    (norm_gridProj_le (activeGrid Λ ε₀ K) hh)
    (oneSubGridProj_isSelfAdjoint (activeGrid Λ ε₀ K) hh)
    ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1, hmemQ⟩
  have hsq2 := re_inner_one_sub_gridProj_le hΛ hm e hL ψ hnorm heig hε₀ hK hδ_half huv_small (hh := hh)
  have hC_pt_nn : 0 ≤ latPullthroughConst Λ m e := latPullthroughConst_nonneg hΛ hm e
  have hL_lip_nn : 0 ≤ latAnnLipConst Λ m e ε₀ := latAnnLipConst_nonneg hΛ hm e hε₀
  have htail_bd :
      latPullthroughConst Λ m e * (864 * (ε₀ + 2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) +
      latPullthroughConst Λ m e * (64 * Real.pi * (ε₀ + 2 * (2 * Λ / (K : ℝ)) + 3 * latSpacing L)) ≤
        η / 2 := by
    have h1 : ε₀ + 2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L ≤ 4 * ε₀ := by linarith
    have h2 : ε₀ + 2 * (2 * Λ / (K : ℝ)) + 3 * latSpacing L ≤ 4 * ε₀ := by linarith
    have h3 : latPullthroughConst Λ m e * (864 * (ε₀ + 2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) +
        latPullthroughConst Λ m e * (64 * Real.pi * (ε₀ + 2 * (2 * Λ / (K : ℝ)) + 3 * latSpacing L)) ≤
        latPullthroughConst Λ m e * (864 + 64 * Real.pi) * (4 * ε₀) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ latPullthroughConst Λ m e * 864)
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ latPullthroughConst Λ m e * (64 * Real.pi))
      linarith
    exact h3.trans hε₀_tail
  have hlip_bd : (3 / 2 : ℝ) * (2 * Λ) ^ 3 *
      (latAnnLipConst Λ m e ε₀ * (2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) ^ 2 ≤ η / 2 := by
    have harg : latAnnLipConst Λ m e ε₀ * (2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L) ≤
        4 * (latAnnLipConst Λ m e ε₀ + 1) * (2 * Λ / (K : ℝ)) := by
      nlinarith [hL_lip_nn, hh, hδ_le_h]
    have harg_sq : (latAnnLipConst Λ m e ε₀ * (2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) ^ 2 ≤
        (4 * (latAnnLipConst Λ m e ε₀ + 1) * (2 * Λ / (K : ℝ))) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hL_lip_nn (by linarith [latSpacing_pos hL])) (by positivity)).mpr harg
    have hstep : (3 / 2 : ℝ) * (2 * Λ) ^ 3 *
          (latAnnLipConst Λ m e ε₀ * (2 * (2 * Λ / (K : ℝ)) + 2 * latSpacing L)) ^ 2 ≤
        (3 / 2 : ℝ) * (2 * Λ) ^ 3 * (4 * (latAnnLipConst Λ m e ε₀ + 1)) ^ 2 *
          (2 * Λ / (K : ℝ)) ^ 2 := by
      have heq : (3 / 2 : ℝ) * (2 * Λ) ^ 3 *
            (4 * (latAnnLipConst Λ m e ε₀ + 1) * (2 * Λ / (K : ℝ))) ^ 2 =
          (3 / 2 : ℝ) * (2 * Λ) ^ 3 * (4 * (latAnnLipConst Λ m e ε₀ + 1)) ^ 2 *
            (2 * Λ / (K : ℝ)) ^ 2 := by ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left harg_sq (by positivity)
    exact hstep.trans hh_lip
  exact hsq1.trans (hsq2.trans (by linarith))

/-- **Strong Precompactness of Embedded Lattice Ground States**: for any sequence of lattice sizes
`L_j → ∞` and unit ground states `ψ_j` of `H_{L_j}(0)`, the embedded sequence
`Γ(ι_{L_j}) ψ_j ∈ FockSpace AmbientPhotonSpace` admits a norm-convergent subsequence with a unit
limit vector `ψ₀`. -/
theorem exists_latGroundState_strong_subseq {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    (hnorm : ∀ j, ‖(ψ j).1‖ = 1)
    (heig : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap (ψ j) =
      (infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap : ℂ) • (ψ j).1) :
    ∃ (φ : ℕ → ℕ) (ψ₀ : FockSpace AmbientPhotonSpace),
      StrictMono φ ∧ ‖ψ₀‖ = 1 ∧
      Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL (φ j))) (ψ (φ j)).1) atTop (𝓝 ψ₀) := by
  let u : ℕ → FockSpace AmbientPhotonSpace := fun j =>
    secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j => by
    dsimp only [u]
    rw [(secondQuantIsometry _).norm_map, hnorm j]
  have happrox : ∀ ε > 0, ∃ (P : FockSpace AmbientPhotonSpace →L[ℂ] FockSpace AmbientPhotonSpace)
      (N₀ : ℕ), FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      ∀ j ≥ N₀, ‖u j - P (u j)‖ ≤ ε := by
    intro ε hε
    obtain ⟨gp⟩ := exists_grid_params hΛ hm e hε L hL_top
    have hh : 0 < 2 * Λ / (gp.K : ℝ) :=
      div_pos (by linarith) (by exact_mod_cast (Nat.succ_le_iff.mp gp.hK))
    let S := activeGrid Λ gp.ε₀ gp.K
    let P_grid := gridProj S hh
    let P_fin : FockSpace AmbientPhotonSpace →L[ℂ] FockSpace AmbientPhotonSpace :=
      (sectorCutoffCLM (ℌ := AmbientPhotonSpace) gp.M).comp
        (secondQuantContraction P_grid (norm_gridProj_le S hh))
    refine ⟨P_fin, gp.N₀, finiteDimensional_range_sectorCutoff_gridProj S hh gp.M, fun j hj => ?_⟩
    have hδ_le_h : latSpacing (L j) ≤ 2 * Λ / (gp.K : ℝ) := by
      have hL_ge : 2 * Real.pi / (2 * Λ / (gp.K : ℝ)) ≤ (L j : ℝ) := gp.hN₀ j hj
      have hL_pos : (0 : ℝ) < (L j : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp (hL j))
      rw [latSpacing, div_le_iff₀ hL_pos]
      have := (div_le_iff₀ hh).mp hL_ge
      linarith
    have hsplit : u j - P_fin (u j) =
        (u j - secondQuantContraction P_grid (norm_gridProj_le S hh) (u j)) +
        (secondQuantContraction P_grid (norm_gridProj_le S hh) (u j) -
          sectorCutoffCLM gp.M (secondQuantContraction P_grid (norm_gridProj_le S hh) (u j))) := by
      dsimp only [P_fin, ContinuousLinearMap.comp_apply]; abel
    have hterm1 : ‖u j - secondQuantContraction P_grid (norm_gridProj_le S hh) (u j)‖ ≤ ε / 2 :=
      (sq_le_sq₀ (norm_nonneg _) (half_pos hε).le).mp
        (norm_sub_gridProj_le_of_params hΛ hm e (hL j) (ψ j) (hnorm j) (heig j)
          gp.hε₀ gp.hK (hh := hh) hδ_le_h gp.hh_half gp.hε₀_Λ gp.hε₀_tail gp.hh_lip)
    have hterm2 :
        ‖secondQuantContraction P_grid (norm_gridProj_le S hh) (u j) -
          sectorCutoffCLM gp.M (secondQuantContraction P_grid (norm_gridProj_le S hh) (u j))‖ ≤
          ε / 2 := by
      have hψ_num := latHf_domain_le_numberOp Λ (hL j)
        (latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2)
      have hsq1 := norm_sub_sectorCutoff_secondQuant_sq_le (latEmbed Λ (hL j))
        P_grid (norm_gridProj_le S hh) gp.M ⟨(ψ j).1, hψ_num⟩
      have hnum_bd := latGroundState_numberOp_le hΛ hm e (hL j) (ψ j) (hnorm j) (heig j)
      exact (sq_le_sq₀ (norm_nonneg _) (half_pos hε).le).mp
        (hsq1.trans ((div_le_div_of_nonneg_right hnum_bd (by positivity)).trans gp.hM_bound))
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨φ, ψ₀, hφ_mono, hconv⟩ :=
    exists_strong_subseq_of_finRank_approx u zero_le_one (fun j => (hu_norm j).le) happrox
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hnorm_lim : Tendsto (fun j => ‖u (φ j)‖) atTop (𝓝 ‖ψ₀‖) := hconv.norm
    have hconst : (fun j => ‖u (φ j)‖) = fun _ => (1 : ℝ) := funext fun j => hu_norm (φ j)
    rw [hconst] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  exact ⟨φ, ψ₀, hφ_mono, hψ₀_norm, hconv⟩

end GridProjectionAndCompactness

end PauliFierzUV.Foundations.Gaussian

