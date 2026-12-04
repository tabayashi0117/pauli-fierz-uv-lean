import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.PaperII.PartI.OctahedralSymmetry
import PauliFierzUV.PaperII.PartI.TrialOptimization

/-!
# Paper II, Part I: 3D Spherical and Angular Integrals

This file formalizes the three-dimensional angular and spherical integrals on `Vec3 = ℝ³`
used in Paper II (`arXiv:2610.34125`), Section 5.1, Equation (5.1), Equation (5.2),
Lemma 5.2(iii), and Section 5.4:

1. Exact Householder orthogonal reflection `householderRefl` mapping `e₃ ↦ ε` for any unit
   vector `ε ∈ Vec3`.
2. The transverse projection `transverseProj k v = P_⊥(k̂) v = v - (⟨k, v⟩ / ‖k‖²) k` and
   its algebraic, metric, and orthogonal-equivariance properties.
3. Exact 3D spherical `lintegral` and Bochner `integral` factorization via iterated
   2D polar coordinates (`Real.lintegral_comp_polarCoord_symm`), avoiding any 3D Jacobian
   computation.
4. The two exact angular integrals of Section 5.1:
   - `∫ ϰ_k² (1 - (ε·k̂)²) Φ(|k|) d³k = (1 / (6π²)) ∫₀^∞ r Φ(r) dr`,
   - `∫ ϰ_k² √(1 - (ε·k̂)²) Φ(|k|) d³k = (1 / (16π)) ∫₀^∞ r Φ(r) dr`,
   together with the transverse vertex integral `⟨u_μ, f⟩ = ε_μ S`, odd-coordinate
   cancellation `⟨f, k_μ f⟩ = 0`, and direct matching to `partIS`, `partIa`, and `partIN`.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace PauliFierzUV.PaperII.PartI

open PauliFierzUV.Foundations.Analysis

/-! ### Householder reflection on `Vec3` -/

/-- Orthogonal Householder reflection `H_u(x) = x - 2 ⟨u, x⟩ u` for a unit vector `u : Vec3`. -/
noncomputable def householderOfUnit (u : Vec3) (hu : ‖u‖ = 1) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun x := x - (2 * ⟪u, x⟫_ℝ) • u
  map_add' x y := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]
    ring_nf
  invFun x := x - (2 * ⟪u, x⟫_ℝ) • u
  left_inv x := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    have hcoef : 2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ) = -(2 * ⟪u, x⟫_ℝ) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    have hcoef : 2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ) = -(2 * ⟪u, x⟫_ℝ) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' x := by
    change ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ = ‖x‖
    have hsq : ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x u, norm_smul,
        Real.norm_eq_abs, hu, mul_one, sq_abs]
      ring
    nlinarith [norm_nonneg (x - (2 * ⟪u, x⟫_ℝ) • u), norm_nonneg x]

/-- An orthogonal linear isometry equivalence of `Vec3` mapping `stdBasis 2` to any given
unit vector `ε : Vec3`. -/
noncomputable def householderRefl (ε : Vec3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  if h : ε = stdBasis 2 then
    LinearIsometryEquiv.refl ℝ Vec3
  else
    let w : Vec3 := ε - stdBasis 2
    have hw : w ≠ 0 := sub_ne_zero.2 h
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwnorm), inv_mul_cancel₀ hwnorm.ne']
    householderOfUnit (‖w‖⁻¹ • w) hu

lemma householderRefl_apply_e3 (ε : Vec3) (hε : ‖ε‖ = 1) :
    householderRefl ε (stdBasis 2) = ε := by
  unfold householderRefl
  split_ifs with h
  · simp [h]
  · set w : Vec3 := ε - stdBasis (d := 3) 2
    have hw : w ≠ 0 := sub_ne_zero.2 h
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hinner : 2 * ⟪w, stdBasis (d := 3) 2⟫_ℝ = -(‖w‖ ^ 2) := by
      have hsq : ‖w‖ ^ 2 = ‖ε‖ ^ 2 - 2 * ⟪ε, stdBasis (d := 3) 2⟫_ℝ + ‖stdBasis (d := 3) 2‖ ^ 2 := by
        simpa [w] using norm_sub_sq_real ε (stdBasis (d := 3) 2)
      have he3 : ‖stdBasis (d := 3) 2‖ = 1 := norm_stdBasis 2
      have hwe3 : ⟪w, stdBasis (d := 3) 2⟫_ℝ = ⟪ε, stdBasis (d := 3) 2⟫_ℝ - 1 := by
        simp [w, inner_sub_left, he3]
      rw [hε, he3] at hsq
      linarith
    show stdBasis (d := 3) 2 - (2 * ⟪‖w‖⁻¹ • w, stdBasis (d := 3) 2⟫_ℝ) • (‖w‖⁻¹ • w) = ε
    rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
    have hcoef : 2 * (‖w‖⁻¹ * ⟪w, stdBasis (d := 3) 2⟫_ℝ) * ‖w‖⁻¹ = -1 := by
      have hne : ‖w‖ ≠ 0 := hwnorm.ne'
      calc
        2 * (‖w‖⁻¹ * ⟪w, stdBasis (d := 3) 2⟫_ℝ) * ‖w‖⁻¹ =
            (2 * ⟪w, stdBasis (d := 3) 2⟫_ℝ) / ‖w‖ ^ 2 := by
          field_simp [hne]
        _ = (-(‖w‖ ^ 2)) / ‖w‖ ^ 2 := by rw [hinner]
        _ = -1 := by field_simp [hne]
    rw [hcoef, neg_one_smul, sub_neg_eq_add]
    simp [w]

lemma inner_unit_householderRefl (ε : Vec3) (hε : ‖ε‖ = 1) (k : Vec3) :
    ⟪ε, householderRefl ε k⟫_ℝ = k 2 := by
  have h1 : ⟪ε, householderRefl ε k⟫_ℝ =
      ⟪householderRefl ε (stdBasis (d := 3) 2), householderRefl ε k⟫_ℝ := by
    rw [householderRefl_apply_e3 ε hε]
  rw [h1, LinearIsometryEquiv.inner_map_map, inner_stdBasis_left]

/-! ### Transverse projection `P_⊥(k̂)` and coupling factor `ϰ_k²` -/

/-- Transverse projection `P_⊥(k̂) v = v - (⟨k, v⟩ / ‖k‖²) k` (and `0` at `k = 0`). -/
noncomputable def transverseProj (k v : Vec3) : Vec3 :=
  if k = 0 then 0 else v - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) • k

/-- Squared coupling factor `ϰ_k² = (2π)⁻³ (2 |k|)⁻¹` (Paper II, Section 3.1). -/
noncomputable def varkappaSq (k : Vec3) : ℝ :=
  1 / ((2 * π) ^ 3 * (2 * ‖k‖))

lemma varkappaSq_nonneg (k : Vec3) : 0 ≤ varkappaSq k := by
  unfold varkappaSq; positivity

lemma varkappaSq_neg (k : Vec3) : varkappaSq (-k) = varkappaSq k := by
  simp [varkappaSq]

lemma transverseProj_zero (v : Vec3) : transverseProj 0 v = 0 := by
  simp [transverseProj]

lemma transverseProj_self (k : Vec3) : transverseProj k k = 0 := by
  unfold transverseProj
  split_ifs with hk
  · rfl
  · have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
    rw [real_inner_self_eq_norm_sq, div_self hne, one_smul, sub_self]

lemma inner_self_transverseProj (k v : Vec3) : ⟪k, transverseProj k v⟫_ℝ = 0 := by
  unfold transverseProj
  split_ifs with hk
  · simp [hk]
  · have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hne,
      sub_self]

lemma transverseProj_idem (k v : Vec3) :
    transverseProj k (transverseProj k v) = transverseProj k v := by
  unfold transverseProj
  split_ifs with hk
  · rfl
  · have horth : ⟪k, v - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) • k⟫_ℝ = 0 := by
      have := inner_self_transverseProj k v
      simpa [transverseProj, hk] using this
    rw [horth, zero_div, zero_smul, sub_zero]

lemma inner_transverseProj_symm (k u v : Vec3) :
    ⟪transverseProj k u, v⟫_ℝ = ⟪u, transverseProj k v⟫_ℝ := by
  unfold transverseProj
  split_ifs with hk
  · simp
  · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
      real_inner_comm u k]
    ring

lemma inner_transverseProj_both (k u v : Vec3) :
    ⟪transverseProj k u, transverseProj k v⟫_ℝ = ⟪u, transverseProj k v⟫_ℝ := by
  rw [inner_transverseProj_symm, transverseProj_idem]

lemma inner_transverseProj_eq (k u v : Vec3) (hk : k ≠ 0) :
    ⟪transverseProj k u, transverseProj k v⟫_ℝ =
      ⟪u, v⟫_ℝ - ⟪k, u⟫_ℝ * ⟪k, v⟫_ℝ / ‖k‖ ^ 2 := by
  rw [inner_transverseProj_both]
  unfold transverseProj
  rw [ite_eq_right_iff.2 (fun h => absurd h hk), inner_sub_right, inner_smul_right,
    real_inner_comm u k]
  ring

lemma norm_sq_transverseProj (k v : Vec3) (hk : k ≠ 0) :
    ‖transverseProj k v‖ ^ 2 = ‖v‖ ^ 2 - (⟪v, k⟫_ℝ / ‖k‖) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_transverseProj_eq k v v hk,
    real_inner_self_eq_norm_sq, real_inner_comm k v, div_pow]
  ring

lemma norm_sq_transverseProj_unit {ε : Vec3} (hε : ‖ε‖ = 1) {k : Vec3} (hk : k ≠ 0) :
    ‖transverseProj k ε‖ ^ 2 = 1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2 := by
  rw [norm_sq_transverseProj k ε hk, hε, one_pow]

lemma norm_transverseProj_unit {ε : Vec3} (hε : ‖ε‖ = 1) {k : Vec3} (hk : k ≠ 0) :
    ‖transverseProj k ε‖ = Real.sqrt (1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2) := by
  rw [← norm_sq_transverseProj_unit hε hk, Real.sqrt_sq (norm_nonneg _)]

lemma transverseProj_neg (k v : Vec3) : transverseProj (-k) v = transverseProj k v := by
  unfold transverseProj
  by_cases hk : k = 0
  · simp [hk]
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [hnk, hk, ↓reduceIte, inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]

lemma transverseProj_linearIsometryEquiv (U : Vec3 ≃ₗᵢ[ℝ] Vec3) (k v : Vec3) :
    transverseProj (U k) (U v) = U (transverseProj k v) := by
  unfold transverseProj
  by_cases hk : k = 0
  · simp [hk]
  · have hUk : U k ≠ 0 := fun h => hk (U.injective (by simpa using h))
    simp only [hUk, hk, ↓reduceIte, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
      map_sub, map_smul]

lemma transverseProj_add (k u v : Vec3) :
    transverseProj k (u + v) = transverseProj k u + transverseProj k v := by
  unfold transverseProj
  split_ifs with hk
  · simp
  · rw [inner_add_right, add_div, add_smul]
    abel

lemma transverseProj_smul (k : Vec3) (c : ℝ) (v : Vec3) :
    transverseProj k (c • v) = c • transverseProj k v := by
  unfold transverseProj
  split_ifs with hk
  · simp
  · rw [real_inner_smul_right, mul_div_assoc, smul_sub, smul_smul]

lemma transverseProj_sum {ι : Type*} (s : Finset ι) (k : Vec3) (f : ι → Vec3) :
    transverseProj k (∑ i ∈ s, f i) = ∑ i ∈ s, transverseProj k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [transverseProj]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, transverseProj_add, ih, Finset.sum_insert ha]

/-! ### Measure-preserving splitting `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` -/

/-- Measurable equivalence `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `k ↦ (k 2, (k 0, k 1))`. -/
noncomputable def vec3EquivProd : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

lemma vec3EquivProd_apply (k : Vec3) :
    vec3EquivProd k = (k 2, (k 0, k 1)) := by
  simp [vec3EquivProd, MeasurableEquiv.piFinSuccAbove_apply]
  rfl

lemma vec3EquivProd_symm_coord (z x y : ℝ) :
    vec3EquivProd.symm (z, (x, y)) 0 = x ∧
    vec3EquivProd.symm (z, (x, y)) 1 = y ∧
    vec3EquivProd.symm (z, (x, y)) 2 = z := by
  have h := vec3EquivProd_apply (vec3EquivProd.symm (z, (x, y)))
  rw [MeasurableEquiv.apply_symm_apply] at h
  have h2 : vec3EquivProd.symm (z, (x, y)) 2 = z := congrArg Prod.fst h
  have h01 : (vec3EquivProd.symm (z, (x, y)) 0, vec3EquivProd.symm (z, (x, y)) 1) = (x, y) :=
    congrArg Prod.snd h
  exact ⟨congrArg Prod.fst h01, congrArg Prod.snd h01, h2⟩

lemma norm_vec3EquivProd_symm (z x y : ℝ) :
    ‖vec3EquivProd.symm (z, (x, y))‖ = Real.sqrt (z ^ 2 + (x ^ 2 + y ^ 2)) := by
  obtain ⟨h0, h1, h2⟩ := vec3EquivProd_symm_coord z x y
  have hsq : ‖vec3EquivProd.symm (z, (x, y))‖ ^ 2 = z ^ 2 + (x ^ 2 + y ^ 2) := by
    rw [norm_sq_vec, Fin.sum_univ_three, h0, h1, h2]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma volume_preserving_vec3EquivProd :
    MeasurePreserving vec3EquivProd volume volume := by
  unfold vec3EquivProd
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (@MeasurableEquiv.finTwoArrow ℝ _))
      volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

/-! ### Exact 3D spherical `lintegral` and Bochner `integral` -/

/-- Exact 3D spherical `lintegral` factorization around the `z`-axis (`stdBasis 2`), proved by
iterated 2D polar coordinates (`Real.lintegral_comp_polarCoord_symm`). -/
theorem lintegral_vec3_spherical_z (Φ Ψ : ℝ → ℝ≥0∞)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    ∫⁻ k : Vec3, Φ ‖k‖ * Ψ (k 2 / ‖k‖) =
      ENNReal.ofReal (2 * π) *
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * Φ r) *
        (∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ)) := by
  -- Helper function `F z ρ = Φ √(z² + ρ²) * Ψ (z / √(z² + ρ²))`
  let F : ℝ → ℝ → ℝ≥0∞ := fun z ρ =>
    Φ (Real.sqrt (z ^ 2 + ρ ^ 2)) * Ψ (z / Real.sqrt (z ^ 2 + ρ ^ 2))
  have hF_meas : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    have hrad : Measurable (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.measurable.comp
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable)
    exact (hΦ.comp hrad).mul (hΨ.comp (measurable_fst.div hrad))
  -- Step 1: Change coordinates `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)`
  have hstep1 : ∫⁻ k : Vec3, Φ ‖k‖ * Ψ (k 2 / ‖k‖) =
      ∫⁻ p : ℝ × (ℝ × ℝ), F p.1 (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) := by
    rw [← volume_preserving_vec3EquivProd.symm.lintegral_comp_emb
      vec3EquivProd.symm.measurableEmbedding]
    refine lintegral_congr fun p => ?_
    rcases p with ⟨z, ⟨x, y⟩⟩
    obtain ⟨_, _, h2⟩ := vec3EquivProd_symm_coord z x y
    have hnorm := norm_vec3EquivProd_symm z x y
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [F, h2, hnorm, hsq]
  rw [hstep1]
  -- Step 2: Fubini into `∫⁻ z, ∫⁻ xy`
  have hmeas3 : Measurable (fun p : ℝ × (ℝ × ℝ) => F p.1 (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2))) :=
    hF_meas.comp (measurable_fst.prodMk
      (Real.continuous_sqrt.measurable.comp
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable.comp measurable_snd)))
  change ∫⁻ p : ℝ × (ℝ × ℝ), F p.1 (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ∂(volume.prod volume) = _
  rw [lintegral_prod _ hmeas3.aemeasurable]
  -- Step 3: Apply 2D polar coordinates in `(x, y)` for each fixed `z`
  have hinner : ∀ z : ℝ,
      ∫⁻ xy : ℝ × ℝ, F z (Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2)) =
        ENNReal.ofReal (2 * π) *
          ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F z ρ := by
    intro z
    rw [← lintegral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
    rw [htarget]
    have hcongr : ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ENNReal.ofReal q.1 • F z (Real.sqrt ((polarCoord.symm q).1 ^ 2 +
          (polarCoord.symm q).2 ^ 2)) =
        ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal q.1 * F z q.1 := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      have hρ : 0 < q.1 := hq.1
      have hpyth : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        calc
          (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
              = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
          _ = q.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = q.1 ^ 2 := mul_one _
      rw [hpyth, Real.sqrt_sq hρ.le, smul_eq_mul]
    rw [hcongr]
    have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
        (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) :=
      (Measure.prod_restrict (Ioi (0 : ℝ)) (Ioo (-π) π)).symm
    rw [hprod_meas]
    have hmq : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * F z q.1) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hF_meas.comp (measurable_const.prodMk measurable_fst))
    rw [lintegral_prod _ hmq.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have h2pi : π - -π = 2 * π := by ring
    have hmz : Measurable (fun ρ : ℝ => ENNReal.ofReal ρ * F z ρ) :=
      ENNReal.measurable_ofReal.mul (hF_meas.comp (measurable_const.prodMk measurable_id))
    rw [h2pi, lintegral_mul_const _ hmz, mul_comm]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by
    have hmeas_inner : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.2 * F p.1 p.2) :=
      (ENNReal.measurable_ofReal.comp measurable_snd).mul hF_meas
    exact hmeas_inner.lintegral_prod_right')]
  -- Step 4: Combine `(z, ρ)` into `ℝ × ℝ` and apply 2D polar coordinates a second time!
  have hstep4 :
      ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F z ρ =
        ∫⁻ p : ℝ × ℝ, (Ioi (0 : ℝ)).indicator (fun ρ => ENNReal.ofReal ρ * F p.1 ρ) p.2 := by
    have hmeas_ind : Measurable (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ)).indicator (fun ρ => ENNReal.ofReal ρ * F p.1 ρ) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ)} :=
        measurableSet_Ioi.preimage measurable_snd
      have heq : (fun p : ℝ × ℝ =>
          (Ioi (0 : ℝ)).indicator (fun ρ => ENNReal.ofReal ρ * F p.1 ρ) p.2) =
          ({p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ)}).indicator (fun p => ENNReal.ofReal p.2 * F p.1 p.2) := by
        ext p
        by_cases hp : p.2 ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ)} from hp)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ)} from hp)]
      rw [heq]
      exact ((ENNReal.measurable_ofReal.comp measurable_snd).mul hF_meas).indicator hset
    change _ = ∫⁻ p : ℝ × ℝ, (Ioi (0 : ℝ)).indicator (fun ρ => ENNReal.ofReal ρ * F p.1 ρ) p.2
      ∂(volume.prod volume)
    rw [lintegral_prod _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun z => ?_
    dsimp only
    rw [lintegral_indicator measurableSet_Ioi]
  rw [hstep4, ← lintegral_comp_polarCoord_symm]
  have htarget2 : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget2]
  -- Simplify the integrand on `Ioi 0 ×ˢ Ioo (-π) π`
  have hcongr2 :
      ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ENNReal.ofReal q.1 •
          (Ioi (0 : ℝ)).indicator
            (fun ρ => ENNReal.ofReal ρ * F (polarCoord.symm q).1 ρ)
            (polarCoord.symm q).2 =
      ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        (Ioo (0 : ℝ) π).indicator
          (fun θ => (ENNReal.ofReal (q.1 ^ 2) * Φ q.1) *
            (ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ))) q.2 := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
    rcases q with ⟨r, θ⟩
    have hr : 0 < r := hq.1
    have hθ_range : θ ∈ Ioo (-π) π := hq.2
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hθ : θ ∈ Ioo (0 : ℝ) π
    · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hmem : r * Real.sin θ ∈ Ioi (0 : ℝ) := mul_pos hr hsin
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hθ]
      have hpyth : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      have hsqrt : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        rw [hpyth, Real.sqrt_sq hr.le]
      have hdiv : r * Real.cos θ / r = Real.cos θ := mul_div_cancel_left₀ _ hr.ne'
      have hjac : ENNReal.ofReal r * ENNReal.ofReal (r * Real.sin θ) =
          ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (Real.sin θ) := by
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
        congr 1; ring
      dsimp only [F]
      rw [hsqrt, hdiv, ← mul_assoc, hjac]
      ring
    · have hsin_le : Real.sin θ ≤ 0 := by
        by_cases h0 : θ ≤ 0
        · have hneg_nn : 0 ≤ -θ := by linarith
          have hneg_lt : -θ < π := by linarith [hθ_range.1]
          have h1 : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn hneg_lt.le
          rw [Real.sin_neg] at h1
          linarith
        · push Not at h0
          exfalso
          exact hθ ⟨h0, hθ_range.2⟩
      have hnotmem : r * Real.sin θ ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos hr.le hsin_le
      rw [Set.indicator_of_notMem hnotmem, Set.indicator_of_notMem hθ, mul_zero]
  rw [hcongr2]
  have hprod_meas2 : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) :=
    (Measure.prod_restrict (Ioi (0 : ℝ)) (Ioo (-π) π)).symm
  rw [hprod_meas2]
  have hmq2 : Measurable (fun q : ℝ × ℝ =>
      (Ioo (0 : ℝ) π).indicator
        (fun θ => (ENNReal.ofReal (q.1 ^ 2) * Φ q.1) *
          (ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ))) q.2) := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) π} :=
      measurableSet_Ioo.preimage measurable_snd
    have heq : (fun q : ℝ × ℝ =>
        (Ioo (0 : ℝ) π).indicator
          (fun θ => (ENNReal.ofReal (q.1 ^ 2) * Φ q.1) *
            (ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ))) q.2) =
        ({q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) π}).indicator
          (fun q => (ENNReal.ofReal (q.1 ^ 2) * Φ q.1) *
            (ENNReal.ofReal (Real.sin q.2) * Ψ (Real.cos q.2))) := by
      ext q
      by_cases h : q.2 ∈ Ioo (0 : ℝ) π
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) π} from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) π} from h)]
    rw [heq]
    exact (((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)).mul
      (hΦ.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp (Real.continuous_sin.measurable.comp measurable_snd)).mul
        (hΨ.comp (Real.continuous_cos.measurable.comp measurable_snd)))).indicator hset
  rw [lintegral_prod _ hmq2.aemeasurable]
  have hinner2 : ∀ r : ℝ,
      ∫⁻ θ in Ioo (-π) π,
        (Ioo (0 : ℝ) π).indicator
          (fun θ => (ENNReal.ofReal (r ^ 2) * Φ r) *
            (ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ))) θ =
        (ENNReal.ofReal (r ^ 2) * Φ r) *
          ∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ) := by
    intro r
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Ioo (0 : ℝ) π ∩ Ioo (-π) π = Ioo (0 : ℝ) π :=
      Set.inter_eq_left.2 fun x hx => ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    rw [hinter]
    exact lintegral_const_mul _
      ((ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable).mul
        (hΨ.comp Real.continuous_cos.measurable))
  simp_rw [hinner2]
  have hmr : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2) * Φ r) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul hΦ
  rw [lintegral_mul_const _ hmr, mul_assoc]

/-- Exact 3D spherical `lintegral` factorization around any unit vector `ε : Vec3`. -/
theorem lintegral_vec3_spherical {ε : Vec3} (hε : ‖ε‖ = 1)
    (Φ Ψ : ℝ → ℝ≥0∞) (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    ∫⁻ k : Vec3, Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖) =
      ENNReal.ofReal (2 * π) *
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * Φ r) *
        (∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin θ) * Ψ (Real.cos θ)) := by
  let U := householderRefl ε
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  rw [← hmp.lintegral_comp_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have hcongr : ∀ k : Vec3,
      Φ ‖U k‖ * Ψ (⟪ε, U k⟫_ℝ / ‖U k‖) = Φ ‖k‖ * Ψ (k 2 / ‖k‖) := fun k => by
    rw [U.norm_map, inner_unit_householderRefl ε hε k]
  simp_rw [hcongr]
  exact lintegral_vec3_spherical_z Φ Ψ hΦ hΨ

/-- Integrability criterion on `Vec3` from 1D radial and polar integrability. -/
theorem integrable_vec3_spherical {ε : Vec3} (hε : ‖ε‖ = 1)
    (Φ Ψ : ℝ → ℝ) (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    (hΦ : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0))
    (hΨ : IntegrableOn (fun θ => Real.sin θ * Ψ (Real.cos θ)) (Ioo 0 π)) :
    Integrable (fun k : Vec3 => Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖)) := by
  have hmeas : Measurable (fun k : Vec3 => Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖)) :=
    (hΦ_m.comp continuous_norm.measurable).mul
      (hΨ_m.comp ((continuous_const.inner continuous_id).measurable.div continuous_norm.measurable))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ k : Vec3, ‖Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖)‖ₑ =
      ∫⁻ k : Vec3, ENNReal.ofReal |Φ ‖k‖| * ENNReal.ofReal |Ψ (⟪ε, k⟫_ℝ / ‖k‖)| := by
    refine lintegral_congr fun k => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hcongr, lintegral_vec3_spherical hε
    (fun r => ENNReal.ofReal |Φ r|) (fun c => ENNReal.ofReal |Ψ c|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hΦ_m))
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hΨ_m))]
  have h1 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal |Φ r|) < ⊤ := by
    have heq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal |Φ r|) =
        ∫⁻ r in Ioi (0 : ℝ), ‖r ^ 2 * Φ r‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (sq_nonneg r),
        ENNReal.ofReal_mul (sq_nonneg r)]
    rw [heq]
    exact hΦ.2
  have h2 : (∫⁻ θ in Ioo (0 : ℝ) π,
      ENNReal.ofReal (Real.sin θ) * ENNReal.ofReal |Ψ (Real.cos θ)|) < ⊤ := by
    have heq : (∫⁻ θ in Ioo (0 : ℝ) π,
        ENNReal.ofReal (Real.sin θ) * ENNReal.ofReal |Ψ (Real.cos θ)|) =
        ∫⁻ θ in Ioo (0 : ℝ) π, ‖Real.sin θ * Ψ (Real.cos θ)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hsin, ENNReal.ofReal_mul hsin]
    rw [heq]
    exact hΨ.2
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1) h2

/-- Exact 3D spherical Bochner integral for nonnegative `Φ, Ψ`. -/
lemma integral_vec3_spherical_nonneg {ε : Vec3} (hε : ‖ε‖ = 1)
    (Φ Ψ : ℝ → ℝ) (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    (hΦ_nn : ∀ r, 0 ≤ Φ r) (hΨ_nn : ∀ c, 0 ≤ Ψ c) :
    ∫ k : Vec3, Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖) =
      (2 * π) * (∫ r in Ioi (0 : ℝ), r ^ 2 * Φ r) *
        (∫ θ in Ioo (0 : ℝ) π, Real.sin θ * Ψ (Real.cos θ)) := by
  have h1 : ∫ k : Vec3, Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖) =
      (∫⁻ k : Vec3, ENNReal.ofReal (Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖))).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun k => mul_nonneg (hΦ_nn _) (hΨ_nn _))
      (((hΦ_m.comp continuous_norm.measurable).mul
        (hΨ_m.comp ((continuous_const.inner continuous_id).measurable.div
          continuous_norm.measurable))).aestronglyMeasurable)
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ 2 * Φ r =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Φ r)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun r => mul_nonneg (sq_nonneg r) (hΦ_nn r))
      (((measurable_id.pow_const 2).mul hΦ_m).aestronglyMeasurable)
  have h3 : ∫ θ in Ioo (0 : ℝ) π, Real.sin θ * Ψ (Real.cos θ) =
      (∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin θ * Ψ (Real.cos θ))).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ =>
        mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le (hΨ_nn _))
      ((Real.continuous_sin.measurable.mul (hΨ_m.comp Real.continuous_cos.measurable)).aestronglyMeasurable)
  rw [h1, h2, h3]
  have hcongrL :
      ∫⁻ k : Vec3, ENNReal.ofReal (Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖)) =
        ∫⁻ k : Vec3, ENNReal.ofReal (Φ ‖k‖) * ENNReal.ofReal (Ψ (⟪ε, k⟫_ℝ / ‖k‖)) :=
    lintegral_congr fun k => ENNReal.ofReal_mul (hΦ_nn _)
  rw [hcongrL, lintegral_vec3_spherical hε
    (fun r => ENNReal.ofReal (Φ r)) (fun c => ENNReal.ofReal (Ψ c))
    (ENNReal.measurable_ofReal.comp hΦ_m) (ENNReal.measurable_ofReal.comp hΨ_m)]
  have hcongrR :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (Φ r)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Φ r) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r _ => (ENNReal.ofReal_mul (sq_nonneg r)).symm
  have hcongrT :
      (∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin θ) * ENNReal.ofReal (Ψ (Real.cos θ))) =
        ∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (Real.sin θ * Ψ (Real.cos θ)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun θ hθ =>
      (ENNReal.ofReal_mul (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le).symm
  rw [hcongrR, hcongrT, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- Exact 3D spherical Bochner integral for arbitrary signed integrable `Φ` and nonnegative `Ψ`. -/
theorem integral_vec3_spherical {ε : Vec3} (hε : ‖ε‖ = 1)
    (Φ Ψ : ℝ → ℝ) (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    (hΨ_nn : ∀ c, 0 ≤ Ψ c)
    (hΦ : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0))
    (hΨ : IntegrableOn (fun θ => Real.sin θ * Ψ (Real.cos θ)) (Ioo 0 π)) :
    ∫ k : Vec3, Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖) =
      (2 * π) * (∫ r in Ioi (0 : ℝ), r ^ 2 * Φ r) *
        (∫ θ in Ioo (0 : ℝ) π, Real.sin θ * Ψ (Real.cos θ)) := by
  let Φp : ℝ → ℝ := fun r => max (Φ r) 0
  let Φn : ℝ → ℝ := fun r => max (-Φ r) 0
  have hΦp_m : Measurable Φp := hΦ_m.max measurable_const
  have hΦn_m : Measurable Φn := hΦ_m.neg.max measurable_const
  have hΦp_nn : ∀ r, 0 ≤ Φp r := fun r => le_max_right _ _
  have hΦn_nn : ∀ r, 0 ≤ Φn r := fun r => le_max_right _ _
  have hsplit : ∀ r, Φ r = Φp r - Φn r := fun r => by
    dsimp only [Φp, Φn]; rcases le_total 0 (Φ r) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hΦp_int : IntegrableOn (fun r => r ^ 2 * Φp r) (Ioi 0) := by
    refine hΦ.norm.mono' (((measurable_id.pow_const 2).mul hΦp_m).aestronglyMeasurable)
      (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (hΦp_nn r)),
      abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg r)
  have hΦn_int : IntegrableOn (fun r => r ^ 2 * Φn r) (Ioi 0) := by
    refine hΦ.norm.mono' (((measurable_id.pow_const 2).mul hΦn_m).aestronglyMeasurable)
      (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (hΦn_nn r)),
      abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg r)
  have hint_p := integrable_vec3_spherical hε Φp Ψ hΦp_m hΨ_m hΦp_int hΨ
  have hint_n := integrable_vec3_spherical hε Φn Ψ hΦn_m hΨ_m hΦn_int hΨ
  have hL : ∫ k : Vec3, Φ ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖) =
      (∫ k : Vec3, Φp ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖)) -
      (∫ k : Vec3, Φn ‖k‖ * Ψ (⟪ε, k⟫_ℝ / ‖k‖)) := by
    rw [← integral_sub hint_p hint_n]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [hsplit ‖k‖, sub_mul]
  have hR : ∫ r in Ioi (0 : ℝ), r ^ 2 * Φ r =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * Φp r) - (∫ r in Ioi (0 : ℝ), r ^ 2 * Φn r) := by
    rw [← integral_sub hΦp_int hΦn_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [hsplit r, mul_sub]
  rw [hL, hR, integral_vec3_spherical_nonneg hε Φp Ψ hΦp_m hΨ_m hΦp_nn hΨ_nn,
    integral_vec3_spherical_nonneg hε Φn Ψ hΦn_m hΨ_m hΦn_nn hΨ_nn]
  ring

/-! ### Exact 1D polar integrals on `(0, π)` -/

lemma integral_sin_Ioo : ∫ θ in Ioo (0 : ℝ) π, Real.sin θ = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp [integral_sin]
  norm_num

lemma integral_sin_sq_Ioo : ∫ θ in Ioo (0 : ℝ) π, Real.sin θ ^ 2 = π / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun x => x / 2 - Real.sin (2 * x) / 4) (Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id' θ).div_const 2
    have h2 : HasDerivAt (fun x => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ := by
      have hm : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa using (hasDerivAt_id' θ).const_mul 2
      exact (Real.hasDerivAt_sin (2 * θ)).comp θ hm
    have h3 : HasDerivAt (fun x => Real.sin (2 * x) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      h2.div_const 4
    convert h1.sub h3 using 1
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcont : IntervalIntegrable (fun θ => Real.sin θ ^ 2) volume 0 π :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 π
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
  simp [Real.sin_two_mul]

lemma integral_sin_cube_Ioo : ∫ θ in Ioo (0 : ℝ) π, Real.sin θ ^ 3 = 4 / 3 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun x => -Real.cos x + Real.cos x ^ 3 / 3) (Real.sin θ ^ 3) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ := by
      have hneg := (Real.hasDerivAt_cos θ).const_mul (-1 : ℝ)
      convert hneg using 1
      · ext x; ring
      · ring
    have h2 : HasDerivAt (fun x => Real.cos x ^ 3 / 3)
        (3 * Real.cos θ ^ 2 * (-Real.sin θ) / 3) θ :=
      ((Real.hasDerivAt_cos θ).pow 3).div_const 3
    convert h1.add h2 using 1
    have hpyth : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    rw [hpyth]
    ring
  have hcont : IntervalIntegrable (fun θ => Real.sin θ ^ 3) volume 0 π :=
    (Real.continuous_sin.pow 3).intervalIntegrable 0 π
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
  simp only [Real.cos_pi, Real.cos_zero]
  norm_num

/-! ### The two angular integrals of Paper II, Section 5.1 -/

/-- Exact 3D radial integral `∫_{ℝ³} Φ(|k|) d³k = 4π ∫₀^∞ r² Φ(r) dr`. -/
theorem integral_radial_vec3 (Φ : ℝ → ℝ) (hΦ_m : Measurable Φ)
    (hΦ : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0)) :
    ∫ k : Vec3, Φ ‖k‖ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * Φ r := by
  have hΨ : IntegrableOn (fun θ => Real.sin θ * (1 : ℝ)) (Ioo 0 π) := by
    simpa using Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h := integral_vec3_spherical (norm_stdBasis 2) Φ (fun _ => 1) hΦ_m measurable_const
    (fun _ => zero_le_one) hΦ hΨ
  simp only [mul_one] at h
  rw [h, integral_sin_Ioo]
  ring

/-- **Paper II, Section 5.1, first angular integral**:
`∫_{ℝ³} ϰ_k² (1 - (ε·k̂)²) Φ(|k|) d³k = (1 / (6π²)) ∫₀^∞ r Φ(r) dr`. -/
theorem integral_varkappa_transverse_sq {ε : Vec3} (hε : ‖ε‖ = 1)
    (Φ : ℝ → ℝ) (hΦ_m : Measurable Φ)
    (hΦ : IntegrableOn (fun r => r * Φ r) (Ioi 0)) :
    ∫ k : Vec3, varkappaSq k * ‖transverseProj k ε‖ ^ 2 * Φ ‖k‖ =
      1 / (6 * π ^ 2) * ∫ r in Ioi (0 : ℝ), r * Φ r := by
  let Φ₁ : ℝ → ℝ := fun r => (1 / ((2 * π) ^ 3 * (2 * r))) * Φ r
  let Ψ₁ : ℝ → ℝ := fun c => max (1 - c ^ 2) 0
  have hΦ₁_m : Measurable Φ₁ :=
    (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))).mul hΦ_m
  have hΨ₁_m : Measurable Ψ₁ :=
    (measurable_const.sub (measurable_id.pow_const 2)).max measurable_const
  have hΦ₁_eq : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * Φ₁ r = (1 / (16 * π ^ 3)) * (r * Φ r) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    dsimp only [Φ₁]
    field_simp [hr0, Real.pi_pos.ne']
    ring
  have hΦ₁_int : IntegrableOn (fun r => r ^ 2 * Φ₁ r) (Ioi 0) :=
    IntegrableOn.congr_fun (hΦ.const_mul (1 / (16 * π ^ 3)))
      (fun r hr => (hΦ₁_eq r hr).symm) measurableSet_Ioi
  have hΨ₁_eq : ∀ θ ∈ Ioo (0 : ℝ) π, Real.sin θ * Ψ₁ (Real.cos θ) = Real.sin θ ^ 3 := by
    intro θ _
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Ψ₁]
    rw [h1, max_eq_left (sq_nonneg _)]
    ring
  have hΨ₁_int : IntegrableOn (fun θ => Real.sin θ * Ψ₁ (Real.cos θ)) (Ioo 0 π) :=
    IntegrableOn.congr_fun
      ((Continuous.continuousOn (Real.continuous_sin.pow 3)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      (fun θ hθ => (hΨ₁_eq θ hθ).symm) measurableSet_Ioo
  have hae : (fun k : Vec3 => varkappaSq k * ‖transverseProj k ε‖ ^ 2 * Φ ‖k‖) =ᵐ[volume]
      (fun k : Vec3 => Φ₁ ‖k‖ * Ψ₁ (⟪ε, k⟫_ℝ / ‖k‖)) := by
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hk0 : k ≠ 0 := hk
    have hsq := norm_sq_transverseProj_unit hε hk0
    have hnn : 0 ≤ 1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2 := by rw [← hsq]; positivity
    dsimp only [Φ₁, Ψ₁, varkappaSq]
    rw [hsq, max_eq_left hnn]
    ring
  rw [integral_congr_ae hae,
    integral_vec3_spherical hε Φ₁ Ψ₁ hΦ₁_m hΨ₁_m (fun _ => le_max_right _ _) hΦ₁_int hΨ₁_int,
    setIntegral_congr_fun measurableSet_Ioi hΦ₁_eq, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioo hΨ₁_eq, integral_sin_cube_Ioo]
  field_simp [Real.pi_pos.ne']
  ring

/-- **Paper II, Section 5.1, second angular integral**:
`∫_{ℝ³} ϰ_k² √(1 - (ε·k̂)²) Φ(|k|) d³k = (1 / (16π)) ∫₀^∞ r Φ(r) dr`. -/
theorem integral_varkappa_transverse_norm {ε : Vec3} (hε : ‖ε‖ = 1)
    (Φ : ℝ → ℝ) (hΦ_m : Measurable Φ)
    (hΦ : IntegrableOn (fun r => r * Φ r) (Ioi 0)) :
    ∫ k : Vec3, varkappaSq k * ‖transverseProj k ε‖ * Φ ‖k‖ =
      1 / (16 * π) * ∫ r in Ioi (0 : ℝ), r * Φ r := by
  let Φ₁ : ℝ → ℝ := fun r => (1 / ((2 * π) ^ 3 * (2 * r))) * Φ r
  let Ψ₂ : ℝ → ℝ := fun c => Real.sqrt (1 - c ^ 2)
  have hΦ₁_m : Measurable Φ₁ :=
    (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))).mul hΦ_m
  have hΨ₂_m : Measurable Ψ₂ :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
  have hΦ₁_eq : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * Φ₁ r = (1 / (16 * π ^ 3)) * (r * Φ r) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    dsimp only [Φ₁]
    field_simp [hr0, Real.pi_pos.ne']
    ring
  have hΦ₁_int : IntegrableOn (fun r => r ^ 2 * Φ₁ r) (Ioi 0) :=
    IntegrableOn.congr_fun (hΦ.const_mul (1 / (16 * π ^ 3)))
      (fun r hr => (hΦ₁_eq r hr).symm) measurableSet_Ioi
  have hΨ₂_eq : ∀ θ ∈ Ioo (0 : ℝ) π, Real.sin θ * Ψ₂ (Real.cos θ) = Real.sin θ ^ 2 := by
    intro θ hθ
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    dsimp only [Ψ₂]
    rw [h1, Real.sqrt_sq hsin]
    ring
  have hΨ₂_int : IntegrableOn (fun θ => Real.sin θ * Ψ₂ (Real.cos θ)) (Ioo 0 π) :=
    IntegrableOn.congr_fun
      ((Continuous.continuousOn (Real.continuous_sin.pow 2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      (fun θ hθ => (hΨ₂_eq θ hθ).symm) measurableSet_Ioo
  have hae : (fun k : Vec3 => varkappaSq k * ‖transverseProj k ε‖ * Φ ‖k‖) =ᵐ[volume]
      (fun k : Vec3 => Φ₁ ‖k‖ * Ψ₂ (⟪ε, k⟫_ℝ / ‖k‖)) := by
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hk0 : k ≠ 0 := hk
    dsimp only [Φ₁, Ψ₂, varkappaSq]
    rw [norm_transverseProj_unit hε hk0]
    ring
  rw [integral_congr_ae hae,
    integral_vec3_spherical hε Φ₁ Ψ₂ hΦ₁_m hΨ₂_m (fun _ => Real.sqrt_nonneg _) hΦ₁_int hΨ₂_int,
    setIntegral_congr_fun measurableSet_Ioi hΦ₁_eq, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioo hΨ₂_eq, integral_sin_sq_Ioo]
  field_simp [Real.pi_pos.ne']

/-! ### Off-diagonal cancellation, vertex inner product, and odd-coordinate vanishing -/

/-- **Paper II, Equation (5.1)**: for any even function `G : Vec3 → ℝ`,
`∫ k_μ G(k) d³k = 0`. -/
theorem integral_odd_coord_zero (μ : Fin 3) {G : Vec3 → ℝ} (hG : ∀ k, G (-k) = G k) :
    ∫ k : Vec3, k μ * G k = 0 := by
  let U : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  have hneg : ∫ k : Vec3, k μ * G k = ∫ k : Vec3, (-k) μ * G (-k) := by
    have h := hmp.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun k : Vec3 => k μ * G k)
    simpa [U] using h.symm
  have hsimp : (∫ k : Vec3, (-k) μ * G (-k)) = -(∫ k : Vec3, k μ * G k) := by
    calc
      (∫ k : Vec3, (-k) μ * G (-k)) = ∫ k : Vec3, -(k μ * G k) := by
        refine integral_congr_ae (ae_of_all _ fun k => ?_)
        dsimp only
        rw [hG k]
        simp
      _ = -(∫ k : Vec3, k μ * G k) := integral_neg _
  linarith

/-- Coordinate reflection of `Vec3` negating the `μ`-th entry. -/
noncomputable def coordRefl (μ : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  householderOfUnit (stdBasis μ) (norm_stdBasis μ)

lemma coordRefl_apply_self (μ : Fin 3) : coordRefl μ (stdBasis μ) = -(stdBasis μ) := by
  unfold coordRefl householderOfUnit
  change stdBasis μ - (2 * ⟪stdBasis μ, stdBasis μ⟫_ℝ) • stdBasis μ = -(stdBasis μ)
  rw [real_inner_self_eq_norm_sq, norm_stdBasis]
  norm_num
  rw [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

lemma coordRefl_apply_ne {μ ν : Fin 3} (hμν : μ ≠ ν) :
    coordRefl μ (stdBasis ν) = stdBasis ν := by
  unfold coordRefl householderOfUnit
  change stdBasis ν - (2 * ⟪stdBasis μ, stdBasis ν⟫_ℝ) • stdBasis μ = stdBasis ν
  rw [inner_stdBasis_left, stdBasis_apply, ite_eq_right_iff.2 (fun h => absurd h hμν)]
  simp

/-- Off-diagonal transverse inner product integral vanishes for `μ ≠ ν` by reflection of
coordinate `μ`. -/
lemma integral_varkappa_transverse_offdiag {μ ν : Fin 3} (hμν : μ ≠ ν)
    (Φ : ℝ → ℝ) :
    ∫ k : Vec3, varkappaSq k *
      ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖ = 0 := by
  let R : Vec3 ≃ₗᵢ[ℝ] Vec3 := coordRefl μ
  have hRμ : R (stdBasis μ) = -(stdBasis μ) := coordRefl_apply_self μ
  have hRν : R (stdBasis ν) = stdBasis ν := coordRefl_apply_ne hμν
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hcomp :
      ∫ k : Vec3, varkappaSq k *
        ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖ =
      ∫ k : Vec3, varkappaSq (R k) *
        ⟪transverseProj (R k) (stdBasis μ), transverseProj (R k) (stdBasis ν)⟫_ℝ * Φ ‖R k‖ :=
    (hmp.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun k : Vec3 => varkappaSq k *
        ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖)).symm
  have hneg :
      ∫ k : Vec3, varkappaSq (R k) *
        ⟪transverseProj (R k) (stdBasis μ), transverseProj (R k) (stdBasis ν)⟫_ℝ * Φ ‖R k‖ =
      -(∫ k : Vec3, varkappaSq k *
        ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    have hnorm : ‖R k‖ = ‖k‖ := R.norm_map k
    have hvk : varkappaSq (R k) = varkappaSq k := by simp [varkappaSq, hnorm]
    have hproj1 : transverseProj (R k) (stdBasis μ) = -(R (transverseProj k (stdBasis μ))) := by
      have h1 : stdBasis μ = R (-(stdBasis μ)) := by rw [map_neg, hRμ, neg_neg]
      conv_lhs => arg 2; rw [h1]
      rw [transverseProj_linearIsometryEquiv, show -(stdBasis μ) = (-1 : ℝ) • stdBasis μ by simp,
        transverseProj_smul, map_smul, neg_one_smul]
    have hproj2 : transverseProj (R k) (stdBasis ν) = R (transverseProj k (stdBasis ν)) := by
      conv_lhs => arg 2; rw [← hRν]
      exact transverseProj_linearIsometryEquiv R k (stdBasis ν)
    rw [hvk, hnorm, hproj1, hproj2, inner_neg_left, LinearIsometryEquiv.inner_map_map]
    ring
  linarith

/-- Integrability of `k ↦ ϰ_k² ⟨P_⊥(k̂) e_μ, P_⊥(k̂) e_ν⟩ Φ(|k|)` when `r Φ(r)` is integrable. -/
lemma integrable_varkappa_transverse_inner_basis (μ ν : Fin 3)
    (Φ : ℝ → ℝ) (hΦ_m : Measurable Φ)
    (hΦ : IntegrableOn (fun r => r * Φ r) (Ioi 0)) :
    Integrable (fun k : Vec3 => varkappaSq k *
      ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖) := by
  have hdom : Integrable (fun k : Vec3 =>
      (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * |Φ ‖k‖| * (1 : ℝ)) := by
    have h1 := integrable_vec3_spherical (norm_stdBasis 2)
      (fun r => (1 / ((2 * π) ^ 3 * (2 * r))) * |Φ r|) (fun _ => 1)
      ((measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))).mul
        (continuous_abs.measurable.comp hΦ_m))
      measurable_const
      (by
        refine IntegrableOn.congr_fun (hΦ.norm.const_mul (1 / (16 * π ^ 3)))
          (fun r hr => ?_) measurableSet_Ioi
        have hr0 : r ≠ 0 := hr.ne'
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
        field_simp [hr0, Real.pi_pos.ne']
        ring)
      (by simpa using Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    exact h1
  have hmeas_inner : Measurable (fun k : Vec3 =>
      ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ) := by
    have heq : (fun k : Vec3 =>
        ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ) =
        fun k => if k = 0 then 0 else
          ⟪stdBasis μ, stdBasis ν⟫_ℝ - ⟪k, stdBasis μ⟫_ℝ * ⟪k, stdBasis ν⟫_ℝ / ‖k‖ ^ 2 := by
      ext k
      by_cases hk : k = 0
      · simp [hk, transverseProj_zero]
      · simp [hk, inner_transverseProj_eq k _ _ hk]
    rw [heq]
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact measurable_const.sub
      (((continuous_id.inner continuous_const).measurable.mul
        (continuous_id.inner continuous_const).measurable).div
        (continuous_norm.measurable.pow_const 2))
  have hmeas : Measurable (fun k : Vec3 => varkappaSq k *
      ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖) :=
    ((measurable_const.div (measurable_const.mul (measurable_const.mul continuous_norm.measurable))).mul
      hmeas_inner).mul (hΦ_m.comp continuous_norm.measurable)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun k => ?_)
  have hcs : |⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ| ≤ 1 := by
    have h1 := abs_real_inner_le_norm (transverseProj k (stdBasis μ)) (transverseProj k (stdBasis ν))
    have hle : ∀ i : Fin 3, ‖transverseProj k (stdBasis i)‖ ≤ 1 := fun i => by
      by_cases hk : k = 0
      · simp [hk, transverseProj_zero]
      · have hsq : ‖transverseProj k (stdBasis i)‖ ^ 2 ≤ 1 := by
          rw [norm_sq_transverseProj_unit (norm_stdBasis i) hk]
          linarith [sq_nonneg (⟪stdBasis i, k⟫_ℝ / ‖k‖)]
        nlinarith [norm_nonneg (transverseProj k (stdBasis i))]
    nlinarith [hle μ, hle ν, norm_nonneg (transverseProj k (stdBasis μ)),
      norm_nonneg (transverseProj k (stdBasis ν))]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (varkappaSq_nonneg k), mul_one]
  dsimp only [varkappaSq]
  have hpos : 0 ≤ 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) := by positivity
  calc
    1 / ((2 * π) ^ 3 * (2 * ‖k‖)) *
        |⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ| * |Φ ‖k‖|
        ≤ 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * 1 * |Φ ‖k‖| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hpos) (abs_nonneg _)
    _ = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * |Φ ‖k‖| := by ring

/-- **Paper II, Section 5.1, Equation (5.2) vertex inner product (`⟨u_μ, f⟩ = ε_μ S`)**:
for any vector `ε : Vec3` and coordinate `μ : Fin 3`,
`∫ ϰ_k² ⟨P_⊥(k̂) e_μ, P_⊥(k̂) ε⟩ Φ(|k|) d³k = ε_μ · (1/(6π²)) ∫₀^∞ r Φ(r) dr`. -/
theorem integral_varkappa_transverse_inner (μ : Fin 3) (ε : Vec3)
    (Φ : ℝ → ℝ) (hΦ_m : Measurable Φ)
    (hΦ : IntegrableOn (fun r => r * Φ r) (Ioi 0)) :
    ∫ k : Vec3, varkappaSq k *
      ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ * Φ ‖k‖ =
      ε μ * (1 / (6 * π ^ 2) * ∫ r in Ioi (0 : ℝ), r * Φ r) := by
  have hexpand : ∀ k : Vec3,
      varkappaSq k * ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ * Φ ‖k‖ =
      ∑ ν : Fin 3, ε ν * (varkappaSq k *
        ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis ν)⟫_ℝ * Φ ‖k‖) := by
    intro k
    conv_lhs => rw [vec_eq_sum_stdBasis ε]
    rw [transverseProj_sum, inner_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [transverseProj_smul, real_inner_smul_right]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun ν _ =>
    (integrable_varkappa_transverse_inner_basis μ ν Φ hΦ_m hΦ).const_mul (ε ν)]
  rw [Finset.sum_eq_single μ]
  · rw [integral_const_mul]
    congr 1
    have hdiag : ∀ k : Vec3,
        varkappaSq k * ⟪transverseProj k (stdBasis μ), transverseProj k (stdBasis μ)⟫_ℝ * Φ ‖k‖ =
        varkappaSq k * ‖transverseProj k (stdBasis μ)‖ ^ 2 * Φ ‖k‖ := fun k => by
      rw [real_inner_self_eq_norm_sq]
    simp_rw [hdiag]
    exact integral_varkappa_transverse_sq (norm_stdBasis μ) Φ hΦ_m hΦ
  · intro ν _ hνμ
    rw [integral_const_mul, integral_varkappa_transverse_offdiag hνμ.symm Φ, mul_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-! ### Exact 3D matching to Part I trial-state quantities (`partIS`, `partIa`, `partIN`) -/

private lemma integrableOn_indicator_Icc_Ioi {k1 K : ℝ} (hk1 : 0 < k1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc k1 K)) :
    IntegrableOn ((Icc k1 K).indicator g) (Ioi (0 : ℝ)) := by
  have hsub : Icc k1 K ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hk1 hr.1
  unfold IntegrableOn
  rw [integrable_indicator_iff measurableSet_Icc]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub]
  exact hg.integrableOn_Icc

private lemma setIntegral_indicator_Icc_Ioi {k1 K : ℝ} (hk1 : 0 < k1) (hK : k1 < K) (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), (Icc k1 K).indicator g r = ∫ r in k1..K, g r := by
  have hsub : Icc k1 K ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hk1 hr.1
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hK.le]

/-- **Paper II, Equation (5.2)**: 3D momentum integral for `S = ⟨f, Ω_k f⟩ = partIS m k1 K`. -/
theorem partI_S_3d_eq {ε : Vec3} (hε : ‖ε‖ = 1) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    ∫ k : Vec3, varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹) ‖k‖) *
      ‖transverseProj k ε‖ ^ 2 = partIS m k1 K := by
  let Φ : ℝ → ℝ := (Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹)
  have hΦ_m : Measurable Φ := by
    have hc : Measurable (fun r : ℝ => (omegaDisp m r)⁻¹) :=
      ((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv)
    exact hc.indicator measurableSet_Icc
  have hmul_eq : (fun r => r * Φ r) = (Icc k1 K).indicator (fun r => r / omegaDisp m r) := by
    ext r; by_cases hr : r ∈ Icc k1 K <;> simp [Φ, Set.indicator, hr, div_eq_mul_inv]
  have hcont : ContinuousOn (fun r => r / omegaDisp m r) (Icc k1 K) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hk1 hr.1
    have hω : omegaDisp m r ≠ 0 := (omegaDisp_pos hm hr0).ne'
    exact (continuousAt_id.div
      (continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))) hω).continuousWithinAt
  have hΦ_int : IntegrableOn (fun r => r * Φ r) (Ioi 0) := by
    rw [hmul_eq]; exact integrableOn_indicator_Icc_Ioi hk1 hcont
  have hrew : (fun k : Vec3 => varkappaSq k * Φ ‖k‖ * ‖transverseProj k ε‖ ^ 2) =
      (fun k : Vec3 => varkappaSq k * ‖transverseProj k ε‖ ^ 2 * Φ ‖k‖) := by
    ext k; ring
  change ∫ k : Vec3, varkappaSq k * Φ ‖k‖ * ‖transverseProj k ε‖ ^ 2 = partIS m k1 K
  rw [hrew, integral_varkappa_transverse_sq hε Φ hΦ_m hΦ_int, hmul_eq,
    setIntegral_indicator_Icc_Ioi hk1 hK, integral_S_radial hm hk1 hK]

/-- **Paper II, Equation (5.2)**: 3D vertex inner product `⟨u_μ, f⟩ = ε_μ · partIS m k1 K`. -/
theorem partI_vertex_3d_eq (μ : Fin 3) (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    ∫ k : Vec3, varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹) ‖k‖) *
      ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ = ε μ * partIS m k1 K := by
  let Φ : ℝ → ℝ := (Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹)
  have hΦ_m : Measurable Φ :=
    ((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).indicator
      measurableSet_Icc
  have hmul_eq : (fun r => r * Φ r) = (Icc k1 K).indicator (fun r => r / omegaDisp m r) := by
    ext r; by_cases hr : r ∈ Icc k1 K <;> simp [Φ, Set.indicator, hr, div_eq_mul_inv]
  have hcont : ContinuousOn (fun r => r / omegaDisp m r) (Icc k1 K) := by
    intro r hr
    have hω : omegaDisp m r ≠ 0 := (omegaDisp_pos hm (lt_of_lt_of_le hk1 hr.1)).ne'
    exact (continuousAt_id.div
      (continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))) hω).continuousWithinAt
  have hΦ_int : IntegrableOn (fun r => r * Φ r) (Ioi 0) := by
    rw [hmul_eq]; exact integrableOn_indicator_Icc_Ioi hk1 hcont
  have hrew : (fun k : Vec3 => varkappaSq k * Φ ‖k‖ *
        ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ) =
      (fun k : Vec3 => varkappaSq k *
        ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ * Φ ‖k‖) := by
    ext k; ring
  change ∫ k : Vec3, varkappaSq k * Φ ‖k‖ *
    ⟪transverseProj k (stdBasis μ), transverseProj k ε⟫_ℝ = ε μ * partIS m k1 K
  rw [hrew, integral_varkappa_transverse_inner μ ε Φ hΦ_m hΦ_int, hmul_eq,
    setIntegral_indicator_Icc_Ioi hk1 hK, integral_S_radial hm hk1 hK]

/-- **Paper II, Lemma 5.2(iii)**: 3D Minkowski annihilation amplitude integral bound `≤ a_K`. -/
theorem partI_amplitude_3d_le {ε : Vec3} (hε : ‖ε‖ = 1) {e m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    |e| / m * ∫ k : Vec3, ‖k‖ * varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ * betaAmp m r) ‖k‖) *
      ‖transverseProj k ε‖ ≤ partIa e m K := by
  let Φ : ℝ → ℝ := (Icc k1 K).indicator (fun r => r * ((omegaDisp m r)⁻¹ * betaAmp m r))
  have hΦ_m : Measurable Φ := by
    have hβ : Measurable (betaAmp m) :=
      Real.continuous_sqrt.measurable.comp
        ((measurable_const.div (measurable_const.mul measurable_id)).mul
          (measurable_const.add (measurable_id.div_const (2 * m))))
    exact (measurable_id.mul
      (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).mul hβ)).indicator
      measurableSet_Icc
  have hmul_eq : (fun r => r * Φ r) =
      (Icc k1 K).indicator (fun r => r ^ 2 / omegaDisp m r * betaAmp m r) := by
    ext r; by_cases hr : r ∈ Icc k1 K
    · simp only [Φ, Set.indicator_of_mem hr, div_eq_mul_inv]; ring
    · simp [Φ, Set.indicator_of_notMem hr]
  have hcont : ContinuousOn (fun r => r ^ 2 / omegaDisp m r * betaAmp m r) (Icc k1 K) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hk1 hr.1
    have hω : omegaDisp m r ≠ 0 := (omegaDisp_pos hm hr0).ne'
    have hβ : ContinuousAt (betaAmp m) r :=
      Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero two_ne_zero hr0.ne')).mul
          (continuousAt_const.add (continuousAt_id.div_const (2 * m))))
    exact (((continuousAt_id.pow 2).div
      (continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))) hω).mul hβ).continuousWithinAt
  have hΦ_int : IntegrableOn (fun r => r * Φ r) (Ioi 0) := by
    rw [hmul_eq]; exact integrableOn_indicator_Icc_Ioi hk1 hcont
  have hrew : (fun k : Vec3 => ‖k‖ * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ * betaAmp m r) ‖k‖) *
        ‖transverseProj k ε‖) =
      (fun k : Vec3 => varkappaSq k * ‖transverseProj k ε‖ * Φ ‖k‖) := by
    ext k; dsimp only [Φ]
    by_cases hk : ‖k‖ ∈ Icc k1 K
    · simp only [Set.indicator_of_mem hk]; ring
    · simp [Set.indicator_of_notMem hk]
  rw [hrew, integral_varkappa_transverse_norm hε Φ hΦ_m hΦ_int, hmul_eq,
    setIntegral_indicator_Icc_Ioi hk1 hK]
  have hcoef : |e| / m * (1 / (16 * π) * ∫ k in k1..K, k ^ 2 / omegaDisp m k * betaAmp m k) =
      |e| / (16 * π * m) * ∫ k in k1..K, k ^ 2 / omegaDisp m k * betaAmp m k := by ring
  rw [hcoef]
  exact integral_amplitude_bound hm hk1 hK

/-- **Paper II, Section 5.4**: 3D photon recoil integral `‖k f‖² = ∑_μ ‖k_μ f‖² ≤ N_K`. -/
theorem partI_recoil_3d_le {ε : Vec3} (hε : ‖ε‖ = 1) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    ∫ k : Vec3, ‖k‖ ^ 2 * varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
      ‖transverseProj k ε‖ ^ 2 ≤ partIN m K := by
  let Φ : ℝ → ℝ := (Icc k1 K).indicator (fun r => r ^ 2 * (omegaDisp m r)⁻¹ ^ 2)
  have hΦ_m : Measurable Φ :=
    ((measurable_id.pow_const 2).mul
      (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).pow_const 2)).indicator
      measurableSet_Icc
  have hmul_eq : (fun r => r * Φ r) =
      (Icc k1 K).indicator (fun r => r ^ 3 / omegaDisp m r ^ 2) := by
    ext r; by_cases hr : r ∈ Icc k1 K
    · simp only [Φ, Set.indicator_of_mem hr, div_eq_mul_inv, inv_pow]; ring
    · simp [Φ, Set.indicator_of_notMem hr]
  have hcont : ContinuousOn (fun r => r ^ 3 / omegaDisp m r ^ 2) (Icc k1 K) := by
    intro r hr
    have hω : omegaDisp m r ^ 2 ≠ 0 := pow_ne_zero 2 (omegaDisp_pos hm (lt_of_lt_of_le hk1 hr.1)).ne'
    exact ((continuousAt_id.pow 3).div
      ((continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))).pow 2) hω).continuousWithinAt
  have hΦ_int : IntegrableOn (fun r => r * Φ r) (Ioi 0) := by
    rw [hmul_eq]; exact integrableOn_indicator_Icc_Ioi hk1 hcont
  have hrew : (fun k : Vec3 => ‖k‖ ^ 2 * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2) =
      (fun k : Vec3 => varkappaSq k * ‖transverseProj k ε‖ ^ 2 * Φ ‖k‖) := by
    ext k; dsimp only [Φ]
    by_cases hk : ‖k‖ ∈ Icc k1 K
    · simp only [Set.indicator_of_mem hk]; ring
    · simp [Set.indicator_of_notMem hk]
  rw [hrew, integral_varkappa_transverse_sq hε Φ hΦ_m hΦ_int, hmul_eq,
    setIntegral_indicator_Icc_Ioi hk1 hK]
  exact integral_recoil_bound hm hk1 hK

/-- **Paper II, Section 5.4 identity**: `⟨f, ω f⟩ + (1/(2m)) ‖k f‖² = ⟨f, Ω_k f⟩ = S`. -/
theorem partI_energy_sum_3d_eq {ε : Vec3} (hε : ‖ε‖ = 1) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    (∫ k : Vec3, ‖k‖ * varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
      ‖transverseProj k ε‖ ^ 2) +
    1 / (2 * m) * (∫ k : Vec3, ‖k‖ ^ 2 * varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
      ‖transverseProj k ε‖ ^ 2) = partIS m k1 K := by
  have hint_fn : ∀ p : ℕ,
      Integrable (fun k : Vec3 => ‖k‖ ^ p * varkappaSq k *
        ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2) := by
    intro p
    let Φp : ℝ → ℝ := (Icc k1 K).indicator (fun r => r ^ p * (1 / ((2 * π) ^ 3 * (2 * r))) *
      (omegaDisp m r)⁻¹ ^ 2)
    have hΦp_m : Measurable Φp :=
      (((measurable_id.pow_const p).mul
        (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id)))).mul
        (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).pow_const 2)).indicator
        measurableSet_Icc
    have hΨ_m : Measurable (fun c : ℝ => max (1 - c ^ 2) 0) :=
      (measurable_const.sub (measurable_id.pow_const 2)).max measurable_const
    have hΦp_int : IntegrableOn (fun r => r ^ 2 * Φp r) (Ioi 0) := by
      have heq : (fun r => r ^ 2 * Φp r) = (Icc k1 K).indicator
          (fun r => r ^ 2 * (r ^ p * (1 / ((2 * π) ^ 3 * (2 * r))) * (omegaDisp m r)⁻¹ ^ 2)) := by
        ext r; by_cases hr : r ∈ Icc k1 K <;> simp [Φp, Set.indicator, hr]
      rw [heq]
      refine integrableOn_indicator_Icc_Ioi hk1 fun r hr => ?_
      have hr0 : 0 < r := lt_of_lt_of_le hk1 hr.1
      have hω : omegaDisp m r ≠ 0 := (omegaDisp_pos hm hr0).ne'
      have hden0 : (2 * π) ^ 3 * (2 * r) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 (by positivity)) (mul_ne_zero two_ne_zero hr0.ne')
      exact ((continuousAt_id.pow 2).mul
        (((continuousAt_id.pow p).mul
          (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))
            hden0)).mul
          (((continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))).inv₀ hω).pow 2))).continuousWithinAt
    have hΨ_int : IntegrableOn (fun θ => Real.sin θ * max (1 - Real.cos θ ^ 2) 0) (Ioo 0 π) := by
      refine IntegrableOn.congr_fun
        ((Continuous.continuousOn (Real.continuous_sin.pow 3)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self) (fun θ _ => ?_) measurableSet_Ioo
      have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      change Real.sin θ ^ 3 = Real.sin θ * max (1 - Real.cos θ ^ 2) 0
      rw [h1, max_eq_left (sq_nonneg _)]; ring
    have hbase := integrable_vec3_spherical hε Φp (fun c => max (1 - c ^ 2) 0)
      hΦp_m hΨ_m hΦp_int hΨ_int
    refine hbase.congr ?_
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hk0 : k ≠ 0 := hk
    have hsq := norm_sq_transverseProj_unit hε hk0
    have hnn : 0 ≤ 1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2 := by rw [← hsq]; positivity
    dsimp only [Φp, varkappaSq]
    rw [hsq, max_eq_left hnn]
    by_cases hmem : ‖k‖ ∈ Icc k1 K
    · simp only [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hint1 : Integrable (fun k : Vec3 => ‖k‖ * varkappaSq k *
      ((Icc k1 K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
      ‖transverseProj k ε‖ ^ 2) := by
    simpa [pow_one] using hint_fn 1
  have hint2 := (hint_fn 2).const_mul (1 / (2 * m))
  rw [← integral_const_mul, ← integral_add hint1 hint2, ← partI_S_3d_eq hε hm hk1 hK]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  by_cases hmem : ‖k‖ ∈ Icc k1 K
  · simp only [Set.indicator_of_mem hmem]
    have hω : omegaDisp m ‖k‖ ≠ 0 := (omegaDisp_pos hm (lt_of_lt_of_le hk1 hmem.1)).ne'
    have hdef : ‖k‖ + 1 / (2 * m) * ‖k‖ ^ 2 = omegaDisp m ‖k‖ := by unfold omegaDisp; ring
    calc
      ‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 +
        1 / (2 * m) * (‖k‖ ^ 2 * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2)
          = (‖k‖ + 1 / (2 * m) * ‖k‖ ^ 2) * varkappaSq k *
              (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by ring
      _ = omegaDisp m ‖k‖ * varkappaSq k *
              (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by rw [hdef]
      _ = varkappaSq k * (omegaDisp m ‖k‖)⁻¹ * ‖transverseProj k ε‖ ^ 2 := by
        field_simp [hω]
  · simp [Set.indicator_of_notMem hmem]

end PauliFierzUV.PaperII.PartI
