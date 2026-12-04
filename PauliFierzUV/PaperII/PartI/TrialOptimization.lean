import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.LiminfLimsup
import PauliFierzUV.PaperII.PartIConstants

/-!
# Paper II, Section 5 and Appendix C: Radial integrals and trial-state optimization

Paper II is arXiv:2610.34125. This module formalizes the exact 1D radial integrals,
the quadratic trial-state minimization, the `k₁ ↓ 0` infrared limit, and the passage from
the global energy-momentum bound `E(P) - E₀ ≤ P² / (2m) · B⁻¹` to the `ENNReal` effective-mass
lower bound `ENNReal.ofReal B ≤ h_ls` (Section 5.4 and Appendix C):

* `omegaDisp m k = k + k² / (2m)` and `betaAmp m k = √(m/(2k) · (1 + k/(2m)))`.
* `integral_S_radial`: `(1/(6π²)) ∫_{k₁}^K k / Ω_k dk = (m/(3π²)) log((2m+K)/(2m+k₁)) = S(k₁)`.
* `integral_amplitude_bound`: `(|e|/(16πm)) ∫_{k₁}^K k² g β dk ≤ a_K = (|e|m/(8π)) L(σ)`.
* `integral_recoil_bound`: `(1/(6π²)) ∫_{k₁}^K k³ g² dk ≤ N_K`.
* `partI_energy_bound_of_boost`: from the coherent-boost quadratic bound on each band `[k₁, K]`,
  minimization over `θ ∈ ℝ` and the limit `k₁ ↓ 0` yield
  `E_diff ≤ p² / (2m) · (partIBound α σ)⁻¹`.
* `h_ls_ge_of_energy_bound`: from `0 ≤ E_diff p ≤ p² / (2m) · B⁻¹`, deduce
  `ENNReal.ofReal B ≤ (limsup_{p → 0, p ≠ 0} ENNReal.ofReal (2m E_diff p / p²))⁻¹`.
-/

open Real Filter Topology intervalIntegral

namespace PauliFierzUV.PaperII.PartI

/-- Dispersion `Ω_k = k + k² / (2m)` for `k > 0` (Paper II, Section 5.1). -/
noncomputable def omegaDisp (m k : ℝ) : ℝ :=
  k + k ^ 2 / (2 * m)

/-- Resolvent amplitude bound `β(k) = √((m / (2k)) (1 + k / (2m)))` (Paper II, Lemma 5.2(ii)). -/
noncomputable def betaAmp (m k : ℝ) : ℝ :=
  Real.sqrt (m / (2 * k) * (1 + k / (2 * m)))

/-- Band overlap integral `S(k₁) = (m / (3π²)) log ((2m + K) / (2m + k₁))` (Paper II, (5.2)). -/
noncomputable def partIS (m k1 K : ℝ) : ℝ :=
  m / (3 * π ^ 2) * log ((2 * m + K) / (2 * m + k1))

/-- Uniform recoil bound `N_K = (2m² / (3π²)) (log(1 + σ) - σ/(1 + σ))` (Paper II, Section 5.4). -/
noncomputable def partIN (m K : ℝ) : ℝ :=
  2 * m ^ 2 / (3 * π ^ 2) * (log (1 + K / (2 * m)) - (K / (2 * m)) / (1 + K / (2 * m)))

/-- Uniform annihilation amplitude bound `a_K = (|e| m / (8π)) L(σ)` (Paper II, Section 5.4). -/
noncomputable def partIa (e m K : ℝ) : ℝ :=
  |e| * m / (8 * π) * Lfun (K / (2 * m))

/-- Band error factor `ρ(k₁) = (2 / (m S(k₁))) (√N_K a_K + a_K²)` (Paper II, Section 5.4). -/
noncomputable def partIRho (e m k1 K : ℝ) : ℝ :=
  2 / (m * partIS m k1 K) * (Real.sqrt (partIN m K) * partIa e m K + partIa e m K ^ 2)

lemma omegaDisp_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < omegaDisp m k := by
  unfold omegaDisp; positivity

lemma k_div_omegaDisp {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    k / omegaDisp m k = 2 * m / (2 * m + k) := by
  unfold omegaDisp
  have h1 : 0 < k + k ^ 2 / (2 * m) := by positivity
  have h2 : 0 < 2 * m + k := by linarith
  field_simp [hm.ne', hk.ne', h1.ne', h2.ne']

/-- **Paper II, Equation (5.2)**:
`(1 / (6π²)) ∫_{k₁}^K (k / Ω_k) dk = (m / (3π²)) log ((2m + K) / (2m + k₁)) = partIS m k1 K`. -/
theorem integral_S_radial {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    1 / (6 * π ^ 2) * ∫ k in k1..K, k / omegaDisp m k = partIS m k1 K := by
  have hcongr : ∫ k in k1..K, k / omegaDisp m k = ∫ k in k1..K, 2 * m / (2 * m + k) := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [Set.uIcc_of_le hK.le] at hk
    exact k_div_omegaDisp hm (lt_of_lt_of_le hk1 hk.1)
  rw [hcongr]
  have hd : ∀ k ∈ Set.uIcc k1 K,
      HasDerivAt (fun x : ℝ => 2 * m * log (2 * m + x)) (2 * m / (2 * m + k)) k := by
    intro k hk
    rw [Set.uIcc_of_le hK.le] at hk
    have hpos : 0 < 2 * m + k := by linarith [hk.1]
    have h1 : HasDerivAt (fun x : ℝ => 2 * m + x) 1 k := (hasDerivAt_id' k).const_add (2 * m)
    have h2 := (h1.log hpos.ne').const_mul (2 * m)
    convert h2 using 1
    field_simp [hpos.ne']
  have hcont : IntervalIntegrable (fun k : ℝ => 2 * m / (2 * m + k)) MeasureTheory.volume k1 K := by
    apply ContinuousOn.intervalIntegrable
    intro k hk
    rw [Set.uIcc_of_le hK.le] at hk
    have hpos : 2 * m + k ≠ 0 := by linarith [hk.1]
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) hpos).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
  have h2mK : 0 < 2 * m + K := by linarith
  have h2mk1 : 0 < 2 * m + k1 := by linarith
  have hlog : log (2 * m + K) - log (2 * m + k1) = log ((2 * m + K) / (2 * m + k1)) :=
    (Real.log_div h2mK.ne' h2mk1.ne').symm
  unfold partIS
  rw [← mul_sub, hlog]
  ring

/-- **Paper II, Appendix C identity**: `k² / Ω_k · β(k) = m √(k / (2m + k))`. -/
lemma k_sq_div_omega_mul_beta {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    k ^ 2 / omegaDisp m k * betaAmp m k = m * √(k / (2 * m + k)) := by
  have h1 : k ^ 2 / omegaDisp m k = 2 * m * k / (2 * m + k) := by
    have := k_div_omegaDisp hm hk
    calc
      k ^ 2 / omegaDisp m k = k * (k / omegaDisp m k) := by ring
      _ = k * (2 * m / (2 * m + k)) := by rw [this]
      _ = 2 * m * k / (2 * m + k) := by ring
  rw [h1]
  unfold betaAmp
  have h2mk : 0 < 2 * m + k := by linarith
  have harg : m / (2 * k) * (1 + k / (2 * m)) = (2 * m + k) / (4 * k) := by
    field_simp [hm.ne', hk.ne']
    ring
  rw [harg]
  have hposL : 0 ≤ 2 * m * k / (2 * m + k) * √((2 * m + k) / (4 * k)) := by positivity
  have hposR : 0 ≤ m * √(k / (2 * m + k)) := by positivity
  have hsq : (2 * m * k / (2 * m + k) * √((2 * m + k) / (4 * k))) ^ 2 =
      (m * √(k / (2 * m + k))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hm.ne', hk.ne', h2mk.ne']
    ring
  nlinarith

/-- **Paper II, Appendix C bound**: `(|e|/(16πm)) ∫_{k₁}^K k²/Ω_k · β(k) dk ≤ a_K`. -/
theorem integral_amplitude_bound {e m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    |e| / (16 * π * m) * ∫ k in k1..K, k ^ 2 / omegaDisp m k * betaAmp m k ≤ partIa e m K := by
  have hcongr : ∫ k in k1..K, k ^ 2 / omegaDisp m k * betaAmp m k =
      ∫ k in k1..K, m * √(k / (2 * m + k)) := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [Set.uIcc_of_le hK.le] at hk
    exact k_sq_div_omega_mul_beta hm (lt_of_lt_of_le hk1 hk.1)
  rw [hcongr]
  have hint_fn : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun k : ℝ => m * √(k / (2 * m + k))) MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro k hk
    rw [Set.uIcc_of_le hab] at hk
    have hpos : 2 * m + k ≠ 0 := by linarith [hk.1]
    exact (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_id.div (continuousAt_const.add continuousAt_id) hpos))).continuousWithinAt
  have hle : ∫ k in k1..K, m * √(k / (2 * m + k)) ≤ ∫ k in (0 : ℝ)..K, m * √(k / (2 * m + k)) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn 0 k1 le_rfl hk1.le) (hint_fn k1 K hk1.le hK.le)
    have hnn : 0 ≤ ∫ k in (0 : ℝ)..k1, m * √(k / (2 * m + k)) :=
      intervalIntegral.integral_nonneg hk1.le fun k _ => by positivity
    linarith
  rw [integral_amplitude hm (hk1.trans hK)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ |e| / (16 * π * m) by positivity)
  have hrew : |e| / (16 * π * m) * (2 * m ^ 2 * Lfun (K / (2 * m))) = partIa e m K := by
    unfold partIa
    field_simp [hm.ne', Real.pi_pos.ne']
    ring
  linarith

/-- **Paper II, Appendix C identity**: `k³ / Ω_k² = 4 m² k / (2m + k)²`. -/
lemma k_cube_div_omega_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    k ^ 3 / (omegaDisp m k) ^ 2 = 4 * m ^ 2 * k / (2 * m + k) ^ 2 := by
  have h := k_div_omegaDisp hm hk
  calc
    k ^ 3 / (omegaDisp m k) ^ 2 = k * (k / omegaDisp m k) ^ 2 := by ring
    _ = k * (2 * m / (2 * m + k)) ^ 2 := by rw [h]
    _ = 4 * m ^ 2 * k / (2 * m + k) ^ 2 := by rw [div_pow]; ring

/-- **Paper II, Appendix C bound**: `(1/(6π²)) ∫_{k₁}^K k³ / Ω_k² dk ≤ N_K`. -/
theorem integral_recoil_bound {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    1 / (6 * π ^ 2) * ∫ k in k1..K, k ^ 3 / (omegaDisp m k) ^ 2 ≤ partIN m K := by
  have hcongr : ∫ k in k1..K, k ^ 3 / (omegaDisp m k) ^ 2 =
      ∫ k in k1..K, 4 * m ^ 2 * k / (2 * m + k) ^ 2 := by
    refine intervalIntegral.integral_congr fun k hk => ?_
    rw [Set.uIcc_of_le hK.le] at hk
    exact k_cube_div_omega_sq hm (lt_of_lt_of_le hk1 hk.1)
  rw [hcongr]
  have hint_fn : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun k : ℝ => 4 * m ^ 2 * k / (2 * m + k) ^ 2) MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro k hk
    rw [Set.uIcc_of_le hab] at hk
    have hpos : (2 * m + k) ^ 2 ≠ 0 := by
      have : 0 < 2 * m + k := by linarith [hk.1]
      positivity
    exact ((continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.add continuousAt_id).pow 2) hpos).continuousWithinAt
  have hle : ∫ k in k1..K, 4 * m ^ 2 * k / (2 * m + k) ^ 2 ≤
      ∫ k in (0 : ℝ)..K, 4 * m ^ 2 * k / (2 * m + k) ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn 0 k1 le_rfl hk1.le) (hint_fn k1 K hk1.le hK.le)
    have hnn : 0 ≤ ∫ k in (0 : ℝ)..k1, 4 * m ^ 2 * k / (2 * m + k) ^ 2 :=
      intervalIntegral.integral_nonneg hk1.le fun k hk => by
        have hk0 : 0 ≤ k := hk.1
        positivity
    linarith
  rw [integral_recoil hm (hk1.trans hK)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (6 * π ^ 2) by positivity)
  have hrew : 1 / (6 * π ^ 2) *
      (4 * m ^ 2 * (log (1 + K / (2 * m)) - K / (2 * m) / (1 + K / (2 * m)))) = partIN m K := by
    unfold partIN; ring
  linarith

/-! ### Exact trial-state minimization and `k₁ ↓ 0` limit (Paper II, Section 5.4) -/

lemma partIS_pos {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    0 < partIS m k1 K := by
  unfold partIS
  have h1 : 1 < (2 * m + K) / (2 * m + k1) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hlog : 0 < log ((2 * m + K) / (2 * m + k1)) := Real.log_pos h1
  positivity

lemma partIN_nonneg {m K : ℝ} (hm : 0 < m) (hK : 0 < K) : 0 ≤ partIN m K := by
  unfold partIN
  set σ : ℝ := K / (2 * m)
  have hσ : 0 < σ := div_pos hK (by positivity)
  have hlog : σ / (1 + σ) ≤ log (1 + σ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + σ)⁻¹ by positivity)
    rw [Real.log_inv] at h1
    have h2 : (1 + σ)⁻¹ - 1 = -(σ / (1 + σ)) := by field_simp [(by linarith : 1 + σ ≠ 0)]; ring
    linarith
  have hsub : 0 ≤ log (1 + σ) - σ / (1 + σ) := sub_nonneg.2 hlog
  positivity

lemma partIa_nonneg {e m K : ℝ} (hm : 0 < m) (hK : 0 < K) : 0 ≤ partIa e m K := by
  unfold partIa
  have hL : 0 ≤ Lfun (K / (2 * m)) := by
    rw [← integral_Lfun (div_pos hK (by positivity))]
    exact intervalIntegral.integral_nonneg (div_pos hK (by positivity)).le fun _ _ =>
      Real.sqrt_nonneg _
  positivity

lemma partIRho_nonneg {e m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1) (hK : k1 < K) :
    0 ≤ partIRho e m k1 K := by
  unfold partIRho
  have hS := partIS_pos hm hk1 hK
  have ha := partIa_nonneg (e := e) hm (hk1.trans hK)
  positivity

/-- Minimization of the coherent-boost quadratic bound over `θ ∈ ℝ`:
taking `θ = p e S / (m Q)` gives `E_diff ≤ p²/(2m) · (1 - 2 e² S² / (m Q))`. -/
theorem partI_quad_min {m e S Q p E_diff : ℝ} (hm : 0 < m) (hQ : 0 < Q)
    (hupper : ∀ θ : ℝ, E_diff ≤ p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ ^ 2 * Q) :
    E_diff ≤ p ^ 2 / (2 * m) * (1 - 2 * e ^ 2 * S ^ 2 / (m * Q)) := by
  have h := hupper (p * e * S / (m * Q))
  have hval : p ^ 2 / (2 * m) - 2 * (p * e * S / (m * Q)) * p * e * S / m +
      (p * e * S / (m * Q)) ^ 2 * Q =
      p ^ 2 / (2 * m) * (1 - 2 * e ^ 2 * S ^ 2 / (m * Q)) := by
    field_simp [hm.ne', hQ.ne']
    ring
  linarith

/-- Algebraic identity: `1 - 2x / (1 + 2x + ρ) = (1 + 2x / (1 + ρ))⁻¹` for `x, ρ ≥ 0`. -/
lemma partI_frac_identity {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) :
    1 - 2 * x / (1 + 2 * x + ρ) = (1 + 2 * x / (1 + ρ))⁻¹ := by
  have h1 : 0 < 1 + ρ := by linarith
  have h2 : 0 < 1 + 2 * x + ρ := by linarith
  field_simp [h1.ne', h2.ne']
  ring

/-- Limit `S(k₁) → (m / (3π²)) log (1 + K / (2m))` as `k₁ → 0⁺`. -/
lemma tendsto_partIS {m K : ℝ} (hm : 0 < m) (hK : 0 < K) :
    Tendsto (fun k1 : ℝ => partIS m k1 K) (𝓝[>] 0)
      (𝓝 (m / (3 * π ^ 2) * log (1 + K / (2 * m)))) := by
  unfold partIS
  have hlim_arg : (2 * m + K) / (2 * m + 0) = 1 + K / (2 * m) := by
    rw [add_zero]
    field_simp [hm.ne']
  have harg : Tendsto (fun k1 : ℝ => (2 * m + K) / (2 * m + k1)) (𝓝 0)
      (𝓝 (1 + K / (2 * m))) := by
    rw [← hlim_arg]
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by linarith : (2 * m + 0 : ℝ) ≠ 0)).tendsto
  have hlog : Tendsto (fun k1 : ℝ => log ((2 * m + K) / (2 * m + k1))) (𝓝 0)
      (𝓝 (log (1 + K / (2 * m)))) :=
    (Real.continuousAt_log (by positivity : (1 + K / (2 * m) : ℝ) ≠ 0)).tendsto.comp harg
  exact (hlog.const_mul (m / (3 * π ^ 2))).mono_left nhdsWithin_le_nhds

/-- Limit of `ρ(k₁)` as `k₁ → 0⁺`: `ρ(k₁) → ρ_K(α, σ)` with `α = e²/(4π)` and `σ = K/(2m)`. -/
lemma tendsto_partIRho {e m K : ℝ} (hm : 0 < m) (hK : 0 < K) :
    Tendsto (fun k1 : ℝ => partIRho e m k1 K) (𝓝[>] 0)
      (𝓝 (ρK (e ^ 2 / (4 * π)) (K / (2 * m)))) := by
  set α : ℝ := e ^ 2 / (4 * π)
  set σ : ℝ := K / (2 * m)
  have hσ : 0 < σ := div_pos hK (by positivity)
  have hS0_pos : 0 < m / (3 * π ^ 2) * log (1 + σ) := by
    have : 0 < log (1 + σ) := Real.log_pos (by linarith)
    positivity
  have hS := tendsto_partIS hm hK
  have hlim : Tendsto (fun k1 : ℝ => partIRho e m k1 K) (𝓝[>] 0)
      (𝓝 (2 / (m * (m / (3 * π ^ 2) * log (1 + σ))) *
        (Real.sqrt (partIN m K) * partIa e m K + partIa e m K ^ 2))) := by
    unfold partIRho
    have hden : Tendsto (fun k1 : ℝ => m * partIS m k1 K) (𝓝[>] 0)
        (𝓝 (m * (m / (3 * π ^ 2) * log (1 + σ)))) := hS.const_mul m
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden (mul_pos hm hS0_pos).ne'
    exact hdiv.mul tendsto_const_nhds
  have hval : 2 / (m * (m / (3 * π ^ 2) * log (1 + σ))) *
      (Real.sqrt (partIN m K) * partIa e m K + partIa e m K ^ 2) = ρK α σ := by
    have hmS : m * (m / (3 * π ^ 2) * log (1 + σ)) = m ^ 2 / (3 * π ^ 2) * log (1 + σ) := by ring
    have he : e ^ 2 = 4 * π * α := by simp only [α]; field_simp [Real.pi_pos.ne']
    have ht_eq : partIa e m K ^ 2 / (m ^ 2 / (3 * π ^ 2) * log (1 + σ)) = tK α σ := by
      have h1 := tK_from_amplitude hm hσ he
      have h2 : |e| / (16 * π * m) * (2 * m ^ 2 * Lfun σ) = partIa e m K := by
        unfold partIa
        change |e| / (16 * π * m) * (2 * m ^ 2 * Lfun σ) = |e| * m / (8 * π) * Lfun σ
        have hcoef : |e| / (16 * π * m) * (2 * m ^ 2) = |e| * m / (8 * π) := by
          field_simp [hm.ne', Real.pi_pos.ne']
          ring
        rw [← mul_assoc, hcoef]
      rwa [h2] at h1
    have hq_eq : partIN m K / (m ^ 2 / (3 * π ^ 2) * log (1 + σ)) = qK σ := by
      have h1 := qK_from_recoil hm hσ
      have h2 : 1 / (6 * π ^ 2) * (4 * m ^ 2 * (log (1 + σ) - σ / (1 + σ))) = partIN m K := by
        unfold partIN; ring
      rwa [h2] at h1
    have hD_pos : 0 < m ^ 2 / (3 * π ^ 2) * log (1 + σ) := by
      have : 0 < log (1 + σ) := Real.log_pos (by linarith)
      positivity
    have hN_nn : 0 ≤ partIN m K := partIN_nonneg hm hK
    have ha_nn : 0 ≤ partIa e m K := partIa_nonneg hm hK
    have hsqrt_eq : Real.sqrt (partIN m K) * partIa e m K / (m ^ 2 / (3 * π ^ 2) * log (1 + σ)) =
        Real.sqrt (qK σ * tK α σ) := by
      rw [← hq_eq, ← ht_eq, Real.sqrt_mul (div_nonneg hN_nn hD_pos.le),
        Real.sqrt_div hN_nn, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha_nn]
      have hsqD : Real.sqrt (m ^ 2 / (3 * π ^ 2) * log (1 + σ)) *
          Real.sqrt (m ^ 2 / (3 * π ^ 2) * log (1 + σ)) = m ^ 2 / (3 * π ^ 2) * log (1 + σ) :=
        Real.mul_self_sqrt hD_pos.le
      rw [div_mul_div_comm, hsqD]
    rw [hmS]
    unfold ρK
    calc
      2 / (m ^ 2 / (3 * π ^ 2) * log (1 + σ)) *
          (Real.sqrt (partIN m K) * partIa e m K + partIa e m K ^ 2)
          = 2 * (Real.sqrt (partIN m K) * partIa e m K / (m ^ 2 / (3 * π ^ 2) * log (1 + σ))) +
            2 * (partIa e m K ^ 2 / (m ^ 2 / (3 * π ^ 2) * log (1 + σ))) := by ring
      _ = 2 * Real.sqrt (qK σ * tK α σ) + 2 * tK α σ := by rw [hsqrt_eq, ht_eq]
  rwa [hval] at hlim

/-- **Paper II, Section 5.4 assembly**:
if for every `0 < k₁ < K` there is `0 < Q ≤ S(k₁) (1 + 2 x(k₁) + ρ(k₁))` satisfying the
coherent-boost quadratic bound `∀ θ, E_diff ≤ p²/(2m) - 2 θ p e S(k₁) / m + θ² Q`, then
`E_diff ≤ p² / (2m) · (partIBound (e²/(4π)) (K/(2m)))⁻¹`. -/
theorem partI_energy_bound_of_boost {m e K p E_diff : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hboost : ∀ k1 : ℝ, 0 < k1 → k1 < K →
      ∃ Q : ℝ, 0 < Q ∧
        Q ≤ partIS m k1 K * (1 + 2 * (e ^ 2 * partIS m k1 K / m) + partIRho e m k1 K) ∧
        ∀ θ : ℝ, E_diff ≤ p ^ 2 / (2 * m) - 2 * θ * p * e * partIS m k1 K / m + θ ^ 2 * Q) :
    E_diff ≤ p ^ 2 / (2 * m) * (partIBound (e ^ 2 / (4 * π)) (K / (2 * m)))⁻¹ := by
  set α : ℝ := e ^ 2 / (4 * π)
  set σ : ℝ := K / (2 * m)
  have hσ : 0 < σ := div_pos hK (by positivity)
  have hα : 0 ≤ α := by positivity
  -- Show `E_diff ≤ p²/(2m) * (1 + 2 x(k1) / (1 + ρ(k1)))⁻¹` for every `k1 ∈ (0, K)`
  have hev : ∀ᶠ k1 in 𝓝[>] (0 : ℝ),
      E_diff ≤ p ^ 2 / (2 * m) *
        (1 + 2 * (e ^ 2 * partIS m k1 K / m) / (1 + partIRho e m k1 K))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hK)] with k1 hk1 hk1K
    obtain ⟨Q, hQpos, hQle, hup⟩ := hboost k1 hk1 hk1K
    have hmin := partI_quad_min hm hQpos hup
    have hSpos := partIS_pos hm hk1 hk1K
    set x1 : ℝ := e ^ 2 * partIS m k1 K / m
    have hx1 : 0 ≤ x1 := by positivity
    have hρ1 : 0 ≤ partIRho e m k1 K := partIRho_nonneg hm hk1 hk1K
    have hden_pos : 0 < 1 + 2 * x1 + partIRho e m k1 K := by linarith
    have hfrac_le : 2 * x1 / (1 + 2 * x1 + partIRho e m k1 K) ≤
        2 * e ^ 2 * partIS m k1 K ^ 2 / (m * Q) := by
      have hrew : 2 * e ^ 2 * partIS m k1 K ^ 2 / (m * Q) =
          2 * x1 * partIS m k1 K / Q := by
        simp only [x1]; field_simp [hm.ne', hQpos.ne']
      rw [hrew, div_le_div_iff₀ hden_pos hQpos]
      have hmul := mul_le_mul_of_nonneg_left hQle (show 0 ≤ 2 * x1 by positivity)
      linarith
    have h1m : 1 - 2 * e ^ 2 * partIS m k1 K ^ 2 / (m * Q) ≤
        (1 + 2 * x1 / (1 + partIRho e m k1 K))⁻¹ := by
      rw [← partI_frac_identity hx1 hρ1]
      linarith
    calc
      E_diff ≤ p ^ 2 / (2 * m) * (1 - 2 * e ^ 2 * partIS m k1 K ^ 2 / (m * Q)) := hmin
      _ ≤ p ^ 2 / (2 * m) * (1 + 2 * x1 / (1 + partIRho e m k1 K))⁻¹ :=
          mul_le_mul_of_nonneg_left h1m (by positivity)
  -- Pass to the limit `k1 → 0⁺`
  have htend_x : Tendsto (fun k1 : ℝ => e ^ 2 * partIS m k1 K / m) (𝓝[>] 0) (𝓝 (xK α σ)) := by
    have h1 := ((tendsto_partIS hm hK).const_mul (e ^ 2)).div_const m
    have hval : e ^ 2 * (m / (3 * π ^ 2) * log (1 + σ)) / m = xK α σ := by
      unfold xK
      simp only [α]
      field_simp [hm.ne', Real.pi_pos.ne']
    rwa [hval] at h1
  have htend_ρ := tendsto_partIRho (e := e) hm hK
  have h1ρ_ne : (1 + ρK α σ : ℝ) ≠ 0 := by
    have := ρK_nonneg hα hσ; linarith
  have hpb_ne : partIBound α σ ≠ 0 := by
    have hρ := ρK_nonneg hα hσ
    have hx : 0 ≤ xK α σ := by
      unfold xK
      have : 0 < log (1 + σ) := Real.log_pos (by linarith)
      positivity
    unfold partIBound
    positivity
  have htend_rhs : Tendsto
      (fun k1 : ℝ => p ^ 2 / (2 * m) *
        (1 + 2 * (e ^ 2 * partIS m k1 K / m) / (1 + partIRho e m k1 K))⁻¹)
      (𝓝[>] 0)
      (𝓝 (p ^ 2 / (2 * m) * (partIBound α σ)⁻¹)) := by
    have hnum : Tendsto (fun k1 : ℝ => 2 * (e ^ 2 * partIS m k1 K / m)) (𝓝[>] 0)
        (𝓝 (2 * xK α σ)) := htend_x.const_mul 2
    have hden : Tendsto (fun k1 : ℝ => 1 + partIRho e m k1 K) (𝓝[>] 0)
        (𝓝 (1 + ρK α σ)) := tendsto_const_nhds.add htend_ρ
    have hfrac := hnum.div hden h1ρ_ne
    have hpb : Tendsto (fun k1 : ℝ => 1 + 2 * (e ^ 2 * partIS m k1 K / m) / (1 + partIRho e m k1 K))
        (𝓝[>] 0) (𝓝 (partIBound α σ)) := by
      unfold partIBound
      exact tendsto_const_nhds.add hfrac
    exact (hpb.inv₀ hpb_ne).const_mul (p ^ 2 / (2 * m))
  exact ge_of_tendsto htend_rhs hev

/-- Passage from a quadratic energy-momentum upper bound to an `ENNReal` effective-mass
ratio lower bound (Paper II, Theorem 3.1, "hence `h ≥ B`"). -/
theorem h_ls_ge_of_energy_bound {m B : ℝ} (hm : 0 < m) (hB : 0 < B) {E_diff : ℝ → ℝ}
    (hupper : ∀ p : ℝ, p ≠ 0 → E_diff p ≤ p ^ 2 / (2 * m) * B⁻¹) :
    ENNReal.ofReal B ≤
      (Filter.limsup (fun p : ℝ => ENNReal.ofReal (2 * m * E_diff p / p ^ 2)) (𝓝[≠] 0))⁻¹ := by
  have hev : ∀ᶠ p in 𝓝[≠] (0 : ℝ),
      ENNReal.ofReal (2 * m * E_diff p / p ^ 2) ≤ (ENNReal.ofReal B)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : p ≠ 0 := hp
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp0
    have h1 : 2 * m * E_diff p / p ^ 2 ≤ B⁻¹ := by
      rw [div_le_iff₀ hp2]
      have hup := hupper p hp0
      have hmul := mul_le_mul_of_nonneg_left hup (show 0 ≤ 2 * m by positivity)
      have hrew : 2 * m * (p ^ 2 / (2 * m) * B⁻¹) = B⁻¹ * p ^ 2 := by
        field_simp [hm.ne']
      linarith
    rw [← ENNReal.ofReal_inv_of_pos hB]
    exact ENNReal.ofReal_le_ofReal h1
  have hlim : Filter.limsup (fun p : ℝ => ENNReal.ofReal (2 * m * E_diff p / p ^ 2)) (𝓝[≠] 0) ≤
      (ENNReal.ofReal B)⁻¹ :=
    Filter.limsup_le_of_le (by isBoundedDefault) hev
  have hinv := ENNReal.inv_le_inv.2 hlim
  rwa [inv_inv] at hinv

end PauliFierzUV.PaperII.PartI
