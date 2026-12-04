import PauliFierzUV.Foundations.Analysis.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Shifted Legendre Polynomials, Reproducing Kernel `(N_∞)`, and Direct `L²` Markov Inequality `(M_2)`

Using Mathlib's `Polynomial.shiftedLegendre` (with Rodrigues' formula
`factorial_mul_shiftedLegendre_eq`), we prove:
1. Sturm–Liouville ODE `X(1 - X) L_n'' + (1 - 2X) L_n' + n(n+1) L_n = 0`.
2. Uniform bound `|L_n(t)| ≤ 1` for all `t ∈ [0, 1]` via monotonicity of
   `G(t) = L_n(t)² + t(1 - t)/(n(n+1)) * L_n'(t)²`.
3. Orthogonality `∫₀¹ L_m(t) L_n(t) dt = δ_{mn} / (2n + 1)`.
4. Exact derivative expansion `L_n' = ∑_{j < n} (2j + 1) ((-1)^{n+j} - 1) L_j`.
5. 1D and `d`-dimensional cube reproducing-kernel bound `(N_∞)`:
   `|P(x)|² ≤ ((n + 1)^{2d} / |Q|) ∫_Q |P|²` (for `d = 3`, `‖P‖_∞ ≤ (n + 1)³ s^{-3/2} ‖P‖₂`).
6. Direct 1D and `d`-dimensional cube `L²` Markov inequality `(M_2)`:
   `‖P'‖_{L²(a,b)}² ≤ (n(n+1)²(n+2) / (b-a)²) ‖P‖_{L²(a,b)}² ≤ (2 n²(n+1)/(b-a))² ‖P‖_{L²(a,b)}²`,
   and on a 3D cube of side `s > 0`:
   `∑ i : Fin 3, ∫_Q |∂_i P|² ≤ (2√3 n²(n+1) / s)² ∫_Q |P|²`.
-/

open MeasureTheory Polynomial Set Finset
open scoped Polynomial Interval

namespace PauliFierzUV.Foundations.Analysis.Polynomials

private lemma map_iterate_derivative {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : R[X]) :
    ∀ n : ℕ, (derivative^[n] p).map f = derivative^[n] (p.map f)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← Polynomial.derivative_map, map_iterate_derivative f p n]

private lemma poly_continuous (p : ℝ[X]) : Continuous (fun t : ℝ => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]
    exact continuous_const.mul (continuous_id.pow n)

private lemma mvPoly_continuous_eval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp_rw [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply j)

private lemma iterate_derivative_of_natDegree_le :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n →
      derivative^[n] p = Polynomial.C ((n.factorial : ℝ) * p.coeff n)
  | 0, p, hp => by
    have h0 : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    conv_lhs => rw [h0]
    simp
  | m + 1, p, hp => by
    rw [Function.iterate_succ_apply]
    have hd : (derivative p).natDegree ≤ m := by
      have := Polynomial.natDegree_derivative_le p
      omega
    rw [iterate_derivative_of_natDegree_le m (derivative p) hd, Polynomial.coeff_derivative,
      Nat.factorial_succ]
    congr 1
    push_cast
    ring

/-- Real shifted Legendre polynomial `L_n ∈ ℝ[X]` on `[0, 1]`. -/
noncomputable def shiftedLegendreR (n : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

/-- Rodrigues generating polynomial `u_n(X) = X^n (1 - X)^n ∈ ℝ[X]`. -/
noncomputable def rodriguesBase (n : ℕ) : ℝ[X] :=
  (X : ℝ[X]) ^ n * (1 - X) ^ n

lemma shiftedLegendreR_rodrigues (n : ℕ) :
    (n.factorial : ℝ[X]) * shiftedLegendreR n =
      derivative^[n] (rodriguesBase n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative] at h
  simpa [shiftedLegendreR, rodriguesBase, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] using h

@[simp]
lemma natDegree_shiftedLegendreR (n : ℕ) : (shiftedLegendreR n).natDegree = n := by
  rw [shiftedLegendreR]
  have h := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℝ)
    Int.cast_injective (p := Polynomial.shiftedLegendre n)
  rw [h, Polynomial.natDegree_shiftedLegendre]

lemma coeff_shiftedLegendreR (n k : ℕ) :
    (shiftedLegendreR n).coeff k =
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose n : ℝ) := by
  rw [shiftedLegendreR, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp

lemma leadingCoeff_shiftedLegendreR (n : ℕ) :
    (shiftedLegendreR n).leadingCoeff = (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_shiftedLegendreR, coeff_shiftedLegendreR]
  simp [two_mul]

@[simp]
lemma eval_zero_shiftedLegendreR (n : ℕ) : (shiftedLegendreR n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_shiftedLegendreR]
  simp

@[simp]
lemma eval_one_shiftedLegendreR (n : ℕ) : (shiftedLegendreR n).eval 1 = (-1 : ℝ) ^ n := by
  have h := Polynomial.shiftedLegendre_eval_symm n (R := ℝ) (0 : ℝ)
  have h0 : Polynomial.aeval (0 : ℝ) (Polynomial.shiftedLegendre n) = (shiftedLegendreR n).eval 0 := by
    simp [shiftedLegendreR, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have h1 : Polynomial.aeval (1 : ℝ) (Polynomial.shiftedLegendre n) = (shiftedLegendreR n).eval 1 := by
    simp [shiftedLegendreR, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [sub_zero, h0, h1, eval_zero_shiftedLegendreR] at h
  have hmul := congrArg (fun z : ℝ => (-1 : ℝ) ^ n * z) h
  simpa [← mul_assoc, ← mul_pow] using hmul.symm

lemma shiftedLegendreR_zero : shiftedLegendreR 0 = 1 := by
  ext k
  rw [coeff_shiftedLegendreR]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_one, Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]

/-! ### Step 1: Sturm–Liouville ODE and `|L_n(t)| ≤ 1` on `[0, 1]` -/

lemma rodriguesBase_firstOrder_ode (n : ℕ) :
    (X : ℝ[X]) * (1 - X) * derivative (rodriguesBase n) =
      (n : ℝ[X]) * (1 - 2 * X) * rodriguesBase n := by
  cases n with
  | zero => simp [rodriguesBase]
  | succ m =>
    have hd : derivative (rodriguesBase (m + 1)) =
        ((m + 1 : ℕ) : ℝ[X]) * X ^ m * (1 - X) ^ (m + 1) -
        ((m + 1 : ℕ) : ℝ[X]) * X ^ (m + 1) * (1 - X) ^ m := by
      unfold rodriguesBase
      rw [derivative_mul, derivative_pow, derivative_pow, derivative_X, derivative_sub,
        derivative_one, derivative_X]
      simp only [Nat.add_sub_cancel, mul_one, sub_eq_add_neg, Polynomial.C_eq_natCast]
      ring
    rw [hd]
    unfold rodriguesBase
    push_cast
    ring

/-- Sturm–Liouville differential equation for shifted Legendre polynomials:
`X(1 - X) L_n'' + (1 - 2X) L_n' + n(n+1) L_n = 0`. -/
theorem shiftedLegendreR_ode (n : ℕ) :
    (X : ℝ[X]) * (1 - X) * derivative (derivative (shiftedLegendreR n)) +
      (1 - 2 * X) * derivative (shiftedLegendreR n) +
      ((n * (n + 1) : ℕ) : ℝ[X]) * shiftedLegendreR n = 0 := by
  have h0 := congrArg (derivative^[n + 1]) (rodriguesBase_firstOrder_ode n)
  let p2 : ℝ[X] := X * (1 - X)
  let p1 : ℝ[X] := (n : ℝ[X]) * (1 - 2 * X)
  have hp2_1 : derivative p2 = 1 - 2 * X := by
    simp only [p2, derivative_mul, derivative_X, derivative_sub, derivative_one]
    ring
  have hp2_2 : derivative^[2] p2 = -2 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      hp2_1, derivative_sub, derivative_one, derivative_mul, derivative_ofNat, zero_mul,
      zero_add, derivative_X, mul_one]
    ring
  have hp2_ge3 : ∀ k, 3 ≤ k → derivative^[k] p2 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 3 m, Function.iterate_add_apply]
    have h3 : derivative^[3] p2 = 0 := by
      change derivative (derivative^[2] p2) = 0
      rw [hp2_2]; simp
    rw [h3]
    clear hp2_1 hp2_2 hk
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hp1_1 : derivative p1 = -2 * (n : ℝ[X]) := by
    simp only [p1, derivative_mul, derivative_natCast, zero_mul, zero_add, derivative_sub,
      derivative_one, derivative_X, derivative_ofNat, mul_one]
    ring
  have hp1_ge2 : ∀ k, 2 ≤ k → derivative^[k] p1 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 2 m, Function.iterate_add_apply]
    have h2 : derivative^[2] p1 = 0 := by
      change derivative (derivative p1) = 0
      rw [hp1_1]; simp
    rw [h2]
    clear hp1_1 hk
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hLHS : derivative^[n + 1] (p2 * derivative (rodriguesBase n)) =
      p2 * derivative^[n + 2] (rodriguesBase n) +
      ((n + 1 : ℕ) : ℝ[X]) * (1 - 2 * X) * derivative^[n + 1] (rodriguesBase n) -
      ((n * (n + 1) : ℕ) : ℝ[X]) * derivative^[n] (rodriguesBase n) := by
    rw [mul_comm p2, Polynomial.iterate_derivative_mul]
    simp_rw [nsmul_eq_mul]
    cases n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
        Function.iterate_zero, Function.iterate_one, id_eq, Nat.cast_one, one_mul,
        hp2_1, Nat.cast_zero, zero_mul, sub_zero, p2]
      have h2 : derivative^[2] (rodriguesBase 0) = derivative (derivative (rodriguesBase 0)) := rfl
      rw [h2]; ring
    | succ m =>
      have hsum : ∀ k ∈ Finset.range (m + 1 + 1 + 1), k ∉ ({0, 1, 2} : Finset ℕ) →
          ((m + 1 + 1).choose k : ℝ[X]) *
            (derivative^[m + 1 + 1 - k] (derivative (rodriguesBase (m + 1))) * derivative^[k] p2) = 0 := by
        intro k _ hk
        have hk3 : 3 ≤ k := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          omega
        rw [hp2_ge3 k hk3, mul_zero, mul_zero]
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (m + 1 + 1 + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub hsum,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Function.iterate_zero,
        Function.iterate_one, id_eq, hp2_1, hp2_2, Nat.sub_zero, Nat.add_sub_cancel]
      have hch2 : ((m + 2).choose 2 : ℝ[X]) * (-2) = -(((m + 1) * (m + 2) : ℕ) : ℝ[X]) := by
        have hnat : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ (m + 2) * (m + 1) := by
            rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
            · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
          have := Nat.mul_div_cancel' hdvd
          have hsub1 : m + 2 - 1 = m + 1 := rfl
          rw [hsub1]
          linarith [mul_comm (m + 2) (m + 1)]
        have hc : (2 : ℝ[X]) * ((m + 2).choose 2 : ℝ[X]) = (((m + 1) * (m + 2) : ℕ) : ℝ[X]) := by
          exact_mod_cast hnat
        calc ((m + 2).choose 2 : ℝ[X]) * (-2)
            = -((2 : ℝ[X]) * ((m + 2).choose 2 : ℝ[X])) := by ring
          _ = -(((m + 1) * (m + 2) : ℕ) : ℝ[X]) := by rw [hc]
      have hd_shift : ∀ k, derivative^[k] (derivative (rodriguesBase (m + 1))) =
          derivative^[k + 1] (rodriguesBase (m + 1)) := fun k => by
        rw [← Function.iterate_succ_apply]
      simp only [hd_shift]
      have hsub2 : m + 1 + 1 - 2 + 1 = m + 1 := by omega
      rw [hsub2]
      push_cast
      have hch2' : ((m + 2).choose 2 : ℝ[X]) * (-2) = -(((m + 1 : ℕ) : ℝ[X]) * ((m + 2 : ℕ) : ℝ[X])) := by
        simpa [Nat.cast_mul] using hch2
      push_cast at hch2'
      have h1 : (m + 1 + 1).choose 2 = (m + 2).choose 2 := rfl
      rw [h1]
      linear_combination (derivative^[m + 1] (rodriguesBase (m + 1))) * hch2'
  have hRHS : derivative^[n + 1] (p1 * rodriguesBase n) =
      p1 * derivative^[n + 1] (rodriguesBase n) -
      2 * ((n * (n + 1) : ℕ) : ℝ[X]) * derivative^[n] (rodriguesBase n) := by
    rw [mul_comm p1, Polynomial.iterate_derivative_mul]
    simp_rw [nsmul_eq_mul]
    have hsum : ∀ k ∈ Finset.range (n + 1 + 1), k ∉ ({0, 1} : Finset ℕ) →
        ((n + 1).choose k : ℝ[X]) *
          (derivative^[n + 1 - k] (rodriguesBase n) * derivative^[k] p1) = 0 := by
      intro k _ hk
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        omega
      rw [hp1_ge2 k hk2, mul_zero, mul_zero]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub hsum]
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, Nat.choose_zero_right, Nat.choose_one_right, Function.iterate_zero,
      Function.iterate_one, id_eq, hp1_1, Nat.sub_zero, Nat.add_sub_cancel]
    push_cast
    ring
  have hcomb : p2 * derivative^[n + 2] (rodriguesBase n) +
      (1 - 2 * X) * derivative^[n + 1] (rodriguesBase n) +
      ((n * (n + 1) : ℕ) : ℝ[X]) * derivative^[n] (rodriguesBase n) = 0 := by
    have heq : derivative^[n + 1] (p2 * derivative (rodriguesBase n)) =
        derivative^[n + 1] (p1 * rodriguesBase n) := h0
    rw [hLHS, hRHS] at heq
    have hp1_eq : p1 = (n : ℝ[X]) * (1 - 2 * X) := rfl
    rw [hp1_eq] at heq
    push_cast at heq ⊢
    linear_combination heq
  have hr0 := shiftedLegendreR_rodrigues n
  have hr1 : (n.factorial : ℝ[X]) * derivative (shiftedLegendreR n) =
      derivative^[n + 1] (rodriguesBase n) := by
    rw [Function.iterate_succ_apply', ← hr0, derivative_mul, derivative_natCast, zero_mul, zero_add]
  have hr2 : (n.factorial : ℝ[X]) * derivative (derivative (shiftedLegendreR n)) =
      derivative^[n + 2] (rodriguesBase n) := by
    rw [Function.iterate_succ_apply', ← hr1, derivative_mul, derivative_natCast, zero_mul, zero_add]
  rw [← hr0, ← hr1, ← hr2] at hcomb
  have hfac : (n.factorial : ℝ[X]) *
      (p2 * derivative (derivative (shiftedLegendreR n)) +
       (1 - 2 * X) * derivative (shiftedLegendreR n) +
       ((n * (n + 1) : ℕ) : ℝ[X]) * shiftedLegendreR n) = 0 := by
    linear_combination hcomb
  have hne : (n.factorial : ℝ[X]) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_eq_zero.mp hfac).resolve_left hne

/-- Uniform bound `|L_n(t)| ≤ 1` for every `n : ℕ` and every `t ∈ [0, 1]`. -/
theorem abs_eval_shiftedLegendreR_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(shiftedLegendreR n).eval t| ≤ 1 := by
  cases n with
  | zero => simp [shiftedLegendreR_zero]
  | succ m =>
    set k : ℕ := m + 1
    set lam : ℝ := ((k * (k + 1) : ℕ) : ℝ)
    have hlam : 0 < lam := by positivity
    let L := shiftedLegendreR k
    let G : ℝ → ℝ := fun x => L.eval x ^ 2 + x * (1 - x) / lam * (derivative L).eval x ^ 2
    have hode_eval : ∀ x : ℝ,
        x * (1 - x) * (derivative (derivative L)).eval x +
          (1 - 2 * x) * (derivative L).eval x + lam * L.eval x = 0 := by
      intro x
      have h := congrArg (Polynomial.eval x) (shiftedLegendreR_ode k)
      simpa [L, lam, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast] using h
    have hGderiv : ∀ x : ℝ,
        HasDerivAt G ((2 * x - 1) / lam * (derivative L).eval x ^ 2) x := by
      intro x
      have h1 : HasDerivAt (fun y => L.eval y ^ 2) (2 * L.eval x * (derivative L).eval x) x := by
        have h := (L.hasDerivAt x).pow 2
        convert h using 1
        ring
      have h2a : HasDerivAt (fun y => y * (1 - y) / lam) ((1 - 2 * x) / lam) x := by
        have hp : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
          have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
            simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
          have hmul := (hasDerivAt_id' x).mul hsub
          convert hmul using 1
          ring
        exact hp.div_const lam
      have h2b : HasDerivAt (fun y => (derivative L).eval y ^ 2)
          (2 * (derivative L).eval x * (derivative (derivative L)).eval x) x := by
        have h := ((derivative L).hasDerivAt x).pow 2
        convert h using 1
        ring
      have hsum := h1.add (h2a.mul h2b)
      convert hsum using 1
      have ho := hode_eval x
      field_simp [hlam.ne']
      linear_combination -2 * (derivative L).eval x * ho
    have hGdiff : Differentiable ℝ G := fun x => (hGderiv x).differentiableAt
    have hG_le_one : G t ≤ 1 := by
      rcases le_total t (1 / 2) with hle | hge
      · have hanti : AntitoneOn G (Set.Icc 0 (1 / 2)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
            hGdiff.continuous.continuousOn hGdiff.differentiableOn fun x hx => ?_
          have hx' := interior_subset hx
          rw [(hGderiv x).deriv]
          have hx2 : 2 * x - 1 ≤ 0 := by linarith [hx'.2]
          exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hx2 hlam.le)
            (sq_nonneg _)
        have hG0 : G 0 = 1 := by simp [G, L, eval_zero_shiftedLegendreR]
        calc G t ≤ G 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨ht.1, hle⟩ ht.1
          _ = 1 := hG0
      · have hmono : MonotoneOn G (Set.Icc (1 / 2) 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
            hGdiff.continuous.continuousOn hGdiff.differentiableOn fun x hx => ?_
          have hx' := interior_subset hx
          rw [(hGderiv x).deriv]
          have hx2 : 0 ≤ 2 * x - 1 := by linarith [hx'.1]
          exact mul_nonneg (div_nonneg hx2 hlam.le) (sq_nonneg _)
        have hG1 : G 1 = 1 := by
          simp only [G, L, eval_one_shiftedLegendreR, sub_self, mul_zero, zero_div, zero_mul, add_zero]
          rw [← pow_mul, mul_comm k 2, pow_mul]
          norm_num
        calc G t ≤ G 1 := hmono ⟨hge, ht.2⟩ ⟨by norm_num, le_rfl⟩ ht.2
          _ = 1 := hG1
    have hnonneg : 0 ≤ t * (1 - t) / lam * (derivative L).eval t ^ 2 := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      exact mul_nonneg (div_nonneg (mul_nonneg ht.1 h1t) hlam.le) (sq_nonneg _)
    have hsq : L.eval t ^ 2 ≤ 1 := by linarith [hG_le_one, hnonneg]
    exact sq_le_one_iff_abs_le_one _ |>.mp hsq

/-! ### Step 2: Orthogonality and Exact `L²` Norms on `[0, 1]` -/

lemma dvd_iterate_derivative_pow_mul (p q : ℝ[X]) :
    ∀ j k : ℕ, j ≤ k → p ^ (k - j) ∣ derivative^[j] (p ^ k * q) := by
  intro j
  induction j with
  | zero =>
    intro k _
    simp
  | succ j ih =>
    intro k hjk
    have hjk' : j ≤ k := Nat.le_of_succ_le hjk
    obtain ⟨r, hr⟩ := ih k hjk'
    rw [Function.iterate_succ_apply', hr, derivative_mul]
    have hpos : 1 ≤ k - j := by omega
    have hsplit : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsplit, derivative_pow, Nat.add_sub_cancel]
    have h1 : p ^ (k - (j + 1)) ∣
        ((k - (j + 1) + 1 : ℕ) : ℝ[X]) * p ^ (k - (j + 1)) * derivative p * r :=
      ⟨((k - (j + 1) + 1 : ℕ) : ℝ[X]) * derivative p * r, by ring⟩
    have h2 : p ^ (k - (j + 1)) ∣ p ^ (k - (j + 1) + 1) * derivative r :=
      ⟨p * derivative r, by rw [pow_succ]; ring⟩
    exact dvd_add h1 h2

lemma eval_zero_iterate_derivative_rodriguesBase {n j : ℕ} (hj : j < n) :
    (derivative^[j] (rodriguesBase n)).eval 0 = 0 := by
  have hdvd := dvd_iterate_derivative_pow_mul (X : ℝ[X]) ((1 - X) ^ n) j n hj.le
  obtain ⟨r, hr⟩ := hdvd
  have hpos : 0 < n - j := Nat.sub_pos_of_lt hj
  change (derivative^[j] ((X : ℝ[X]) ^ n * (1 - X) ^ n)).eval 0 = 0
  rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hpos.ne', zero_mul]

lemma eval_one_iterate_derivative_rodriguesBase {n j : ℕ} (hj : j < n) :
    (derivative^[j] (rodriguesBase n)).eval 1 = 0 := by
  have hcomm : rodriguesBase n = (1 - X) ^ n * X ^ n := by
    unfold rodriguesBase; ring
  have hdvd := dvd_iterate_derivative_pow_mul (1 - X : ℝ[X]) (X ^ n) j n hj.le
  obtain ⟨r, hr⟩ := hdvd
  have hpos : 0 < n - j := Nat.sub_pos_of_lt hj
  rw [hcomm, hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow hpos.ne', zero_mul]

/-- Repeated integration by parts for Rodrigues' formula on `[0, 1]`. -/
lemma integral_iterate_derivative_rodriguesBase_mul (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      ∫ t in (0 : ℝ)..1, (derivative^[n] (rodriguesBase n)).eval t * q.eval t =
        (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
          (derivative^[n - k] (rodriguesBase n)).eval t * (derivative^[k] q).eval t := by
  intro k
  induction k with
  | zero =>
    intro _ q
    simp
  | succ k ih =>
    intro hk q
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [ih hk' q]
    set m : ℕ := n - (k + 1)
    have hm_lt : m < n := by omega
    have hstep : n - k = m + 1 := by omega
    rw [hstep]
    let u : ℝ[X] := derivative^[m] (rodriguesBase n)
    let v : ℝ[X] := derivative^[k] q
    have hu0 : u.eval 0 = 0 := eval_zero_iterate_derivative_rodriguesBase hm_lt
    have hu1 : u.eval 1 = 0 := eval_one_iterate_derivative_rodriguesBase hm_lt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => v.eval t) (v := fun t => u.eval t)
      (u' := fun t => (derivative v).eval t) (v' := fun t => (derivative u).eval t)
      (a := (0 : ℝ)) (b := 1)
      (fun x _ => v.hasDerivAt x)
      (fun x _ => u.hasDerivAt x)
      ((poly_continuous (derivative v)).intervalIntegrable 0 1)
      ((poly_continuous (derivative u)).intervalIntegrable 0 1)
    simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
    have hre1 : (∫ t in (0 : ℝ)..1, (derivative^[m + 1] (rodriguesBase n)).eval t * v.eval t) =
        ∫ t in (0 : ℝ)..1, v.eval t * (derivative u).eval t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Function.iterate_succ_apply', mul_comm]
    have hre2 : (∫ t in (0 : ℝ)..1, (derivative v).eval t * u.eval t) =
        ∫ t in (0 : ℝ)..1, u.eval t * (derivative^[k + 1] q).eval t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Function.iterate_succ_apply', mul_comm]
    rw [hre1, hibp, hre2]
    ring

lemma integral_shiftedLegendreR_mul_eq (n : ℕ) (q : ℝ[X]) :
    (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1, (shiftedLegendreR n).eval t * q.eval t =
      (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..1, (rodriguesBase n).eval t * (derivative^[n] q).eval t := by
  have h := integral_iterate_derivative_rodriguesBase_mul n n le_rfl q
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hr := congrArg (Polynomial.eval t) (shiftedLegendreR_rodrigues n)
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast] at hr
  rw [← hr, mul_assoc]

/-- Shifted Legendre polynomial `L_n` is orthogonal on `[0, 1]` to all polynomials of degree `< n`. -/
theorem integral_shiftedLegendreR_mul_of_natDegree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < n) :
    ∫ t in (0 : ℝ)..1, (shiftedLegendreR n).eval t * q.eval t = 0 := by
  have h := integral_shiftedLegendreR_mul_eq n q
  rw [Polynomial.iterate_derivative_eq_zero hq] at h
  simp only [Polynomial.eval_zero, mul_zero, intervalIntegral.integral_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Orthogonality of shifted Legendre polynomials on `[0, 1]` for `m ≠ n`. -/
theorem integral_shiftedLegendreR_mul_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..1, (shiftedLegendreR m).eval t * (shiftedLegendreR n).eval t = 0 := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h : ∫ t in (0 : ℝ)..1, (shiftedLegendreR m).eval t * (shiftedLegendreR n).eval t =
        ∫ t in (0 : ℝ)..1, (shiftedLegendreR n).eval t * (shiftedLegendreR m).eval t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [h]
    exact integral_shiftedLegendreR_mul_of_natDegree_lt (by simpa using hlt)
  · exact integral_shiftedLegendreR_mul_of_natDegree_lt (by simpa using hgt)

/-- Euler beta integral for natural powers: `∫₀¹ t^a (1 - t)^b dt = a! b! / (a + b + 1)!`. -/
lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    have hpow : ∫ t in (0 : ℝ)..1, t ^ a = (1 : ℝ) / ((a + 1 : ℕ) : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (x ^ a) x := fun x _ => by
        have h1 := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
        have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert h1 using 1
        rw [Nat.add_sub_cancel]
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.pow a).intervalIntegrable 0 1)]
      simp [zero_pow (Nat.succ_ne_zero a)]
    rw [hpow, Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (1 - t) ^ (b + 1))
      (v := fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
      (u' := fun t : ℝ => -((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
      (v' := fun t : ℝ => t ^ a)
      (a := (0 : ℝ)) (b := 1)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        convert h1.pow (b + 1) using 1
        rw [Nat.add_sub_cancel]; ring)
      (fun x _ => by
        have h1 := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
        have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert h1 using 1
        rw [Nat.add_sub_cancel]
        field_simp)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow b)).intervalIntegrable 0 1)
      ((continuous_id.pow a).intervalIntegrable 0 1)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_mul,
      zero_pow (Nat.succ_ne_zero a), zero_div, mul_zero, sub_zero, zero_sub] at hibp
    have hL : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    have hR : (∫ t in (0 : ℝ)..1, -((b + 1 : ℕ) : ℝ) * (1 - t) ^ b *
          (t ^ (a + 1) / ((a + 1 : ℕ) : ℝ))) =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hL, hibp, hR, neg_mul, neg_neg, ih (a + 1)]
    have hfact_a : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfact_b : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_idx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum_idx, hfact_a, hfact_b]
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

/-- Exact `L²` norm squared of `shiftedLegendreR n` on `[0, 1]`: `∫₀¹ L_n(t)² dt = 1 / (2n + 1)`. -/
theorem integral_shiftedLegendreR_sq (n : ℕ) :
    ∫ t in (0 : ℝ)..1, ((shiftedLegendreR n).eval t) ^ 2 = 1 / (2 * (n : ℝ) + 1) := by
  have h := integral_shiftedLegendreR_mul_eq n (shiftedLegendreR n)
  have hderiv : derivative^[n] (shiftedLegendreR n) =
      Polynomial.C ((n.factorial : ℝ) * (shiftedLegendreR n).leadingCoeff) := by
    have h1 := iterate_derivative_of_natDegree_le n (shiftedLegendreR n) (by simp)
    rw [Polynomial.leadingCoeff, natDegree_shiftedLegendreR]
    exact h1
  rw [hderiv, leadingCoeff_shiftedLegendreR] at h
  have hsimp : (∫ t in (0 : ℝ)..1, (rodriguesBase n).eval t *
      (Polynomial.C ((n.factorial : ℝ) * ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)))).eval t) =
      (n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [rodriguesBase, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    ring
  rw [hsimp, integral_pow_mul_one_sub_pow n n] at h
  have hch : ((2 * n).choose n : ℝ) * ((n.factorial : ℝ) * (n.factorial : ℝ)) =
      ((2 * n).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hnat
    exact_mod_cast (by linarith [mul_assoc ((2 * n).choose n) n.factorial n.factorial] :
      (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial)
  have h2n1 : ((n + n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    have heq : n + n + 1 = 2 * n + 1 := by omega
    rw [heq, Nat.factorial_succ]
    push_cast
    ring
  have hsq : (∫ t in (0 : ℝ)..1, (shiftedLegendreR n).eval t * (shiftedLegendreR n).eval t) =
      ∫ t in (0 : ℝ)..1, ((shiftedLegendreR n).eval t) ^ 2 :=
    intervalIntegral.integral_congr fun t _ => (sq _).symm
  rw [hsq] at h
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2nf : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hcalc : (-1 : ℝ) ^ n * ((n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) *
      ((n.factorial : ℝ) * (n.factorial : ℝ) / ((n + n + 1).factorial : ℝ))) =
      (n.factorial : ℝ) * (1 / (2 * (n : ℝ) + 1)) := by
    rw [h2n1]
    have h1 : (-1 : ℝ) ^ n * ((n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) *
        ((n.factorial : ℝ) * (n.factorial : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ)))) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (n.factorial : ℝ) *
          (((2 * n).choose n : ℝ) * ((n.factorial : ℝ) * (n.factorial : ℝ))) /
          ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ)) := by ring
    rw [h1, hsign, one_mul, hch]
    field_simp [h2nf, hden]
  rw [hcalc] at h
  exact mul_left_cancel₀ hnf h

/-! ### Step 3: Legendre Basis Expansion and Exact Derivative Formula -/

/-- Orthogonal expansion of any polynomial `p` of degree `≤ n` in the shifted Legendre basis. -/
theorem eq_sum_shiftedLegendreR {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((2 * (j : ℝ) + 1) *
        ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t) * shiftedLegendreR j := by
  induction n generalizing p with
  | zero =>
    rw [Finset.sum_range_one]
    have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    rw [hconst]
    simp [shiftedLegendreR_zero]
  | succ m ih =>
    by_cases hlt : p.natDegree ≤ m
    · rw [Finset.sum_range_succ, ← ih hlt]
      have h0 : ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR (m + 1)).eval t = 0 := by
        have hcomm : (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR (m + 1)).eval t) =
            ∫ t in (0 : ℝ)..1, (shiftedLegendreR (m + 1)).eval t * p.eval t :=
          intervalIntegral.integral_congr fun t _ => mul_comm _ _
        rw [hcomm]
        exact integral_shiftedLegendreR_mul_of_natDegree_lt (Nat.lt_succ_of_le hlt)
      simp [h0]
    · have hdeg : p.natDegree = m + 1 := by omega
      let c : ℝ := p.leadingCoeff / (shiftedLegendreR (m + 1)).leadingCoeff
      have hlc_ne : (shiftedLegendreR (m + 1)).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_shiftedLegendreR]
        refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
        exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      let r : ℝ[X] := p - Polynomial.C c * shiftedLegendreR (m + 1)
      have hr_deg : r.natDegree ≤ m := by
        have hle : r.natDegree ≤ m + 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg.le ?_)
          exact (Polynomial.natDegree_C_mul_le c _).trans (by simp)
        have hcoeff : r.coeff (m + 1) = 0 := by
          simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hp1 : p.coeff (m + 1) = p.leadingCoeff := by rw [← hdeg]; rfl
          have hL1 : (shiftedLegendreR (m + 1)).coeff (m + 1) =
              (shiftedLegendreR (m + 1)).leadingCoeff := by
            rw [Polynomial.leadingCoeff, natDegree_shiftedLegendreR]
          rw [hp1, hL1]
          simp [c, div_mul_cancel₀ _ hlc_ne]
        by_contra hnot
        have heq : r.natDegree = m + 1 := by omega
        have hne : r.coeff (m + 1) ≠ 0 := by
          rw [← heq]
          refine Polynomial.leadingCoeff_ne_zero.mpr ?_
          intro hr0
          rw [hr0, Polynomial.natDegree_zero] at heq
          omega
        exact hne hcoeff
      have hp_eq : p = r + Polynomial.C c * shiftedLegendreR (m + 1) := by simp [r]
      have hc_val : c = (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR (m + 1)).eval t := by
        have hint : ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR (m + 1)).eval t =
            c * ∫ t in (0 : ℝ)..1, ((shiftedLegendreR (m + 1)).eval t) ^ 2 := by
          have hr_orth : ∫ t in (0 : ℝ)..1, r.eval t * (shiftedLegendreR (m + 1)).eval t = 0 := by
            have hcomm : (∫ t in (0 : ℝ)..1, r.eval t * (shiftedLegendreR (m + 1)).eval t) =
                ∫ t in (0 : ℝ)..1, (shiftedLegendreR (m + 1)).eval t * r.eval t :=
              intervalIntegral.integral_congr fun t _ => mul_comm _ _
            rw [hcomm]
            exact integral_shiftedLegendreR_mul_of_natDegree_lt (Nat.lt_succ_of_le hr_deg)
          have hsplit : (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR (m + 1)).eval t) =
              (∫ t in (0 : ℝ)..1, r.eval t * (shiftedLegendreR (m + 1)).eval t) +
              (∫ t in (0 : ℝ)..1, (c * (shiftedLegendreR (m + 1)).eval t) *
                (shiftedLegendreR (m + 1)).eval t) := by
            have hi1 : IntervalIntegrable (fun t => r.eval t * (shiftedLegendreR (m + 1)).eval t) volume 0 1 :=
              ((poly_continuous r).mul (poly_continuous (shiftedLegendreR (m + 1)))).intervalIntegrable 0 1
            have hi2 : IntervalIntegrable
                (fun t => (c * (shiftedLegendreR (m + 1)).eval t) * (shiftedLegendreR (m + 1)).eval t)
                volume 0 1 :=
              (((continuous_const.mul (poly_continuous (shiftedLegendreR (m + 1)))).mul
                (poly_continuous (shiftedLegendreR (m + 1)))).intervalIntegrable 0 1)
            rw [← intervalIntegral.integral_add hi1 hi2]
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [hp_eq]
            simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, add_mul]
          rw [hsplit, hr_orth, zero_add, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          ring
        rw [hint, integral_shiftedLegendreR_sq (m + 1)]
        have hpos : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
      have hcoeff_eq : ∀ j ∈ Finset.range (m + 1),
          ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t =
            ∫ t in (0 : ℝ)..1, r.eval t * (shiftedLegendreR j).eval t := by
        intro j hj
        have hne : m + 1 ≠ j := by
          rw [Finset.mem_range] at hj
          omega
        have horth := integral_shiftedLegendreR_mul_ne hne
        have hsplit : (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t) =
            (∫ t in (0 : ℝ)..1, r.eval t * (shiftedLegendreR j).eval t) +
            c * ∫ t in (0 : ℝ)..1, (shiftedLegendreR (m + 1)).eval t * (shiftedLegendreR j).eval t := by
          have hi1 : IntervalIntegrable (fun t => r.eval t * (shiftedLegendreR j).eval t) volume 0 1 :=
            ((poly_continuous r).mul (poly_continuous (shiftedLegendreR j))).intervalIntegrable 0 1
          have hi2 : IntervalIntegrable
              (fun t => c * ((shiftedLegendreR (m + 1)).eval t * (shiftedLegendreR j).eval t)) volume 0 1 :=
            ((continuous_const.mul ((poly_continuous (shiftedLegendreR (m + 1))).mul
              (poly_continuous (shiftedLegendreR j)))).intervalIntegrable 0 1)
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [hp_eq]
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          ring
        rw [hsplit, horth, mul_zero, add_zero]
      have hsum_eq : ∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((2 * (j : ℝ) + 1) *
              ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t) * shiftedLegendreR j =
          ∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((2 * (j : ℝ) + 1) *
              ∫ t in (0 : ℝ)..1, r.eval t * (shiftedLegendreR j).eval t) * shiftedLegendreR j :=
        Finset.sum_congr rfl fun j hj => by rw [hcoeff_eq j hj]
      rw [Finset.sum_range_succ, ← hc_val, hsum_eq, ← ih hr_deg]
      exact hp_eq

/-- Parseval identity for polynomials of degree `≤ n` on `[0, 1]`. -/
theorem integral_sq_eq_sum_legendreCoeff {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        (2 * (j : ℝ) + 1) * (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t) ^ 2 := by
  let a : ℕ → ℝ := fun j =>
    (2 * (j : ℝ) + 1) * ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t
  have hexp : p = ∑ j ∈ Finset.range (n + 1), Polynomial.C (a j) * shiftedLegendreR j :=
    eq_sum_shiftedLegendreR hp
  have h1 : (∫ t in (0 : ℝ)..1, (p.eval t) ^ 2) =
      ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range (n + 1),
        a j * (p.eval t * (shiftedLegendreR j).eval t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hp_t := congrArg (Polynomial.eval t) hexp
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hp_t
    calc (p.eval t) ^ 2 = p.eval t * p.eval t := sq _
      _ = p.eval t * ∑ j ∈ Finset.range (n + 1), a j * (shiftedLegendreR j).eval t := by rw [hp_t]
      _ = ∑ j ∈ Finset.range (n + 1), a j * (p.eval t * (shiftedLegendreR j).eval t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [a]
    ring
  · intro j _
    exact ((continuous_const.mul ((poly_continuous p).mul
      (poly_continuous (shiftedLegendreR j)))).intervalIntegrable 0 1)

/-- Exact Legendre expansion of the derivative of `shiftedLegendreR n`:
`L_n' = ∑_{j < n} (2j + 1) ((-1)^{n+j} - 1) L_j`. -/
theorem derivative_shiftedLegendreR_eq_sum (n : ℕ) :
    derivative (shiftedLegendreR n) =
      ∑ j ∈ Finset.range n,
        Polynomial.C ((2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (n + j) - 1)) * shiftedLegendreR j := by
  cases n with
  | zero => simp [shiftedLegendreR_zero]
  | succ m =>
    have hdeg : (derivative (shiftedLegendreR (m + 1))).natDegree ≤ m := by
      have := Polynomial.natDegree_derivative_le (shiftedLegendreR (m + 1))
      rw [natDegree_shiftedLegendreR] at this
      exact this
    rw [eq_sum_shiftedLegendreR hdeg]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => (shiftedLegendreR j).eval t)
      (v := fun t => (shiftedLegendreR (m + 1)).eval t)
      (u' := fun t => (derivative (shiftedLegendreR j)).eval t)
      (v' := fun t => (derivative (shiftedLegendreR (m + 1))).eval t)
      (a := (0 : ℝ)) (b := 1)
      (fun x _ => (shiftedLegendreR j).hasDerivAt x)
      (fun x _ => (shiftedLegendreR (m + 1)).hasDerivAt x)
      ((poly_continuous (derivative (shiftedLegendreR j))).intervalIntegrable 0 1)
      ((poly_continuous (derivative (shiftedLegendreR (m + 1)))).intervalIntegrable 0 1)
    have hcomm : (∫ t in (0 : ℝ)..1,
        (derivative (shiftedLegendreR (m + 1))).eval t * (shiftedLegendreR j).eval t) =
        ∫ t in (0 : ℝ)..1,
          (shiftedLegendreR j).eval t * (derivative (shiftedLegendreR (m + 1))).eval t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    have horth : ∫ t in (0 : ℝ)..1,
        (derivative (shiftedLegendreR j)).eval t * (shiftedLegendreR (m + 1)).eval t = 0 := by
      have hc2 : (∫ t in (0 : ℝ)..1,
          (derivative (shiftedLegendreR j)).eval t * (shiftedLegendreR (m + 1)).eval t) =
          ∫ t in (0 : ℝ)..1,
            (shiftedLegendreR (m + 1)).eval t * (derivative (shiftedLegendreR j)).eval t :=
        intervalIntegral.integral_congr fun t _ => mul_comm _ _
      rw [hc2]
      refine integral_shiftedLegendreR_mul_of_natDegree_lt ?_
      have := Polynomial.natDegree_derivative_le (shiftedLegendreR j)
      rw [natDegree_shiftedLegendreR] at this
      omega
    rw [hcomm, hibp, horth, sub_zero, eval_one_shiftedLegendreR, eval_one_shiftedLegendreR,
      eval_zero_shiftedLegendreR, eval_zero_shiftedLegendreR, one_mul, ← pow_add, add_comm j (m + 1)]

/-! ### Step 4: 1D Reproducing Kernel `(N_∞)` and Direct `L²` Markov `(M_2)` -/

/-- 1D reproducing kernel inequality `(N_∞)` on `[0, 1]`:
`|p(x)|² ≤ (n + 1)² ∫₀¹ p(t)² dt` for `deg p ≤ n` and `x ∈ [0, 1]`. -/
theorem eval_sq_le_reproducing_unit {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (p.eval x) ^ 2 ≤ ((n + 1 : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := by
  let c : ℕ → ℝ := fun j =>
    Real.sqrt (2 * (j : ℝ) + 1) * ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t
  let e : ℕ → ℝ := fun j => Real.sqrt (2 * (j : ℝ) + 1) * (shiftedLegendreR j).eval x
  have hpx : p.eval x = ∑ j ∈ Finset.range (n + 1), c j * e j := by
    have h := congrArg (Polynomial.eval x) (eq_sum_shiftedLegendreR hp)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, e]
    have hpos : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
    calc (2 * (j : ℝ) + 1) * (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t) *
          (shiftedLegendreR j).eval x
        = (Real.sqrt (2 * (j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
            (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR j).eval t) *
            (shiftedLegendreR j).eval x := by rw [Real.mul_self_sqrt hpos]
      _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) c e
  rw [← hpx] at hcs
  have hnorm_c : ∑ j ∈ Finset.range (n + 1), c j ^ 2 = ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := by
    rw [integral_sq_eq_sum_legendreCoeff hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1)]
  have hnorm_e : ∑ j ∈ Finset.range (n + 1), e j ^ 2 ≤ ((n + 1 : ℝ) ^ 2) := by
    calc ∑ j ∈ Finset.range (n + 1), e j ^ 2
        = ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 1) * ((shiftedLegendreR j).eval x) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [e, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1)]
      _ ≤ ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 1) * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sq_le_one_iff_abs_le_one _ |>.mpr (abs_eval_shiftedLegendreR_le_one j hx)
      _ = ((n + 1 : ℝ) ^ 2) := by
          clear hcs hpx hnorm_c c e p hp hx x
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
  rw [hnorm_c] at hcs
  calc (p.eval x) ^ 2
      ≤ (∫ t in (0 : ℝ)..1, (p.eval t) ^ 2) * ∑ j ∈ Finset.range (n + 1), e j ^ 2 := hcs
    _ ≤ (∫ t in (0 : ℝ)..1, (p.eval t) ^ 2) * ((n + 1 : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left hnorm_e ?_
        exact intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    _ = ((n + 1 : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := mul_comm _ _

/-- Combinatorial Hilbert–Schmidt sum identity for the shifted Legendre derivative matrix:
`∑_{k=0}^n ∑_{j=0}^{k-1} (2k+1)(2j+1) ((-1)^{k+j} - 1)² = n (n+1)² (n+2)`. -/
lemma legendre_deriv_hs_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range k,
      (2 * (k : ℝ) + 1) * (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (k + j) - 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) := by
  have hinner : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (k + j) - 1) ^ 2 =
        2 * (k : ℝ) * ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      -- Pair `j` in `range (m+1)` using `((-1)^{m+1+j} - 1)^2 + ((-1)^{m+j} - 1)^2 = 4`
      have hpair : ∀ j : ℕ,
          ((-1 : ℝ) ^ (m + 1 + j) - 1) ^ 2 + ((-1 : ℝ) ^ (m + j) - 1) ^ 2 = 4 := by
        intro j
        have h1 : (-1 : ℝ) ^ (m + 1 + j) = -((-1 : ℝ) ^ (m + j)) := by
          have : m + 1 + j = (m + j) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [h1]
        have hsq : ((-1 : ℝ) ^ (m + j)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith
      have hsum_all : ∑ j ∈ Finset.range m, (2 * (j : ℝ) + 1) * 4 = 4 * (m : ℝ) ^ 2 := by
        rw [← Finset.sum_mul]
        have hodd : ∑ j ∈ Finset.range m, (2 * (j : ℝ) + 1) = (m : ℝ) ^ 2 := by
          clear ih hpair
          induction m with
          | zero => simp
          | succ r ihr => rw [Finset.sum_range_succ, ihr]; push_cast; ring
        rw [hodd]; ring
      have hadd : (∑ j ∈ Finset.range m, (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (m + 1 + j) - 1) ^ 2) +
          (∑ j ∈ Finset.range m, (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (m + j) - 1) ^ 2) =
          4 * (m : ℝ) ^ 2 := by
        rw [← Finset.sum_add_distrib, ← hsum_all]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, hpair j]
      rw [ih] at hadd
      rw [Finset.sum_range_succ]
      have hlast : ((-1 : ℝ) ^ (m + 1 + m) - 1) ^ 2 = 4 := by
        have hpow : (-1 : ℝ) ^ (m + 1 + m) = -1 := by
          have : m + 1 + m = 2 * m + 1 := by omega
          rw [this, pow_succ, pow_mul]
          norm_num
        rw [hpow]
        norm_num
      rw [hlast]
      push_cast
      linarith
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpull : (∑ j ∈ Finset.range (m + 1),
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (m + 1 + j) - 1) ^ 2) =
        (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          ∑ j ∈ Finset.range (m + 1), (2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ (m + 1 + j) - 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hinner (m + 1)]
    push_cast
    ring

/-- Direct `L²` Markov inequality on `[0, 1]` with sharp Hilbert–Schmidt constant:
`∫₀¹ (p'(t))² dt ≤ n (n + 1)² (n + 2) ∫₀¹ p(t)² dt`. -/
theorem integral_deriv_sq_le_unit {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∫ t in (0 : ℝ)..1, ((derivative p).eval t) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := by
  let c : ℕ → ℝ := fun k =>
    Real.sqrt (2 * (k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR k).eval t
  have hnorm_c : ∑ k ∈ Finset.range (n + 1), c k ^ 2 = ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := by
    rw [integral_sq_eq_sum_legendreCoeff hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
  have hdp_deg : (derivative p).natDegree ≤ n :=
    (Polynomial.natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hp)
  rw [integral_sq_eq_sum_legendreCoeff hdp_deg]
  -- Express each Legendre coefficient of `p'` in terms of `c k`
  have hexp : p = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((2 * (k : ℝ) + 1) *
        ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR k).eval t) * shiftedLegendreR k :=
    eq_sum_shiftedLegendreR hp
  have hdp_exp : derivative p = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((2 * (k : ℝ) + 1) *
        ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR k).eval t) *
        derivative (shiftedLegendreR k) := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [derivative_mul]
  have hcoeff_dp : ∀ j ∈ Finset.range (n + 1),
      Real.sqrt (2 * (j : ℝ) + 1) *
        ∫ t in (0 : ℝ)..1, (derivative p).eval t * (shiftedLegendreR j).eval t =
      ∑ k ∈ Finset.range (n + 1),
        (if j < k then Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1) *
          ((-1 : ℝ) ^ (k + j) - 1) else 0) * c k := by
    intro j _
    have hint_sum : (∫ t in (0 : ℝ)..1, (derivative p).eval t * (shiftedLegendreR j).eval t) =
        ∑ k ∈ Finset.range (n + 1),
          ((2 * (k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR k).eval t) *
            ∫ t in (0 : ℝ)..1, (derivative (shiftedLegendreR k)).eval t * (shiftedLegendreR j).eval t := by
      have hpoint : ∀ t, (derivative p).eval t * (shiftedLegendreR j).eval t =
          ∑ k ∈ Finset.range (n + 1),
            ((2 * (k : ℝ) + 1) * ∫ s in (0 : ℝ)..1, p.eval s * (shiftedLegendreR k).eval s) *
              ((derivative (shiftedLegendreR k)).eval t * (shiftedLegendreR j).eval t) := by
        intro t
        have h := congrArg (Polynomial.eval t) hdp_exp
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h
        rw [h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hpoint]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
      · intro k _
        exact ((continuous_const.mul ((poly_continuous (derivative (shiftedLegendreR k))).mul
          (poly_continuous (shiftedLegendreR j)))).intervalIntegrable 0 1)
    rw [hint_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hderiv_ip : ∫ t in (0 : ℝ)..1,
        (derivative (shiftedLegendreR k)).eval t * (shiftedLegendreR j).eval t =
        if j < k then ((-1 : ℝ) ^ (k + j) - 1) else 0 := by
      rw [derivative_shiftedLegendreR_eq_sum k]
      have hpt : ∀ t, (∑ l ∈ Finset.range k,
          Polynomial.C ((2 * (l : ℝ) + 1) * ((-1 : ℝ) ^ (k + l) - 1)) * shiftedLegendreR l).eval t *
            (shiftedLegendreR j).eval t =
          ∑ l ∈ Finset.range k,
            ((2 * (l : ℝ) + 1) * ((-1 : ℝ) ^ (k + l) - 1)) *
              ((shiftedLegendreR l).eval t * (shiftedLegendreR j).eval t) := by
        intro t
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
        split_ifs with hjk
        · rw [Finset.sum_eq_single j]
          · rw [show (∫ t in (0 : ℝ)..1, (shiftedLegendreR j).eval t * (shiftedLegendreR j).eval t) =
                ∫ t in (0 : ℝ)..1, ((shiftedLegendreR j).eval t) ^ 2 from
                intervalIntegral.integral_congr fun t _ => (sq _).symm,
              integral_shiftedLegendreR_sq j]
            have hpos : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hpos]
          · intro l _ hlj
            rw [integral_shiftedLegendreR_mul_ne hlj, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hjk) hnot
        · refine Finset.sum_eq_zero fun l hl => ?_
          have hlj : l ≠ j := by
            have := Finset.mem_range.mp hl
            omega
          rw [integral_shiftedLegendreR_mul_ne hlj, mul_zero]
      · intro l _
        exact ((continuous_const.mul ((poly_continuous (shiftedLegendreR l)).mul
          (poly_continuous (shiftedLegendreR j)))).intervalIntegrable 0 1)
    rw [hderiv_ip]
    split_ifs with hjk
    · simp only [c]
      have hposk : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
      calc Real.sqrt (2 * (j : ℝ) + 1) *
            ((2 * (k : ℝ) + 1) * (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR k).eval t) *
              ((-1 : ℝ) ^ (k + j) - 1))
          = Real.sqrt (2 * (j : ℝ) + 1) *
            ((Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) *
              (∫ t in (0 : ℝ)..1, p.eval t * (shiftedLegendreR k).eval t) *
              ((-1 : ℝ) ^ (k + j) - 1)) := by rw [Real.mul_self_sqrt hposk]
        _ = _ := by ring
    · simp
  -- Apply Cauchy–Schwarz to each `j` and sum over `j`
  let M : ℕ → ℕ → ℝ := fun j k =>
    if j < k then Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1) *
      ((-1 : ℝ) ^ (k + j) - 1) else 0
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (2 * (j : ℝ) + 1) * (∫ t in (0 : ℝ)..1, (derivative p).eval t * (shiftedLegendreR j).eval t) ^ 2
        ≤ (∑ k ∈ Finset.range (n + 1), M j k ^ 2) * ∑ k ∈ Finset.range (n + 1), c k ^ 2 := by
    intro j hj
    have heq : (2 * (j : ℝ) + 1) *
        (∫ t in (0 : ℝ)..1, (derivative p).eval t * (shiftedLegendreR j).eval t) ^ 2 =
        (Real.sqrt (2 * (j : ℝ) + 1) *
          ∫ t in (0 : ℝ)..1, (derivative p).eval t * (shiftedLegendreR j).eval t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1)]
    rw [heq, hcoeff_dp j hj]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (M j) c
  calc ∑ j ∈ Finset.range (n + 1),
        (2 * (j : ℝ) + 1) * (∫ t in (0 : ℝ)..1, (derivative p).eval t * (shiftedLegendreR j).eval t) ^ 2
      ≤ ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1), M j k ^ 2) * ∑ k ∈ Finset.range (n + 1), c k ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), M j k ^ 2) *
          ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := by
        rw [← Finset.sum_mul, hnorm_c]
    _ = (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) *
          ∫ t in (0 : ℝ)..1, (p.eval t) ^ 2 := by
        congr 1
        rw [Finset.sum_comm, ← legendre_deriv_hs_sum n]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hsub : Finset.range k ⊆ Finset.range (n + 1) :=
          Finset.range_mono (Nat.le_of_lt (Finset.mem_range.mp hk))
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          simp only [M, hjk, ↓reduceIte, mul_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1)]
        · intro j _ hnot
          have hnotlt : ¬ j < k := by simpa [Finset.mem_range] using hnot
          simp [M, hnotlt]

/-- Elementary comparison `n (n + 1)² (n + 2) ≤ (2 n² (n + 1))²` for every `n : ℕ`. -/
lemma legendre_markov_const_le (n : ℕ) :
    (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ≤ (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hsq : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : ((m + 1 : ℕ) : ℝ) + 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    calc ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (((m + 1 : ℕ) : ℝ) + 2)
        ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ 2 := by ring

/-! ### Step 5: Rescaled 1D Inequalities on Any Interval `[a, b]` -/

/-- 1D reproducing kernel inequality `(N_∞)` on `[a, b]` (`a < b`):
`|p(x)|² ≤ ((n + 1)² / (b - a)) ∫_a^b p(t)² dt`. -/
theorem eval_sq_le_reproducing_Icc {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (p.eval x) ^ 2 ≤ ((n + 1 : ℝ) ^ 2 / (b - a)) * ∫ t in a..b, (p.eval t) ^ 2 := by
  set s : ℝ := b - a
  have hs : 0 < s := sub_pos.mpr hab
  let q : ℝ[X] := p.comp (Polynomial.C s * X + Polynomial.C a)
  have hq_deg : q.natDegree ≤ n := by
    calc q.natDegree ≤ p.natDegree * (Polynomial.C s * X + Polynomial.C a).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hp (by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le s X).trans (by simp))
      _ = n := Nat.mul_one n
  have hq_eval : ∀ u : ℝ, q.eval u = p.eval (s * u + a) := fun u => by
    simp [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  let u₀ : ℝ := (x - a) / s
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hs.le, ?_⟩
    rw [div_le_one hs]
    linarith [hx.2]
  have hx_eq : s * u₀ + a = x := by
    simp only [u₀]
    field_simp [hs.ne']
    ring
  have hunit := eval_sq_le_reproducing_unit hq_deg hu₀
  rw [hq_eval, hx_eq] at hunit
  have hint : ∫ u in (0 : ℝ)..1, (q.eval u) ^ 2 = s⁻¹ * ∫ t in a..b, (p.eval t) ^ 2 := by
    simp_rw [hq_eval]
    have hch := intervalIntegral.integral_comp_mul_add (f := fun t => (p.eval t) ^ 2)
      (a := (0 : ℝ)) (b := 1) hs.ne' a
    simpa [s, smul_eq_mul] using hch
  rw [hint] at hunit
  calc (p.eval x) ^ 2 ≤ (n + 1 : ℝ) ^ 2 * (s⁻¹ * ∫ t in a..b, (p.eval t) ^ 2) := hunit
    _ = ((n + 1 : ℝ) ^ 2 / s) * ∫ t in a..b, (p.eval t) ^ 2 := by ring

/-- 1D direct `L²` Markov inequality `(M_2)` on `[a, b]` (`a < b`):
`∫_a^b (p'(t))² dt ≤ (n (n + 1)² (n + 2) / (b - a)²) ∫_a^b p(t)² dt`. -/
theorem integral_deriv_sq_le_Icc {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ((derivative p).eval t) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) / (b - a) ^ 2) *
        ∫ t in a..b, (p.eval t) ^ 2 := by
  set s : ℝ := b - a
  have hs : 0 < s := sub_pos.mpr hab
  let q : ℝ[X] := p.comp (Polynomial.C s * X + Polynomial.C a)
  have hq_deg : q.natDegree ≤ n := by
    calc q.natDegree ≤ p.natDegree * (Polynomial.C s * X + Polynomial.C a).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hp (by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le s X).trans (by simp))
      _ = n := Nat.mul_one n
  have hq_eval : ∀ u : ℝ, q.eval u = p.eval (s * u + a) := fun u => by
    simp [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hdq_eval : ∀ u : ℝ, (derivative q).eval u = s * (derivative p).eval (s * u + a) := fun u => by
    have hd : derivative q = (derivative p).comp (Polynomial.C s * X + Polynomial.C a) * Polynomial.C s := by
      simp only [q, Polynomial.derivative_comp, derivative_add, derivative_mul, derivative_C,
        derivative_X, zero_mul, zero_add, mul_one, add_zero]
      ring
    rw [hd, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  have hint_q : ∫ u in (0 : ℝ)..1, (q.eval u) ^ 2 = s⁻¹ * ∫ t in a..b, (p.eval t) ^ 2 := by
    simp_rw [hq_eval]
    have hch := intervalIntegral.integral_comp_mul_add (f := fun t => (p.eval t) ^ 2)
      (a := (0 : ℝ)) (b := 1) hs.ne' a
    simpa [s, smul_eq_mul] using hch
  have hint_dq : ∫ u in (0 : ℝ)..1, ((derivative q).eval u) ^ 2 =
      s * ∫ t in a..b, ((derivative p).eval t) ^ 2 := by
    have h1 : ∫ u in (0 : ℝ)..1, ((derivative q).eval u) ^ 2 =
        s ^ 2 * ∫ u in (0 : ℝ)..1, ((derivative p).eval (s * u + a)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hdq_eval, mul_pow]
    have hch := intervalIntegral.integral_comp_mul_add (f := fun t => ((derivative p).eval t) ^ 2)
      (a := (0 : ℝ)) (b := 1) hs.ne' a
    rw [h1]
    have hch' : ∫ u in (0 : ℝ)..1, ((derivative p).eval (s * u + a)) ^ 2 =
        s⁻¹ * ∫ t in a..b, ((derivative p).eval t) ^ 2 := by
      simpa [s, smul_eq_mul] using hch
    rw [hch']
    field_simp [hs.ne']
  have hunit := integral_deriv_sq_le_unit hq_deg
  rw [hint_dq, hint_q] at hunit
  have hdiv : ∫ t in a..b, ((derivative p).eval t) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * (s⁻¹ * ∫ t in a..b, (p.eval t) ^ 2)) / s :=
    (le_div_iff₀ hs).mpr (by linarith [hunit])
  calc ∫ t in a..b, ((derivative p).eval t) ^ 2
      ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * (s⁻¹ * ∫ t in a..b, (p.eval t) ^ 2)) / s := hdiv
    _ = ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) / s ^ 2) * ∫ t in a..b, (p.eval t) ^ 2 := by
        field_simp [hs.ne']

/-- 1D `L²` Markov inequality with Paper I's explicit constant `2 n² (n + 1) / (b - a)`. -/
theorem integral_deriv_sq_le_Icc_markov {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ((derivative p).eval t) ^ 2 ≤
      (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) / (b - a)) ^ 2 * ∫ t in a..b, (p.eval t) ^ 2 := by
  have hs : 0 < b - a := sub_pos.mpr hab
  have hint_nn : 0 ≤ ∫ t in a..b, (p.eval t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
  calc ∫ t in a..b, ((derivative p).eval t) ^ 2
      ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) / (b - a) ^ 2) *
          ∫ t in a..b, (p.eval t) ^ 2 := integral_deriv_sq_le_Icc hp hab
    _ ≤ ((2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2 / (b - a) ^ 2) *
          ∫ t in a..b, (p.eval t) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hint_nn
        exact div_le_div_of_nonneg_right (legendre_markov_const_le n) (sq_nonneg _)
    _ = (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) / (b - a)) ^ 2 * ∫ t in a..b, (p.eval t) ^ 2 := by
        rw [div_pow]

/-! ### Step 6: Multivariate `(N_∞)` and `(M_2)` on Axis-Aligned Boxes & Cubes in `ℝ^d` -/

/-- Fix all coordinates of `P : MvPolynomial (Fin d) ℝ` except coordinate `i`, producing a
univariate polynomial in variable `i` of degree at most `P.degreeOf i`. -/
noncomputable def slicePoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) P

lemma eval_slicePoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    (slicePoly P x i).eval t = MvPolynomial.eval (Function.update x i t) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [slicePoly]
  | add p q hp hq =>
    simp only [slicePoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [slicePoly, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul] at hp ⊢
    rw [hp]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

lemma derivative_slicePoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    derivative (slicePoly P x i) = slicePoly (MvPolynomial.pderiv i P) x i := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [slicePoly]
  | add p q hp hq =>
    simp only [slicePoly, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [slicePoly, map_mul, MvPolynomial.eval₂Hom_X', derivative_mul,
      Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul] at hp ⊢
    rw [hp]
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same, derivative_X]
      ring
    · simp [hji]
      ring

lemma natDegree_slicePoly_le {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    (slicePoly P x i).natDegree ≤ P.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  conv_lhs => rw [P.as_sum]
  rw [slicePoly, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  change (P.support.sup fun m =>
    (MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else Polynomial.C (x j))
      (MvPolynomial.monomial m (P.coeff m))).natDegree) ≤ P.support.sup fun m => m i
  rw [Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, MvPolynomial.eval₂Hom_C, map_prod]
  have hterm : (Polynomial.C (P.coeff m) *
      ∏ j ∈ m.support, (if j = i then (Polynomial.X : ℝ[X]) else Polynomial.C (x j)) ^ m j).natDegree
      ≤ m i := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∑ j ∈ m.support, ((if j = i then (Polynomial.X : ℝ[X]) else Polynomial.C (x j)) ^ m j).natDegree
        ≤ ∑ j ∈ m.support, (if j = i then m i else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hji
      · subst hji; simp
      · rw [← Polynomial.C_pow]; simp
    refine hle.trans ?_
    by_cases hi : i ∈ m.support
    · simp [Finset.sum_ite_eq', hi]
    · simp [Finset.sum_ite_eq', hi]
  simpa [map_pow, MvPolynomial.eval₂Hom_X'] using
    hterm.trans (Finset.le_sup (f := fun m : Fin d →₀ ℕ => m i) hm)

/-- Box-integral form of 1D `(M_2)` along coordinate `i` on `openBox a b ⊆ Vec d`. -/
theorem integral_pderiv_sq_openBox_le {d : ℕ} {n : ℕ} (P : MvPolynomial (Fin d) ℝ)
    {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) (i : Fin d) (hdeg : P.degreeOf i ≤ n) :
    ∫ x in openBox a b, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P)) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) / (b i - a i) ^ 2) *
        ∫ x in openBox a b, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := by
  classical
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    -- Transfer integral from `Vec (m + 1)` to `Fin (m + 1) → ℝ` via `PiLp.volume_preserving_ofLp`
    let B : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun j => Set.Ioo (a j) (b j)
    have htrans : ∀ (Q : MvPolynomial (Fin (m + 1)) ℝ),
        ∫ x in openBox a b, (MvPolynomial.eval (WithLp.ofLp x) Q) ^ 2 =
          ∫ y in B, (MvPolynomial.eval y Q) ^ 2 := fun Q => by
      rw [openBox_eq_preimage_pi]
      exact (PiLp.volume_preserving_ofLp (Fin (m + 1))).setIntegral_preimage_emb
        (PiLp.homeomorph 2 (fun _ : Fin (m + 1) => ℝ)).measurableEmbedding
        (fun y => (MvPolynomial.eval y Q) ^ 2) B
    rw [htrans (MvPolynomial.pderiv i P), htrans P]
    -- Split `Fin (m + 1) → ℝ` into `ℝ × (Fin m → ℝ)` via `MeasurableEquiv.piFinSuccAbove`
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have he_mp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let Ii : Set ℝ := Set.Ioo (a i) (b i)
    let B2 : Set (Fin m → ℝ) := Set.univ.pi fun k => Set.Ioo (a (i.succAbove k)) (b (i.succAbove k))
    have hpre : e ⁻¹' (Ii ×ˢ B2) = B := by
      ext y
      simp only [Set.mem_preimage, Set.mem_prod, Ii, B2, B, Set.mem_univ_pi, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; exact h1
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          exact h2 k
      · intro h
        exact ⟨h i, fun k => h (i.succAbove k)⟩
    have he_symm_cont : Continuous e.symm := by
      refine continuous_pi fun j => ?_
      by_cases hj : j = i
      · subst hj
        have hfn : (fun p : ℝ × (Fin m → ℝ) => e.symm p j) = Prod.fst := by
          ext ⟨t, z⟩; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hfn]; exact continuous_fst
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        have hfn : (fun p : ℝ × (Fin m → ℝ) => e.symm p (i.succAbove k)) = fun p => p.2 k := by
          ext ⟨t, z⟩; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hfn]; exact (continuous_apply k).comp continuous_snd
    have he_update : ∀ (z : Fin m → ℝ) (t : ℝ),
        e.symm (t, z) = Function.update (e.symm (a i, z)) i t := by
      intro z t
      ext j
      by_cases hj : j = i
      · subst hj
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Function.update_self]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hsplit_int : ∀ (Q : MvPolynomial (Fin (m + 1)) ℝ),
        ∫ y in B, (MvPolynomial.eval y Q) ^ 2 =
          ∫ z in B2, ∫ t in (a i)..(b i),
            (MvPolynomial.eval (Function.update (e.symm (a i, z)) i t) Q) ^ 2 := fun Q => by
      have hcomp : ∫ y in B, (MvPolynomial.eval y Q) ^ 2 =
          ∫ p in Ii ×ˢ B2, (MvPolynomial.eval (e.symm p) Q) ^ 2 := by
        rw [← hpre]
        have hfn : (fun y : Fin (m + 1) → ℝ => (MvPolynomial.eval y Q) ^ 2) =
            fun y => (MvPolynomial.eval (e.symm (e y)) Q) ^ 2 := by
          ext y; simp
        rw [hfn]
        exact he_mp.setIntegral_preimage_emb e.measurableEmbedding
          (fun p => (MvPolynomial.eval (e.symm p) Q) ^ 2) (Ii ×ˢ B2)
      rw [hcomp]
      have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) => (MvPolynomial.eval (e.symm p) Q) ^ 2) :=
        ((mvPoly_continuous_eval Q).comp he_symm_cont).pow 2
      have hint_prod : Integrable (fun p => (MvPolynomial.eval (e.symm p) Q) ^ 2)
          ((volume.restrict Ii).prod (volume.restrict B2)) := by
        rw [Measure.prod_restrict]
        let K2 : Set (Fin m → ℝ) := Set.univ.pi fun k => Set.Icc (a (i.succAbove k)) (b (i.succAbove k))
        have hK : IsCompact (Set.Icc (a i) (b i) ×ˢ K2) :=
          isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
        have hsub : Ii ×ˢ B2 ⊆ Set.Icc (a i) (b i) ×ˢ K2 :=
          Set.prod_mono Set.Ioo_subset_Icc_self (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
        exact (hcont.continuousOn.integrableOn_compact hK).mono_set hsub
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_prod]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun z _ => ?_
      rw [intervalIntegral.integral_of_le (hab i).le, ← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [he_update z t]
    rw [hsplit_int (MvPolynomial.pderiv i P), hsplit_int P, ← integral_const_mul]
    have hint_B2 : ∀ (Q : MvPolynomial (Fin (m + 1)) ℝ),
        IntegrableOn (fun z => ∫ t in (a i)..(b i),
          (MvPolynomial.eval (Function.update (e.symm (a i, z)) i t) Q) ^ 2) B2 volume := by
      intro Q
      let K2 : Set (Fin m → ℝ) := Set.univ.pi fun k => Set.Icc (a (i.succAbove k)) (b (i.succAbove k))
      have hK2 : IsCompact K2 := isCompact_univ_pi fun _ => isCompact_Icc
      have hsub2 : B2 ⊆ K2 := Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
      have hcont2 : Continuous (fun z : Fin m → ℝ =>
          ∫ t in (a i)..(b i),
            (MvPolynomial.eval (Function.update (e.symm (a i, z)) i t) Q) ^ 2) := by
        have hfn : Continuous (Function.uncurry fun (z : Fin m → ℝ) (t : ℝ) =>
            (MvPolynomial.eval (Function.update (e.symm (a i, z)) i t) Q) ^ 2) := by
          have heq : (Function.uncurry fun (z : Fin m → ℝ) (t : ℝ) =>
              (MvPolynomial.eval (Function.update (e.symm (a i, z)) i t) Q) ^ 2) =
              fun p : (Fin m → ℝ) × ℝ => (MvPolynomial.eval (e.symm (p.2, p.1)) Q) ^ 2 := by
            ext ⟨z, t⟩; dsimp only [Function.uncurry]; rw [← he_update]
          rw [heq]
          exact ((mvPoly_continuous_eval Q).comp
            (he_symm_cont.comp (continuous_snd.prodMk continuous_fst))).pow 2
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfn (a i) (b i)
      exact (hcont2.continuousOn.integrableOn_compact hK2).mono_set hsub2
    refine setIntegral_mono_on (hint_B2 (MvPolynomial.pderiv i P))
      ((hint_B2 P).const_mul _) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun z _ => ?_
    let x₀ : Fin (m + 1) → ℝ := e.symm (a i, z)
    have hslice_deg : (slicePoly P x₀ i).natDegree ≤ n := (natDegree_slicePoly_le P x₀ i).trans hdeg
    have h1d := integral_deriv_sq_le_Icc hslice_deg (hab i)
    have hL : (∫ t in (a i)..(b i), (MvPolynomial.eval (Function.update x₀ i t) (MvPolynomial.pderiv i P)) ^ 2) =
        ∫ t in (a i)..(b i), ((derivative (slicePoly P x₀ i)).eval t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [derivative_slicePoly, eval_slicePoly]
    have hR : (∫ t in (a i)..(b i), (MvPolynomial.eval (Function.update x₀ i t) P) ^ 2) =
        ∫ t in (a i)..(b i), ((slicePoly P x₀ i).eval t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [eval_slicePoly]
    rw [hL, hR]
    exact h1d

/-- **3D Cube Direct `L²` Markov Inequality `(M_2)`**:
For `P : MvPolynomial (Fin 3) ℝ` of degree `≤ n` in each variable on a cube `Q = openCube c s`
(`s > 0`), `∑ i : Fin 3, ∫_Q (∂_i P)² ≤ (2√3 n²(n + 1) / s)² ∫_Q P²`. -/
theorem markov_L2_cube3 {n : ℕ} (P : MvPolynomial (Fin 3) ℝ) (hdeg : ∀ i : Fin 3, P.degreeOf i ≤ n)
    (c : Vec3) {s : ℝ} (hs : 0 < s) :
    ∑ i : Fin 3, ∫ x in openCube c s,
        (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P)) ^ 2 ≤
      (2 * Real.sqrt 3 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) / s) ^ 2 *
        ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := by
  let a : Fin 3 → ℝ := fun i => c i - s / 2
  let b : Fin 3 → ℝ := fun i => c i + s / 2
  have hab : ∀ i : Fin 3, a i < b i := fun i => by simp only [a, b]; linarith
  have hba : ∀ i : Fin 3, b i - a i = s := fun i => by simp only [a, b]; ring
  have hint_nn : 0 ≤ ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 :=
    setIntegral_nonneg (measurableSet_openCube c s) fun _ _ => sq_nonneg _
  have hcoord : ∀ i : Fin 3,
      ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P)) ^ 2 ≤
        ((2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2 / s ^ 2) *
          ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := by
    intro i
    have hi := integral_pderiv_sq_openBox_le P hab i (hdeg i)
    rw [hba i] at hi
    calc ∫ x in openBox a b, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P)) ^ 2
        ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) / s ^ 2) *
            ∫ x in openBox a b, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := hi
      _ ≤ ((2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2 / s ^ 2) *
            ∫ x in openBox a b, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hint_nn
          exact div_le_div_of_nonneg_right (legendre_markov_const_le n) (sq_nonneg _)
  calc ∑ i : Fin 3, ∫ x in openCube c s,
        (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P)) ^ 2
      ≤ ∑ _i : Fin 3, ((2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2 / s ^ 2) *
          ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = (3 * ((2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2 / s ^ 2)) *
          ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := by
        simp [Finset.sum_const, mul_assoc]
    _ = (2 * Real.sqrt 3 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) / s) ^ 2 *
          ∫ x in openCube c s, (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 := by
        congr 1
        simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring

/-- **3D Cube Reproducing-Kernel Inequality `(N_∞)`**:
For `P : MvPolynomial (Fin 3) ℝ` of degree `≤ n` in each variable on a cube `Q = openCube c s`
(`s > 0`) and every `x ∈ closedBox (c - s/2) (c + s/2)`:
`P(x)² ≤ ((n + 1)⁶ / s³) ∫_Q P²`. -/
theorem reproducing_Linf_cube3 {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (hdeg : ∀ i : Fin 3, P.degreeOf i ≤ n)
    (c : Vec3) {s : ℝ} (hs : 0 < s) {x : Vec3}
    (hx : x ∈ closedBox (fun i => c i - s / 2) (fun i => c i + s / 2)) :
    (MvPolynomial.eval (WithLp.ofLp x) P) ^ 2 ≤
      (((n : ℝ) + 1) ^ 6 / s ^ 3) *
        ∫ y in openCube c s, (MvPolynomial.eval (WithLp.ofLp y) P) ^ 2 := by
  let a : Fin 3 → ℝ := fun i => c i - s / 2
  let b : Fin 3 → ℝ := fun i => c i + s / 2
  have hab : ∀ i : Fin 3, a i < b i := fun i => by simp only [a, b]; linarith
  have hba : ∀ i : Fin 3, b i - a i = s := fun i => by simp only [a, b]; ring
  let p3 : ℝ → ℝ → ℝ → ℝ := fun t0 t1 t2 => MvPolynomial.eval ![t0, t1, t2] P
  have hcont_p3 : Continuous (fun q : ℝ × ℝ × ℝ => (p3 q.1 q.2.1 q.2.2) ^ 2) := by
    have hm : Continuous (fun q : ℝ × ℝ × ℝ => ![q.1, q.2.1, q.2.2]) := by
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    exact ((mvPoly_continuous_eval P).comp hm).pow 2
  let g2 : ℝ → ℝ → ℝ := fun u0 u1 => ∫ u2 in (a 2)..(b 2), (p3 u0 u1 u2) ^ 2
  have hcont_u2 : Continuous (Function.uncurry g2) := by
    have hassoc : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hfn : Continuous (Function.uncurry fun (q : ℝ × ℝ) (u2 : ℝ) => (p3 q.1 q.2 u2) ^ 2) := by
      have heq : (Function.uncurry fun (q : ℝ × ℝ) (u2 : ℝ) => (p3 q.1 q.2 u2) ^ 2) =
          (fun q : ℝ × ℝ × ℝ => (p3 q.1 q.2.1 q.2.2) ^ 2) ∘
            (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) :=
        funext fun ⟨⟨_, _⟩, _⟩ => rfl
      rw [heq]
      exact hcont_p3.comp hassoc
    have hpar := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hfn (a 2) (b 2)
    have heq : Function.uncurry g2 = fun q : ℝ × ℝ => ∫ u2 in (a 2)..(b 2), (p3 q.1 q.2 u2) ^ 2 :=
      funext fun ⟨_, _⟩ => rfl
    rw [heq]
    exact hpar
  have hcont_u1 : Continuous (fun u0 : ℝ => ∫ u1 in (a 1)..(b 1), g2 u0 u1) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_u2 (a 1) (b 1)
  have hstep : ∀ (t0 t1 t2 : ℝ), t0 ∈ Set.Icc (a 0) (b 0) →
      t1 ∈ Set.Icc (a 1) (b 1) → t2 ∈ Set.Icc (a 2) (b 2) →
      (p3 t0 t1 t2) ^ 2 ≤ (((n : ℝ) + 1) ^ 6 / s ^ 3) *
        ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), g2 u0 u1 := by
    intro t0 t1 t2 ht0 ht1 ht2
    -- Apply 1D `(N_∞)` in variable 0, then 1, then 2
    have h0 : (p3 t0 t1 t2) ^ 2 ≤ ((n + 1 : ℝ) ^ 2 / s) *
        ∫ u0 in (a 0)..(b 0), (p3 u0 t1 t2) ^ 2 := by
      have h1d := eval_sq_le_reproducing_Icc
        ((natDegree_slicePoly_le P ![t0, t1, t2] 0).trans (hdeg 0)) (hab 0) ht0
      rw [hba 0] at h1d
      have hev : ∀ u, (slicePoly P ![t0, t1, t2] 0).eval u = p3 u t1 t2 := fun u => by
        rw [eval_slicePoly]
        have hu : Function.update ![t0, t1, t2] 0 u = ![u, t1, t2] := by
          ext j; fin_cases j <;> simp
        rw [hu]
      simpa [hev] using h1d
    have h1 : ∀ u0, (p3 u0 t1 t2) ^ 2 ≤ ((n + 1 : ℝ) ^ 2 / s) *
        ∫ u1 in (a 1)..(b 1), (p3 u0 u1 t2) ^ 2 := fun u0 => by
      have h1d := eval_sq_le_reproducing_Icc
        ((natDegree_slicePoly_le P ![u0, t1, t2] 1).trans (hdeg 1)) (hab 1) ht1
      rw [hba 1] at h1d
      have hev : ∀ u, (slicePoly P ![u0, t1, t2] 1).eval u = p3 u0 u t2 := fun u => by
        rw [eval_slicePoly]
        have hu : Function.update ![u0, t1, t2] 1 u = ![u0, u, t2] := by
          ext j; fin_cases j <;> simp
        rw [hu]
      simpa [hev] using h1d
    have h2 : ∀ u0 u1, (p3 u0 u1 t2) ^ 2 ≤ ((n + 1 : ℝ) ^ 2 / s) * g2 u0 u1 := fun u0 u1 => by
      have h1d := eval_sq_le_reproducing_Icc
        ((natDegree_slicePoly_le P ![u0, u1, t2] 2).trans (hdeg 2)) (hab 2) ht2
      rw [hba 2] at h1d
      have hev : ∀ u, (slicePoly P ![u0, u1, t2] 2).eval u = p3 u0 u1 u := fun u => by
        rw [eval_slicePoly]
        have hu : Function.update ![u0, u1, t2] 2 u = ![u0, u1, u] := by
          ext j; fin_cases j <;> simp
        rw [hu]
      simpa [g2, hev] using h1d
    have hcont_slice12 : Continuous (fun u0 : ℝ => ∫ u1 in (a 1)..(b 1), (p3 u0 u1 t2) ^ 2) := by
      have hfn : Continuous (Function.uncurry fun (u0 u1 : ℝ) => (p3 u0 u1 t2) ^ 2) := by
        have heq : (Function.uncurry fun (u0 u1 : ℝ) => (p3 u0 u1 t2) ^ 2) =
            (fun q : ℝ × ℝ × ℝ => (p3 q.1 q.2.1 q.2.2) ^ 2) ∘
              (fun p : ℝ × ℝ => (p.1, p.2, t2)) :=
          funext fun ⟨_, _⟩ => rfl
        rw [heq]
        exact hcont_p3.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfn (a 1) (b 1)
    have hcont_u0 : Continuous (fun u0 : ℝ => (p3 u0 t1 t2) ^ 2) := by
      have heq : (fun u0 : ℝ => (p3 u0 t1 t2) ^ 2) =
          (fun q : ℝ × ℝ × ℝ => (p3 q.1 q.2.1 q.2.2) ^ 2) ∘ fun u0 : ℝ => (u0, t1, t2) :=
        funext fun _ => rfl
      rw [heq]
      exact hcont_p3.comp (continuous_id.prodMk continuous_const)
    have hstep1 : ∫ u0 in (a 0)..(b 0), (p3 u0 t1 t2) ^ 2 ≤
        ((n + 1 : ℝ) ^ 2 / s) *
          ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), (p3 u0 u1 t2) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hab 0).le
        (hcont_u0.intervalIntegrable _ _)
        ((continuous_const.mul hcont_slice12).intervalIntegrable _ _)
        fun u0 _ => h1 u0
    have hstep2 : ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), (p3 u0 u1 t2) ^ 2 ≤
        ((n + 1 : ℝ) ^ 2 / s) *
          ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), g2 u0 u1 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hab 0).le
        (hcont_slice12.intervalIntegrable _ _)
        ((continuous_const.mul hcont_u1).intervalIntegrable _ _) fun u0 _ => ?_
      have hcont_u1_slice : Continuous (fun u1 : ℝ => (p3 u0 u1 t2) ^ 2) := by
        have heq : (fun u1 : ℝ => (p3 u0 u1 t2) ^ 2) =
            (fun q : ℝ × ℝ × ℝ => (p3 q.1 q.2.1 q.2.2) ^ 2) ∘ fun u1 : ℝ => (u0, u1, t2) :=
          funext fun _ => rfl
        rw [heq]
        exact hcont_p3.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      have hcont_g2_slice : Continuous (fun u1 : ℝ => g2 u0 u1) := by
        have heq : (fun u1 : ℝ => g2 u0 u1) = Function.uncurry g2 ∘ fun u1 : ℝ => (u0, u1) :=
          funext fun _ => rfl
        rw [heq]
        exact hcont_u2.comp (continuous_const.prodMk continuous_id)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hab 1).le
        (hcont_u1_slice.intervalIntegrable _ _)
        ((continuous_const.mul hcont_g2_slice).intervalIntegrable _ _)
        fun u1 _ => h2 u0 u1
    have hfac_nn : 0 ≤ (n + 1 : ℝ) ^ 2 / s := by positivity
    calc (p3 t0 t1 t2) ^ 2
        ≤ ((n + 1 : ℝ) ^ 2 / s) * ∫ u0 in (a 0)..(b 0), (p3 u0 t1 t2) ^ 2 := h0
      _ ≤ ((n + 1 : ℝ) ^ 2 / s) * (((n + 1 : ℝ) ^ 2 / s) *
            ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), (p3 u0 u1 t2) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 hfac_nn
      _ ≤ ((n + 1 : ℝ) ^ 2 / s) * (((n + 1 : ℝ) ^ 2 / s) * (((n + 1 : ℝ) ^ 2 / s) *
            ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), g2 u0 u1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 hfac_nn) hfac_nn
      _ = (((n : ℝ) + 1) ^ 6 / s ^ 3) *
            ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), g2 u0 u1 := by
          ring
  -- Identify the iterated 3D interval integral with `∫ y in openCube c s, (eval y P)²`
  have hbox_eq : ∫ y in openCube c s, (MvPolynomial.eval (WithLp.ofLp y) P) ^ 2 =
      ∫ u0 in (a 0)..(b 0), ∫ u1 in (a 1)..(b 1), g2 u0 u1 := by
    let B : Set (Fin 3 → ℝ) := Set.univ.pi fun j => Set.Ioo (a j) (b j)
    have h1 : ∫ y in openCube c s, (MvPolynomial.eval (WithLp.ofLp y) P) ^ 2 =
        ∫ y in B, (MvPolynomial.eval y P) ^ 2 := by
      rw [openCube, openCubeD, openBox_eq_preimage_pi]
      exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
        (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).measurableEmbedding
        (fun y => (MvPolynomial.eval y P) ^ 2) B
    rw [h1]
    let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
              (MeasurableEquiv.funUnique (Fin 1) ℝ))))
    have he3_mp : MeasurePreserving e3 volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurePreserving.id volume).prod
          ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ))))
    let I0 := Set.Ioo (a 0) (b 0)
    let I1 := Set.Ioo (a 1) (b 1)
    let I2 := Set.Ioo (a 2) (b 2)
    have hpre : e3 ⁻¹' (I0 ×ˢ (I1 ×ˢ I2)) = B := by
      ext y
      have he3y : e3 y = (y 0, y 1, y 2) := rfl
      rw [Set.mem_preimage, he3y]
      simp only [Set.mem_prod, B, Set.mem_univ_pi, I0, I1, I2]
      constructor
      · rintro ⟨h0, h1, h2⟩ j
        fin_cases j
        · exact h0
        · exact h1
        · exact h2
      · intro h
        exact ⟨h 0, h 1, h 2⟩
    have he3_symm : ∀ q : ℝ × ℝ × ℝ, e3.symm q = ![q.1, q.2.1, q.2.2] := by
      intro ⟨u0, u1, u2⟩
      ext j
      fin_cases j <;> rfl
    have hcomp3 : ∫ y in B, (MvPolynomial.eval y P) ^ 2 =
        ∫ q in I0 ×ˢ (I1 ×ˢ I2), (MvPolynomial.eval (e3.symm q) P) ^ 2 := by
      rw [← hpre]
      have hfn3 : (fun y : Fin 3 → ℝ => (MvPolynomial.eval y P) ^ 2) =
          fun y => (MvPolynomial.eval (e3.symm (e3 y)) P) ^ 2 := by
        ext y; simp
      rw [hfn3]
      exact he3_mp.setIntegral_preimage_emb e3.measurableEmbedding
        (fun q => (MvPolynomial.eval (e3.symm q) P) ^ 2) (I0 ×ˢ (I1 ×ˢ I2))
    rw [hcomp3]
    have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ => (MvPolynomial.eval (e3.symm q) P) ^ 2) := by
      simpa [he3_symm] using hcont_p3
    have hint3 : Integrable (fun q => (MvPolynomial.eval (e3.symm q) P) ^ 2)
        ((volume.restrict I0).prod ((volume.restrict I1).prod (volume.restrict I2))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      have hK : IsCompact (Set.Icc (a 0) (b 0) ×ˢ (Set.Icc (a 1) (b 1) ×ˢ Set.Icc (a 2) (b 2))) :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hsub : I0 ×ˢ (I1 ×ˢ I2) ⊆
          Set.Icc (a 0) (b 0) ×ˢ (Set.Icc (a 1) (b 1) ×ˢ Set.Icc (a 2) (b 2)) :=
        Set.prod_mono Set.Ioo_subset_Icc_self (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      exact (hcont3.continuousOn.integrableOn_compact hK).mono_set hsub
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, integral_prod _ hint3, intervalIntegral.integral_of_le (hab 0).le,
      ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun u0 _ => ?_
    have hint2 : Integrable (fun q : ℝ × ℝ => (MvPolynomial.eval (e3.symm (u0, q)) P) ^ 2)
        ((volume.restrict I1).prod (volume.restrict I2)) := by
      rw [Measure.prod_restrict]
      have hK : IsCompact (Set.Icc (a 1) (b 1) ×ˢ Set.Icc (a 2) (b 2)) :=
        isCompact_Icc.prod isCompact_Icc
      have hsub : I1 ×ˢ I2 ⊆ Set.Icc (a 1) (b 1) ×ˢ Set.Icc (a 2) (b 2) :=
        Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      exact ((hcont3.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK).mono_set hsub
    rw [integral_prod _ hint2,
      intervalIntegral.integral_of_le (hab 1).le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun u1 _ => ?_
    dsimp only [g2]
    rw [intervalIntegral.integral_of_le (hab 2).le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun u2 _ => ?_
    rw [he3_symm]
  have hxvec : WithLp.ofLp x = ![x 0, x 1, x 2] := by
    ext j; fin_cases j <;> rfl
  rw [hbox_eq, hxvec]
  exact hstep (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)

end PauliFierzUV.Foundations.Analysis.Polynomials
