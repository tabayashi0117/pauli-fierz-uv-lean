import PauliFierzUV.Foundations.MinimalCoupling.CouplingData
import PauliFierzUV.Foundations.MinimalCoupling.VectorLaplacian
import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.Foundations.Operators.Perturbation

/-!
# Quadratic Kato–Rellich Continuation and Field Operator Bounds

This module builds the Fock-space operator-theoretic tools needed for minimal coupling:
1. **Quadratic Kato–Rellich continuation (`katoRellichContinuationQuad`)** for one-parameter
   quadratic families `H(t) = H₀ + t V₁ + t² V₂` (`t ∈ [0, 1]`) with a uniform a priori bound.
2. **Energy-relative field bounds and exact commutators** for the vector potential components
   `A_μ(x) = fieldOp (couplingVec data x μ)`:
   - `H_f`-form-relative and `H_f`-operator-relative bounds for `A_μ(x)` and `[H_f, A_μ(x)]`,
   - exact commutators `[H_f, A_μ(x)] = conjField (couplingVecOmega data x μ)` and
     `[P_{f,ν}, A_μ(x)] = conjField (couplingVecK data x ν μ)` on finite-particle cores,
   - exact Coulomb gauge `∑_μ [P_{f,μ}, A_μ(x)] = 0`,
   - domain mapping `A_μ(x) (D(H_f)) ⊆ Q(H_f) ⊆ D(A_μ(x))` and the quadratic bound
     `‖A_μ(x)² ψ‖ ≤ M₁ ‖H_f ψ‖ + M₂ ‖ψ‖` on `D(H_f)` with constants independent of `x`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap NNReal ENNReal Matrix
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.MinimalCoupling

/-! ### 1. Quadratic Kato–Rellich Continuation -/

section QuadraticKatoRellich

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma linearPMap_smul_isSymmetric {V : H →ₗ.[ℂ] H} (hV : V.IsSymmetric) (r : ℝ) :
    ((r : ℂ) • V).IsSymmetric := fun x y => by
  change ⟪(r : ℂ) • V x, (y : H)⟫_ℂ = ⟪(x : H), (r : ℂ) • V y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hV x y]

omit [CompleteSpace H] in
private lemma linearPMap_add_isSymmetric {V₁ V₂ : H →ₗ.[ℂ] H}
    (hV₁ : V₁.IsSymmetric) (hV₂ : V₂.IsSymmetric) :
    (V₁ + V₂).IsSymmetric := fun x y => by
  change ⟪V₁ ⟨x.1, x.2.1⟩ + V₂ ⟨x.1, x.2.2⟩, (y : H)⟫_ℂ =
    ⟪(x : H), V₁ ⟨y.1, y.2.1⟩ + V₂ ⟨y.1, y.2.2⟩⟫_ℂ
  rw [inner_add_left, inner_add_right, hV₁ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩,
    hV₂ ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩]

/-- **Quadratic Kato–Rellich Continuation Theorem**:
Suppose `H₀` is self-adjoint, `V₁, V₂` are symmetric with `D(H₀) ≤ D(V₁) ⊓ D(V₂)` and finite
`H₀`-relative bounds `‖V₁ x‖ ≤ M₁ ‖H₀ x‖ + B₁ ‖x‖`, `‖V₂ x‖ ≤ M₂ ‖H₀ x‖ + B₂ ‖x‖`, and we have
the uniform a priori bound
`‖H₀ x‖ ≤ C * (‖H₀ x + t V₁ x + t² V₂ x‖ + ‖x‖)` for all `t ∈ [0, 1]` and `x ∈ D(H₀)`.
Then `H₀ + V₁ + V₂` is self-adjoint on `D(H₀)`, and every core of `H₀` is a core of
`H₀ + V₁ + V₂`. -/
theorem katoRellichContinuationQuad {H₀ : SelfAdjointOperator H} {V₁ V₂ : H →ₗ.[ℂ] H}
    (hV₁sym : V₁.IsSymmetric) (hV₂sym : V₂.IsSymmetric)
    (hdom₁ : H₀.toPMap.domain ≤ V₁.domain) (hdom₂ : H₀.toPMap.domain ≤ V₂.domain)
    {M₁ B₁ M₂ B₂ C : ℝ} (hM₁ : 0 ≤ M₁) (hB₁ : 0 ≤ B₁) (hM₂ : 0 ≤ M₂) (hB₂ : 0 ≤ B₂) (hC : 0 ≤ C)
    (hV₁_bdd : ∀ x : H₀.toPMap.domain, ‖V₁ ⟨x.1, hdom₁ x.2⟩‖ ≤ M₁ * ‖H₀.toPMap x‖ + B₁ * ‖(x : H)‖)
    (hV₂_bdd : ∀ x : H₀.toPMap.domain, ‖V₂ ⟨x.1, hdom₂ x.2⟩‖ ≤ M₂ * ‖H₀.toPMap x‖ + B₂ * ‖(x : H)‖)
    (hapriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : H₀.toPMap.domain,
      ‖H₀.toPMap x‖ ≤ C * (‖H₀.toPMap x + (t : ℂ) • V₁ ⟨x.1, hdom₁ x.2⟩ +
        ((t ^ 2 : ℝ) : ℂ) • V₂ ⟨x.1, hdom₂ x.2⟩‖ + ‖(x : H)‖)) :
    IsSelfAdjoint ((H₀.toPMap + V₁) + V₂) ∧
    ((H₀.toPMap + V₁) + V₂).domain = H₀.toPMap.domain ∧
    (∀ D : Submodule ℂ H, H₀.toPMap.HasCore D → ((H₀.toPMap + V₁) + V₂).HasCore D) := by
  let M : ℝ := M₁ + 2 * M₂
  let B : ℝ := B₁ + 2 * B₂
  have hM : 0 ≤ M := by positivity
  have hB : 0 ≤ B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M * C + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN.le
  set δ : ℝ := ((N : ℝ))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  have hδMC : δ * M * C < 1 / 2 := by
    dsimp [δ]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
    linarith
  let Ht : ℝ → H →ₗ.[ℂ] H := fun t => (H₀.toPMap + (t : ℂ) • V₁) + ((t ^ 2 : ℝ) : ℂ) • V₂
  have hHt_dom : ∀ t : ℝ, (Ht t).domain = H₀.toPMap.domain := fun t => by
    change (H₀.toPMap.domain ⊓ V₁.domain) ⊓ V₂.domain = H₀.toPMap.domain
    rw [inf_eq_left.mpr hdom₁, inf_eq_left.mpr hdom₂]
  have hstep : ∀ k : ℕ, k ≤ N →
      IsSelfAdjoint (Ht ((k : ℝ) / (N : ℝ))) ∧
      (∀ D : Submodule ℂ H, H₀.toPMap.HasCore D → (Ht ((k : ℝ) / (N : ℝ))).HasCore D) := by
    intro k hk
    induction k with
    | zero =>
      have heq : Ht ((0 : ℕ) / (N : ℝ)) = H₀.toPMap := by
        refine LinearPMap.ext (hHt_dom _) fun x hx₁ hx₂ => ?_
        change (H₀.toPMap ⟨x, hx₁.1.1⟩ + (((0 : ℕ) / (N : ℝ) : ℝ) : ℂ) • V₁ ⟨x, hx₁.1.2⟩) +
            (((((0 : ℕ) / (N : ℝ)) ^ 2 : ℝ)) : ℂ) • V₂ ⟨x, hx₁.2⟩ = H₀.toPMap ⟨x, hx₂⟩
        simp
      rw [heq]
      exact ⟨H₀.isSelfAdjoint, fun _ h => h⟩
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨hSA_k, hcore_k⟩ := ih hk'
      set tk : ℝ := (k : ℝ) / (N : ℝ)
      have htk_mem : tk ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk')⟩
      let Hk : SelfAdjointOperator H := ⟨Ht tk, hSA_k⟩
      have hHk_dom_eq : Hk.toPMap.domain = H₀.toPMap.domain := hHt_dom tk
      let c₂ : ℝ := (2 * (k : ℝ) + 1) / ((N : ℝ) ^ 2)
      have hc₂_nn : 0 ≤ c₂ := by positivity
      have hc₂_le : c₂ ≤ 2 * δ := by
        dsimp only [c₂, δ]
        have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
        rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]
        have hmul : 2 * (N : ℝ)⁻¹ * (N : ℝ) ^ 2 = 2 * (N : ℝ) := by
          field_simp [hN_pos.ne']
        rw [hmul]; linarith
      let W : H →ₗ.[ℂ] H := (δ : ℂ) • V₁ + (c₂ : ℂ) • V₂
      have hW_sym : W.IsSymmetric :=
        linearPMap_add_isSymmetric (linearPMap_smul_isSymmetric hV₁sym δ)
          (linearPMap_smul_isSymmetric hV₂sym c₂)
      have hW_dom : Hk.toPMap.domain ≤ W.domain := by
        rw [hHk_dom_eq]
        exact le_inf hdom₁ hdom₂
      have hrel_step : ∀ x : Hk.toPMap.domain,
          ‖W ⟨x.1, hW_dom x.2⟩‖ ≤
            (δ * M * C) * ‖Hk.toPMap x‖ + (δ * M * C + δ * B) * ‖(x : H)‖ := by
        intro x
        have hx0 : x.1 ∈ H₀.toPMap.domain := hHk_dom_eq ▸ x.2
        have hHk_val : Hk.toPMap x = H₀.toPMap ⟨x.1, hx0⟩ + (tk : ℂ) • V₁ ⟨x.1, hdom₁ hx0⟩ +
            ((tk ^ 2 : ℝ) : ℂ) • V₂ ⟨x.1, hdom₂ hx0⟩ := rfl
        have hap := hapriori tk htk_mem ⟨x.1, hx0⟩
        rw [← hHk_val] at hap
        have h1 := hV₁_bdd ⟨x.1, hx0⟩
        have h2 := hV₂_bdd ⟨x.1, hx0⟩
        change ‖(δ : ℂ) • V₁ ⟨x.1, hdom₁ hx0⟩ + (c₂ : ℂ) • V₂ ⟨x.1, hdom₂ hx0⟩‖ ≤ _
        calc ‖(δ : ℂ) • V₁ ⟨x.1, hdom₁ hx0⟩ + (c₂ : ℂ) • V₂ ⟨x.1, hdom₂ hx0⟩‖
            ≤ ‖(δ : ℂ) • V₁ ⟨x.1, hdom₁ hx0⟩‖ + ‖(c₂ : ℂ) • V₂ ⟨x.1, hdom₂ hx0⟩‖ := norm_add_le _ _
          _ = δ * ‖V₁ ⟨x.1, hdom₁ hx0⟩‖ + c₂ * ‖V₂ ⟨x.1, hdom₂ hx0⟩‖ := by
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hδ_pos.le, Real.norm_of_nonneg hc₂_nn]
          _ ≤ δ * ‖V₁ ⟨x.1, hdom₁ hx0⟩‖ + (2 * δ) * ‖V₂ ⟨x.1, hdom₂ hx0⟩‖ := by gcongr
          _ ≤ δ * (M₁ * ‖H₀.toPMap ⟨x.1, hx0⟩‖ + B₁ * ‖(x : H)‖) +
                (2 * δ) * (M₂ * ‖H₀.toPMap ⟨x.1, hx0⟩‖ + B₂ * ‖(x : H)‖) := by gcongr
          _ = δ * M * ‖H₀.toPMap ⟨x.1, hx0⟩‖ + δ * B * ‖(x : H)‖ := by dsimp only [M, B]; ring
          _ ≤ δ * M * (C * (‖Hk.toPMap x‖ + ‖(x : H)‖)) + δ * B * ‖(x : H)‖ := by gcongr
          _ = (δ * M * C) * ‖Hk.toPMap x‖ + (δ * M * C + δ * B) * ‖(x : H)‖ := by ring
      have hKR := katoRellich hW_sym hW_dom (by positivity) (by linarith) (by positivity) hrel_step
      have heq_next : Hk.toPMap + W = Ht (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        refine LinearPMap.ext ?_ ?_
        · rw [hKR.2, hHk_dom_eq, hHt_dom]
        · intro x hx₁ hx₂
          have h1eq : tk + δ = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
            dsimp only [tk, δ]; push_cast; field_simp [hN_pos.ne']
          have h2eq : tk ^ 2 + c₂ = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 := by
            dsimp only [tk, c₂]; push_cast; field_simp [hN_pos.ne']; ring
          have h2eq' : (tk + δ) ^ 2 = tk ^ 2 + c₂ := by rw [h1eq, h2eq]
          change ((H₀.toPMap ⟨x, hx₁.1.1.1⟩ + (tk : ℂ) • V₁ ⟨x, hx₁.1.1.2⟩) +
              ((tk ^ 2 : ℝ) : ℂ) • V₂ ⟨x, hx₁.1.2⟩) +
              ((δ : ℂ) • V₁ ⟨x, hx₁.2.1⟩ + (c₂ : ℂ) • V₂ ⟨x, hx₁.2.2⟩) =
            (H₀.toPMap ⟨x, hx₂.1.1⟩ + ((((k + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • V₁ ⟨x, hx₂.1.2⟩) +
              ((((((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 : ℝ)) : ℂ) • V₂ ⟨x, hx₂.2⟩
          rw [← h1eq, h2eq']
          push_cast
          rw [add_smul, add_smul]
          abel
      rw [← heq_next]
      exact ⟨hKR.1, fun D hD => katoRellich_hasCore hW_sym hW_dom (by positivity) (by linarith)
        (by positivity) hrel_step (hcore_k D hD)⟩
  obtain ⟨hSA_N, hcore_N⟩ := hstep N le_rfl
  have hNN : ((N : ℝ) / (N : ℝ)) = 1 := div_self hN_pos.ne'
  have hHt1 : Ht ((N : ℝ) / (N : ℝ)) = (H₀.toPMap + V₁) + V₂ := by
    rw [hNN]
    refine LinearPMap.ext (by rw [hHt_dom]; change H₀.toPMap.domain = (H₀.toPMap.domain ⊓ V₁.domain) ⊓ V₂.domain; rw [inf_eq_left.mpr hdom₁, inf_eq_left.mpr hdom₂]) ?_
    intro x hx₁ hx₂
    change (H₀.toPMap ⟨x, hx₁.1.1⟩ + ((1 : ℝ) : ℂ) • V₁ ⟨x, hx₁.1.2⟩) +
        (((1 ^ 2 : ℝ)) : ℂ) • V₂ ⟨x, hx₁.2⟩ =
      (H₀.toPMap ⟨x, hx₂.1.1⟩ + V₁ ⟨x, hx₂.1.2⟩) + V₂ ⟨x, hx₂.2⟩
    simp
  rw [← hHt1]
  exact ⟨hSA_N, hHt_dom _, hcore_N⟩

/-- Variant of `katoRellichContinuationQuad` stated directly for a target operator `S` equal to
`H₀ + V₁ + V₂` on `D(H₀)`, avoiding `LinearPMap.add` instance diamonds on concrete Hilbert spaces. -/
theorem katoRellichContinuationQuad_of_eq {H₀ : SelfAdjointOperator H} {V₁ V₂ S : H →ₗ.[ℂ] H}
    (hV₁sym : V₁.IsSymmetric) (hV₂sym : V₂.IsSymmetric)
    (hdom₁ : H₀.toPMap.domain ≤ V₁.domain) (hdom₂ : H₀.toPMap.domain ≤ V₂.domain)
    {M₁ B₁ M₂ B₂ C : ℝ} (hM₁ : 0 ≤ M₁) (hB₁ : 0 ≤ B₁) (hM₂ : 0 ≤ M₂) (hB₂ : 0 ≤ B₂) (hC : 0 ≤ C)
    (hV₁_bdd : ∀ x : H₀.toPMap.domain, ‖V₁ ⟨x.1, hdom₁ x.2⟩‖ ≤ M₁ * ‖H₀.toPMap x‖ + B₁ * ‖(x : H)‖)
    (hV₂_bdd : ∀ x : H₀.toPMap.domain, ‖V₂ ⟨x.1, hdom₂ x.2⟩‖ ≤ M₂ * ‖H₀.toPMap x‖ + B₂ * ‖(x : H)‖)
    (hapriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : H₀.toPMap.domain,
      ‖H₀.toPMap x‖ ≤ C * (‖H₀.toPMap x + (t : ℂ) • V₁ ⟨x.1, hdom₁ x.2⟩ +
        ((t ^ 2 : ℝ) : ℂ) • V₂ ⟨x.1, hdom₂ x.2⟩‖ + ‖(x : H)‖))
    (hS_dom : S.domain = H₀.toPMap.domain)
    (hS_apply : ∀ x : H₀.toPMap.domain,
      S ⟨x.1, hS_dom.symm ▸ x.2⟩ = H₀.toPMap x + V₁ ⟨x.1, hdom₁ x.2⟩ + V₂ ⟨x.1, hdom₂ x.2⟩) :
    IsSelfAdjoint S ∧ S.domain = H₀.toPMap.domain ∧
      (∀ D : Submodule ℂ H, H₀.toPMap.HasCore D → S.HasCore D) := by
  have hKR := katoRellichContinuationQuad hV₁sym hV₂sym hdom₁ hdom₂
    hM₁ hB₁ hM₂ hB₂ hC hV₁_bdd hV₂_bdd hapriori
  have hSeq : S = (H₀.toPMap + V₁) + V₂ :=
    LinearPMap.ext (hS_dom.trans hKR.2.1.symm) fun x hx1 hx2 => by
      have hx0 : x ∈ H₀.toPMap.domain := hS_dom ▸ hx1
      have h1 : S ⟨x, hx1⟩ = S ⟨x, hS_dom.symm ▸ hx0⟩ := congrArg S (Subtype.ext rfl)
      rw [h1, hS_apply ⟨x, hx0⟩]; rfl
  rw [hSeq]
  exact hKR

/-- Single-perturbation (`V₁ = 0`) specialization of `katoRellichContinuationQuad_of_eq`. -/
theorem katoRellichContinuationOne_of_eq {H₀ : SelfAdjointOperator H} {V₂ S : H →ₗ.[ℂ] H}
    (hV₂sym : V₂.IsSymmetric) (hdom₂ : H₀.toPMap.domain ≤ V₂.domain)
    {M₂ B₂ C : ℝ} (hM₂ : 0 ≤ M₂) (hB₂ : 0 ≤ B₂) (hC : 0 ≤ C)
    (hV₂_bdd : ∀ x : H₀.toPMap.domain, ‖V₂ ⟨x.1, hdom₂ x.2⟩‖ ≤ M₂ * ‖H₀.toPMap x‖ + B₂ * ‖(x : H)‖)
    (hapriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : H₀.toPMap.domain,
      ‖H₀.toPMap x‖ ≤ C * (‖H₀.toPMap x + ((t ^ 2 : ℝ) : ℂ) • V₂ ⟨x.1, hdom₂ x.2⟩‖ + ‖(x : H)‖))
    (hS_dom : S.domain = H₀.toPMap.domain)
    (hS_apply : ∀ x : H₀.toPMap.domain,
      S ⟨x.1, hS_dom.symm ▸ x.2⟩ = H₀.toPMap x + V₂ ⟨x.1, hdom₂ x.2⟩) :
    IsSelfAdjoint S ∧ S.domain = H₀.toPMap.domain ∧
      (∀ D : Submodule ℂ H, H₀.toPMap.HasCore D → S.HasCore D) := by
  let V₁ : H →ₗ.[ℂ] H := { domain := ⊤, toFun := 0 }
  exact katoRellichContinuationQuad_of_eq (V₁ := V₁)
    (fun _ _ => by change ⟪(0 : H), _⟫_ℂ = ⟪_, (0 : H)⟫_ℂ; simp)
    hV₂sym (fun _ _ => trivial) hdom₂ le_rfl le_rfl hM₂ hB₂ hC
    (fun _ => by change ‖(0 : H)‖ ≤ _; simp)
    hV₂_bdd
    (fun t ht x => by
      have h0 : V₁ ⟨x.1, trivial⟩ = 0 := rfl
      rw [h0, smul_zero, add_zero]
      exact hapriori t ht x)
    hS_dom
    (fun x => by
      have h0 : V₁ ⟨x.1, trivial⟩ = 0 := rfl
      rw [h0, add_zero]
      exact hS_apply x)

end QuadraticKatoRellich

/-! ### 2. Field Operator Bounds, Exact Commutators, and Quadratic `A_μ²` Bound -/

section FieldBounds

private lemma inner_self_re_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- Pointwise a.e. energy-weight relation `‖u_μ(x, k)‖ ≤ √‖k‖ · ‖(ω^{-1/2} u_μ)(x, k)‖`. -/
lemma norm_couplingVec_le_sqrt_mul_invSqrtOmega {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ‖(couplingVec data x μ).toLp k‖ ≤
        Real.sqrt ‖k‖ * ‖(couplingVecInvSqrtOmega data x μ).toLp k‖ := by
  filter_upwards [couplingVec_coeFn_ae data x μ, couplingVecInvSqrtOmega_coeFn_ae data x μ]
    with k h1 h2
  rw [h1, h2]
  by_cases hk : k = 0
  · subst hk
    simp [couplingVecFun]
  · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hrt_pos : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr hk_pos
    dsimp only [couplingVecInvSqrtOmegaFun]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrt_pos.le),
      ← mul_assoc, mul_inv_cancel₀ hrt_pos.ne', one_mul]

/-- Pointwise a.e. energy-weight relation `‖(ω u_μ)(x, k)‖ ≤ √‖k‖ · ‖(ω^{1/2} u_μ)(x, k)‖`. -/
lemma norm_couplingVecOmega_le_sqrt_mul_sqrtOmega {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ‖(couplingVecOmega data x μ).toLp k‖ ≤
        Real.sqrt ‖k‖ * ‖(couplingVecSqrtOmega data x μ).toLp k‖ := by
  filter_upwards [couplingVecOmega_coeFn_ae data x μ, couplingVecSqrtOmega_coeFn_ae data x μ]
    with k h1 h2
  rw [h1, h2]
  dsimp only [couplingVecOmegaFun, couplingVecSqrtOmegaFun]
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg k), Real.norm_of_nonneg (Real.sqrt_nonneg ‖k‖),
    ← mul_assoc, Real.mul_self_sqrt (norm_nonneg k)]

/-- `couplingVec data x μ` belongs to `D(photonEnergyOp d)`, with `ω u_μ(x) = couplingVecOmega data x μ`. -/
lemma couplingVec_mem_photonEnergyOp_domain {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    couplingVec data x μ ∈ (photonEnergyOp d).toPMap.domain := by
  change MemLp (fun k : Vec d => (‖k‖ : ℂ) • (couplingVec data x μ).toLp k) 2 volume
  refine (Lp.memLp (couplingVecOmega data x μ).toLp).ae_eq ?_
  filter_upwards [couplingVecOmega_coeFn_ae data x μ, couplingVec_coeFn_ae data x μ] with k h1 h2
  rw [h1, h2]; rfl

lemma photonEnergyOp_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    (photonEnergyOp d).toPMap ⟨couplingVec data x μ, couplingVec_mem_photonEnergyOp_domain data x μ⟩ =
      couplingVecOmega data x μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseMultOp_coeFn_ae d continuous_norm.measurable
      ⟨couplingVec data x μ, couplingVec_mem_photonEnergyOp_domain data x μ⟩,
    couplingVec_coeFn_ae data x μ, couplingVecOmega_coeFn_ae data x μ] with k h1 h2 h3
  change ((transverseMultOp d continuous_norm.measurable).toPMap
    ⟨couplingVec data x μ, couplingVec_mem_photonEnergyOp_domain data x μ⟩).toLp k = _
  rw [h1, h2, h3]; rfl

/-- `couplingVec data x μ` belongs to `D(photonMomentumOp d ν)`, with
`k_ν u_μ(x) = couplingVecK data x ν μ`. -/
lemma couplingVec_mem_photonMomentumOp_domain {d : ℕ} (data : CouplingData d)
    (x : Vec d) (ν μ : Fin d) :
    couplingVec data x μ ∈ (photonMomentumOp d ν).toPMap.domain := by
  change MemLp (fun k : Vec d => (k ν : ℂ) • (couplingVec data x μ).toLp k) 2 volume
  refine (Lp.memLp (couplingVecK data x ν μ).toLp).ae_eq ?_
  filter_upwards [couplingVecK_coeFn_ae data x ν μ, couplingVec_coeFn_ae data x μ] with k h1 h2
  rw [h1, h2]; rfl

lemma photonMomentumOp_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d) :
    (photonMomentumOp d ν).toPMap
      ⟨couplingVec data x μ, couplingVec_mem_photonMomentumOp_domain data x ν μ⟩ =
      couplingVecK data x ν μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseMultOp_coeFn_ae d (PiLp.continuous_apply 2 _ ν).measurable
      ⟨couplingVec data x μ, couplingVec_mem_photonMomentumOp_domain data x ν μ⟩,
    couplingVec_coeFn_ae data x μ, couplingVecK_coeFn_ae data x ν μ] with k h1 h2 h3
  change ((transverseMultOp d (PiLp.continuous_apply 2 _ ν).measurable).toPMap
    ⟨couplingVec data x μ, couplingVec_mem_photonMomentumOp_domain data x ν μ⟩).toLp k = _
  rw [h1, h2, h3]; rfl

/-- One-photon quadratic bound `|⟪f, h⟫|² ≤ ‖g‖² Re ⟪h, ω h⟫` when `‖f(k)‖ ≤ √‖k‖ ‖g(k)‖` a.e. -/
lemma photonEnergyOp_inner_sq_le {d : ℕ} (f g : TransversePhotonSpace d)
    (hfg : ∀ᵐ k ∂(volume : Measure (Vec d)), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖)
    (h : (photonEnergyOp d).toPMap.domain) :
    ‖⟪f, (h : TransversePhotonSpace d)⟫_ℂ‖ ^ 2 ≤
      ‖g‖ ^ 2 * (⟪(h : TransversePhotonSpace d), (photonEnergyOp d).toPMap h⟫_ℂ).re :=
  multOp_inner_sq_le (volume : Measure (Vec d)) (VecC d) continuous_norm.measurable
    (Eventually.of_forall fun k => norm_nonneg k) f.toLp g.toLp hfg ⟨h.1.toLp, h.2⟩

/-- `Q(H_f) ≤ createDomain (couplingVec data x μ)` for every `x : Vec d` and `μ : Fin d`. -/
lemma Hf_form_domain_le_createDomain_couplingVec {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    ((Hf d).form (Hf_bddBelow d)).domain ≤ createDomain (couplingVec data x μ) :=
  dGamma_form_domain_le_createDomain (photonEnergyOp d) (photonEnergyOp_isSemiboundedBelow_zero d)
    (couplingVec data x μ)
    (photonEnergyOp_inner_sq_le (couplingVec data x μ) (couplingVecInvSqrtOmega data x μ)
      (norm_couplingVec_le_sqrt_mul_invSqrtOmega data x μ))

/-- `D(H_f) ≤ createDomain (couplingVec data x μ)` for every `x : Vec d` and `μ : Fin d`. -/
lemma Hf_domain_le_createDomain_couplingVec {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    (Hf d).toPMap.domain ≤ createDomain (couplingVec data x μ) :=
  ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
    (Hf_form_domain_le_createDomain_couplingVec data x μ)

/-- Uniform `H_f`-form bound on `fieldOp (couplingVec data x μ)` (constants independent of `x`). -/
theorem norm_fieldOp_couplingVec_sq_le_Hf_form {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) (ψ : ((Hf d).form (Hf_bddBelow d)).domain) :
    ‖fieldOp (couplingVec data x μ)
      ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ ψ.2⟩‖ ^ 2 ≤
      4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ψ +
      2 * ‖couplingVec data 0 μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
  have h1 := norm_fieldOp_sq_le_dGamma_form (photonEnergyOp d)
    (photonEnergyOp_isSemiboundedBelow_zero d) (couplingVec data x μ)
    (photonEnergyOp_inner_sq_le (couplingVec data x μ) (couplingVecInvSqrtOmega data x μ)
      (norm_couplingVec_le_sqrt_mul_invSqrtOmega data x μ)) ψ
  have hn1 : ‖couplingVecInvSqrtOmega data x μ‖ = ‖couplingVecInvSqrtOmega data 0 μ‖ :=
    norm_couplingVecInvSqrtOmega_eq_zero data x μ
  have hrhs : 4 * ‖couplingVecInvSqrtOmega data x μ‖ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ψ +
      2 * ‖couplingVec data x μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 =
      4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ψ +
      2 * ‖couplingVec data 0 μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
    rw [hn1, norm_couplingVec_eq_zero]
  exact h1.trans_eq hrhs

/-- Uniform `H_f`-operator bound on `fieldOp (couplingVec data x μ)` (constants independent of `x`). -/
theorem norm_fieldOp_couplingVec_sq_le_Hf {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) (ψ : (Hf d).toPMap.domain) :
    ‖fieldOp (couplingVec data x μ)
      ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩‖ ^ 2 ≤
      4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 *
        (⟪(ψ : FockSpace (TransversePhotonSpace d)), (Hf d).toPMap ψ⟫_ℂ).re +
      2 * ‖couplingVec data 0 μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
  have h := norm_fieldOp_couplingVec_sq_le_Hf_form data x μ
    ⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2⟩
  rwa [(Hf d).form_eval_domain (Hf_bddBelow d) ψ] at h

/-- `Q(H_f) ≤ createDomain (couplingVecOmega data x μ)` and `H_f`-bound on `conjField (ω u_μ)`. -/
lemma Hf_form_domain_le_createDomain_couplingVecOmega {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    ((Hf d).form (Hf_bddBelow d)).domain ≤ createDomain (couplingVecOmega data x μ) :=
  dGamma_form_domain_le_createDomain (photonEnergyOp d) (photonEnergyOp_isSemiboundedBelow_zero d)
    (couplingVecOmega data x μ)
    (photonEnergyOp_inner_sq_le (couplingVecOmega data x μ) (couplingVecSqrtOmega data x μ)
      (norm_couplingVecOmega_le_sqrt_mul_sqrtOmega data x μ))

lemma norm_conjField_sq_le_annihilate {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (f : ℌ) (ψ : createDomain f) :
    ‖conjField f ψ‖ ^ 2 ≤ 4 * ‖annihilate f ψ‖ ^ 2 + 2 * ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  have htr : ‖conjField f ψ‖ ≤ ‖create f ψ‖ + ‖annihilate f ψ‖ := by
    change ‖create f ψ - annihilate f ψ‖ ≤ _
    exact norm_sub_le _ _
  have hsq : ‖conjField f ψ‖ ^ 2 ≤ 2 * ‖create f ψ‖ ^ 2 + 2 * ‖annihilate f ψ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖create f ψ‖ - ‖annihilate f ψ‖), norm_nonneg (conjField f ψ),
      norm_nonneg (create f ψ), norm_nonneg (annihilate f ψ)]
  rw [norm_create_sq_eq f ψ] at hsq
  linarith

theorem norm_conjField_couplingVecOmega_sq_le_Hf {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) (ψ : (Hf d).toPMap.domain) :
    ‖conjField (couplingVecOmega data x μ)
      ⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
        (Hf_form_domain_le_createDomain_couplingVecOmega data x μ) ψ.2⟩‖ ^ 2 ≤
      4 * ‖couplingVecSqrtOmega data 0 μ‖ ^ 2 *
        (⟪(ψ : FockSpace (TransversePhotonSpace d)), (Hf d).toPMap ψ⟫_ℂ).re +
      2 * ‖couplingVecOmega data 0 μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
  have hψq : ψ.1 ∈ ((Hf d).form (Hf_bddBelow d)).domain :=
    ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2
  have h1 := norm_conjField_sq_le_annihilate (couplingVecOmega data x μ)
    ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVecOmega data x μ hψq⟩
  have h2 := norm_annihilate_sq_le_dGamma_form (photonEnergyOp d)
    (photonEnergyOp_isSemiboundedBelow_zero d) (couplingVecOmega data x μ)
    (photonEnergyOp_inner_sq_le (couplingVecOmega data x μ) (couplingVecSqrtOmega data x μ)
      (norm_couplingVecOmega_le_sqrt_mul_sqrtOmega data x μ)) ⟨ψ.1, hψq⟩
  have hev : ((dGamma (photonEnergyOp d)).form (Hf_bddBelow d)).eval ⟨ψ.1, hψq⟩ =
      (⟪(ψ : FockSpace (TransversePhotonSpace d)), (Hf d).toPMap ψ⟫_ℂ).re :=
    (Hf d).form_eval_domain (Hf_bddBelow d) ψ
  have hn1 : ‖couplingVecSqrtOmega data x μ‖ = ‖couplingVecSqrtOmega data 0 μ‖ := by
    have heq : phaseShiftUnitary x (couplingVecSqrtOmega data x μ) = couplingVecSqrtOmega data 0 μ := by
      apply TransversePhotonSpace.ext_ae
      filter_upwards [phaseShiftUnitary_coeFn_ae x (couplingVecSqrtOmega data x μ),
        couplingVecSqrtOmega_coeFn_ae data x μ, couplingVecSqrtOmega_coeFn_ae data 0 μ] with k hk1 hk2 hk3
      rw [hk1, hk2, hk3]
      dsimp only [couplingVecSqrtOmegaFun, couplingVecFun]
      simp only [smul_smul, inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      congr 1
      have hexp : Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (((Real.sqrt ‖k‖ : ℝ) : ℂ) *
            ((((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) *
            (data.formFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))))))
          = (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) *
              (((Real.sqrt ‖k‖ : ℝ) : ℂ) * ((((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) * data.formFactor k)) := by ring
        _ = _ := by rw [hexp, one_mul]
    rw [← (phaseShiftUnitary x).norm_map, heq]
  have hn2 : ‖couplingVecOmega data x μ‖ = ‖couplingVecOmega data 0 μ‖ :=
    norm_couplingVecOmega_eq_zero data x μ
  have h2' : ‖annihilate (couplingVecOmega data x μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVecOmega data x μ hψq⟩‖ ^ 2 ≤
      ‖couplingVecSqrtOmega data 0 μ‖ ^ 2 *
        (⟪(ψ : FockSpace (TransversePhotonSpace d)), (Hf d).toPMap ψ⟫_ℂ).re := by
    calc ‖annihilate (couplingVecOmega data x μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVecOmega data x μ hψq⟩‖ ^ 2
        ≤ ‖couplingVecSqrtOmega data x μ‖ ^ 2 *
          ((dGamma (photonEnergyOp d)).form (Hf_bddBelow d)).eval ⟨ψ.1, hψq⟩ := h2
      _ = ‖couplingVecSqrtOmega data 0 μ‖ ^ 2 *
          (⟪(ψ : FockSpace (TransversePhotonSpace d)), (Hf d).toPMap ψ⟫_ℂ).re := by
          rw [hn1, hev]
  have h1' : ‖conjField (couplingVecOmega data x μ)
        ⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
          (Hf_form_domain_le_createDomain_couplingVecOmega data x μ) ψ.2⟩‖ ^ 2 ≤
      4 * ‖annihilate (couplingVecOmega data x μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVecOmega data x μ hψq⟩‖ ^ 2 +
      2 * ‖couplingVecOmega data 0 μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
    calc _ ≤ 4 * ‖annihilate (couplingVecOmega data x μ)
              ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVecOmega data x μ hψq⟩‖ ^ 2 +
            2 * ‖couplingVecOmega data x μ‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := h1
      _ = _ := by rw [hn2]
  linarith

/-- `dGamma T` maps `finiteParticleCore D(T)` into `finiteParticle ℌ`. -/
lemma dGamma_mem_finiteParticle {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : SelfAdjointOperator ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticleCore T.toPMap.domain) :
    (dGamma T).toPMap ⟨ψ, finiteParticleCore_le_dGamma_domain T hψ⟩ ∈ finiteParticle ℌ := by
  rw [mem_finiteParticle_iff_exists_bound]
  obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp (finiteParticleCore_le_finiteParticle T.toPMap.domain hψ)
  refine ⟨N, fun n hn => ?_⟩
  rw [dGamma_apply]
  have h0 : (⟨ψ n, (finiteParticleCore_le_dGamma_domain T hψ).1 n⟩ : (dGammaSector n T).toPMap.domain) = 0 :=
    Subtype.ext (hN n hn)
  rw [h0, LinearPMap.map_zero]

lemma mem_Hf_of_core {d : ℕ} {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain) :
    ψ ∈ (Hf d).toPMap.domain :=
  finiteParticleCore_le_dGamma_domain (photonEnergyOp d) hψ

lemma mem_Pf_of_core {d : ℕ} (ν : Fin d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (photonMomentumOp d ν).toPMap.domain) :
    ψ ∈ (Pf d ν).toPMap.domain :=
  finiteParticleCore_le_dGamma_domain (photonMomentumOp d ν) hψ

lemma mem_create_of_core {d : ℕ} {D : Submodule ℂ (TransversePhotonSpace d)}
    (f : TransversePhotonSpace d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore D) :
    ψ ∈ createDomain f :=
  finiteParticle_le_createDomain f (finiteParticleCore_le_finiteParticle D hψ)

lemma mem_Pf_core_of_iInf {d : ℕ} (μ : Fin d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (⨅ ν : Fin d, (photonMomentumOp d ν).toPMap.domain)) :
    ψ ∈ finiteParticleCore (photonMomentumOp d μ).toPMap.domain :=
  finiteParticleCore_mono (iInf_le (fun ν : Fin d => (photonMomentumOp d ν).toPMap.domain) μ) hψ

lemma Hf_mem_finiteParticle {d : ℕ} {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain)
    (hψ_Hf : ψ ∈ (Hf d).toPMap.domain) :
    (Hf d).toPMap ⟨ψ, hψ_Hf⟩ ∈ finiteParticle (TransversePhotonSpace d) :=
  dGamma_mem_finiteParticle (photonEnergyOp d) hψ

lemma Pf_mem_finiteParticle {d : ℕ} (ν : Fin d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (photonMomentumOp d ν).toPMap.domain)
    (hψ_Pf : ψ ∈ (Pf d ν).toPMap.domain) :
    (Pf d ν).toPMap ⟨ψ, hψ_Pf⟩ ∈ finiteParticle (TransversePhotonSpace d) :=
  dGamma_mem_finiteParticle (photonMomentumOp d ν) hψ

private lemma conjField_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} (h : f = g) {ψ : FockSpace ℌ}
    (h1 : ψ ∈ createDomain f) (h2 : ψ ∈ createDomain g) :
    conjField f ⟨ψ, h1⟩ = conjField g ⟨ψ, h2⟩ := by
  subst h; rfl

private lemma fieldOp_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} (h : f = g) {ψ φ : FockSpace ℌ} (hψ : ψ = φ)
    (h1 : ψ ∈ createDomain f) (h2 : φ ∈ createDomain g) :
    fieldOp f ⟨ψ, h1⟩ = fieldOp g ⟨φ, h2⟩ := by
  subst h; subst hψ; rfl

/-- Exact commutator `[dΓ(T), fieldOp f] = conjField (T f)` on `finiteParticleCore T.toPMap.domain`. -/
theorem commutator_dGamma_fieldOp_finiteParticleCore {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : SelfAdjointOperator ℌ) (f : T.toPMap.domain) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticleCore T.toPMap.domain)
    (hψ_c : ψ ∈ createDomain (f : ℌ))
    (hψ_Tc : ψ ∈ createDomain (T.toPMap f))
    (hψ_dG : ψ ∈ (dGamma T).toPMap.domain)
    (h_fψ_dG : fieldOp (f : ℌ) ⟨ψ, hψ_c⟩ ∈ (dGamma T).toPMap.domain)
    (h_dGψ_c : (dGamma T).toPMap ⟨ψ, hψ_dG⟩ ∈ createDomain (f : ℌ)) :
    (dGamma T).toPMap ⟨fieldOp (f : ℌ) ⟨ψ, hψ_c⟩, h_fψ_dG⟩ -
        fieldOp (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ =
      conjField (T.toPMap f) ⟨ψ, hψ_Tc⟩ := by
  have hc : (dGamma T).toPMap ⟨create (f : ℌ) ⟨ψ, hψ_c⟩,
        finiteParticleCore_le_dGamma_domain T (create_mem_finiteParticleCore f.2 hψ)⟩ -
      create (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ =
      create (T.toPMap f) ⟨ψ, hψ_Tc⟩ :=
    commutator_dGamma_create_finiteParticleCore T f hψ
  have ha : (dGamma T).toPMap ⟨annihilate (f : ℌ) ⟨ψ, hψ_c⟩,
        finiteParticleCore_le_dGamma_domain T (annihilate_mem_finiteParticleCore (f : ℌ) hψ)⟩ -
      annihilate (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ =
      -annihilate (T.toPMap f) ⟨ψ, hψ_Tc⟩ :=
    commutator_dGamma_annihilate_finiteParticleCore T f hψ
  have hadd_dG : (dGamma T).toPMap ⟨fieldOp (f : ℌ) ⟨ψ, hψ_c⟩, h_fψ_dG⟩ =
      (dGamma T).toPMap ⟨create (f : ℌ) ⟨ψ, hψ_c⟩,
        finiteParticleCore_le_dGamma_domain T (create_mem_finiteParticleCore f.2 hψ)⟩ +
      (dGamma T).toPMap ⟨annihilate (f : ℌ) ⟨ψ, hψ_c⟩,
        finiteParticleCore_le_dGamma_domain T (annihilate_mem_finiteParticleCore (f : ℌ) hψ)⟩ := by
    rw [← (dGamma T).toPMap.map_add]; rfl
  have hf_dG : fieldOp (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ =
      create (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ +
      annihilate (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ := rfl
  have hcf : conjField (T.toPMap f) ⟨ψ, hψ_Tc⟩ =
      create (T.toPMap f) ⟨ψ, hψ_Tc⟩ + -annihilate (T.toPMap f) ⟨ψ, hψ_Tc⟩ := by
    change create (T.toPMap f) ⟨ψ, hψ_Tc⟩ - annihilate (T.toPMap f) ⟨ψ, hψ_Tc⟩ = _
    rw [sub_eq_add_neg]
  rw [hadd_dG, hf_dG, hcf, ← hc, ← ha]
  abel

/-- Exact commutator `[H_f, A_μ(x)] = conjField (couplingVecOmega data x μ)` on
`finiteParticleCore (photonEnergyOp d).toPMap.domain`. -/
theorem commutator_Hf_fieldOp_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain)
    (hψ_c : ψ ∈ createDomain (couplingVec data x μ))
    (hψ_oc : ψ ∈ createDomain (couplingVecOmega data x μ))
    (hψ_Hf : ψ ∈ (Hf d).toPMap.domain)
    (h_Aψ_Hf : fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩ ∈ (Hf d).toPMap.domain)
    (h_Hfψ_c : (Hf d).toPMap ⟨ψ, hψ_Hf⟩ ∈ createDomain (couplingVec data x μ)) :
    (Hf d).toPMap ⟨fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩, h_Aψ_Hf⟩ -
        fieldOp (couplingVec data x μ) ⟨(Hf d).toPMap ⟨ψ, hψ_Hf⟩, h_Hfψ_c⟩ =
      conjField (couplingVecOmega data x μ) ⟨ψ, hψ_oc⟩ := by
  have h := commutator_dGamma_fieldOp_finiteParticleCore (photonEnergyOp d)
    ⟨couplingVec data x μ, couplingVec_mem_photonEnergyOp_domain data x μ⟩ hψ hψ_c
    (mem_create_of_core _ hψ)
    hψ_Hf h_Aψ_Hf h_Hfψ_c
  exact h.trans (conjField_eq_of_eq (photonEnergyOp_couplingVec data x μ) _ hψ_oc)

/-- Exact commutator `[P_{f,ν}, A_μ(x)] = conjField (couplingVecK data x ν μ)` on
`finiteParticleCore (photonMomentumOp d ν).toPMap.domain`. -/
theorem commutator_Pf_fieldOp_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d)
    {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (photonMomentumOp d ν).toPMap.domain)
    (hψ_c : ψ ∈ createDomain (couplingVec data x μ))
    (hψ_kc : ψ ∈ createDomain (couplingVecK data x ν μ))
    (hψ_Pf : ψ ∈ (Pf d ν).toPMap.domain)
    (h_Aψ_Pf : fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩ ∈ (Pf d ν).toPMap.domain)
    (h_Pfψ_c : (Pf d ν).toPMap ⟨ψ, hψ_Pf⟩ ∈ createDomain (couplingVec data x μ)) :
    (Pf d ν).toPMap ⟨fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩, h_Aψ_Pf⟩ -
        fieldOp (couplingVec data x μ) ⟨(Pf d ν).toPMap ⟨ψ, hψ_Pf⟩, h_Pfψ_c⟩ =
      conjField (couplingVecK data x ν μ) ⟨ψ, hψ_kc⟩ := by
  have h := commutator_dGamma_fieldOp_finiteParticleCore (photonMomentumOp d ν)
    ⟨couplingVec data x μ, couplingVec_mem_photonMomentumOp_domain data x ν μ⟩ hψ hψ_c
    (mem_create_of_core _ hψ)
    hψ_Pf h_Aψ_Pf h_Pfψ_c
  exact h.trans (conjField_eq_of_eq (photonMomentumOp_couplingVec data x ν μ) _ hψ_kc)

private lemma createSector_zero {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] (m : ℕ) :
    createSector (ℌ := ℌ) m 0 = 0 := by
  simpa using createSector_smul (ℌ := ℌ) m (0 : ℂ) 0

private lemma annihilateSector_zero {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (m : ℕ) :
    annihilateSector (ℌ := ℌ) m 0 = 0 := by
  rw [annihilateSector, createSector_zero, map_zero]

private lemma annihilateSector_add {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (m : ℕ) (f₁ f₂ : ℌ) :
    annihilateSector m (f₁ + f₂) = annihilateSector m f₁ + annihilateSector m f₂ := by
  rw [annihilateSector, createSector_add, map_add]; rfl

private lemma annihilateSector_real_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (m : ℕ) (a : ℝ) (f : ℌ) :
    annihilateSector m (((a : ℝ) : ℂ) • f) = ((a : ℝ) : ℂ) • annihilateSector m f := by
  rw [annihilateSector, createSector_smul, map_smulₛₗ, Complex.conj_ofReal]; rfl

private lemma conjField_sum_finiteParticle {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {ι : Type*} (s : Finset ι) (g : ι → ℌ)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    ∑ i ∈ s, conjField (g i) ⟨ψ, finiteParticle_le_createDomain (g i) hψ⟩ =
      conjField (∑ i ∈ s, g i) ⟨ψ, finiteParticle_le_createDomain (∑ i ∈ s, g i) hψ⟩ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_zero, Pi.zero_apply]
    change (0 : SymHilbert n ℌ) =
      (create (0 : ℌ) ⟨ψ, finiteParticle_le_createDomain 0 hψ⟩ -
        annihilate (0 : ℌ) ⟨ψ, finiteParticle_le_createDomain 0 hψ⟩) n
    rw [lp.coeFn_sub, Pi.sub_apply]
    cases n with
    | zero =>
      change 0 = (0 : SymHilbert 0 ℌ) - annihilateSector 0 0 (ψ 1)
      rw [annihilateSector_zero, zero_apply, sub_zero]
    | succ m =>
      change 0 = createSector m 0 (ψ m) - annihilateSector (m + 1) 0 (ψ (m + 2))
      rw [createSector_zero, annihilateSector_zero, zero_apply, zero_apply, sub_self]
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih]
    refine lp.ext (funext fun n => ?_)
    have hcr : ∀ f₁ f₂ : ℌ,
        (create (f₁ + f₂) ⟨ψ, finiteParticle_le_createDomain _ hψ⟩) n =
          (create f₁ ⟨ψ, finiteParticle_le_createDomain _ hψ⟩) n +
          (create f₂ ⟨ψ, finiteParticle_le_createDomain _ hψ⟩) n := fun f₁ f₂ => by
      cases n with
      | zero => change (0 : SymHilbert 0 ℌ) = 0 + 0; simp
      | succ m =>
        change createSector m (f₁ + f₂) (ψ m) = createSector m f₁ (ψ m) + createSector m f₂ (ψ m)
        rw [createSector_add, add_apply]
    have hann : ∀ f₁ f₂ : ℌ,
        (annihilate (f₁ + f₂) ⟨ψ, finiteParticle_le_createDomain _ hψ⟩) n =
          (annihilate f₁ ⟨ψ, finiteParticle_le_createDomain _ hψ⟩) n +
          (annihilate f₂ ⟨ψ, finiteParticle_le_createDomain _ hψ⟩) n := fun f₁ f₂ => by
      change annihilateSector n (f₁ + f₂) (ψ (n + 1)) =
        annihilateSector n f₁ (ψ (n + 1)) + annihilateSector n f₂ (ψ (n + 1))
      rw [annihilateSector_add, add_apply]
    rw [lp.coeFn_add, Pi.add_apply]
    change (create (g a) ⟨ψ, _⟩ - annihilate (g a) ⟨ψ, _⟩) n +
        (create (∑ i ∈ t, g i) ⟨ψ, _⟩ - annihilate (∑ i ∈ t, g i) ⟨ψ, _⟩) n =
      (create (g a + ∑ i ∈ t, g i) ⟨ψ, _⟩ - annihilate (g a + ∑ i ∈ t, g i) ⟨ψ, _⟩) n
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rw [hcr, hann]; abel

private lemma conjField_zero_finiteParticle {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    conjField (0 : ℌ) ⟨ψ, finiteParticle_le_createDomain 0 hψ⟩ = 0 := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_zero, Pi.zero_apply]
  change (create (0 : ℌ) ⟨ψ, finiteParticle_le_createDomain 0 hψ⟩ -
    annihilate (0 : ℌ) ⟨ψ, finiteParticle_le_createDomain 0 hψ⟩) n = 0
  rw [lp.coeFn_sub, Pi.sub_apply]
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) - annihilateSector 0 0 (ψ 1) = 0
    rw [annihilateSector_zero, zero_apply, sub_zero]
  | succ m =>
    change createSector m 0 (ψ m) - annihilateSector (m + 1) 0 (ψ (m + 2)) = 0
    rw [createSector_zero, annihilateSector_zero, zero_apply, zero_apply, sub_self]

/-- Single term `[P_{f,μ}, A_μ(x)] ψ` on `finiteParticleCore (⨅ ν, D(k_ν))`. -/
def pfFieldCommTerm {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (⨅ ν : Fin d, (photonMomentumOp d ν).toPMap.domain)) :
    FockSpace (TransversePhotonSpace d) :=
  let hψμ := mem_Pf_core_of_iInf μ hψ
  let hψc := mem_create_of_core (couplingVec data x μ) hψμ
  let hψPf := mem_Pf_of_core μ hψμ
  (Pf d μ).toPMap ⟨fieldOp (couplingVec data x μ) ⟨ψ, hψc⟩,
    mem_Pf_of_core μ
      (Submodule.add_mem _
        (create_mem_finiteParticleCore (couplingVec_mem_photonMomentumOp_domain data x μ μ) hψμ)
        (annihilate_mem_finiteParticleCore (couplingVec data x μ) hψμ))⟩ -
  fieldOp (couplingVec data x μ)
    ⟨(Pf d μ).toPMap ⟨ψ, hψPf⟩,
      finiteParticle_le_createDomain (couplingVec data x μ) (Pf_mem_finiteParticle μ hψμ hψPf)⟩

/-- Exact Coulomb gauge identity on finite-particle momentum-core vectors:
`∑_μ [P_{f,μ}, A_μ(x)] ψ = 0`. -/
theorem sum_commutator_Pf_fieldOp_eq_zero {d : ℕ} (data : CouplingData d) (x : Vec d)
    {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ finiteParticleCore (⨅ ν : Fin d, (photonMomentumOp d ν).toPMap.domain)) :
    ∑ μ : Fin d, pfFieldCommTerm data x μ hψ = 0 := by
  have hfin : ψ ∈ finiteParticle (TransversePhotonSpace d) :=
    finiteParticleCore_le_finiteParticle (⨅ ν : Fin d, (photonMomentumOp d ν).toPMap.domain) hψ
  have hterm : ∀ μ : Fin d, pfFieldCommTerm data x μ hψ =
      conjField (couplingVecK data x μ μ)
        ⟨ψ, finiteParticle_le_createDomain (couplingVecK data x μ μ) hfin⟩ := fun μ => by
    dsimp only [pfFieldCommTerm]
    exact commutator_Pf_fieldOp_couplingVec data x μ μ (mem_Pf_core_of_iInf μ hψ)
      (mem_create_of_core (couplingVec data x μ) (mem_Pf_core_of_iInf μ hψ))
      (finiteParticle_le_createDomain (couplingVecK data x μ μ) hfin)
      (mem_Pf_of_core μ (mem_Pf_core_of_iInf μ hψ)) _ _
  have hsum : ∑ μ : Fin d, pfFieldCommTerm data x μ hψ =
      ∑ μ : Fin d, conjField (couplingVecK data x μ μ)
        ⟨ψ, finiteParticle_le_createDomain (couplingVecK data x μ μ) hfin⟩ :=
    Finset.sum_congr rfl fun μ _ => hterm μ
  rw [hsum, conjField_sum_finiteParticle Finset.univ (fun μ => couplingVecK data x μ μ) hfin]
  exact (conjField_eq_of_eq (sum_couplingVecK_diag_eq_zero data x) _ _).trans
    (conjField_zero_finiteParticle hfin)

private lemma mul_le_half_sq {a b : ℝ} : a * b ≤ (1 / 2) * a ^ 2 + (1 / 2) * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Pure real-algebra reduction for `fieldOp_sq_and_Hf_form_bound_core`. -/
private lemma fieldOp_sq_algebra_bound
    {c0 u0 c1 o0 a a2 b h n r r1 r2 : ℝ}
    (hc0 : 0 ≤ c0) (hu0 : 0 ≤ u0) (hc1 : 0 ≤ c1) (ho0 : 0 ≤ o0)
    (hA_sq : a ^ 2 ≤ 2 * c0 * h ^ 2 + (2 * c0 + 2 * u0) * n ^ 2)
    (hB_sq : b ^ 2 ≤ 2 * c1 * h ^ 2 + (2 * c1 + 2 * o0) * n ^ 2)
    (hre_split : r = r1 + r2)
    (hcs1 : r1 ≤ a2 * h)
    (hcs2 : r2 ≤ (1 / 2) * a ^ 2 + (1 / 2) * b ^ 2)
    (hA2_raw : a2 ^ 2 ≤ 4 * c0 * r + 2 * u0 * a ^ 2) :
    let K₁ : ℝ := 24 * c0 ^ 2 + 8 * c0 * c1 + 8 * u0 * c0 + 2 * c0 + 2 * c1 + 1
    let K₂ : ℝ := 8 * c0 ^ 2 + 16 * c0 * u0 + 8 * c0 * c1 + 8 * c0 * o0 + 8 * u0 ^ 2 +
      2 * c0 + 2 * u0 + 2 * c1 + 2 * o0
    a2 ^ 2 ≤ K₁ * h ^ 2 + K₂ * n ^ 2 ∧ r ≤ K₁ * h ^ 2 + K₂ * n ^ 2 := by
  intro K₁ K₂
  have hyoung : 4 * c0 * (a2 * h) ≤ (1 / 2) * a2 ^ 2 + 8 * c0 ^ 2 * h ^ 2 := by
    nlinarith [sq_nonneg (a2 - 4 * c0 * h)]
  have hA2_half : (1 / 2) * a2 ^ 2 ≤
      8 * c0 ^ 2 * h ^ 2 + 2 * c0 * (a ^ 2 + b ^ 2) + 2 * u0 * a ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) (by positivity : 0 ≤ 4 * c0)
    rw [← hre_split] at hm1
    linarith
  have hmA : (4 * c0 + 4 * u0) * a ^ 2 ≤
      (4 * c0 + 4 * u0) * (2 * c0 * h ^ 2 + (2 * c0 + 2 * u0) * n ^ 2) :=
    mul_le_mul_of_nonneg_left hA_sq (by positivity)
  have hmB : (4 * c0) * b ^ 2 ≤
      (4 * c0) * (2 * c1 * h ^ 2 + (2 * c1 + 2 * o0) * n ^ 2) :=
    mul_le_mul_of_nonneg_left hB_sq (by positivity)
  have hA2_bd : a2 ^ 2 ≤
      (24 * c0 ^ 2 + 8 * c0 * c1 + 8 * u0 * c0) * h ^ 2 +
      (8 * c0 ^ 2 + 16 * c0 * u0 + 8 * c0 * c1 + 8 * c0 * o0 + 8 * u0 ^ 2) * n ^ 2 := by
    linarith
  have hre_bd : r ≤ a2 ^ 2 + h ^ 2 + a ^ 2 + b ^ 2 := by
    rw [hre_split]
    have h1 : r1 ≤ (1 / 2) * a2 ^ 2 + (1 / 2) * h ^ 2 := by
      nlinarith [sq_nonneg (a2 - h)]
    have hnnA2 : 0 ≤ a2 ^ 2 := sq_nonneg _
    have hnnHf : 0 ≤ h ^ 2 := sq_nonneg _
    have hnnA : 0 ≤ a ^ 2 := sq_nonneg _
    have hnnB : 0 ≤ b ^ 2 := sq_nonneg _
    linarith
  refine ⟨?_, ?_⟩
  · have hK1_le : 24 * c0 ^ 2 + 8 * c0 * c1 + 8 * u0 * c0 ≤ K₁ := by
      dsimp only [K₁]; linarith
    have hK2_le : 8 * c0 ^ 2 + 16 * c0 * u0 + 8 * c0 * c1 + 8 * c0 * o0 + 8 * u0 ^ 2 ≤ K₂ := by
      dsimp only [K₂]; linarith
    have hm1 := mul_le_mul_of_nonneg_right hK1_le (sq_nonneg h)
    have hm2 := mul_le_mul_of_nonneg_right hK2_le (sq_nonneg n)
    linarith
  · have hsum_coeff :
        (24 * c0 ^ 2 + 8 * c0 * c1 + 8 * u0 * c0) * h ^ 2 +
        (8 * c0 ^ 2 + 16 * c0 * u0 + 8 * c0 * c1 + 8 * c0 * o0 + 8 * u0 ^ 2) * n ^ 2 +
        h ^ 2 + (2 * c0 * h ^ 2 + (2 * c0 + 2 * u0) * n ^ 2) +
        (2 * c1 * h ^ 2 + (2 * c1 + 2 * o0) * n ^ 2) =
        K₁ * h ^ 2 + K₂ * n ^ 2 := by
      dsimp only [K₁, K₂]; ring
    linarith

/-- Core quadratic `A_μ(x)²` and `H_f`-form bound on `finiteParticleCore D(ω)`:
using `[H_f, A_μ(x)] = conjField (ω u_μ(x))` and Young's inequality, there exist `x`-independent
constants `K₁, K₂ ≥ 0` controlling both `‖A_μ(x)² ψ‖²` and `Re ⟪A_μ(x) ψ, H_f (A_μ(x) ψ)⟫` by
`K₁ ‖H_f ψ‖² + K₂ ‖ψ‖²`. -/
private lemma fieldOp_sq_and_Hf_form_bound_core {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    ∃ (K₁ K₂ : ℝ), 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (x : Vec d) {ψ : FockSpace (TransversePhotonSpace d)}
        (_hψ : ψ ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain)
        (hψ_c : ψ ∈ createDomain (couplingVec data x μ))
        (hA_c : fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩ ∈ createDomain (couplingVec data x μ))
        (hψ_Hf : ψ ∈ (Hf d).toPMap.domain)
        (hA_Hf : fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩ ∈ (Hf d).toPMap.domain),
        ‖fieldOp (couplingVec data x μ) ⟨fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩, hA_c⟩‖ ^ 2 ≤
          K₁ * ‖(Hf d).toPMap ⟨ψ, hψ_Hf⟩‖ ^ 2 + K₂ * ‖ψ‖ ^ 2 ∧
        (⟪fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩,
            (Hf d).toPMap ⟨fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩, hA_Hf⟩⟫_ℂ).re ≤
          K₁ * ‖(Hf d).toPMap ⟨ψ, hψ_Hf⟩‖ ^ 2 + K₂ * ‖ψ‖ ^ 2 := by
  set c0 := ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  set u0 := ‖couplingVec data 0 μ‖ ^ 2
  set c1 := ‖couplingVecSqrtOmega data 0 μ‖ ^ 2
  set o0 := ‖couplingVecOmega data 0 μ‖ ^ 2
  have hc0 : 0 ≤ c0 := sq_nonneg _
  have hu0 : 0 ≤ u0 := sq_nonneg _
  have hc1 : 0 ≤ c1 := sq_nonneg _
  have ho0 : 0 ≤ o0 := sq_nonneg _
  let K₁ : ℝ := 24 * c0 ^ 2 + 8 * c0 * c1 + 8 * u0 * c0 + 2 * c0 + 2 * c1 + 1
  let K₂ : ℝ := 8 * c0 ^ 2 + 16 * c0 * u0 + 8 * c0 * c1 + 8 * c0 * o0 + 8 * u0 ^ 2 +
    2 * c0 + 2 * u0 + 2 * c1 + 2 * o0
  refine ⟨K₁, K₂, by positivity, by positivity, fun x ψ hψ hψ_c hA_c hψ_Hf hA_Hf => ?_⟩
  set Aψ := fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩
  set A2ψ := fieldOp (couplingVec data x μ) ⟨Aψ, hA_c⟩
  set Hfψ := (Hf d).toPMap ⟨ψ, hψ_Hf⟩
  set HfAψ := (Hf d).toPMap ⟨Aψ, hA_Hf⟩
  have hψ_oc : ψ ∈ createDomain (couplingVecOmega data x μ) :=
    mem_create_of_core (couplingVecOmega data x μ) hψ
  have hHfψ_c : Hfψ ∈ createDomain (couplingVec data x μ) :=
    finiteParticle_le_createDomain (couplingVec data x μ) (Hf_mem_finiteParticle hψ hψ_Hf)
  have hcomm := commutator_Hf_fieldOp_couplingVec data x μ hψ hψ_c hψ_oc hψ_Hf hA_Hf hHfψ_c
  set Bψ := conjField (couplingVecOmega data x μ) ⟨ψ, hψ_oc⟩
  have hHfA_eq : HfAψ = fieldOp (couplingVec data x μ) ⟨Hfψ, hHfψ_c⟩ + Bψ :=
    (eq_add_of_sub_eq hcomm).trans (add_comm _ _)
  have hHf_re : (⟪ψ, Hfψ⟫_ℂ).re ≤ (1 / 2) * ‖Hfψ‖ ^ 2 + (1 / 2) * ‖ψ‖ ^ 2 :=
    ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (by rw [mul_comm]; exact mul_le_half_sq)
  have hA_sq : ‖Aψ‖ ^ 2 ≤ 2 * c0 * ‖Hfψ‖ ^ 2 + (2 * c0 + 2 * u0) * ‖ψ‖ ^ 2 := by
    have h := norm_fieldOp_couplingVec_sq_le_Hf data x μ ⟨ψ, hψ_Hf⟩
    have hfeq : Aψ = fieldOp (couplingVec data x μ)
        ⟨ψ, Hf_domain_le_createDomain_couplingVec data x μ hψ_Hf⟩ :=
      fieldOp_eq_of_eq rfl rfl _ _
    have hm := mul_le_mul_of_nonneg_left hHf_re (by positivity : 0 ≤ 4 * c0)
    have h' : ‖Aψ‖ ^ 2 ≤ 4 * c0 * (⟪ψ, Hfψ⟫_ℂ).re + 2 * u0 * ‖ψ‖ ^ 2 := by
      rw [hfeq]; exact h
    linarith only [h', hm]
  have hB_sq : ‖Bψ‖ ^ 2 ≤ 2 * c1 * ‖Hfψ‖ ^ 2 + (2 * c1 + 2 * o0) * ‖ψ‖ ^ 2 := by
    have h := norm_conjField_couplingVecOmega_sq_le_Hf data x μ ⟨ψ, hψ_Hf⟩
    have hceq : Bψ = conjField (couplingVecOmega data x μ)
        ⟨ψ, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
          (Hf_form_domain_le_createDomain_couplingVecOmega data x μ) hψ_Hf⟩ :=
      conjField_eq_of_eq rfl _ _
    have hm := mul_le_mul_of_nonneg_left hHf_re (by positivity : 0 ≤ 4 * c1)
    have h' : ‖Bψ‖ ^ 2 ≤ 4 * c1 * (⟪ψ, Hfψ⟫_ℂ).re + 2 * o0 * ‖ψ‖ ^ 2 := by
      rw [hceq]; exact h
    linarith only [h', hm]
  have hre_split : (⟪Aψ, HfAψ⟫_ℂ).re = (⟪A2ψ, Hfψ⟫_ℂ).re + (⟪Aψ, Bψ⟫_ℂ).re := by
    rw [hHfA_eq, inner_add_right, Complex.add_re]
    congr 1
    exact congrArg Complex.re
      (fieldOp_isFormalAdjoint (couplingVec data x μ) ⟨Aψ, hA_c⟩ ⟨Hfψ, hHfψ_c⟩).symm
  have hcs1 : (⟪A2ψ, Hfψ⟫_ℂ).re ≤ ‖A2ψ‖ * ‖Hfψ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hcs2 : (⟪Aψ, Bψ⟫_ℂ).re ≤ (1 / 2) * ‖Aψ‖ ^ 2 + (1 / 2) * ‖Bψ‖ ^ 2 :=
    ((Complex.re_le_norm (⟪Aψ, Bψ⟫_ℂ)).trans (norm_inner_le_norm Aψ Bψ)).trans mul_le_half_sq
  have hA2_raw : ‖A2ψ‖ ^ 2 ≤ 4 * c0 * (⟪Aψ, HfAψ⟫_ℂ).re + 2 * u0 * ‖Aψ‖ ^ 2 := by
    have h := norm_fieldOp_couplingVec_sq_le_Hf data x μ ⟨Aψ, hA_Hf⟩
    have hfeq : A2ψ = fieldOp (couplingVec data x μ)
        ⟨Aψ, Hf_domain_le_createDomain_couplingVec data x μ hA_Hf⟩ :=
      fieldOp_eq_of_eq rfl rfl _ _
    rw [hfeq]; exact h
  exact fieldOp_sq_algebra_bound hc0 hu0 hc1 ho0
    hA_sq hB_sq hre_split hcs1 hcs2 hA2_raw

/-- Lower bound transfer from a semibounded self-adjoint operator to its closed quadratic form. -/
theorem selfAdjoint_form_eval_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) {m : ℝ} (hT : T.toPMap.IsSemiboundedBelow m)
    (hB : T.toPMap.BddBelow) (x : (T.form hB).domain) :
    m * ‖(x : H)‖ ^ 2 ≤ (T.form hB).eval x := by
  obtain ⟨γ, hγ⟩ := (T.form hB).exists_coerciveShift
  have hcl : (⟨x⟩ : SemiboundedForm.FormSpace (T.form hB) γ hγ) ∈
      _root_.closure {y : SemiboundedForm.FormSpace (T.form hB) γ hγ | (y.val : H) ∈ T.toPMap.domain} :=
    (T.form_hasFormCore_domain hB).2 γ hγ ⟨x⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, huD, hulim⟩ := hcl
  have huH : Tendsto (fun n => ((u n).val : H)) atTop (𝓝 (x : H)) :=
    (SemiboundedForm.FormSpace.toHilbert (T.form hB) γ hγ).continuous.tendsto ⟨x⟩ |>.comp hulim
  have heval_lim : Tendsto (fun n => (T.form hB).eval (u n).val) atTop (𝓝 ((T.form hB).eval x)) := by
    have hnorm : Tendsto (fun n => ‖u n‖ ^ 2 - γ * ‖((u n).val : H)‖ ^ 2) atTop
        (𝓝 (‖(⟨x⟩ : SemiboundedForm.FormSpace (T.form hB) γ hγ)‖ ^ 2 - γ * ‖(x : H)‖ ^ 2)) :=
      (hulim.norm.pow 2).sub ((tendsto_const_nhds (x := γ)).mul (huH.norm.pow 2))
    have heq_n : ∀ n, ‖u n‖ ^ 2 - γ * ‖((u n).val : H)‖ ^ 2 = (T.form hB).eval (u n).val := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    have heq_x : ‖(⟨x⟩ : SemiboundedForm.FormSpace (T.form hB) γ hγ)‖ ^ 2 - γ * ‖(x : H)‖ ^ 2 =
        (T.form hB).eval x := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    simpa only [heq_n, heq_x] using hnorm
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := m)).mul (huH.norm.pow 2)) heval_lim
    (Eventually.of_forall fun n => ?_)
  have hev := T.form_eval_domain hB ⟨(u n).val.1, huD n⟩
  have hsub : (⟨(u n).val.1, (T.form_hasFormCore_domain hB).le_domain (huD n)⟩ : (T.form hB).domain) =
      (u n).val := Subtype.ext rfl
  rw [hsub] at hev
  dsimp only
  rw [hev]
  exact hT.2 ⟨(u n).val.1, huD n⟩

lemma Hf_form_eval_nonneg {d : ℕ} (ψ : ((Hf d).form (Hf_bddBelow d)).domain) :
    0 ≤ ((Hf d).form (Hf_bddBelow d)).eval ψ := by
  simpa using selfAdjoint_form_eval_ge (Hf d) (Hf_isSemiboundedBelow_zero d) (Hf_bddBelow d) ψ

/-- Coercive shift `γ = 1` for the nonnegative form `(Hf d).form (Hf_bddBelow d)`. -/
lemma Hf_form_isCoerciveShift_one (d : ℕ) :
    ((Hf d).form (Hf_bddBelow d)).IsCoerciveShift 1 := fun ψ => by
  linarith [Hf_form_eval_nonneg ψ]

/-- Continuity of `fieldOp (couplingVec data x μ)` from `FormSpace ((Hf d).form _) 1` to `FockSpace`. -/
lemma norm_fieldOp_couplingVec_le_formSpace {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) (ψ : ((Hf d).form (Hf_bddBelow d)).domain) :
    ‖fieldOp (couplingVec data x μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ ψ.2⟩‖ ≤
      Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 + 2 * ‖couplingVec data 0 μ‖ ^ 2) *
        ‖(⟨ψ⟩ : SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1
          (Hf_form_isCoerciveShift_one d))‖ := by
  set C := 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 + 2 * ‖couplingVec data 0 μ‖ ^ 2
  have hC : 0 ≤ C := by positivity
  have hqnn : 0 ≤ ((Hf d).form (Hf_bddBelow d)).eval ψ := Hf_form_eval_nonneg ψ
  have hsq : ‖fieldOp (couplingVec data x μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ ψ.2⟩‖ ^ 2 ≤
      C * ‖(⟨ψ⟩ : SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1
        (Hf_form_isCoerciveShift_one d))‖ ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    have h1 := norm_fieldOp_couplingVec_sq_le_Hf_form data x μ ψ
    dsimp only [C]
    nlinarith [sq_nonneg ‖couplingVecInvSqrtOmega data 0 μ‖,
      sq_nonneg ‖couplingVec data 0 μ‖, sq_nonneg ‖(ψ : FockSpace (TransversePhotonSpace d))‖]
  have hsq' : ‖fieldOp (couplingVec data x μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ ψ.2⟩‖ ^ 2 ≤
      (Real.sqrt C *
        ‖(⟨ψ⟩ : SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1
          (Hf_form_isCoerciveShift_one d))‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]; exact hsq
  nlinarith [norm_nonneg (fieldOp (couplingVec data x μ)
    ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ ψ.2⟩),
    mul_nonneg (Real.sqrt_nonneg C)
      (norm_nonneg (⟨ψ⟩ : SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1
        (Hf_form_isCoerciveShift_one d)))]

/-- Core approximation in `H_f`-graph norm for any `ψ ∈ D(H_f)`. -/
lemma exists_seq_core_tendsto_Hf {d : ℕ} (ψ : (Hf d).toPMap.domain) :
    ∃ (u : ℕ → FockSpace (TransversePhotonSpace d))
      (hu : ∀ n, u n ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain),
      Tendsto u atTop (𝓝 (ψ : FockSpace (TransversePhotonSpace d))) ∧
      Tendsto (fun n => (Hf d).toPMap ⟨u n, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu n)⟩)
        atTop (𝓝 ((Hf d).toPMap ψ)) := by
  have hcore : (Hf d).toPMap.HasCore (finiteParticleCore (photonEnergyOp d).toPMap.domain) :=
    dGamma_hasCore_finiteParticleCore (photonEnergyOp d)
  have hcl : ((Hf d).toPMap.domRestrict
      (finiteParticleCore (photonEnergyOp d).toPMap.domain)).IsClosable :=
    (Hf d).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem_cl : (ψ.1, (Hf d).toPMap ψ) ∈
      _root_.closure ((((Hf d).toPMap.domRestrict
        (finiteParticleCore (photonEnergyOp d).toPMap.domain)).graph :
        Set (FockSpace (TransversePhotonSpace d) × FockSpace (TransversePhotonSpace d)))) := by
    have h1 : (ψ.1, (Hf d).toPMap ψ) ∈ (Hf d).toPMap.graph := (Hf d).toPMap.mem_graph ψ
    have hgr : (Hf d).toPMap.graph =
        ((Hf d).toPMap.domRestrict (finiteParticleCore (photonEnergyOp d).toPMap.domain)).closure.graph :=
      congrArg LinearPMap.graph hcore.2.symm
    rw [hgr, ← hcl.graph_closure_eq_closure_graph] at h1
    exact h1
  rw [mem_closure_iff_seq_limit] at hmem_cl
  obtain ⟨p, hp_mem, hp_tend⟩ := hmem_cl
  have hp_core : ∀ n, (p n).1 ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, _⟩ := hm
    simpa [hw1] using w.2.1
  have hp_Hf : ∀ n, (p n).2 =
      (Hf d).toPMap ⟨(p n).1, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hp_core n)⟩ := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, hw2⟩ := hm
    have heq : (⟨w.1, w.2.2⟩ : (Hf d).toPMap.domain) =
        ⟨(p n).1, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hp_core n)⟩ :=
      Subtype.ext hw1
    rw [← hw2]
    exact congrArg (Hf d).toPMap heq
  refine ⟨fun n => (p n).1, hp_core, (continuous_fst.tendsto _).comp hp_tend, ?_⟩
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 ((Hf d).toPMap ψ)) :=
    (continuous_snd.tendsto _).comp hp_tend
  simpa only [hp_Hf] using h2

private lemma Hf_formSpace_tendsto_of_graph_tendsto {d : ℕ} (ψ : (Hf d).toPMap.domain)
    {u : ℕ → FockSpace (TransversePhotonSpace d)}
    (hu_dom : ∀ n, u n ∈ (Hf d).toPMap.domain)
    (hu_tend : Tendsto u atTop (𝓝 (ψ : FockSpace (TransversePhotonSpace d))))
    (hHfu_tend : Tendsto (fun n => (Hf d).toPMap ⟨u n, hu_dom n⟩) atTop (𝓝 ((Hf d).toPMap ψ))) :
    Tendsto (fun n => (⟨⟨u n,
      ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (hu_dom n)⟩⟩ :
      SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d)))
      atTop (𝓝 ⟨⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2⟩⟩) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdiff_u : Tendsto (fun n => ‖u n - ψ.1‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hu_tend.sub_const ψ.1)
  have hdiff_H : Tendsto (fun n => ‖(Hf d).toPMap ⟨u n, hu_dom n⟩ - (Hf d).toPMap ψ‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hHfu_tend.sub_const ((Hf d).toPMap ψ))
  have hsum_t : Tendsto (fun n =>
      ‖u n - ψ.1‖ * ‖(Hf d).toPMap ⟨u n, hu_dom n⟩ - (Hf d).toPMap ψ‖ + ‖u n - ψ.1‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using (hdiff_u.mul hdiff_H).add (hdiff_u.pow 2)
  filter_upwards [Metric.tendsto_nhds.mp hsum_t (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
  rw [dist_eq_norm]
  let dψ : (Hf d).toPMap.domain := ⟨u n, hu_dom n⟩ - ψ
  have hd1 : (dψ : FockSpace (TransversePhotonSpace d)) = u n - ψ.1 := rfl
  have hsub_Hf : (Hf d).toPMap dψ = (Hf d).toPMap ⟨u n, hu_dom n⟩ - (Hf d).toPMap ψ :=
    (Hf d).toPMap.map_sub ⟨u n, hu_dom n⟩ ψ
  have hsq : ‖(⟨⟨u n, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (hu_dom n)⟩⟩ :
        SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d)) -
        ⟨⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2⟩⟩‖ ^ 2 ≤
      ‖u n - ψ.1‖ * ‖(Hf d).toPMap ⟨u n, hu_dom n⟩ - (Hf d).toPMap ψ‖ + ‖u n - ψ.1‖ ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    have hev := (Hf d).form_eval_domain (Hf_bddBelow d) dψ
    change ((Hf d).form (Hf_bddBelow d)).eval
        ⟨dψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain dψ.2⟩ +
        ‖(dψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 ≤ _
    rw [hev, hsub_Hf, hd1]
    have hcs : (⟪u n - ψ.1, (Hf d).toPMap ⟨u n, hu_dom n⟩ - (Hf d).toPMap ψ⟫_ℂ).re ≤
        ‖u n - ψ.1‖ * ‖(Hf d).toPMap ⟨u n, hu_dom n⟩ - (Hf d).toPMap ψ‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    linarith
  have hlt : ‖(⟨⟨u n, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (hu_dom n)⟩⟩ :
        SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d)) -
        ⟨⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2⟩⟩‖ ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt hsq hn
  nlinarith [norm_nonneg ((⟨⟨u n, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (hu_dom n)⟩⟩ :
        SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d)) -
        ⟨⟨ψ.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2⟩⟩)]

private lemma tendsto_fieldOp_of_Hf_formSpace {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    {v : ℕ → SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d)}
    {w : SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d)}
    (hlim : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => fieldOp (couplingVec data x μ)
        ⟨(v n).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n).val.2⟩)
      atTop (𝓝 (fieldOp (couplingVec data x μ)
        ⟨w.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ w.val.2⟩)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 + 2 * ‖couplingVec data 0 μ‖ ^ 2) + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / C) (div_pos hε hC)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hsub : fieldOp (couplingVec data x μ)
        ⟨(v n).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n).val.2⟩ -
      fieldOp (couplingVec data x μ)
        ⟨w.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ w.val.2⟩ =
      fieldOp (couplingVec data x μ)
        ⟨(v n - w).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n - w).val.2⟩ :=
    ((fieldOp (couplingVec data x μ)).map_sub
      ⟨(v n).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n).val.2⟩
      ⟨w.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ w.val.2⟩).symm
  rw [hsub]
  have hle := norm_fieldOp_couplingVec_le_formSpace data x μ (v n - w).val
  have hC1 : Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 +
      2 * ‖couplingVec data 0 μ‖ ^ 2) ≤ C := by dsimp only [C]; linarith
  calc ‖fieldOp (couplingVec data x μ)
        ⟨(v n - w).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n - w).val.2⟩‖
      ≤ C * ‖v n - w‖ := hle.trans (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hn hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma fieldOp_Hf_formSpace_cauchy {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hcore_bd : ∀ {ψ : FockSpace (TransversePhotonSpace d)}
        (_hψ : ψ ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain)
        (hψ_c : ψ ∈ createDomain (couplingVec data x μ))
        (hψ_Hf : ψ ∈ (Hf d).toPMap.domain)
        (hA_Hf : fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩ ∈ (Hf d).toPMap.domain),
        (⟪fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩,
            (Hf d).toPMap ⟨fieldOp (couplingVec data x μ) ⟨ψ, hψ_c⟩, hA_Hf⟩⟫_ℂ).re ≤
          K₁ * ‖(Hf d).toPMap ⟨ψ, hψ_Hf⟩‖ ^ 2 + K₂ * ‖ψ‖ ^ 2)
    {u : ℕ → FockSpace (TransversePhotonSpace d)}
    (hu_core : ∀ n, u n ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain)
    (hu_cauchy : CauchySeq u)
    (hHfu_cauchy : CauchySeq fun n =>
      (Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩)
    (v : ℕ → SemiboundedForm.FormSpace ((Hf d).form (Hf_bddBelow d)) 1 (Hf_form_isCoerciveShift_one d))
    (hv_eq : ∀ n, ((v n).val : FockSpace (TransversePhotonSpace d)) =
      fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩) :
    CauchySeq v := by
  let qHf := (Hf d).form (Hf_bddBelow d)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set c0 := ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  set u0 := ‖couplingVec data 0 μ‖ ^ 2
  set M := K₁ + K₂ + 2 * c0 + 2 * u0 + 1
  have hM : 0 < M := by positivity
  set δ := ε / Real.sqrt (2 * M)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu_cauchy δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hHfu_cauchy δ hδ
  refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
  have hdm : ‖u m - u n‖ < δ := by
    simpa [dist_eq_norm] using hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hdH : ‖(Hf d).toPMap ⟨u m, mem_Hf_of_core (hu_core m)⟩ -
      (Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩‖ < δ := by
    simpa [dist_eq_norm] using hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hsub_core : u m - u n ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain :=
    Submodule.sub_mem _ (hu_core m) (hu_core n)
  have hsub_c : u m - u n ∈ createDomain (couplingVec data x μ) :=
    mem_create_of_core (couplingVec data x μ) hsub_core
  have hsub_Hf_mem : u m - u n ∈ (Hf d).toPMap.domain := mem_Hf_of_core hsub_core
  have hA_sub_Hf : fieldOp (couplingVec data x μ) ⟨u m - u n, hsub_c⟩ ∈ (Hf d).toPMap.domain :=
    mem_Hf_of_core (Submodule.add_mem _
      (create_mem_finiteParticleCore (couplingVec_mem_photonEnergyOp_domain data x μ) hsub_core)
      (annihilate_mem_finiteParticleCore (couplingVec data x μ) hsub_core))
  have hsub_A : ((v m - v n).val : FockSpace (TransversePhotonSpace d)) =
      fieldOp (couplingVec data x μ) ⟨u m - u n, hsub_c⟩ := by
    change ((v m).val : FockSpace (TransversePhotonSpace d)) -
        ((v n).val : FockSpace (TransversePhotonSpace d)) = _
    rw [hv_eq m, hv_eq n]
    exact ((fieldOp (couplingVec data x μ)).map_sub
      ⟨u m, mem_create_of_core (couplingVec data x μ) (hu_core m)⟩
      ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩).symm
  have hsub_Hf : (Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩ =
      (Hf d).toPMap ⟨u m, mem_Hf_of_core (hu_core m)⟩ -
      (Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩ :=
    (Hf d).toPMap.map_sub ⟨u m, mem_Hf_of_core (hu_core m)⟩
      ⟨u n, mem_Hf_of_core (hu_core n)⟩
  have hA_diff_sq : ‖((v m - v n).val : FockSpace (TransversePhotonSpace d))‖ ^ 2 ≤
      2 * c0 * ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 +
      (2 * c0 + 2 * u0) * ‖u m - u n‖ ^ 2 := by
    rw [hsub_A]
    have h1 := norm_fieldOp_couplingVec_sq_le_Hf data x μ ⟨u m - u n, hsub_Hf_mem⟩
    have hcs : (⟪u m - u n, (Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩⟫_ℂ).re ≤
        (1 / 2) * ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 + (1 / 2) * ‖u m - u n‖ ^ 2 := by
      have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (u m - u n)
        ((Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩))
      nlinarith [sq_nonneg (‖u m - u n‖ - ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖)]
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * c0)
    linarith
  have hq_diff : qHf.eval (v m - v n).val ≤
      K₁ * ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 + K₂ * ‖u m - u n‖ ^ 2 := by
    have hval : qHf.eval (v m - v n).val =
        (⟪fieldOp (couplingVec data x μ) ⟨u m - u n, hsub_c⟩,
          (Hf d).toPMap ⟨fieldOp (couplingVec data x μ) ⟨u m - u n, hsub_c⟩, hA_sub_Hf⟩⟫_ℂ).re := by
      have hev := (Hf d).form_eval_domain (Hf_bddBelow d)
        ⟨fieldOp (couplingVec data x μ) ⟨u m - u n, hsub_c⟩, hA_sub_Hf⟩
      have hsub : (v m - v n).val =
          ⟨fieldOp (couplingVec data x μ) ⟨u m - u n, hsub_c⟩,
            ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain hA_sub_Hf⟩ :=
        Subtype.ext hsub_A
      rw [hsub]; exact hev
    rw [hval]
    exact hcore_bd hsub_core hsub_c hsub_Hf_mem hA_sub_Hf
  rw [dist_eq_norm]
  have hsq : ‖v m - v n‖ ^ 2 < ε ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    have hdm2 : ‖u m - u n‖ ^ 2 < δ ^ 2 :=
      sq_lt_sq' (by linarith [hδ, norm_nonneg (u m - u n)]) hdm
    have hdH2 : ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 < δ ^ 2 := by
      rw [hsub_Hf]
      exact sq_lt_sq' (by
        linarith [hδ, norm_nonneg
          ((Hf d).toPMap ⟨u m, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu_core m)⟩ -
            (Hf d).toPMap ⟨u n, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu_core n)⟩)]) hdH
    have hδ2 : 2 * M * δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hM.ne']
    have hle_M : qHf.eval (v m - v n).val + ‖((v m - v n).val : FockSpace (TransversePhotonSpace d))‖ ^ 2 ≤
        M * ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 + M * ‖u m - u n‖ ^ 2 := by
      have hm1 : (K₁ + 2 * c0) * ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 ≤
          M * ‖(Hf d).toPMap ⟨u m - u n, hsub_Hf_mem⟩‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [sq_nonneg ‖couplingVec data 0 μ‖])
          (sq_nonneg _)
      have hm2 : (K₂ + 2 * c0 + 2 * u0) * ‖u m - u n‖ ^ 2 ≤ M * ‖u m - u n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
      linarith
    have hm1' := mul_lt_mul_of_pos_left hdH2 hM
    have hm2' := mul_lt_mul_of_pos_left hdm2 hM
    linarith
  nlinarith [norm_nonneg (v m - v n)]

/-- Extension of `fieldOp_sq_and_Hf_form_bound_core` to ALL `ψ ∈ D(H_f)`:
`A_μ(x) ψ ∈ Q(H_f) ≤ createDomain (u_μ(x))` and both `‖A_μ(x)² ψ‖²` and `q_{H_f}[A_μ(x) ψ]` are
bounded by `K₁ ‖H_f ψ‖² + K₂ ‖ψ‖²` with `x`-independent constants `K₁, K₂ ≥ 0`. -/
theorem fieldOp_sq_and_Hf_form_bound_Hf_domain {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    ∃ (K₁ K₂ : ℝ), 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (x : Vec d) (ψ : (Hf d).toPMap.domain),
        ∃ (hA_q : fieldOp (couplingVec data x μ)
            ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩ ∈
            ((Hf d).form (Hf_bddBelow d)).domain),
          ‖fieldOp (couplingVec data x μ)
            ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩,
              Hf_form_domain_le_createDomain_couplingVec data x μ hA_q⟩‖ ^ 2 ≤
            K₁ * ‖(Hf d).toPMap ψ‖ ^ 2 + K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 ∧
          ((Hf d).form (Hf_bddBelow d)).eval
            ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩, hA_q⟩ ≤
            K₁ * ‖(Hf d).toPMap ψ‖ ^ 2 + K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hcore_bd⟩ := fieldOp_sq_and_Hf_form_bound_core data μ
  refine ⟨K₁, K₂, hK₁, hK₂, fun x ψ => ?_⟩
  let qHf := (Hf d).form (Hf_bddBelow d)
  let hγ := Hf_form_isCoerciveShift_one d
  have : CompleteSpace (SemiboundedForm.FormSpace qHf 1 hγ) :=
    ((Hf d).form_isClosed (Hf_bddBelow d)).completeSpace hγ
  obtain ⟨u, hu_core, hu_tend, hHfu_tend⟩ := exists_seq_core_tendsto_Hf ψ
  have hA_core : ∀ n, fieldOp (couplingVec data x μ)
      ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩ ∈
      finiteParticleCore (photonEnergyOp d).toPMap.domain := fun n =>
    Submodule.add_mem _
      (create_mem_finiteParticleCore (couplingVec_mem_photonEnergyOp_domain data x μ) (hu_core n))
      (annihilate_mem_finiteParticleCore (couplingVec data x μ) (hu_core n))
  have hA_q_n : ∀ n, fieldOp (couplingVec data x μ)
      ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩ ∈
      qHf.domain := fun n =>
    ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (mem_Hf_of_core (hA_core n))
  let v : ℕ → SemiboundedForm.FormSpace qHf 1 hγ := fun n =>
    ⟨⟨fieldOp (couplingVec data x μ)
      ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
      hA_q_n n⟩⟩
  have hu_form := Hf_formSpace_tendsto_of_graph_tendsto ψ
    (fun n => mem_Hf_of_core (hu_core n)) hu_tend hHfu_tend
  have hv_fock : Tendsto (fun n => ((v n).val : FockSpace (TransversePhotonSpace d))) atTop
      (𝓝 (fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩)) := by
    have hv0 := tendsto_fieldOp_of_Hf_formSpace data x μ hu_form
    have hlim : fieldOp (couplingVec data x μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ
            (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain ψ.2)⟩ =
        fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩ :=
      congrArg (fieldOp (couplingVec data x μ)) (Subtype.ext rfl)
    rw [← hlim]
    exact hv0.congr fun n => congrArg (fieldOp (couplingVec data x μ)) (Subtype.ext rfl)
  have hv_cauchy : CauchySeq v :=
    fieldOp_Hf_formSpace_cauchy data x μ hK₁ hK₂
      (fun hφ hφc hφHf hAHf =>
        (hcore_bd x hφ hφc
          (mem_create_of_core (couplingVec data x μ)
            (Submodule.add_mem _
              (create_mem_finiteParticleCore (couplingVec_mem_photonEnergyOp_domain data x μ) hφ)
              (annihilate_mem_finiteParticleCore (couplingVec data x μ) hφ)))
          hφHf hAHf).2)
      hu_core hu_tend.cauchySeq hHfu_tend.cauchySeq v (fun _ => rfl)
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hw_fock : Tendsto (fun n => ((v n).val : FockSpace (TransversePhotonSpace d))) atTop
      (𝓝 (w.val : FockSpace (TransversePhotonSpace d))) :=
    (SemiboundedForm.FormSpace.toHilbert qHf 1 hγ).continuous.tendsto w |>.comp hw_lim
  have hw_eq : (w.val : FockSpace (TransversePhotonSpace d)) =
      fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩ :=
    tendsto_nhds_unique hw_fock hv_fock
  have hA_q : fieldOp (couplingVec data x μ)
      ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩ ∈ qHf.domain :=
    hw_eq ▸ w.val.2
  refine ⟨hA_q, ?_, ?_⟩
  · have hA2_tend0 := tendsto_fieldOp_of_Hf_formSpace data x μ hw_lim
    have hA2_eq : fieldOp (couplingVec data x μ)
          ⟨w.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ w.val.2⟩ =
        fieldOp (couplingVec data x μ)
          ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩,
            Hf_form_domain_le_createDomain_couplingVec data x μ hA_q⟩ :=
      fieldOp_eq_of_eq rfl hw_eq _ _
    rw [hA2_eq] at hA2_tend0
    refine le_of_tendsto_of_tendsto (hA2_tend0.norm.pow 2)
      (((tendsto_const_nhds (x := K₁)).mul (hHfu_tend.norm.pow 2)).add
        ((tendsto_const_nhds (x := K₂)).mul (hu_tend.norm.pow 2)))
      (Eventually.of_forall fun n => ?_)
    have hsub : fieldOp (couplingVec data x μ)
          ⟨(v n).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n).val.2⟩ =
        fieldOp (couplingVec data x μ)
          ⟨fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
            mem_create_of_core (couplingVec data x μ) (hA_core n)⟩ :=
      fieldOp_eq_of_eq rfl rfl _ _
    have hbd := (hcore_bd x (hu_core n) (mem_create_of_core (couplingVec data x μ) (hu_core n))
      (mem_create_of_core (couplingVec data x μ) (hA_core n))
      (mem_Hf_of_core (hu_core n)) (mem_Hf_of_core (hA_core n))).1
    have hHf_eq : (Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩ =
        (Hf d).toPMap ⟨u n, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu_core n)⟩ :=
      congrArg (Hf d).toPMap (Subtype.ext rfl)
    calc ‖fieldOp (couplingVec data x μ)
          ⟨(v n).val.1, Hf_form_domain_le_createDomain_couplingVec data x μ (v n).val.2⟩‖ ^ 2
        = ‖fieldOp (couplingVec data x μ)
          ⟨fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
            mem_create_of_core (couplingVec data x μ) (hA_core n)⟩‖ ^ 2 := by rw [hsub]
      _ ≤ K₁ * ‖(Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩‖ ^ 2 + K₂ * ‖u n‖ ^ 2 := hbd
      _ = K₁ * ‖(Hf d).toPMap ⟨u n, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu_core n)⟩‖ ^ 2 +
          K₂ * ‖u n‖ ^ 2 := by rw [hHf_eq]
  · have hq_tend : Tendsto (fun n => qHf.eval (v n).val) atTop
        (𝓝 (qHf.eval ⟨fieldOp (couplingVec data x μ)
          ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩, hA_q⟩)) := by
      have hnorm_t : Tendsto (fun n => ‖v n‖ ^ 2 - ‖((v n).val : FockSpace (TransversePhotonSpace d))‖ ^ 2)
          atTop (𝓝 (‖w‖ ^ 2 - ‖(w.val : FockSpace (TransversePhotonSpace d))‖ ^ 2)) :=
        (hw_lim.norm.pow 2).sub (hw_fock.norm.pow 2)
      have heq_n : ∀ n, ‖v n‖ ^ 2 - ‖((v n).val : FockSpace (TransversePhotonSpace d))‖ ^ 2 =
          qHf.eval (v n).val := fun n => by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; ring
      have heq_w : ‖w‖ ^ 2 - ‖(w.val : FockSpace (TransversePhotonSpace d))‖ ^ 2 =
          qHf.eval ⟨fieldOp (couplingVec data x μ)
            ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩, hA_q⟩ := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
        have hsub : w.val = ⟨fieldOp (couplingVec data x μ)
            ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩, hA_q⟩ := Subtype.ext hw_eq
        rw [hsub]; ring
      simpa only [heq_n, heq_w] using hnorm_t
    refine le_of_tendsto_of_tendsto hq_tend
      (((tendsto_const_nhds (x := K₁)).mul (hHfu_tend.norm.pow 2)).add
        ((tendsto_const_nhds (x := K₂)).mul (hu_tend.norm.pow 2)))
      (Eventually.of_forall fun n => ?_)
    have hsub_v : qHf.eval (v n).val =
        (⟪fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
          (Hf d).toPMap ⟨fieldOp (couplingVec data x μ)
            ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
            mem_Hf_of_core (hA_core n)⟩⟫_ℂ).re := by
      have h1 : (v n).val =
          ⟨fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
            ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (mem_Hf_of_core (hA_core n))⟩ :=
        Subtype.ext rfl
      exact (congrArg qHf.eval h1).trans
        ((Hf d).form_eval_domain (Hf_bddBelow d)
          ⟨fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
            mem_Hf_of_core (hA_core n)⟩)
    have hbd := (hcore_bd x (hu_core n) (mem_create_of_core (couplingVec data x μ) (hu_core n))
      (mem_create_of_core (couplingVec data x μ) (hA_core n))
      (mem_Hf_of_core (hu_core n)) (mem_Hf_of_core (hA_core n))).2
    have hHf_eq : (Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩ =
        (Hf d).toPMap ⟨u n, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu_core n)⟩ :=
      congrArg (Hf d).toPMap (Subtype.ext rfl)
    calc qHf.eval (v n).val
        = (⟪fieldOp (couplingVec data x μ) ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
            (Hf d).toPMap ⟨fieldOp (couplingVec data x μ)
              ⟨u n, mem_create_of_core (couplingVec data x μ) (hu_core n)⟩,
              mem_Hf_of_core (hA_core n)⟩⟫_ℂ).re := hsub_v
      _ ≤ K₁ * ‖(Hf d).toPMap ⟨u n, mem_Hf_of_core (hu_core n)⟩‖ ^ 2 + K₂ * ‖u n‖ ^ 2 := hbd
      _ = K₁ * ‖(Hf d).toPMap ⟨u n, finiteParticleCore_le_dGamma_domain (photonEnergyOp d) (hu_core n)⟩‖ ^ 2 +
          K₂ * ‖u n‖ ^ 2 := by rw [hHf_eq]

/-- `A_μ(x)` maps `D(H_f)` into `Q(H_f) ≤ createDomain (couplingVec data x μ)`. -/
lemma fieldOp_couplingVec_mem_Hf_form_domain {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) (ψ : (Hf d).toPMap.domain) :
    fieldOp (couplingVec data x μ)
      ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩ ∈
      ((Hf d).form (Hf_bddBelow d)).domain := by
  obtain ⟨_, _, _, _, h⟩ := fieldOp_sq_and_Hf_form_bound_Hf_domain data μ
  exact (h x ψ).1

/-- `A_μ(x)` maps `D(H_f)` into `createDomain (couplingVec data x μ)`. -/
lemma fieldOp_couplingVec_mem_createDomain_of_Hf_domain {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) (ψ : (Hf d).toPMap.domain) :
    fieldOp (couplingVec data x μ)
      ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩ ∈
      createDomain (couplingVec data x μ) :=
  Hf_form_domain_le_createDomain_couplingVec data x μ
    (fieldOp_couplingVec_mem_Hf_form_domain data x μ ψ)

/-- Linear `H_f`-operator bound on `A_μ(x)²`: there exist `x`-independent constants `M₁, M₂ ≥ 0`
such that `‖A_μ(x)² ψ‖ ≤ M₁ ‖H_f ψ‖ + M₂ ‖ψ‖` for all `x` and `ψ ∈ D(H_f)`. -/
theorem norm_fieldOp_sq_couplingVec_le_Hf {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ (x : Vec d) (ψ : (Hf d).toPMap.domain),
        ‖fieldOp (couplingVec data x μ)
          ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩,
            fieldOp_couplingVec_mem_createDomain_of_Hf_domain data x μ ψ⟩‖ ≤
          M₁ * ‖(Hf d).toPMap ψ‖ + M₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hbd⟩ := fieldOp_sq_and_Hf_form_bound_Hf_domain data μ
  refine ⟨Real.sqrt K₁, Real.sqrt K₂, Real.sqrt_nonneg _, Real.sqrt_nonneg _, fun x ψ => ?_⟩
  obtain ⟨_, h1, _⟩ := hbd x ψ
  have hsq : ‖fieldOp (couplingVec data x μ)
        ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data x μ ψ⟩‖ ^ 2 ≤
      (Real.sqrt K₁ * ‖(Hf d).toPMap ψ‖ +
        Real.sqrt K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖) ^ 2 := by
    have hrhs : (Real.sqrt K₁ * ‖(Hf d).toPMap ψ‖ +
          Real.sqrt K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖) ^ 2 =
        K₁ * ‖(Hf d).toPMap ψ‖ ^ 2 + K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 +
        2 * (Real.sqrt K₁ * ‖(Hf d).toPMap ψ‖) *
          (Real.sqrt K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖) := by
      have hsq1 : (Real.sqrt K₁ * ‖(Hf d).toPMap ψ‖) ^ 2 = K₁ * ‖(Hf d).toPMap ψ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK₁]
      have hsq2 : (Real.sqrt K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖) ^ 2 =
          K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK₂]
      nlinarith
    rw [hrhs]
    have hcross : 0 ≤ 2 * (Real.sqrt K₁ * ‖(Hf d).toPMap ψ‖) *
        (Real.sqrt K₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖) := by positivity
    linarith
  nlinarith [norm_nonneg (fieldOp (couplingVec data x μ)
    ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩,
      fieldOp_couplingVec_mem_createDomain_of_Hf_domain data x μ ψ⟩),
    mul_nonneg (Real.sqrt_nonneg K₁) (norm_nonneg ((Hf d).toPMap ψ)),
    mul_nonneg (Real.sqrt_nonneg K₂) (norm_nonneg (ψ : FockSpace (TransversePhotonSpace d)))]

end FieldBounds

/-! ### 3. Reusable Form-Closedness and Symmetry Helpers -/

section FormAndSymmetryHelpers

/-- A semibounded form with the same domain as a closed form `q₀` and an equivalent shifted
quadratic form norm is closed. -/
theorem isClosed_of_equiv_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q q₀ : SemiboundedForm H} (hq₀ : q₀.IsClosed) (hdom : q.domain = q₀.domain)
    {γ γ₀ c₁ c₂ : ℝ} (hγ : q.IsCoerciveShift γ) (hγ₀ : q₀.IsCoerciveShift γ₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x : q.domain, c₁ * (q₀.eval ⟨x.1, hdom ▸ x.2⟩ + γ₀ * ‖(x : H)‖ ^ 2) ≤
      q.eval x + γ * ‖(x : H)‖ ^ 2)
    (hhi : ∀ x : q.domain, q.eval x + γ * ‖(x : H)‖ ^ 2 ≤
      c₂ * (q₀.eval ⟨x.1, hdom ▸ x.2⟩ + γ₀ * ‖(x : H)‖ ^ 2)) :
    q.IsClosed := by
  have : CompleteSpace (SemiboundedForm.FormSpace q₀ γ₀ hγ₀) := hq₀.completeSpace hγ₀
  let fwd : SemiboundedForm.FormSpace q γ hγ →L[ℂ] SemiboundedForm.FormSpace q₀ γ₀ hγ₀ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨⟨x.val.1, hdom ▸ x.val.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt c₁⁻¹)
      (fun x => by
        change ‖(⟨⟨x.val.1, hdom ▸ x.val.2⟩⟩ : SemiboundedForm.FormSpace q₀ γ₀ hγ₀)‖ ≤
          Real.sqrt c₁⁻¹ * ‖x‖
        have hsq : ‖(⟨⟨x.val.1, hdom ▸ x.val.2⟩⟩ : SemiboundedForm.FormSpace q₀ γ₀ hγ₀)‖ ^ 2 ≤
            (Real.sqrt c₁⁻¹ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc₁.le),
            SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
          have h1 := hlo x.val
          rw [inv_mul_eq_div, le_div_iff₀ hc₁]
          linarith
        nlinarith [norm_nonneg (⟨⟨x.val.1, hdom ▸ x.val.2⟩⟩ : SemiboundedForm.FormSpace q₀ γ₀ hγ₀),
          mul_nonneg (Real.sqrt_nonneg c₁⁻¹) (norm_nonneg x)])
  let bwd : SemiboundedForm.FormSpace q₀ γ₀ hγ₀ →L[ℂ] SemiboundedForm.FormSpace q γ hγ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨⟨x.val.1, hdom.symm ▸ x.val.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt c₂)
      (fun x => by
        change ‖(⟨⟨x.val.1, hdom.symm ▸ x.val.2⟩⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ≤
          Real.sqrt c₂ * ‖x‖
        have hsq : ‖(⟨⟨x.val.1, hdom.symm ▸ x.val.2⟩⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 ≤
            (Real.sqrt c₂ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc₂.le,
            SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
          exact hhi ⟨x.val.1, hdom.symm ▸ x.val.2⟩
        nlinarith [norm_nonneg (⟨⟨x.val.1, hdom.symm ▸ x.val.2⟩⟩ : SemiboundedForm.FormSpace q γ hγ),
          mul_nonneg (Real.sqrt_nonneg c₂) (norm_nonneg x)])
  let e : SemiboundedForm.FormSpace q γ hγ ≃L[ℂ] SemiboundedForm.FormSpace q₀ γ₀ hγ₀ :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd (fun _ => rfl) (fun _ => rfl)
  refine ⟨γ, hγ, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have hc : CauchySeq (fun n => e (u n)) := e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e.symm y, ?_⟩
  simpa [Function.comp_def, e.symm_apply_apply] using (e.symm.continuous.tendsto y).comp hy

/-- Orthogonal invariance of a finite sum of squared norms in any complex Hilbert space:
`∑_μ ‖∑_ν R_{νμ} w_ν‖² = ∑_ν ‖w_ν‖²` for `R ∈ O(d)`. -/
lemma sum_norm_sq_orth_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (w : Fin d → E) :
    ∑ μ : Fin d, ‖∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • w ν‖ ^ 2 = ∑ ν : Fin d, ‖w ν‖ ^ 2 := by
  have hRR : ∀ ν₁ ν₂ : Fin d, ∑ μ : Fin d, R.1 ν₁ μ * R.1 ν₂ μ = if ν₁ = ν₂ then 1 else 0 := by
    intro ν₁ ν₂
    have hmul : R.1 * R.1ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.2
    have h1 := congrFun (congrFun hmul ν₁) ν₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hterm : ∀ μ : Fin d,
      ‖∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • w ν‖ ^ 2 =
        ∑ ν₁ : Fin d, ∑ ν₂ : Fin d, (R.1 ν₁ μ * R.1 ν₂ μ) * (⟪w ν₁, w ν₂⟫_ℂ).re := fun μ => by
    rw [← inner_self_re_eq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ν₂ _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∑ ν₂ : Fin d, ∑ μ : Fin d, (R.1 ν₁ μ * R.1 ν₂ μ) * (⟪w ν₁, w ν₂⟫_ℂ).re =
      ∑ ν₂ : Fin d, (if ν₁ = ν₂ then (1 : ℝ) else 0) * (⟪w ν₁, w ν₂⟫_ℂ).re := by
    refine Finset.sum_congr rfl fun ν₂ _ => ?_
    rw [← Finset.sum_mul, hRR ν₁ ν₂]
  rw [hinner]
  simp [← Complex.ofReal_pow]

private lemma createSector_sum_real_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {ι : Type*} (s : Finset ι) (r : ι → ℝ) (g : ι → ℌ) (m : ℕ) :
    createSector m (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i) =
      ∑ i ∈ s, ((r i : ℝ) : ℂ) • createSector m (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [createSector_zero]
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons, createSector_add, createSector_smul, ih]

private lemma annihilateSector_sum_real_smul {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] {ι : Type*} (s : Finset ι) (r : ι → ℝ) (g : ι → ℌ)
    (m : ℕ) :
    annihilateSector m (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i) =
      ∑ i ∈ s, ((r i : ℝ) : ℂ) • annihilateSector m (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [annihilateSector_zero]
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons, annihilateSector_add, annihilateSector_real_smul, ih]

/-- `ℝ`-linearity of `fieldOp` in the test function on any vector in the intersection of domains. -/
lemma fieldOp_sum_real_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {ι : Type*} (s : Finset ι) (r : ι → ℝ) (g : ι → ℌ)
    {ψ : FockSpace ℌ}
    (hψ_all : ∀ i : ι, ψ ∈ createDomain (g i))
    (hψ_sum : ψ ∈ createDomain (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i)) :
    fieldOp (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i) ⟨ψ, hψ_sum⟩ =
      ∑ i ∈ s, ((r i : ℝ) : ℂ) • fieldOp (g i) ⟨ψ, hψ_all i⟩ := by
  refine lp.ext (funext fun n => ?_)
  have hsum_lp : ∀ (t : Finset ι) (F : ι → FockSpace ℌ),
      (∑ i ∈ t, F i) n = ∑ i ∈ t, (F i) n := fun t F => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_lp]
  simp only [lp.coeFn_smul, Pi.smul_apply]
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) +
        annihilateSector 0 (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i) (ψ 1) =
      ∑ i ∈ s, ((r i : ℝ) : ℂ) • ((0 : SymHilbert 0 ℌ) + annihilateSector 0 (g i) (ψ 1))
    rw [zero_add, annihilateSector_sum_real_smul, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => by simp
  | succ m =>
    change createSector m (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i) (ψ m) +
        annihilateSector (m + 1) (∑ i ∈ s, ((r i : ℝ) : ℂ) • g i) (ψ (m + 2)) =
      ∑ i ∈ s, ((r i : ℝ) : ℂ) • (createSector m (g i) (ψ m) + annihilateSector (m + 1) (g i) (ψ (m + 2)))
    rw [createSector_sum_real_smul, annihilateSector_sum_real_smul,
      FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [smul_add]

/-- Every second-quantized operator `dΓ(T)` commutes with the field reflection `Γ(-1)`. -/
theorem dGamma_fieldReflection {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) :
    SelfAdjointOperator.conjUnitary (fieldReflection ℌ) (dGamma T) = dGamma T := by
  have h1 : SelfAdjointOperator.conjUnitary (phaseUnitary ℌ (-1) (by simp)) T = T := by
    ext1
    refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le
      (SelfAdjointOperator.conjUnitary (phaseUnitary ℌ (-1) (by simp)) T).isSelfAdjoint
      T.isSelfAdjoint ?_
    refine ⟨fun x hx => ?_, fun x₁ x₂ h12 => ?_⟩
    · rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
      have hxy : x = -y := by simpa using hyx.symm
      rw [hxy]; exact Submodule.neg_mem _ hy
    · have hx2 : x₁.1 ∈ T.toPMap.domain := h12 ▸ x₂.2
      have hneg : -x₁.1 ∈ T.toPMap.domain := Submodule.neg_mem _ hx2
      let U := phaseUnitary ℌ (-1) (by simp)
      have hsub : (⟨x₁.1, x₁.2⟩ : (LinearPMap.conjUnitary U T.toPMap).domain) =
          ⟨U (-x₁.1), conjUnitary_mem U T.toPMap hneg⟩ := by
        apply Subtype.ext; simp [U]
      change LinearPMap.conjUnitary U T.toPMap ⟨x₁.1, x₁.2⟩ = T.toPMap x₂
      rw [hsub, conjUnitary_apply U T.toPMap ⟨-x₁.1, hneg⟩]
      have hTneg : T.toPMap ⟨-x₁.1, hneg⟩ = -T.toPMap ⟨x₁.1, hx2⟩ :=
        T.toPMap.map_neg ⟨x₁.1, hx2⟩
      rw [hTneg]
      have heq2 : (⟨x₁.1, hx2⟩ : T.toPMap.domain) = x₂ := Subtype.ext h12
      rw [heq2]; simp [U]
  rw [fieldReflection, dGamma_conjUnitary, h1]

theorem Hf_fieldReflection (d : ℕ) :
    SelfAdjointOperator.conjUnitary (fieldReflection (TransversePhotonSpace d)) (Hf d) = Hf d :=
  dGamma_fieldReflection (photonEnergyOp d)

theorem Pf_fieldReflection (d : ℕ) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (fieldReflection (TransversePhotonSpace d)) (Pf d μ) = Pf d μ :=
  dGamma_fieldReflection (photonMomentumOp d μ)

private def pullbackMem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {S : Submodule ℂ H₁} (y : S.map U.toLinearMap) : S :=
  ⟨U.symm y.1, by
    rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    have h : U.symm y.1 = x := by rw [← hxy]; exact U.symm_apply_apply x
    rwa [h]⟩

private lemma pullbackMem_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {S : Submodule ℂ H₁} (y₁ y₂ : S.map U.toLinearMap) :
    pullbackMem U (y₁ + y₂) = pullbackMem U y₁ + pullbackMem U y₂ :=
  Subtype.ext (map_add U.symm y₁.1 y₂.1)

private lemma pullbackMem_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {S : Submodule ℂ H₁} (c : ℂ) (y : S.map U.toLinearMap) :
    pullbackMem U (c • y) = c • pullbackMem U y :=
  Subtype.ext (map_smul U.symm c y.1)

/-- Unitary pullback & inverse scaling of a semibounded form:
`(pullbackForm U a ha q₁)[y] = a⁻¹ * q₁[U⁻¹ y]` on `U (q₁.domain)`. -/
def pullbackForm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (a : ℝ) (ha : 0 < a) (q₁ : SemiboundedForm H₁) :
    SemiboundedForm H₂ where
  domain := q₁.domain.map U.toLinearMap
  toSesq :=
    { toFun := fun y₁ =>
        { toFun := fun y₂ => ((a⁻¹ : ℝ) : ℂ) * q₁.toSesq (pullbackMem U y₁) (pullbackMem U y₂)
          map_add' := fun z₁ z₂ => by rw [pullbackMem_add, map_add, mul_add]
          map_smul' := fun c z => by
            rw [pullbackMem_smul, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun w₁ w₂ => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, pullbackMem_add,
          map_add, mul_add]
      map_smul' := fun c w => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, pullbackMem_smul,
          map_smulₛₗ, smul_eq_mul]
        ring }
  isHermitian := fun y₁ y₂ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Complex.conj_ofReal, q₁.isHermitian]
  bddBelow := by
    obtain ⟨m, hm⟩ := q₁.bddBelow
    refine ⟨a⁻¹ * m, fun y => ?_⟩
    change (a⁻¹ * m) * ‖(y : H₂)‖ ^ 2 ≤
      (((a⁻¹ : ℝ) : ℂ) * q₁.toSesq (pullbackMem U y) (pullbackMem U y)).re
    rw [Complex.re_ofReal_mul, mul_assoc, ← U.symm.norm_map y.1]
    exact mul_le_mul_of_nonneg_left (hm (pullbackMem U y)) (inv_nonneg.mpr ha.le)

lemma pullbackForm_mem_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (a : ℝ) (ha : 0 < a) (q₁ : SemiboundedForm H₁) (y : H₂) :
    y ∈ (pullbackForm U a ha q₁).domain ↔ U.symm y ∈ q₁.domain := by
  constructor
  · intro hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    have h : U.symm y = x := by rw [← hxy]; exact U.symm_apply_apply x
    rwa [h]
  · intro h
    exact Submodule.mem_map.mpr ⟨U.symm y, h, U.apply_symm_apply y⟩

lemma pullbackForm_eval {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (a : ℝ) (ha : 0 < a) (q₁ : SemiboundedForm H₁)
    (y : (pullbackForm U a ha q₁).domain) :
    (pullbackForm U a ha q₁).eval y =
      a⁻¹ * q₁.eval ⟨U.symm y.1, (pullbackForm_mem_iff U a ha q₁ y.1).mp y.2⟩ := by
  change (((a⁻¹ : ℝ) : ℂ) * q₁.toSesq (pullbackMem U y) (pullbackMem U y)).re = _
  rw [Complex.re_ofReal_mul]; rfl

theorem pullbackForm_eq_selfAdjoint_form {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {a : ℝ} (ha : 0 < a)
    {T₁ : SelfAdjointOperator H₁} (hB₁ : T₁.toPMap.BddBelow)
    {T₂ : SelfAdjointOperator H₂} (hB₂ : T₂.toPMap.BddBelow)
    (hU : SelfAdjointOperator.conjUnitary U T₁ = smulRealSelfAdjoint a ha T₂) :
    pullbackForm U a ha (T₁.form hB₁) = T₂.form hB₂ := by
  let q₁ := T₁.form hB₁
  let qp := pullbackForm U a ha q₁
  obtain ⟨γ₁, hγ₁⟩ := q₁.exists_coerciveShift
  let γp : ℝ := max (a⁻¹ * γ₁) 1 + 1
  have hγp : qp.IsCoerciveShift γp := fun y => by
    rw [pullbackForm_eval]
    have h1 := hγ₁ ⟨U.symm y.1, (pullbackForm_mem_iff U a ha q₁ y.1).mp y.2⟩
    rw [U.symm.norm_map] at h1
    have hmul : a⁻¹ * ‖(y : H₂)‖ ^ 2 ≤
        a⁻¹ * q₁.eval ⟨U.symm y.1, (pullbackForm_mem_iff U a ha q₁ y.1).mp y.2⟩ +
        (a⁻¹ * γ₁) * ‖(y : H₂)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
      linarith
    have hγ_ge : a⁻¹ * γ₁ + 1 ≤ γp := by dsimp only [γp]; linarith [le_max_left (a⁻¹ * γ₁) 1]
    nlinarith [sq_nonneg ‖(y : H₂)‖, inv_pos.mpr ha]
  let γ₁' : ℝ := max γ₁ (a * γp)
  have hγ₁' : q₁.IsCoerciveShift γ₁' := fun x =>
    (hγ₁ x).trans (by gcongr; exact le_max_left _ _)
  have : CompleteSpace (SemiboundedForm.FormSpace q₁ γ₁' hγ₁') :=
    (T₁.form_isClosed hB₁).completeSpace hγ₁'
  have hC1 : 0 < a + (γ₁' - a * γp) := by
    have : 0 ≤ γ₁' - a * γp := sub_nonneg.mpr (le_max_right _ _)
    linarith
  let fwd : SemiboundedForm.FormSpace qp γp hγp →L[ℂ] SemiboundedForm.FormSpace q₁ γ₁' hγ₁' :=
    LinearMap.mkContinuous
      { toFun := fun y => ⟨⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩⟩
        map_add' := fun _ _ => SemiboundedForm.FormSpace.ext (Subtype.ext (map_add U.symm _ _))
        map_smul' := fun c _ => SemiboundedForm.FormSpace.ext (Subtype.ext (map_smul U.symm c _)) }
      (Real.sqrt (a + (γ₁' - a * γp)))
      (fun y => by
        change ‖(⟨⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩⟩ :
            SemiboundedForm.FormSpace q₁ γ₁' hγ₁')‖ ≤ Real.sqrt (a + (γ₁' - a * γp)) * ‖y‖
        have hsq : ‖(⟨⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩⟩ :
            SemiboundedForm.FormSpace q₁ γ₁' hγ₁')‖ ^ 2 ≤ (a + (γ₁' - a * γp)) * ‖y‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq,
            pullbackForm_eval, U.symm.norm_map]
          have hy := hγp y.val
          rw [pullbackForm_eval] at hy
          have ha_cancel : a * (a⁻¹ * q₁.eval ⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩) =
              q₁.eval ⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩ := by
            field_simp [ha.ne']
          have hsub : 0 ≤ γ₁' - a * γp := sub_nonneg.mpr (le_max_right _ _)
          nlinarith
        have hsq' : ‖(⟨⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩⟩ :
            SemiboundedForm.FormSpace q₁ γ₁' hγ₁')‖ ^ 2 ≤
            (Real.sqrt (a + (γ₁' - a * γp)) * ‖y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC1.le]; exact hsq
        nlinarith [norm_nonneg (⟨⟨U.symm y.val.1, (pullbackForm_mem_iff U a ha q₁ y.val.1).mp y.val.2⟩⟩ :
            SemiboundedForm.FormSpace q₁ γ₁' hγ₁'),
          mul_nonneg (Real.sqrt_nonneg (a + (γ₁' - a * γp))) (norm_nonneg y)])
  let bwd : SemiboundedForm.FormSpace q₁ γ₁' hγ₁' →L[ℂ] SemiboundedForm.FormSpace qp γp hγp :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨⟨U x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩⟩
        map_add' := fun _ _ => SemiboundedForm.FormSpace.ext (Subtype.ext (map_add U _ _))
        map_smul' := fun c _ => SemiboundedForm.FormSpace.ext (Subtype.ext (map_smul U c _)) }
      (Real.sqrt a⁻¹)
      (fun x => by
        change ‖(⟨⟨U x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩⟩ :
            SemiboundedForm.FormSpace qp γp hγp)‖ ≤ Real.sqrt a⁻¹ * ‖x‖
        have hsq : ‖(⟨⟨U x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩⟩ :
            SemiboundedForm.FormSpace qp γp hγp)‖ ^ 2 ≤ a⁻¹ * ‖x‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq,
            pullbackForm_eval, U.norm_map]
          have hsub : (⟨U.symm (U x.val.1),
              (pullbackForm_mem_iff U a ha q₁ (U x.val.1)).mp
                (Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩)⟩ : q₁.domain) = x.val :=
            Subtype.ext (U.symm_apply_apply x.val.1)
          rw [hsub]
          have hle : γp ≤ a⁻¹ * γ₁' := by
            rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]; exact le_max_right _ _
          nlinarith [sq_nonneg ‖(x.val : H₁)‖]
        have hsq' : ‖(⟨⟨U x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩⟩ :
            SemiboundedForm.FormSpace qp γp hγp)‖ ^ 2 ≤ (Real.sqrt a⁻¹ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ha.le)]; exact hsq
        nlinarith [norm_nonneg (⟨⟨U x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩⟩ :
            SemiboundedForm.FormSpace qp γp hγp),
          mul_nonneg (Real.sqrt_nonneg a⁻¹) (norm_nonneg x)])
  let e : SemiboundedForm.FormSpace qp γp hγp ≃L[ℂ] SemiboundedForm.FormSpace q₁ γ₁' hγ₁' :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd
      (fun y => SemiboundedForm.FormSpace.ext (Subtype.ext (U.apply_symm_apply y.val.1)))
      (fun x => SemiboundedForm.FormSpace.ext (Subtype.ext (U.symm_apply_apply x.val.1)))
  have hqp_closed : qp.IsClosed := by
    refine ⟨γp, hγp, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
    have hc : CauchySeq (fun n => e (u n)) := e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨e.symm z, ?_⟩
    simpa [Function.comp_def, e.symm_apply_apply] using (e.symm.continuous.tendsto z).comp hz
  have hdom_T2 : T₂.toPMap.domain = (T₁.toPMap.domain).map U.toLinearMap := by
    have h := congrArg (fun S : SelfAdjointOperator H₂ => S.toPMap.domain) hU
    exact h.symm
  have hT2_le_qp : T₂.toPMap.domain ≤ qp.domain := by
    rw [hdom_T2]
    exact Submodule.map_mono (T₁.form_hasFormCore_domain hB₁).le_domain
  have hqp_core : qp.HasFormCore T₂.toPMap.domain := by
    refine ⟨hT2_le_qp, fun γ hγ => ?_⟩
    have hd1 : Dense {x : SemiboundedForm.FormSpace q₁ γ₁' hγ₁' | (x.val : H₁) ∈ T₁.toPMap.domain} :=
      (T₁.form_hasFormCore_domain hB₁).2 γ₁' hγ₁'
    have hdp : Dense {y : SemiboundedForm.FormSpace qp γp hγp | (y.val : H₂) ∈ T₂.toPMap.domain} := by
      have hset : {y : SemiboundedForm.FormSpace qp γp hγp | (y.val : H₂) ∈ T₂.toPMap.domain} =
          e ⁻¹' {x : SemiboundedForm.FormSpace q₁ γ₁' hγ₁' | (x.val : H₁) ∈ T₁.toPMap.domain} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        rw [hdom_T2]
        constructor
        · intro hy
          rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
          change U.symm y.val.1 ∈ T₁.toPMap.domain
          have : U.symm y.val.1 = x := by rw [← hxy]; exact U.symm_apply_apply x
          rwa [this]
        · intro hx
          exact Submodule.mem_map.mpr ⟨U.symm y.val.1, hx, U.apply_symm_apply y.val.1⟩
      rw [hset]
      exact hd1.preimage e.toHomeomorph.isOpenMap
    let sh := SemiboundedForm.FormSpace.shiftEquiv hγ hγp
    have hset2 : {y : SemiboundedForm.FormSpace qp γ hγ | (y.val : H₂) ∈ T₂.toPMap.domain} =
        sh ⁻¹' {y : SemiboundedForm.FormSpace qp γp hγp | (y.val : H₂) ∈ T₂.toPMap.domain} := rfl
    rw [hset2]
    exact hdp.preimage sh.toHomeomorph.isOpenMap
  refine SemiboundedForm.eq_of_hasFormCore_eq hqp_closed (T₂.form_isClosed hB₂)
    hqp_core (T₂.form_hasFormCore_domain hB₂) fun y => ?_
  rw [pullbackForm_eval, T₂.form_eval_domain hB₂ y]
  have hy1 : U.symm y.1 ∈ T₁.toPMap.domain := by
    have hy' : y.1 ∈ (T₁.toPMap.domain).map U.toLinearMap := hdom_T2 ▸ y.2
    rcases Submodule.mem_map.mp hy' with ⟨x, hx, hxy⟩
    have : U.symm y.1 = x := by rw [← hxy]; exact U.symm_apply_apply x
    rwa [this]
  rw [T₁.form_eval_domain hB₁ ⟨U.symm y.1, hy1⟩]
  have hmem_c : y.1 ∈ (LinearPMap.conjUnitary U T₁.toPMap).domain := by
    have h := conjUnitary_mem U T₁.toPMap hy1
    rwa [U.apply_symm_apply] at h
  have hconj : LinearPMap.conjUnitary U T₁.toPMap ⟨y.1, hmem_c⟩ =
      U (T₁.toPMap ⟨U.symm y.1, hy1⟩) := by
    have hsub : (⟨y.1, hmem_c⟩ : (LinearPMap.conjUnitary U T₁.toPMap).domain) =
        ⟨U (U.symm y.1), conjUnitary_mem U T₁.toPMap hy1⟩ :=
      Subtype.ext (U.apply_symm_apply y.1).symm
    rw [hsub]
    exact conjUnitary_apply U T₁.toPMap ⟨U.symm y.1, hy1⟩
  have hsmul : LinearPMap.conjUnitary U T₁.toPMap ⟨y.1, hmem_c⟩ =
      (a : ℂ) • T₂.toPMap y := by
    have hgen : ∀ (S₁ S₂ : SelfAdjointOperator H₂) (heq : S₁ = S₂)
        (h1 : y.1 ∈ S₁.toPMap.domain) (h2 : y.1 ∈ S₂.toPMap.domain),
        S₁.toPMap ⟨y.1, h1⟩ = S₂.toPMap ⟨y.1, h2⟩ := by
      rintro S₁ _ rfl h1 h2; rfl
    exact hgen (SelfAdjointOperator.conjUnitary U T₁) (smulRealSelfAdjoint a ha T₂) hU hmem_c y.2
  have hinner : ⟪U.symm y.1, T₁.toPMap ⟨U.symm y.1, hy1⟩⟫_ℂ =
      (a : ℂ) * ⟪(y : H₂), T₂.toPMap y⟫_ℂ := by
    calc ⟪U.symm y.1, T₁.toPMap ⟨U.symm y.1, hy1⟩⟫_ℂ
        = ⟪U (U.symm y.1), U (T₁.toPMap ⟨U.symm y.1, hy1⟩)⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪(y : H₂), (a : ℂ) • T₂.toPMap y⟫_ℂ := by rw [U.apply_symm_apply, ← hconj, hsmul]
      _ = (a : ℂ) * ⟪(y : H₂), T₂.toPMap y⟫_ℂ := inner_smul_right _ _ _
  rw [hinner, Complex.re_ofReal_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

lemma selfAdjoint_form_mem_conjUnitary_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {a : ℝ} (ha : 0 < a)
    {T₁ : SelfAdjointOperator H₁} (hB₁ : T₁.toPMap.BddBelow)
    {T₂ : SelfAdjointOperator H₂} (hB₂ : T₂.toPMap.BddBelow)
    (hU : SelfAdjointOperator.conjUnitary U T₁ = smulRealSelfAdjoint a ha T₂) (y : H₂) :
    y ∈ (T₂.form hB₂).domain ↔ U.symm y ∈ (T₁.form hB₁).domain := by
  rw [← pullbackForm_eq_selfAdjoint_form U ha hB₁ hB₂ hU]
  exact pullbackForm_mem_iff U a ha (T₁.form hB₁) y

lemma selfAdjoint_form_eval_conjUnitary_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {a : ℝ} (ha : 0 < a)
    {T₁ : SelfAdjointOperator H₁} (hB₁ : T₁.toPMap.BddBelow)
    {T₂ : SelfAdjointOperator H₂} (hB₂ : T₂.toPMap.BddBelow)
    (hU : SelfAdjointOperator.conjUnitary U T₁ = smulRealSelfAdjoint a ha T₂)
    (y : (T₂.form hB₂).domain) :
    (T₁.form hB₁).eval ⟨U.symm y.1,
        (selfAdjoint_form_mem_conjUnitary_smul U ha hB₁ hB₂ hU y.1).mp y.2⟩ =
      a * (T₂.form hB₂).eval y := by
  have heval_eq : ∀ {q₁ q₂ : SemiboundedForm H₂} (hq : q₁ = q₂)
      (h1 : y.1 ∈ q₁.domain) (h2 : y.1 ∈ q₂.domain),
      q₁.eval ⟨y.1, h1⟩ = q₂.eval ⟨y.1, h2⟩ := by
    rintro q₁ _ rfl h1 h2; rfl
  have hy_p : y.1 ∈ (pullbackForm U a ha (T₁.form hB₁)).domain := by
    rw [pullbackForm_eq_selfAdjoint_form U ha hB₁ hB₂ hU]; exact y.2
  have h2 := heval_eq (pullbackForm_eq_selfAdjoint_form U ha hB₁ hB₂ hU) hy_p y.2
  rw [pullbackForm_eval] at h2
  have hmul := congrArg (a * ·) h2
  dsimp only at hmul
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
  exact hmul

/-- Convenience specialization of `selfAdjoint_form_conjUnitary_smul` for `a = 1`. -/
lemma smulRealSelfAdjoint_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) :
    smulRealSelfAdjoint 1 zero_lt_one T = T := by
  ext1
  refine LinearPMap.ext rfl fun x h1 h2 => by
    change ((1 : ℝ) : ℂ) • T.toPMap ⟨x, h1⟩ = T.toPMap ⟨x, h2⟩
    simp

/-- The sesquilinear form of a semibounded self-adjoint operator `T` pairs a form-domain vector
with an operator-domain vector via the Hilbert inner product `⟪φ, T ψ⟫`. -/
lemma selfAdjoint_form_toSesq_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : SelfAdjointOperator H} (hT : T.toPMap.BddBelow)
    (φ : (T.form hT).domain) (ψ : T.toPMap.domain) :
    (T.form hT).toSesq φ ⟨ψ.1, (T.form_hasFormCore_domain hT).le_domain ψ.2⟩ =
      ⟪(φ : H), T.toPMap ψ⟫_ℂ := by
  have h3 := congrArg SelfAdjointOperator.toPMap (T.form_toSelfAdjointOperator hT)
  have hdom : (T.form hT).associatedDomain = T.toPMap.domain := congrArg LinearPMap.domain h3
  have hψ_a : ψ.1 ∈ (T.form hT).associatedDomain := hdom.symm ▸ ψ.2
  have hgen : ∀ (A B : H →ₗ.[ℂ] H) (_hAB : A = B) (x : B.domain) (hxA : x.1 ∈ A.domain),
      B x = A ⟨x.1, hxA⟩ := by rintro A _ rfl x hxA; rfl
  have h4 : T.toPMap ψ =
      (T.form hT).associatedPMap (T.form_dense_domain hT) ⟨ψ.1, hψ_a⟩ :=
    hgen _ _ h3 ψ hψ_a
  rw [h4]
  exact (SemiboundedForm.associatedPMap_inner (T.form hT) (T.form_dense_domain hT)
    ⟨ψ.1, hψ_a⟩ φ).symm

end FormAndSymmetryHelpers

end PauliFierzUV.Foundations.MinimalCoupling
