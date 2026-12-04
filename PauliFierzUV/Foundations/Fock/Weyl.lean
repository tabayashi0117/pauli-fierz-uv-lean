import PauliFierzUV.Foundations.Fock.CreationAnnihilation

/-!
# Bosonic Weyl Operators, Coherent States, and Shift Identities

This module constructs the bosonic Weyl operators `weylOp g : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ`
(`W(g) = exp(a*(g) - a(g))`) on `FockSpace ℌ` and establishes their fundamental properties:

* Explicit action on exponential vectors:
  `weylOp_apply_expVec : weylOp g (expVec f) = exp(-(‖g‖²/2) - ⟪g, f⟫) • expVec (f + g)`.
* Canonical Weyl relations: `weylOp g (weylOp h ψ) = exp(-i Im ⟪g, h⟫) • weylOp (g + h) ψ`,
  `(weylOp g).symm = weylOp (-g)`, and `weylOp 0 = 1`.
* Strong continuity `g ↦ weylOp g ψ` for every `ψ ∈ FockSpace ℌ`.
* Specializations: `weylSegal g = W((i/√2) g)`, `expField t f = W(i t f)`, and
  `coherentState g = W(g) Ω`.
* Unitary covariance `Γ(U) W(g) = W(U g) Γ(U)`, including the Fourier-phase intertwining
  `ϑ e^{-i t Φ(h)} ϑ⁻¹ = W(t h)` (`fourierPhaseUnitary_expField`) and field reflection
  `Γ(-1) W(g) Γ(-1) = W(-g)`.
* Closedness of `totalAnnihilate` (`𝔟`) and density of `span (range expVec)` in the graph of `𝔟`.
* Exact Weyl shift identities on the full maximal domains:
  - `𝔟 (W(g) ψ) = (1 ⊗̂ W(g)) (𝔟 ψ + g ⊗̂ ψ)` on `numFormDomain ℌ`,
  - `a(h) (W(g) ψ) = W(g) (a(h) ψ + ⟪h, g⟫ • ψ)` on `createDomain h`,
  - `a*(h) (W(g) ψ) = W(g) (a*(h) ψ + ⟪g, h⟫ • ψ)` on `createDomain h`,
  - `Φ(h) (W(g) ψ) = W(g) (Φ(h) ψ + 2 Re ⟪h, g⟫ • ψ)` on `createDomain h`.
-/

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal TensorProduct
open Filter Topology UniformSpace PauliFierzUV.Foundations.Operators

universe u v

namespace PauliFierzUV.Foundations.Fock

/-! ### Construction and algebraic properties of `weylOp` -/

section WeylCore

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable {ℌ₁ : Type u} {ℌ₂ : Type v}
variable [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
variable [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]

/-- Target family for `weylOp g` on exponential vectors:
`f ↦ exp(-(‖g‖²/2) - ⟪g, f⟫) • expVec (f + g)`. -/
private def weylTarget (g : ℌ) (f : ℌ) : FockSpace ℌ :=
  Complex.exp (-((‖g‖ : ℂ) ^ 2 / 2) - ⟪g, f⟫_ℂ) • expVec (f + g)

private lemma inner_weylTarget (g f₁ f₂ : ℌ) :
    ⟪weylTarget g f₁, weylTarget g f₂⟫_ℂ = ⟪expVec f₁, expVec f₂⟫_ℂ := by
  simp only [weylTarget, inner_smul_left, inner_smul_right, inner_expVec]
  rw [← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_neg, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat,
    inner_conj_symm, inner_add_left, inner_add_right]
  have hgg : ⟪g, g⟫_ℂ = ((‖g‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [hgg]
  ring

private lemma dense_span_weylTarget (g : ℌ) :
    (Submodule.span ℂ (Set.range (weylTarget g))).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← dense_span_expVec ℌ]
  refine Submodule.topologicalClosure_mono ?_
  rw [Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  have hmem : weylTarget g (h - g) ∈ Submodule.span ℂ (Set.range (weylTarget g)) :=
    Submodule.subset_span ⟨h - g, rfl⟩
  have hsmul : Complex.exp (((‖g‖ : ℂ) ^ 2 / 2) + ⟪g, h - g⟫_ℂ) • weylTarget g (h - g) ∈
      Submodule.span ℂ (Set.range (weylTarget g)) :=
    Submodule.smul_mem _ _ hmem
  have hEq : Complex.exp (((‖g‖ : ℂ) ^ 2 / 2) + ⟪g, h - g⟫_ℂ) • weylTarget g (h - g) = expVec h := by
    simp only [weylTarget, smul_smul, ← Complex.exp_add, sub_add_cancel]
    have h0 : ((‖g‖ : ℂ) ^ 2 / 2) + ⟪g, h - g⟫_ℂ + (-((‖g‖ : ℂ) ^ 2 / 2) - ⟪g, h - g⟫_ℂ) = 0 := by
      ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [← hEq]
  exact hsmul

/-- Bosonic Weyl unitary operator `W(g) = exp(a*(g) - a(g)) : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ`. -/
def weylOp (g : ℌ) : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  unitaryOfInner expVec (weylTarget g) (dense_span_expVec ℌ) (dense_span_weylTarget g)
    (inner_weylTarget g)

/-- Action of `W(g)` on exponential vectors:
`W(g) Exp(f) = exp(-(‖g‖²/2) - ⟪g, f⟫) • Exp(f + g)`. -/
@[simp]
theorem weylOp_apply_expVec (g f : ℌ) :
    weylOp g (expVec f) = Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - ⟪g, f⟫_ℂ) • expVec (f + g) := by
  have h := unitaryOfInner_apply expVec (weylTarget g) (dense_span_expVec ℌ)
    (dense_span_weylTarget g) (inner_weylTarget g) f
  simp [weylOp, weylTarget]

/-- Two continuous linear maps out of `FockSpace ℌ` agree if they agree on all `expVec f`. -/
theorem ext_expVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : FockSpace ℌ →L[ℂ] E} (h : ∀ f : ℌ, T₁ (expVec f) = T₂ (expVec f)) : T₁ = T₂ := by
  ext ψ
  have hcl : IsClosed {φ : FockSpace ℌ | T₁ φ = T₂ φ} :=
    isClosed_eq T₁.continuous T₂.continuous
  have hsub : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) ⊆
      {φ : FockSpace ℌ | T₁ φ = T₂ φ} := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, rfl⟩
      exact h f
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
      rw [ha, hb]
    | smul c a _ ha =>
      simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
      rw [ha]
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
    have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure :
        Set (FockSpace ℌ)) = Set.univ := by rw [dense_span_expVec]; rfl
    rw [Submodule.topologicalClosure_coe] at htop
    rw [htop]; trivial
  exact hcl.closure_subset_iff.mpr hsub hmem

@[simp]
theorem weylOp_zero : weylOp (0 : ℌ) = LinearIsometryEquiv.refl ℂ (FockSpace ℌ) := by
  have hclm : (weylOp (0 : ℌ)).toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (FockSpace ℌ) :=
    ext_expVec fun f => by simp
  apply LinearIsometryEquiv.ext
  intro ψ
  exact congrArg (fun T => T ψ) hclm

/-- Canonical Weyl relation: `W(g) W(h) ψ = exp(-i Im ⟪g, h⟫) • W(g + h) ψ`. -/
theorem weylOp_mul (g h : ℌ) (ψ : FockSpace ℌ) :
    weylOp g (weylOp h ψ) =
      Complex.exp (-Complex.I * ((⟪g, h⟫_ℂ).im : ℂ)) • weylOp (g + h) ψ := by
  have hclm :
      (weylOp g).toLinearIsometry.toContinuousLinearMap.comp
        (weylOp h).toLinearIsometry.toContinuousLinearMap =
      Complex.exp (-Complex.I * ((⟪g, h⟫_ℂ).im : ℂ)) •
        (weylOp (g + h)).toLinearIsometry.toContinuousLinearMap := by
    refine ext_expVec fun f => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, smul_apply, weylOp_apply_expVec, map_smul,
      smul_smul, ← Complex.exp_add]
    have hadd : f + h + g = f + (g + h) := by abel
    rw [hadd]
    congr 2
    have hnorm : ‖g + h‖ ^ 2 = ‖g‖ ^ 2 + 2 * (⟪g, h⟫_ℂ).re + ‖h‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) g h
    have hnormC : ((‖g + h‖ : ℂ) ^ 2) =
        ((‖g‖ : ℂ) ^ 2) + 2 * ((⟪g, h⟫_ℂ).re : ℂ) + ((‖h‖ : ℂ) ^ 2) := by
      exact_mod_cast hnorm
    have hreim : ((⟪g, h⟫_ℂ).re : ℂ) + ((⟪g, h⟫_ℂ).im : ℂ) * Complex.I = ⟪g, h⟫_ℂ :=
      Complex.re_add_im ⟪g, h⟫_ℂ
    rw [inner_add_right, inner_add_left, hnormC]
    linear_combination hreim
  exact congrArg (fun T => T ψ) hclm

@[simp]
theorem weylOp_symm (g : ℌ) : (weylOp g).symm = weylOp (-g) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  rw [LinearIsometryEquiv.symm_apply_eq, weylOp_mul]
  have him : (⟪g, -g⟫_ℂ).im = 0 := by
    rw [inner_neg_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp [← Complex.ofReal_pow]
  rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, add_neg_cancel, weylOp_zero]
  rfl

theorem weylOp_symm_mul (g h : ℌ) (ψ : FockSpace ℌ) :
    (weylOp g).symm (weylOp h ψ) =
      Complex.exp (Complex.I * ((⟪g, h⟫_ℂ).im : ℂ)) • weylOp (h - g) ψ := by
  rw [weylOp_symm, weylOp_mul, inner_neg_left, Complex.neg_im, Complex.ofReal_neg,
    neg_add_eq_sub]
  congr 2
  ring

/-- Strong continuity of the Weyl representation: `g ↦ W(g) ψ` is continuous on `ℌ`. -/
theorem continuous_weylOp_apply (ψ : FockSpace ℌ) :
    Continuous (fun g : ℌ => weylOp g ψ) := by
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))),
      Continuous (fun g : ℌ => weylOp g φ) := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, rfl⟩
      have hEq : (fun g : ℌ => weylOp g (expVec f)) =
          fun g : ℌ => Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - ⟪g, f⟫_ℂ) • expVec (f + g) := by
        funext g; exact weylOp_apply_expVec g f
      rw [hEq]
      have hsc : Continuous (fun g : ℌ => Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - ⟪g, f⟫_ℂ)) :=
        Complex.continuous_exp.comp
          (((Continuous.div_const ((Complex.continuous_ofReal.comp continuous_norm).pow 2) 2).neg).sub
            (continuous_inner.comp ((continuous_id (X := ℌ)).prodMk continuous_const)))
      exact hsc.smul (continuous_expVec.comp (continuous_const.add (continuous_id (X := ℌ))))
    | zero =>
      simpa only [map_zero] using continuous_const
    | add a b _ _ ha hb =>
      have hEq : (fun g : ℌ => weylOp g (a + b)) = fun g => weylOp g a + weylOp g b :=
        funext fun g => map_add (weylOp g) a b
      rw [hEq]
      exact ha.add hb
    | smul c a _ ha =>
      have hEq : (fun g : ℌ => weylOp g (c • a)) = fun g => c • weylOp g a :=
        funext fun g => map_smul (weylOp g) c a
      rw [hEq]
      exact ha.const_smul c
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) : Set (FockSpace ℌ)) := by
    have htop : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure :
        Set (FockSpace ℌ)) = Set.univ := by rw [dense_span_expVec]; rfl
    rw [Submodule.topologicalClosure_coe] at htop
    rw [htop]; trivial
  obtain ⟨φ, hφ_mem, hφ_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by linarith)
  have hcont_φ := Metric.continuousAt_iff.mp ((hspan φ hφ_mem).continuousAt (x := g₀)) (ε / 3)
    (by linarith)
  obtain ⟨δ, hδ, hball⟩ := hcont_φ
  refine ⟨δ, hδ, fun g hg => ?_⟩
  have h1 : ‖weylOp g (ψ - φ)‖ = ‖ψ - φ‖ := (weylOp g).norm_map _
  have h2 : ‖weylOp g₀ (ψ - φ)‖ = ‖ψ - φ‖ := (weylOp g₀).norm_map _
  have h3 : ‖ψ - φ‖ < ε / 3 := by rwa [dist_eq_norm] at hφ_dist
  have h4 : ‖weylOp g φ - weylOp g₀ φ‖ < ε / 3 := by simpa [dist_eq_norm] using hball hg
  rw [dist_eq_norm]
  have hdecomp : weylOp g ψ - weylOp g₀ ψ =
      weylOp g (ψ - φ) + (weylOp g φ - weylOp g₀ φ) - weylOp g₀ (ψ - φ) := by
    simp only [map_sub]; abel
  calc ‖weylOp g ψ - weylOp g₀ ψ‖
      = ‖weylOp g (ψ - φ) + (weylOp g φ - weylOp g₀ φ) - weylOp g₀ (ψ - φ)‖ := by rw [hdecomp]
    _ ≤ ‖weylOp g (ψ - φ) + (weylOp g φ - weylOp g₀ φ)‖ + ‖weylOp g₀ (ψ - φ)‖ := norm_sub_le _ _
    _ ≤ (‖weylOp g (ψ - φ)‖ + ‖weylOp g φ - weylOp g₀ φ‖) + ‖weylOp g₀ (ψ - φ)‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Segal Weyl operator, `exp(i t Φ(f))`, and coherent states -/

/-- Segal Weyl operator `exp(i φ(g)) = exp(i (a*(g) + a(g))/√2) = W((i/√2) g)`. -/
def weylSegal (g : ℌ) : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  weylOp ((Complex.I / (Real.sqrt 2 : ℂ)) • g)

/-- One-parameter unitary group generated by `Φ(f)`: `e^{i t Φ(f)} = W(i t f)`. -/
def expField (t : ℝ) (f : ℌ) : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ :=
  weylOp ((Complex.I * (t : ℂ)) • f)

lemma expField_add (s t : ℝ) (f : ℌ) (ψ : FockSpace ℌ) :
    expField s f (expField t f ψ) = expField (s + t) f ψ := by
  rw [expField, expField, expField, weylOp_mul]
  have him : (⟪(Complex.I * (s : ℂ)) • f, (Complex.I * (t : ℂ)) • f⟫_ℂ).im = 0 := by
    have hEq : ⟪(Complex.I * (s : ℂ)) • f, (Complex.I * (t : ℂ)) • f⟫_ℂ =
        (((s * t * ‖f‖ ^ 2 : ℝ) : ℂ)) := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(s : ℂ) * (t : ℂ) * ((‖f‖ : ℂ) ^ 2) * hI
    exact (congrArg Complex.im hEq).trans (Complex.ofReal_im _)
  rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, ← add_smul, ← mul_add]
  push_cast
  rfl

/-- Coherent state `W(g) Ω = exp(-‖g‖²/2) • expVec g`. -/
def coherentState (g : ℌ) : FockSpace ℌ :=
  weylOp g (vacuum ℌ)

lemma coherentState_eq (g : ℌ) :
    coherentState g = Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ)) • expVec g := by
  rw [coherentState, ← expVec_zero, weylOp_apply_expVec]
  simp

@[simp]
lemma norm_coherentState (g : ℌ) : ‖coherentState g‖ = 1 := by
  rw [coherentState, (weylOp g).norm_map, norm_vacuum]

theorem inner_coherentState (g h : ℌ) :
    ⟪coherentState g, coherentState h⟫_ℂ =
      Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - (‖h‖ ^ 2 / 2 : ℂ) + ⟪g, h⟫_ℂ) := by
  rw [coherentState_eq, coherentState_eq, inner_smul_left, inner_smul_right, inner_expVec,
    ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  ring

/-! ### Unitary covariance, Fourier phase intertwining, and reflection -/

/-- Unitary covariance `Γ(U) W(g) ψ = W(U g) (Γ(U) ψ)`. -/
theorem secondQuantUnitary_weylOp (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (g : ℌ₁) (ψ : FockSpace ℌ₁) :
    secondQuantUnitary U (weylOp g ψ) = weylOp (U g) (secondQuantUnitary U ψ) := by
  have hclm :
      (secondQuantUnitary U).toLinearIsometry.toContinuousLinearMap.comp
        (weylOp g).toLinearIsometry.toContinuousLinearMap =
      (weylOp (U g)).toLinearIsometry.toContinuousLinearMap.comp
        (secondQuantUnitary U).toLinearIsometry.toContinuousLinearMap := by
    refine ext_expVec fun f => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, weylOp_apply_expVec, map_smul,
      expVec_apply_secondQuantUnitary, map_add, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map]
  exact congrArg (fun T => T ψ) hclm

/-- Fourier phase intertwining `ϑ e^{-i t Φ(h)} ϑ⁻¹ = W(t h)` (where `ϑ = Γ(i)`). -/
theorem fourierPhaseUnitary_expField (t : ℝ) (h : ℌ) (ψ : FockSpace ℌ) :
    fourierPhaseUnitary ℌ (expField (-t) h ((fourierPhaseUnitary ℌ).symm ψ)) =
      weylOp ((t : ℂ) • h) ψ := by
  rw [fourierPhaseUnitary, expField, secondQuantUnitary_weylOp,
    LinearIsometryEquiv.apply_symm_apply, phaseUnitary_apply, smul_smul]
  have hsc : Complex.I * (Complex.I * ((-t : ℝ) : ℂ)) = (t : ℂ) := by
    push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(t : ℂ) * hI
  rw [hsc]

/-- Field reflection conjugates `W(g)` to `W(-g)`. -/
theorem fieldReflection_weylOp (g : ℌ) (ψ : FockSpace ℌ) :
    fieldReflection ℌ (weylOp g (fieldReflection ℌ ψ)) = weylOp (-g) ψ := by
  have hinv : fieldReflection ℌ (fieldReflection ℌ ψ) = ψ := by
    have h := congrArg (fun e => e ψ) (fieldReflection_symm (ℌ := ℌ))
    rw [← h, LinearIsometryEquiv.apply_symm_apply]
  have hstep := secondQuantUnitary_weylOp (phaseUnitary ℌ (-1) (by simp)) g (fieldReflection ℌ ψ)
  change fieldReflection ℌ (weylOp g (fieldReflection ℌ ψ)) =
    weylOp (phaseUnitary ℌ (-1) (by simp) g) (fieldReflection ℌ (fieldReflection ℌ ψ)) at hstep
  rw [hstep, hinv]
  simp

end WeylCore

/-! ### Closedness of `totalAnnihilate` and density of `expVec` in its graph -/

section TotalAnnihilateCore

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Elementary real-analytic coefficient vanishing (local helper for graph density). -/
private lemma coeff_eq_zero_of_tsum_pow_eq_zero_aux {a : ℕ → ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ n, ‖a n‖ ≤ C * R ^ n / Real.sqrt (Nat.factorial n))
    (hzero : ∀ t : ℝ, ∑' n : ℕ, ((t : ℂ) ^ n) * a n = 0) :
    ∀ n : ℕ, a n = 0 := by
  have hsum : ∀ t : ℝ, Summable fun n : ℕ => ((t : ℂ) ^ n) * a n := fun t => by
    have hexp : Summable fun n : ℕ => C * ((|t| * R) ^ n / Real.sqrt (Nat.factorial n)) := by
      have hgeom : Summable fun n : ℕ => C * (1 / 2 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
      have hratio : Summable fun n : ℕ =>
          ((2 * (|t| * R)) ^ 2) ^ n / (Nat.factorial n : ℝ) :=
        (NormedSpace.expSeries_div_hasSum_exp ((2 * (|t| * R)) ^ 2)).summable
      have htend : Tendsto (fun n : ℕ => ((2 * (|t| * R)) ^ 2) ^ n / (Nat.factorial n : ℝ))
          atTop (𝓝 0) := hratio.tendsto_atTop_zero
      have hev : ∀ᶠ n : ℕ in atTop,
          C * ((|t| * R) ^ n / Real.sqrt (Nat.factorial n)) ≤ C * (1 / 2 : ℝ) ^ n := by
        filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn
        gcongr
        have h1 : ((2 * (|t| * R)) ^ n) ^ 2 ≤ (Nat.factorial n : ℝ) := by
          have hpos : (0 : ℝ) < (Nat.factorial n : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos n)
          have hlt := (div_lt_one hpos).mp hn
          rw [← pow_mul, mul_comm 2 n, pow_mul] at hlt
          exact hlt.le
        have h2 : (2 * (|t| * R)) ^ n ≤ Real.sqrt (Nat.factorial n) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (|t| * R)) ^ n)]
          exact Real.sqrt_le_sqrt h1
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
        calc (|t| * R) ^ n = (1 / 2 : ℝ) ^ n * (2 * (|t| * R)) ^ n := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ n * Real.sqrt (Nat.factorial n) := by gcongr
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      exact (summable_nat_add_iff N).mp
        (Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun k => hN (k + N) (Nat.le_add_left N k))
          ((summable_nat_add_iff N).mpr hgeom))
    refine Summable.of_norm_bounded hexp fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |t| ^ n * ‖a n‖
        ≤ |t| ^ n * (C * R ^ n / Real.sqrt (Nat.factorial n)) := by gcongr; exact hbound n
      _ = C * ((|t| * R) ^ n / Real.sqrt (Nat.factorial n)) := by rw [mul_pow]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hshift : ∀ t : ℝ, t ≠ 0 →
        a n + (t : ℂ) * ∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m) = 0 := fun t ht => by
      have hs := hsum t
      have htail : ∑' k : ℕ, ((t : ℂ) ^ (k + n)) * a (k + n) = 0 := by
        have hdecomp := Summable.sum_add_tsum_nat_add n hs
        have hpre : ∑ k ∈ Finset.range n, ((t : ℂ) ^ k) * a k = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.mp hk), mul_zero]
        rw [hpre, zero_add, hzero t] at hdecomp
        exact hdecomp
      have hdecomp1 := Summable.sum_add_tsum_nat_add 1 ((summable_nat_add_iff n).mpr hs)
      rw [htail, Finset.sum_range_one, zero_add] at hdecomp1
      have hfactor : ∀ m : ℕ, ((t : ℂ) ^ (m + 1 + n)) * a (m + 1 + n) =
          ((t : ℂ) ^ n) * ((t : ℂ) * (((t : ℂ) ^ m) * a (n + 1 + m))) := fun m => by
        have hidx : m + 1 + n = n + 1 + m := by omega
        rw [hidx, pow_add, pow_add, pow_one]; ring
      simp_rw [hfactor, tsum_mul_left] at hdecomp1
      rw [← mul_add] at hdecomp1
      exact (mul_eq_zero.mp hdecomp1).resolve_left (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht))
    have htail_sum : Summable fun m : ℕ => ‖a (n + 1 + m)‖ := by
      have h1 := ((summable_nat_add_iff (n + 1)).mpr (hsum 1)).norm
      refine h1.congr fun m => by simp [add_comm]
    let M : ℝ := ∑' m : ℕ, ‖a (n + 1 + m)‖
    have hM : ∀ t : ℝ, |t| ≤ 1 →
        ‖∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)‖ ≤ M := fun t ht => by
      have hsm : Summable fun m : ℕ => ‖((t : ℂ) ^ m) * a (n + 1 + m)‖ :=
        htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
      refine (norm_tsum_le_tsum_norm hsm).trans (Summable.tsum_le_tsum (fun m => ?_) hsm htail_sum)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hM0 : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
    let t : ℝ := min 1 (ε / (M + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht_le1 : |t| ≤ 1 := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
    have haneq : a n = -((t : ℂ) * ∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)) :=
      eq_neg_of_add_eq_zero_left (hshift t ht_pos.ne')
    calc ‖a n‖
        = ‖(t : ℂ) * ∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)‖ := by rw [haneq, norm_neg]
      _ = t * ‖∑' m : ℕ, ((t : ℂ) ^ m) * a (n + 1 + m)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      _ ≤ t * M := mul_le_mul_of_nonneg_left (hM t ht_le1) ht_pos.le
      _ ≤ (ε / (M + 1)) * (M + 1) := by have := min_le_right (1 : ℝ) (ε / (M + 1)); nlinarith
      _ = ε := by field_simp

/-- The graph of `totalAnnihilate` in `WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ))`. -/
def graphTotalAnnihilate (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    Submodule ℂ (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ))) where
  carrier := {p | ∃ h : (WithLp.ofLp p).1 ∈ (totalAnnihilate (ℌ := ℌ)).domain,
    (WithLp.ofLp p).2 = totalAnnihilate ⟨(WithLp.ofLp p).1, h⟩}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, WithLp.ofLp_zero]
    exact ⟨(totalAnnihilate (ℌ := ℌ)).domain.zero_mem,
      (LinearPMap.map_zero (totalAnnihilate (ℌ := ℌ))).symm⟩
  add_mem' := by
    rintro p q ⟨hp, hpeq⟩ ⟨hq, hqeq⟩
    rw [Set.mem_ofPred_eq, WithLp.ofLp_add]
    refine ⟨(totalAnnihilate (ℌ := ℌ)).domain.add_mem hp hq, ?_⟩
    have hsum : (⟨(WithLp.ofLp p + WithLp.ofLp q).1,
          (totalAnnihilate (ℌ := ℌ)).domain.add_mem hp hq⟩ :
        (totalAnnihilate (ℌ := ℌ)).domain) = ⟨(WithLp.ofLp p).1, hp⟩ + ⟨(WithLp.ofLp q).1, hq⟩ :=
      Subtype.ext rfl
    rw [hsum, LinearPMap.map_add, ← hpeq, ← hqeq]
    rfl
  smul_mem' := by
    rintro c p ⟨hp, hpeq⟩
    rw [Set.mem_ofPred_eq, WithLp.ofLp_smul]
    refine ⟨(totalAnnihilate (ℌ := ℌ)).domain.smul_mem c hp, ?_⟩
    have hsm : (⟨(c • WithLp.ofLp p).1, (totalAnnihilate (ℌ := ℌ)).domain.smul_mem c hp⟩ :
        (totalAnnihilate (ℌ := ℌ)).domain) = c • ⟨(WithLp.ofLp p).1, hp⟩ :=
      Subtype.ext rfl
    rw [hsm, LinearPMap.map_smul, ← hpeq]
    rfl

/-- `totalAnnihilate` is a closed operator: its graph `graphTotalAnnihilate ℌ` is closed. -/
theorem isClosed_graphTotalAnnihilate :
    IsClosed (graphTotalAnnihilate ℌ :
      Set (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)))) := by
  have hchar : (graphTotalAnnihilate ℌ :
      Set (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)))) =
      ⋂ n : ℕ, {p | hilbertTensorFockEquiv ℌ (WithLp.ofLp p).2 n =
        (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ ((WithLp.ofLp p).1 (n + 1))} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, heq⟩ n
      rw [heq, hilbertTensorFockEquiv_totalAnnihilate]
    · intro hall
      have hdom : (WithLp.ofLp p).1 ∈ numFormDomain ℌ := by
        rw [mem_numFormDomain_iff, ← summable_nat_add_iff 1]
        have hw : Summable fun n : ℕ => ‖hilbertTensorFockEquiv ℌ (WithLp.ofLp p).2 n‖ ^ 2 := by
          have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
          exact ((lp.memℓp (hilbertTensorFockEquiv ℌ (WithLp.ofLp p).2)).summable
            (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by rw [hr, Real.rpow_two]
        refine hw.congr fun n => ?_
        rw [hall n, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          (SymHilbert.splitHead n ℌ).norm_map, mul_pow, Real.sq_sqrt (by positivity)]
        push_cast; ring
      refine ⟨hdom, ?_⟩
      apply (hilbertTensorFockEquiv ℌ).injective
      refine lp.ext (funext fun n => ?_)
      rw [hall n, hilbertTensorFockEquiv_totalAnnihilate]
  rw [hchar]
  refine isClosed_iInter fun n => ?_
  have hc1 : Continuous (fun p : WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)) =>
      hilbertTensorFockEquiv ℌ (WithLp.ofLp p).2 n) :=
    (lp.evalCLM ℂ (fun k : ℕ => HilbertTensor ℌ (SymHilbert k ℌ)) 2 n).continuous.comp
      ((hilbertTensorFockEquiv ℌ).continuous.comp
        (continuous_snd.comp
          (WithLp.prod_continuous_ofLp 2 (FockSpace ℌ) (HilbertTensor ℌ (FockSpace ℌ)))))
  have hc2 : Continuous (fun p : WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)) =>
      (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ ((WithLp.ofLp p).1 (n + 1))) :=
    ((SymHilbert.splitHead n ℌ).continuous.comp
      ((sectorProj (n + 1)).continuous.comp
        (continuous_fst.comp
          (WithLp.prod_continuous_ofLp 2 (FockSpace ℌ) (HilbertTensor ℌ (FockSpace ℌ)))))).const_smul
      (Real.sqrt (n + 1 : ℝ) : ℂ)
  exact isClosed_eq hc1 hc2

private lemma span_expVec_le_numFormDomain :
    Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) ≤ numFormDomain ℌ :=
  Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact expVec_mem_numFormDomain f)

/-- The span of `{(expVec f, 𝔟 (expVec f)) | f : ℌ}` is dense in `graphTotalAnnihilate ℌ`. -/
theorem dense_expVec_graphTotalAnnihilate (ψ : numFormDomain ℌ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : FockSpace ℌ) (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))),
      ‖ψ.1 - φ‖ < ε ∧
      ‖totalAnnihilate ψ - totalAnnihilate ⟨φ, span_expVec_le_numFormDomain hφ⟩‖ < ε := by
  let G := graphTotalAnnihilate ℌ
  have hGclosed :
      IsClosed (G : Set (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)))) :=
    isClosed_graphTotalAnnihilate (ℌ := ℌ)
  let v : ℌ → WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)) := fun f =>
    WithLp.toLp 2 (expVec f, tmulHilbert f (expVec f))
  let S0 : Submodule ℂ (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ))) :=
    Submodule.span ℂ (Set.range v)
  have hS0_le : S0 ≤ G := Submodule.span_le.mpr (by
    rintro _ ⟨f, rfl⟩
    exact ⟨expVec_mem_numFormDomain f, (totalAnnihilate_expVec f).symm⟩)
  have hK_le : S0.topologicalClosure ≤ G :=
    Submodule.topologicalClosure_minimal S0 hS0_le hGclosed
  have hG_le : G ≤ S0.topologicalClosure := by
    intro p hp
    have : CompleteSpace S0.topologicalClosure :=
      S0.isClosed_topologicalClosure.completeSpace_coe
    let w : S0.topologicalClosure := S0.topologicalClosure.orthogonalProjectionOnto p
    let z : WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)) := p - (w : _)
    have hz_mem_G : z ∈ G := G.sub_mem hp (hK_le w.2)
    have hz_ortho : z ∈ S0.topologicalClosureᗮ :=
      Submodule.sub_starProjection_mem_orthogonal p
    suffices hz0 : z = 0 by
      have hp_eq : p = (w : _) := sub_eq_zero.mp hz0
      rw [hp_eq]
      exact w.2
    obtain ⟨hdom, heq⟩ := hz_mem_G
    let φ : FockSpace ℌ := (WithLp.ofLp z).1
    have hortho : ∀ f : ℌ, ⟪expVec f, φ⟫_ℂ + ⟪tmulHilbert f (expVec f),
        totalAnnihilate ⟨φ, hdom⟩⟫_ℂ = 0 := fun f => by
      rw [Submodule.mem_orthogonal] at hz_ortho
      have h := hz_ortho (v f) (S0.le_topologicalClosure (Submodule.subset_span ⟨f, rfl⟩))
      rw [WithLp.prod_inner_apply] at h
      simpa only [v, WithLp.ofLp_toLp, heq] using h
    have hsum_zero : ∀ f : ℌ,
        ∑' k : ℕ, (((k + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial k) : ℂ)⁻¹)) *
          ⟪SymHilbert.symPow k f, φ k⟫_ℂ = 0 := fun f => by
      have h0 := hortho f
      have h1 : ⟪tmulHilbert f (expVec f), totalAnnihilate ⟨φ, hdom⟩⟫_ℂ =
          ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹)) *
            ⟪SymHilbert.symPow (n + 1) f, φ (n + 1)⟫_ℂ := by
        rw [← (hilbertTensorFockEquiv ℌ).inner_map_map, lp.inner_eq_tsum]
        refine tsum_congr fun n => ?_
        rw [hilbertTensorFockEquiv_tmulHilbert, hilbertTensorFockEquiv_totalAnnihilate,
          expVec_apply, inner_smul_right]
        have htmul : tmulHilbert f (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n f) =
            ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) •
              SymHilbert.splitHead n ℌ (SymHilbert.symPow (n + 1) f) := by
          rw [SymHilbert.splitHead_symPow]
          change ((f ⊗ₜ[ℂ] (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n f) :
              ℌ ⊗[ℂ] SymHilbert n ℌ) : HilbertTensor ℌ (SymHilbert n ℌ)) = _
          rw [TensorProduct.tmul_smul, Completion.coe_smul]
          rfl
        rw [htmul, inner_smul_left, (SymHilbert.splitHead n ℌ).inner_map_map]
        have hconj : (starRingEnd ℂ) ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) =
            ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) := by simp
        rw [hconj, ← mul_assoc]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Complex.ofReal_mul, mul_inv]
        have hne : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne'
        have hsq : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) =
            ((n + 1 : ℕ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        have hcast : (Real.sqrt (n + 1 : ℝ) : ℂ) = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast]
        field_simp [hne]
        rw [sq, hsq]
      have hs1 : Summable fun k : ℕ => ⟪expVec f k, φ k⟫_ℂ := lp.summable_inner (𝕜 := ℂ) _ _
      have hs2 : Summable fun n : ℕ =>
          (((n + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹)) *
            ⟪SymHilbert.symPow (n + 1) f, φ (n + 1)⟫_ℂ := by
        have h := lp.summable_inner (𝕜 := ℂ) (hilbertTensorFockEquiv ℌ (tmulHilbert f (expVec f)))
          (hilbertTensorFockEquiv ℌ (totalAnnihilate ⟨φ, hdom⟩))
        refine h.congr fun n => ?_
        rw [hilbertTensorFockEquiv_tmulHilbert, hilbertTensorFockEquiv_totalAnnihilate,
          expVec_apply, inner_smul_right]
        have htmul : tmulHilbert f (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n f) =
            ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) •
              SymHilbert.splitHead n ℌ (SymHilbert.symPow (n + 1) f) := by
          rw [SymHilbert.splitHead_symPow]
          change ((f ⊗ₜ[ℂ] (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n f) :
              ℌ ⊗[ℂ] SymHilbert n ℌ) : HilbertTensor ℌ (SymHilbert n ℌ)) = _
          rw [TensorProduct.tmul_smul, Completion.coe_smul]
          rfl
        rw [htmul, inner_smul_left, (SymHilbert.splitHead n ℌ).inner_map_map]
        have hconj : (starRingEnd ℂ) ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) =
            ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) := by simp
        rw [hconj, ← mul_assoc]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Complex.ofReal_mul, mul_inv]
        have hne : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne'
        have hsq : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) =
            ((n + 1 : ℕ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        have hcast : (Real.sqrt (n + 1 : ℝ) : ℂ) = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast]
        field_simp [hne]
        rw [sq, hsq]
      have hterm0 : ⟪expVec f 0, φ 0⟫_ℂ =
          (((0 + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial 0) : ℂ)⁻¹)) *
            ⟪SymHilbert.symPow 0 f, φ 0⟫_ℂ := by
        simp [expVec_apply]
      have hterm_succ : ∀ n : ℕ,
          ⟪expVec f (n + 1), φ (n + 1)⟫_ℂ +
            (((n + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹)) *
              ⟪SymHilbert.symPow (n + 1) f, φ (n + 1)⟫_ℂ =
          (((n + 1 + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹)) *
            ⟪SymHilbert.symPow (n + 1) f, φ (n + 1)⟫_ℂ := fun n => by
        rw [expVec_apply, inner_smul_left]
        have hconj : (starRingEnd ℂ) ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹) =
            ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹) := by simp
        rw [hconj]
        push_cast; ring
      have htot_sum : Summable fun k : ℕ =>
          (((k + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial k) : ℂ)⁻¹)) *
            ⟪SymHilbert.symPow k f, φ k⟫_ℂ := by
        rw [← summable_nat_add_iff 1]
        refine (((summable_nat_add_iff 1).mpr hs1).add hs2).congr fun n => hterm_succ n
      rw [← Summable.sum_add_tsum_nat_add 1 htot_sum, Finset.sum_range_one]
      rw [lp.inner_eq_tsum, ← Summable.sum_add_tsum_nat_add 1 hs1, Finset.sum_range_one, h1] at h0
      rw [← hterm0]
      rw [add_assoc] at h0
      rw [← h0]
      congr 1
      rw [← Summable.tsum_add ((summable_nat_add_iff 1).mpr hs1) hs2]
      exact tsum_congr fun n => (hterm_succ n).symm
    have hpow : ∀ (f : ℌ) (k : ℕ), ⟪SymHilbert.symPow k f, φ k⟫_ℂ = 0 := fun f => by
      let a : ℕ → ℂ := fun k =>
        (((k + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial k) : ℂ)⁻¹)) *
          ⟪SymHilbert.symPow k f, φ k⟫_ℂ
      have h2k : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
        induction k with
        | zero => norm_num
        | succ m ihm =>
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          push_cast at ihm ⊢
          rw [pow_succ]
          linarith
      have ha0 : ∀ k, a k = 0 := by
        refine coeff_eq_zero_of_tsum_pow_eq_zero_aux (C := ‖φ‖) (R := 2 * ‖f‖)
          (norm_nonneg φ) (by positivity) ?_ ?_
        · intro k
          simp only [a, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hcs : ‖⟪SymHilbert.symPow k f, φ k⟫_ℂ‖ ≤ ‖f‖ ^ k * ‖φ‖ :=
            (norm_inner_le_norm _ _).trans (by
              rw [SymHilbert.norm_symPow]; exact mul_le_mul_of_nonneg_left (norm_sectorProj_apply_le k φ) (by positivity))
          calc ((k + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.factorial k))⁻¹ *
                ‖⟪SymHilbert.symPow k f, φ k⟫_ℂ‖
              ≤ (2 : ℝ) ^ k * (Real.sqrt (Nat.factorial k))⁻¹ * (‖f‖ ^ k * ‖φ‖) := by
                have := h2k k; gcongr
            _ = ‖φ‖ * (2 * ‖f‖) ^ k / Real.sqrt (Nat.factorial k) := by rw [mul_pow]; ring
        · intro t
          have h := hsum_zero ((t : ℂ) • f)
          refine (tsum_congr fun k => ?_).trans h
          rw [SymHilbert.symPow_smul, inner_smul_left]
          simp only [a, map_pow, Complex.conj_ofReal]
          ring
      intro k
      have h := ha0 k
      have hne : (((k + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.factorial k) : ℂ)⁻¹)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'))
      exact (mul_eq_zero.mp h).resolve_left hne
    have hφ0 : φ = 0 := by
      ext k
      apply (eq_of_inner_symPow_right (u := φ k) (w := 0) fun f => ?_)
      rw [inner_zero_left, ← inner_conj_symm, hpow f k, map_zero]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hφ0
    · change (WithLp.ofLp z).2 = 0
      rw [heq]
      have hsub0 : (⟨φ, hdom⟩ : (totalAnnihilate (ℌ := ℌ)).domain) = 0 := Subtype.ext hφ0
      rw [hsub0, LinearPMap.map_zero]
  let p : WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)) :=
    WithLp.toLp 2 (ψ.1, totalAnnihilate ψ)
  have hp_cl : p ∈ closure (S0 : Set (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)))) :=
    hG_le ⟨ψ.2, rfl⟩
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp hp_cl ε hε
  have hproj_all : ∀ x ∈ S0,
      (WithLp.ofLp x).1 ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, rfl⟩
      exact Submodule.subset_span ⟨f, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  have hproj_mem : (WithLp.ofLp q).1 ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) :=
    hproj_all q hq_mem
  obtain ⟨hq_dom, hq_eq⟩ := hS0_le hq_mem
  refine ⟨(WithLp.ofLp q).1, hproj_mem, ?_, ?_⟩
  · have hd : ‖p - q‖ < ε := by simpa [dist_eq_norm] using hq_dist
    have h1 : ‖ψ.1 - (WithLp.ofLp q).1‖ ≤ ‖p - q‖ := by
      have hsq : ‖p - q‖ ^ 2 =
          ‖ψ.1 - (WithLp.ofLp q).1‖ ^ 2 + ‖totalAnnihilate ψ - (WithLp.ofLp q).2‖ ^ 2 := by
        simp [p, WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (p - q), norm_nonneg (ψ.1 - (WithLp.ofLp q).1),
        sq_nonneg ‖totalAnnihilate ψ - (WithLp.ofLp q).2‖]
    linarith
  · have hd : ‖p - q‖ < ε := by simpa [dist_eq_norm] using hq_dist
    have h2 : ‖totalAnnihilate ψ - (WithLp.ofLp q).2‖ ≤ ‖p - q‖ := by
      have hsq : ‖p - q‖ ^ 2 =
          ‖ψ.1 - (WithLp.ofLp q).1‖ ^ 2 + ‖totalAnnihilate ψ - (WithLp.ofLp q).2‖ ^ 2 := by
        simp [p, WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (p - q), norm_nonneg (totalAnnihilate ψ - (WithLp.ofLp q).2),
        sq_nonneg ‖ψ.1 - (WithLp.ofLp q).1‖]
    rw [hq_eq] at h2
    linarith

end TotalAnnihilateCore

/-! ### Exact Weyl shift identities for `𝔟`, `a(h)`, `a*(h)`, and `Φ(h)` -/

section WeylShifts

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

private lemma span_expVec_le_createDomain (h : ℌ) :
    Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) ≤ createDomain h :=
  span_expVec_le_numFormDomain.trans (numFormDomain_le_createDomain h)

private lemma weylOp_preserves_span_expVec (g : ℌ) {φ : FockSpace ℌ}
    (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))) :
    weylOp g φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) := by
  induction hφ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨f, rfl⟩
    rw [weylOp_apply_expVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f + g, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma mem_annihilate_domain {h : ℌ} {ψ : FockSpace ℌ} (hψ : ψ ∈ createDomain h) :
    ψ ∈ (annihilate h).domain := hψ

private lemma mem_create_domain {h : ℌ} {ψ : FockSpace ℌ} (hψ : ψ ∈ createDomain h) :
    ψ ∈ (create h).domain := hψ

private lemma create_sub_eq (h : ℌ) {x y : FockSpace ℌ}
    (hx : x ∈ (create h).domain) (hy : y ∈ (create h).domain)
    (hxy : x - y ∈ (create h).domain) :
    create h ⟨x - y, hxy⟩ = create h ⟨x, hx⟩ - create h ⟨y, hy⟩ := by
  have hEq : (⟨x - y, hxy⟩ : (create h).domain) = ⟨x, hx⟩ - ⟨y, hy⟩ := Subtype.ext rfl
  rw [hEq, LinearPMap.map_sub]

private lemma mem_totalAnnihilate_domain {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) :
    ψ ∈ (totalAnnihilate (ℌ := ℌ)).domain := hψ

private lemma totalAnnihilate_sub_eq {x y : FockSpace ℌ}
    (hx : x ∈ (totalAnnihilate (ℌ := ℌ)).domain) (hy : y ∈ (totalAnnihilate (ℌ := ℌ)).domain)
    (hxy : x - y ∈ (totalAnnihilate (ℌ := ℌ)).domain) :
    totalAnnihilate ⟨x - y, hxy⟩ = totalAnnihilate ⟨x, hx⟩ - totalAnnihilate ⟨y, hy⟩ := by
  have hEq : (⟨x - y, hxy⟩ : (totalAnnihilate (ℌ := ℌ)).domain) = ⟨x, hx⟩ - ⟨y, hy⟩ :=
    Subtype.ext rfl
  rw [hEq, LinearPMap.map_sub]

private lemma annihilate_weylOp_span (g h : ℌ) {φ : FockSpace ℌ}
    (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))) :
    annihilate h ⟨weylOp g φ,
        mem_annihilate_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩ =
      weylOp g (annihilate h ⟨φ, mem_annihilate_domain (span_expVec_le_createDomain h hφ)⟩ +
        ⟪h, g⟫_ℂ • φ) := by
  induction hφ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨f, rfl⟩
    have hf_mem : weylOp g (expVec f) ∈ (annihilate h).domain :=
      mem_annihilate_domain (span_expVec_le_createDomain h
        (weylOp_preserves_span_expVec g (Submodule.subset_span ⟨f, rfl⟩)))
    have hEq : (⟨weylOp g (expVec f), hf_mem⟩ : (annihilate h).domain) =
        Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - ⟪g, f⟫_ℂ) •
          (⟨expVec (f + g), mem_annihilate_domain (expVec_mem_createDomain h (f + g))⟩ :
            (annihilate h).domain) :=
      Subtype.ext (weylOp_apply_expVec g f)
    have hfg : annihilate h ⟨expVec (f + g),
          mem_annihilate_domain (expVec_mem_createDomain h (f + g))⟩ =
        ⟪h, f + g⟫_ℂ • expVec (f + g) := annihilate_expVec h (f + g)
    have hf : annihilate h ⟨expVec f,
          mem_annihilate_domain (expVec_mem_createDomain h f)⟩ =
        ⟪h, f⟫_ℂ • expVec f := annihilate_expVec h f
    rw [hEq, LinearPMap.map_smul, hfg, hf, inner_add_right,
      ← add_smul ⟪h, f⟫_ℂ ⟪h, g⟫_ℂ (expVec f), map_smul, weylOp_apply_expVec,
      smul_smul, smul_smul, mul_comm]
  | zero =>
    have h0 : (⟨weylOp g 0,
        mem_annihilate_domain (span_expVec_le_createDomain h
          (weylOp_preserves_span_expVec g (Submodule.zero_mem _)))⟩ :
        (annihilate h).domain) = 0 := Subtype.ext (map_zero _)
    have h0' : (⟨(0 : FockSpace ℌ),
        mem_annihilate_domain (span_expVec_le_createDomain h (Submodule.zero_mem _))⟩ :
        (annihilate h).domain) = 0 := Subtype.ext rfl
    rw [h0, h0', LinearPMap.map_zero, smul_zero, add_zero, map_zero]
  | add a b ha_mem hb_mem ha hb =>
    have h1 : (⟨weylOp g (a + b),
          mem_annihilate_domain (span_expVec_le_createDomain h
            (weylOp_preserves_span_expVec g (Submodule.add_mem _ ha_mem hb_mem)))⟩ :
          (annihilate h).domain) =
        (⟨weylOp g a, mem_annihilate_domain (span_expVec_le_createDomain h
            (weylOp_preserves_span_expVec g ha_mem))⟩ :
          (annihilate h).domain) +
        ⟨weylOp g b, mem_annihilate_domain (span_expVec_le_createDomain h
            (weylOp_preserves_span_expVec g hb_mem))⟩ :=
      Subtype.ext (map_add _ _ _)
    have h2 : (⟨a + b, mem_annihilate_domain (span_expVec_le_createDomain h
            (Submodule.add_mem _ ha_mem hb_mem))⟩ :
          (annihilate h).domain) =
        (⟨a, mem_annihilate_domain (span_expVec_le_createDomain h ha_mem)⟩ :
          (annihilate h).domain) +
        ⟨b, mem_annihilate_domain (span_expVec_le_createDomain h hb_mem)⟩ := Subtype.ext rfl
    rw [h1, h2, LinearPMap.map_add, LinearPMap.map_add, ha, hb, smul_add, ← map_add]
    congr 1
    abel
  | smul c a ha_mem ha =>
    have h1 : (⟨weylOp g (c • a),
          mem_annihilate_domain (span_expVec_le_createDomain h
            (weylOp_preserves_span_expVec g (Submodule.smul_mem _ c ha_mem)))⟩ :
          (annihilate h).domain) =
        c • (⟨weylOp g a, mem_annihilate_domain (span_expVec_le_createDomain h
            (weylOp_preserves_span_expVec g ha_mem))⟩ :
          (annihilate h).domain) :=
      Subtype.ext (map_smul _ _ _)
    have h2 : (⟨c • a, mem_annihilate_domain (span_expVec_le_createDomain h
            (Submodule.smul_mem _ c ha_mem))⟩ :
          (annihilate h).domain) =
        c • (⟨a, mem_annihilate_domain (span_expVec_le_createDomain h ha_mem)⟩ :
          (annihilate h).domain) := Subtype.ext rfl
    rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul, ha, smul_comm ⟪h, g⟫_ℂ c a, ← smul_add,
      map_smul]

private lemma create_weylOp_span (g h : ℌ) {φ : FockSpace ℌ}
    (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))) :
    create h ⟨weylOp g φ,
        mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩ =
      weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ +
        ⟪g, h⟫_ℂ • φ) := by
  have hinner : ∀ u ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))),
      ⟪u, create h ⟨weylOp g φ,
        mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩⟫_ℂ =
      ⟪u, weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ +
        ⟪g, h⟫_ℂ • φ)⟫_ℂ := by
    intro u hu
    have hadj1 : ⟪create h ⟨weylOp g φ,
          mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩, u⟫_ℂ =
        ⟪weylOp g φ, annihilate h ⟨u, mem_annihilate_domain (span_expVec_le_createDomain h hu)⟩⟫_ℂ :=
      inner_create_eq_inner_annihilate h
        ⟨weylOp g φ, span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ)⟩
        ⟨u, span_expVec_le_createDomain h hu⟩
    rw [← inner_conj_symm, hadj1, inner_conj_symm]
    have hstep := annihilate_weylOp_span (-g) h hu
    have hwg : annihilate h ⟨weylOp (-g) u,
          mem_annihilate_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hu))⟩ =
        weylOp (-g) (annihilate h ⟨u, mem_annihilate_domain (span_expVec_le_createDomain h hu)⟩ -
          ⟪h, g⟫_ℂ • u) := by
      simpa only [inner_neg_right, neg_smul, ← sub_eq_add_neg] using hstep
    have hrearr : weylOp (-g) (annihilate h ⟨u, mem_annihilate_domain (span_expVec_le_createDomain h hu)⟩) =
        annihilate h ⟨weylOp (-g) u,
          mem_annihilate_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hu))⟩ +
        ⟪h, g⟫_ℂ • weylOp (-g) u := by
      rw [hwg, map_sub, map_smul, sub_add_cancel]
    have hwg_inner : ⟪annihilate h ⟨u, mem_annihilate_domain (span_expVec_le_createDomain h hu)⟩,
          weylOp g φ⟫_ℂ =
        ⟪weylOp (-g) (annihilate h ⟨u, mem_annihilate_domain (span_expVec_le_createDomain h hu)⟩),
          φ⟫_ℂ := by
      rw [← (weylOp g).inner_map_map (weylOp (-g) _), ← weylOp_symm g,
        LinearIsometryEquiv.apply_symm_apply]
    have hwg_rhs : ⟪u, weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ +
          ⟪g, h⟫_ℂ • φ)⟫_ℂ =
        ⟪weylOp (-g) u, create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ +
          ⟪g, h⟫_ℂ • φ⟫_ℂ := by
      rw [← (weylOp g).inner_map_map (weylOp (-g) u) _, ← weylOp_symm g,
        LinearIsometryEquiv.apply_symm_apply]
    have hadj2 : ⟪create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩, weylOp (-g) u⟫_ℂ =
        ⟪φ, annihilate h ⟨weylOp (-g) u,
          mem_annihilate_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hu))⟩⟫_ℂ :=
      inner_create_eq_inner_annihilate h
        ⟨φ, span_expVec_le_createDomain h hφ⟩
        ⟨weylOp (-g) u, span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hu)⟩
    rw [hwg_rhs, hwg_inner, hrearr, inner_add_left, inner_smul_left, inner_conj_symm,
      ← inner_conj_symm (annihilate h _) φ, ← hadj2, inner_conj_symm,
      inner_add_right, inner_smul_right]
  have hclm :
      innerSL ℂ (create h ⟨weylOp g φ,
          mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩) =
      innerSL ℂ (weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ +
          ⟪g, h⟫_ℂ • φ)) := by
    refine ext_expVec fun f => ?_
    apply (starRingEnd ℂ).injective
    simp only [innerSL_apply_apply, inner_conj_symm]
    exact hinner (expVec f) (Submodule.subset_span ⟨f, rfl⟩)
  have hdiff := congrArg (fun k => k (create h ⟨weylOp g φ,
      mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩ -
    weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ + ⟪g, h⟫_ℂ • φ))) hclm
  simp only [innerSL_apply_apply] at hdiff
  have h0 : ⟪create h ⟨weylOp g φ,
      mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩ -
    weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ + ⟪g, h⟫_ℂ • φ),
    create h ⟨weylOp g φ,
      mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec g hφ))⟩ -
    weylOp g (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ)⟩ + ⟪g, h⟫_ℂ • φ)⟫_ℂ = 0 := by
    rw [inner_sub_left, hdiff, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma annihilateSector_weylOp_eq (g h : ℌ) (ψ : createDomain h) (n : ℕ) :
    annihilateSector n h (weylOp g ψ.1 (n + 1)) =
      weylOp g (annihilate h ψ + ⟪h, g⟫_ℂ • ψ.1) n := by
  let χ : FockSpace ℌ := weylOp g (annihilate h ψ + ⟪h, g⟫_ℂ • ψ.1)
  refine ext_inner_left ℂ fun u => ?_
  have hε : ∀ ε > 0, ‖⟪u, annihilateSector n h (weylOp g ψ.1 (n + 1))⟫_ℂ - ⟪u, χ n⟫_ℂ‖ < ε := by
    intro ε hε
    let C : ℝ := ‖ψ.1‖ + ‖h‖ * ‖ψ.1‖ + ‖annihilate h ψ‖ + ‖⟪h, g⟫_ℂ‖ * ‖ψ.1‖ + 1
    have hC : 0 < C := by positivity
    obtain ⟨φ, hφ_mem, hφ1, hφ2⟩ :=
      dense_expVec_graphTotalAnnihilate ⟨sectorIncl n u,
        finiteParticle_le_numFormDomain (sectorIncl_mem_finiteParticle n u)⟩
        (ε / (2 * C)) (div_pos hε (by positivity))
    have hu_num : sectorIncl n u ∈ numFormDomain ℌ :=
      finiteParticle_le_numFormDomain (sectorIncl_mem_finiteParticle n u)
    have hφ_num : φ ∈ numFormDomain ℌ := span_expVec_le_numFormDomain hφ_mem
    have hsub_num : sectorIncl n u - φ ∈ numFormDomain ℌ :=
      (numFormDomain ℌ).sub_mem hu_num hφ_num
    have hEq_φ : ⟪create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ_mem)⟩,
          weylOp g ψ.1⟫_ℂ =
        ⟪φ, χ⟫_ℂ := by
      have h1 : ⟪create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ_mem)⟩,
            weylOp g ψ.1⟫_ℂ =
          ⟪weylOp (-g) (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ_mem)⟩),
            ψ.1⟫_ℂ := by
        rw [← (weylOp g).inner_map_map (weylOp (-g) _), ← weylOp_symm g,
          LinearIsometryEquiv.apply_symm_apply]
      have h2 : weylOp (-g) (create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ_mem)⟩) =
          create h ⟨weylOp (-g) φ,
            mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hφ_mem))⟩ +
          ⟪g, h⟫_ℂ • weylOp (-g) φ := by
        have hc := create_weylOp_span (-g) h hφ_mem
        rw [inner_neg_left, neg_smul, ← sub_eq_add_neg, map_sub, map_smul] at hc
        exact eq_add_of_sub_eq hc.symm
      have hadj : ⟪create h ⟨weylOp (-g) φ,
            mem_create_domain (span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hφ_mem))⟩,
            ψ.1⟫_ℂ =
          ⟪weylOp (-g) φ, annihilate h ψ⟫_ℂ :=
        inner_create_eq_inner_annihilate h
          ⟨weylOp (-g) φ, span_expVec_le_createDomain h (weylOp_preserves_span_expVec (-g) hφ_mem)⟩
          ψ
      rw [h1, h2, inner_add_left, inner_smul_left, inner_conj_symm, hadj,
        ← inner_smul_right, ← inner_add_right]
      rw [← (weylOp g).inner_map_map (weylOp (-g) _), ← weylOp_symm g,
        LinearIsometryEquiv.apply_symm_apply]
    have hLHS : ⟪u, annihilateSector n h (weylOp g ψ.1 (n + 1))⟫_ℂ =
        ⟪create h ⟨sectorIncl n u, mem_create_domain (finiteParticle_le_createDomain h
            (sectorIncl_mem_finiteParticle n u))⟩, weylOp g ψ.1⟫_ℂ := by
      rw [← inner_createSector_left, ← inner_sectorIncl_left (n + 1)]
      congr 1
      refine lp.ext (funext fun m => ?_)
      cases m with
      | zero =>
        rw [sectorIncl_apply_ne (Nat.succ_ne_zero n).symm]
        rfl
      | succ k =>
        change sectorIncl (n + 1) (createSector n h u) (k + 1) =
          createSector k h (sectorIncl n u k)
        by_cases hk : k = n
        · subst hk; simp
        · have hk' : k + 1 ≠ n + 1 := by omega
          simp [sectorIncl_apply_ne hk, sectorIncl_apply_ne hk']
    have hRHS : ⟪u, χ n⟫_ℂ = ⟪sectorIncl n u, χ⟫_ℂ := (inner_sectorIncl_left n u χ).symm
    rw [hLHS, hRHS]
    have hdiff_eq :
        ⟪create h ⟨sectorIncl n u, mem_create_domain (finiteParticle_le_createDomain h
            (sectorIncl_mem_finiteParticle n u))⟩, weylOp g ψ.1⟫_ℂ -
        ⟪sectorIncl n u, χ⟫_ℂ =
        ⟪create h ⟨sectorIncl n u - φ, mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩,
          weylOp g ψ.1⟫_ℂ -
        ⟪sectorIncl n u - φ, χ⟫_ℂ := by
      have hsub : create h ⟨sectorIncl n u - φ,
            mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩ =
          create h ⟨sectorIncl n u, mem_create_domain (finiteParticle_le_createDomain h
            (sectorIncl_mem_finiteParticle n u))⟩ -
          create h ⟨φ, mem_create_domain (span_expVec_le_createDomain h hφ_mem)⟩ :=
        create_sub_eq h
          (mem_create_domain (finiteParticle_le_createDomain h (sectorIncl_mem_finiteParticle n u)))
          (mem_create_domain (span_expVec_le_createDomain h hφ_mem))
          (mem_create_domain (numFormDomain_le_createDomain h hsub_num))
      rw [hsub, inner_sub_left, inner_sub_left, hEq_φ]
      ring
    rw [hdiff_eq]
    have hcr_bd : ‖create h ⟨sectorIncl n u - φ,
          mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩‖ ≤
        ‖h‖ * ‖totalAnnihilate ⟨sectorIncl n u, hu_num⟩ -
          totalAnnihilate ⟨φ, hφ_num⟩‖ +
        ‖h‖ * ‖sectorIncl n u - φ‖ := by
      have hb : ‖create h ⟨sectorIncl n u - φ,
            mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩‖ ≤
          ‖h‖ * ‖totalAnnihilate ⟨sectorIncl n u - φ, hsub_num⟩‖ +
          ‖h‖ * ‖sectorIncl n u - φ‖ :=
        norm_create_le_totalAnnihilate h ⟨sectorIncl n u - φ, hsub_num⟩
      have htsub : totalAnnihilate ⟨sectorIncl n u - φ, hsub_num⟩ =
          totalAnnihilate ⟨sectorIncl n u, hu_num⟩ - totalAnnihilate ⟨φ, hφ_num⟩ :=
        totalAnnihilate_sub_eq hu_num hφ_num hsub_num
      rw [htsub] at hb
      exact hb
    have hχ_norm : ‖χ‖ ≤ ‖annihilate h ψ‖ + ‖⟪h, g⟫_ℂ‖ * ‖ψ.1‖ := by
      rw [show ‖χ‖ = ‖annihilate h ψ + ⟪h, g⟫_ℂ • ψ.1‖ from (weylOp g).norm_map _]
      exact (norm_add_le _ _).trans (by rw [norm_smul])
    have hterm1 : ‖⟪create h ⟨sectorIncl n u - φ,
          mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩,
        weylOp g ψ.1⟫_ℂ‖ ≤ (‖h‖ * (ε / (2 * C)) + ‖h‖ * (ε / (2 * C))) * ‖ψ.1‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(weylOp g).norm_map]
      have hle : ‖h‖ * ‖totalAnnihilate ⟨sectorIncl n u, hu_num⟩ -
            totalAnnihilate ⟨φ, hφ_num⟩‖ +
          ‖h‖ * ‖sectorIncl n u - φ‖ ≤ ‖h‖ * (ε / (2 * C)) + ‖h‖ * (ε / (2 * C)) :=
        add_le_add (mul_le_mul_of_nonneg_left hφ2.le (norm_nonneg h))
          (mul_le_mul_of_nonneg_left hφ1.le (norm_nonneg h))
      exact mul_le_mul_of_nonneg_right (hcr_bd.trans hle) (norm_nonneg ψ.1)
    have hterm2 : ‖⟪sectorIncl n u - φ, χ⟫_ℂ‖ ≤ (ε / (2 * C)) * ‖χ‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hφ1.le (norm_nonneg χ))
    calc ‖⟪create h ⟨sectorIncl n u - φ,
            mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩,
          weylOp g ψ.1⟫_ℂ - ⟪sectorIncl n u - φ, χ⟫_ℂ‖
        ≤ ‖⟪create h ⟨sectorIncl n u - φ,
            mem_create_domain (numFormDomain_le_createDomain h hsub_num)⟩,
          weylOp g ψ.1⟫_ℂ‖ + ‖⟪sectorIncl n u - φ, χ⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ (‖h‖ * (ε / (2 * C)) + ‖h‖ * (ε / (2 * C))) * ‖ψ.1‖ + (ε / (2 * C)) * ‖χ‖ :=
          add_le_add hterm1 hterm2
      _ ≤ (ε / (2 * C)) * (2 * ‖h‖ * ‖ψ.1‖ + (‖annihilate h ψ‖ + ‖⟪h, g⟫_ℂ‖ * ‖ψ.1‖)) := by
          have h1 : (ε / (2 * C)) * ‖χ‖ ≤
              (ε / (2 * C)) * (‖annihilate h ψ‖ + ‖⟪h, g⟫_ℂ‖ * ‖ψ.1‖) :=
            mul_le_mul_of_nonneg_left hχ_norm (by positivity)
          linarith
      _ < (ε / (2 * C)) * (2 * C) := by
          refine mul_lt_mul_of_pos_left ?_ (div_pos hε (by positivity))
          have h01 : 0 ≤ ‖ψ.1‖ := norm_nonneg ψ.1
          have h02 : 0 ≤ ‖annihilate h ψ‖ := norm_nonneg _
          have h03 : 0 ≤ ‖⟪h, g⟫_ℂ‖ * ‖ψ.1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [C]
          linarith
      _ = ε := by field_simp [hC.ne']
  have hnorm0 : ‖⟪u, annihilateSector n h (weylOp g ψ.1 (n + 1))⟫_ℂ - ⟪u, χ n⟫_ℂ‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε_pos => by rw [zero_add]; exact (hε ε hε_pos).le
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- `W(g)` preserves `createDomain h` for all `g, h : ℌ`. -/
theorem weylOp_mem_createDomain (g h : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ createDomain h) :
    weylOp g ψ ∈ createDomain h := by
  rw [mem_createDomain_iff]
  have hEq : (fun n : ℕ => annihilateSector n h (weylOp g ψ (n + 1))) =
      ⇑(weylOp g (annihilate h ⟨ψ, hψ⟩ + ⟪h, g⟫_ℂ • ψ)) :=
    funext fun n => annihilateSector_weylOp_eq g h ⟨ψ, hψ⟩ n
  rw [hEq]
  exact lp.memℓp _

/-- Exact annihilation shift identity on `createDomain h`:
`a(h) (W(g) ψ) = W(g) (a(h) ψ + ⟪h, g⟫_ℂ • ψ)`. -/
theorem annihilate_weylOp (g h : ℌ) (ψ : createDomain h) :
    annihilate h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ =
      weylOp g (annihilate h ψ + ⟪h, g⟫_ℂ • ψ.1) :=
  lp.ext (funext fun n => annihilateSector_weylOp_eq g h ψ n)

/-- Exact creation shift identity on `createDomain h`:
`a*(h) (W(g) ψ) = W(g) (a*(h) ψ + ⟪g, h⟫_ℂ • ψ)`. -/
theorem create_weylOp (g h : ℌ) (ψ : createDomain h) :
    create h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ =
      weylOp g (create h ψ + ⟪g, h⟫_ℂ • ψ.1) := by
  have hclm :
      innerSL ℂ (create h ⟨weylOp g ψ.1, mem_create_domain (weylOp_mem_createDomain g h ψ.2)⟩) =
      innerSL ℂ (weylOp g (create h ψ + ⟪g, h⟫_ℂ • ψ.1)) := by
    refine ext_expVec fun f => ?_
    apply (starRingEnd ℂ).injective
    simp only [innerSL_apply_apply, inner_conj_symm]
    have hadj1 : ⟪create h ⟨weylOp g ψ.1, mem_create_domain (weylOp_mem_createDomain g h ψ.2)⟩,
          expVec f⟫_ℂ =
        ⟪weylOp g ψ.1, annihilate h ⟨expVec f, mem_annihilate_domain (expVec_mem_createDomain h f)⟩⟫_ℂ :=
      inner_create_eq_inner_annihilate h
        ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩
        ⟨expVec f, expVec_mem_createDomain h f⟩
    rw [← inner_conj_symm, hadj1, inner_conj_symm]
    have ha := annihilate_weylOp (-g) h ⟨expVec f, expVec_mem_createDomain h f⟩
    rw [inner_neg_right, neg_smul, ← sub_eq_add_neg, map_sub, map_smul] at ha
    have hrearr : weylOp (-g) (annihilate h ⟨expVec f, mem_annihilate_domain (expVec_mem_createDomain h f)⟩) =
        annihilate h ⟨weylOp (-g) (expVec f),
          mem_annihilate_domain (weylOp_mem_createDomain (-g) h (expVec_mem_createDomain h f))⟩ +
        ⟪h, g⟫_ℂ • weylOp (-g) (expVec f) := eq_add_of_sub_eq ha.symm
    have hwg : ⟪annihilate h ⟨expVec f, mem_annihilate_domain (expVec_mem_createDomain h f)⟩,
          weylOp g ψ.1⟫_ℂ =
        ⟪weylOp (-g) (annihilate h ⟨expVec f, mem_annihilate_domain (expVec_mem_createDomain h f)⟩),
          ψ.1⟫_ℂ := by
      rw [← (weylOp g).inner_map_map (weylOp (-g) _), ← weylOp_symm g,
        LinearIsometryEquiv.apply_symm_apply]
    have hwg_rhs : ⟪expVec f, weylOp g (create h ψ + ⟪g, h⟫_ℂ • ψ.1)⟫_ℂ =
        ⟪weylOp (-g) (expVec f), create h ψ + ⟪g, h⟫_ℂ • ψ.1⟫_ℂ := by
      rw [← (weylOp g).inner_map_map (weylOp (-g) (expVec f)) _, ← weylOp_symm g,
        LinearIsometryEquiv.apply_symm_apply]
    have hadj2 : ⟪create h ψ, weylOp (-g) (expVec f)⟫_ℂ =
        ⟪ψ.1, annihilate h ⟨weylOp (-g) (expVec f),
          mem_annihilate_domain (weylOp_mem_createDomain (-g) h (expVec_mem_createDomain h f))⟩⟫_ℂ :=
      inner_create_eq_inner_annihilate h ψ
        ⟨weylOp (-g) (expVec f), weylOp_mem_createDomain (-g) h (expVec_mem_createDomain h f)⟩
    rw [hwg_rhs, hwg, hrearr, inner_add_left, inner_smul_left, inner_conj_symm,
      ← inner_conj_symm (annihilate h _) ψ.1, ← hadj2, inner_conj_symm,
      inner_add_right, inner_smul_right]
  have hdiff := congrArg (fun k => k (create h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ -
      weylOp g (create h ψ + ⟪g, h⟫_ℂ • ψ.1))) hclm
  simp only [innerSL_apply_apply] at hdiff
  have h0 : ⟪create h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ -
      weylOp g (create h ψ + ⟪g, h⟫_ℂ • ψ.1),
      create h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ -
      weylOp g (create h ψ + ⟪g, h⟫_ℂ • ψ.1)⟫_ℂ = 0 := by
    rw [inner_sub_left, hdiff, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Exact field-operator shift identity on `createDomain h`:
`Φ(h) (W(g) ψ) = W(g) (Φ(h) ψ + (2 * Re ⟪h, g⟫) • ψ)`. -/
theorem fieldOp_weylOp (g h : ℌ) (ψ : createDomain h) :
    fieldOp h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ =
      weylOp g (fieldOp h ψ + ((2 * (⟪h, g⟫_ℂ).re : ℝ) : ℂ) • ψ.1) := by
  change create h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ +
      annihilate h ⟨weylOp g ψ.1, weylOp_mem_createDomain g h ψ.2⟩ =
    weylOp g (create h ψ + annihilate h ψ + ((2 * (⟪h, g⟫_ℂ).re : ℝ) : ℂ) • ψ.1)
  rw [create_weylOp, annihilate_weylOp, ← map_add]
  congr 1
  have hre : ⟪g, h⟫_ℂ + ⟪h, g⟫_ℂ = ((2 * (⟪h, g⟫_ℂ).re : ℝ) : ℂ) := by
    rw [← inner_conj_symm g h, add_comm, Complex.add_conj]
  calc create h ψ + ⟪g, h⟫_ℂ • ψ.1 + (annihilate h ψ + ⟪h, g⟫_ℂ • ψ.1)
      = create h ψ + annihilate h ψ + (⟪g, h⟫_ℂ + ⟪h, g⟫_ℂ) • ψ.1 := by
        rw [add_smul]; abel
    _ = create h ψ + annihilate h ψ + ((2 * (⟪h, g⟫_ℂ).re : ℝ) : ℂ) • ψ.1 := by rw [hre]

private lemma tmulHilbert_add_left (a b : ℌ) (v : FockSpace ℌ) :
    tmulHilbert (a + b) v = tmulHilbert a v + tmulHilbert b v := by
  change ((a + b) ⊗ₜ[ℂ] v : HilbertTensor ℌ (FockSpace ℌ)) = _
  rw [TensorProduct.add_tmul, Completion.coe_add]
  rfl

private lemma tmulHilbert_add_right (a : ℌ) (u v : FockSpace ℌ) :
    tmulHilbert a (u + v) = tmulHilbert a u + tmulHilbert a v := by
  change (a ⊗ₜ[ℂ] (u + v) : HilbertTensor ℌ (FockSpace ℌ)) = _
  rw [TensorProduct.tmul_add, Completion.coe_add]
  rfl

private lemma tmulHilbert_sub_right (a : ℌ) (u v : FockSpace ℌ) :
    tmulHilbert a (u - v) = tmulHilbert a u - tmulHilbert a v := by
  change (a ⊗ₜ[ℂ] (u - v) : HilbertTensor ℌ (FockSpace ℌ)) = _
  rw [TensorProduct.tmul_sub, Completion.coe_sub]
  rfl

private lemma tmulHilbert_smul_right (a : ℌ) (c : ℂ) (v : FockSpace ℌ) :
    tmulHilbert a (c • v) = c • tmulHilbert a v := by
  change (a ⊗ₜ[ℂ] (c • v) : HilbertTensor ℌ (FockSpace ℌ)) = _
  rw [TensorProduct.tmul_smul, Completion.coe_smul]
  rfl

private lemma tmulHilbert_zero_right (a : ℌ) :
    tmulHilbert a (0 : FockSpace ℌ) = 0 := by
  change (a ⊗ₜ[ℂ] (0 : FockSpace ℌ) : HilbertTensor ℌ (FockSpace ℌ)) = 0
  rw [TensorProduct.tmul_zero, Completion.coe_zero]

private lemma totalAnnihilate_weylOp_span (g : ℌ) {φ : FockSpace ℌ}
    (hφ : φ ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))) :
    totalAnnihilate ⟨weylOp g φ, mem_totalAnnihilate_domain
        (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ))⟩ =
      HilbertTensor.lTensor ℌ (weylOp g).toLinearIsometry.toContinuousLinearMap
        (totalAnnihilate ⟨φ, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain hφ)⟩ +
          tmulHilbert g φ) := by
  let L : HilbertTensor ℌ (FockSpace ℌ) →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
    HilbertTensor.lTensor ℌ (weylOp g).toLinearIsometry.toContinuousLinearMap
  change totalAnnihilate _ = L _
  induction hφ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨f, rfl⟩
    have hEq : (⟨weylOp g (expVec f), mem_totalAnnihilate_domain
          (span_expVec_le_numFormDomain
            (weylOp_preserves_span_expVec g (Submodule.subset_span ⟨f, rfl⟩)))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) =
        Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - ⟪g, f⟫_ℂ) •
          (⟨expVec (f + g), mem_totalAnnihilate_domain (expVec_mem_numFormDomain (f + g))⟩ :
            (totalAnnihilate (ℌ := ℌ)).domain) :=
      Subtype.ext (weylOp_apply_expVec g f)
    have hfg : totalAnnihilate ⟨expVec (f + g),
          mem_totalAnnihilate_domain (expVec_mem_numFormDomain (f + g))⟩ =
        tmulHilbert (f + g) (expVec (f + g)) := totalAnnihilate_expVec (f + g)
    have hf : totalAnnihilate ⟨expVec f,
          mem_totalAnnihilate_domain (expVec_mem_numFormDomain f)⟩ =
        tmulHilbert f (expVec f) := totalAnnihilate_expVec f
    rw [hEq, LinearPMap.map_smul, hfg, hf, tmulHilbert_add_left, smul_add, map_add,
      HilbertTensor.lTensor_tmulHilbert, HilbertTensor.lTensor_tmulHilbert]
    simp only [LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, weylOp_apply_expVec, tmulHilbert_smul_right]
  | zero =>
    have h0 : (⟨weylOp g 0, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
        (weylOp_preserves_span_expVec g (Submodule.zero_mem _)))⟩ :
        (totalAnnihilate (ℌ := ℌ)).domain) = 0 := Subtype.ext (map_zero _)
    have h0' : (⟨(0 : FockSpace ℌ), mem_totalAnnihilate_domain
        (span_expVec_le_numFormDomain (Submodule.zero_mem _))⟩ :
        (totalAnnihilate (ℌ := ℌ)).domain) = 0 := Subtype.ext rfl
    rw [h0, h0', LinearPMap.map_zero, tmulHilbert_zero_right, add_zero, map_zero]
  | add a b ha_mem hb_mem ha hb =>
    have h1 : (⟨weylOp g (a + b), mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (weylOp_preserves_span_expVec g (Submodule.add_mem _ ha_mem hb_mem)))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) =
        (⟨weylOp g a, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (weylOp_preserves_span_expVec g ha_mem))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) +
        ⟨weylOp g b, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (weylOp_preserves_span_expVec g hb_mem))⟩ :=
      Subtype.ext (map_add _ _ _)
    have h2 : (⟨a + b, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (Submodule.add_mem _ ha_mem hb_mem))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) =
        (⟨a, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain ha_mem)⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) +
        ⟨b, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain hb_mem)⟩ := Subtype.ext rfl
    rw [h1, h2, LinearPMap.map_add, LinearPMap.map_add, ha, hb, tmulHilbert_add_right, ← map_add]
    congr 1; abel
  | smul c a ha_mem ha =>
    have h1 : (⟨weylOp g (c • a), mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (weylOp_preserves_span_expVec g (Submodule.smul_mem _ c ha_mem)))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) =
        c • (⟨weylOp g a, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (weylOp_preserves_span_expVec g ha_mem))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) :=
      Subtype.ext (map_smul _ _ _)
    have h2 : (⟨c • a, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain
          (Submodule.smul_mem _ c ha_mem))⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) =
        c • (⟨a, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain ha_mem)⟩ :
          (totalAnnihilate (ℌ := ℌ)).domain) := Subtype.ext rfl
    rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul, ha, tmulHilbert_smul_right,
      ← smul_add, map_smul]

/-- `W(g)` preserves `numFormDomain ℌ` and shifts the total annihilation operator:
`𝔟 (W(g) ψ) = (1 ⊗̂ W(g)) (𝔟 ψ + g ⊗̂ ψ)`. -/
theorem weylOp_mem_numFormDomain_and_totalAnnihilate (g : ℌ) (ψ : numFormDomain ℌ) :
    ∃ hmem : weylOp g ψ.1 ∈ numFormDomain ℌ,
      totalAnnihilate ⟨weylOp g ψ.1, hmem⟩ =
        HilbertTensor.lTensor ℌ (weylOp g).toLinearIsometry.toContinuousLinearMap
          (totalAnnihilate ψ + tmulHilbert g ψ.1) := by
  let L : HilbertTensor ℌ (FockSpace ℌ) →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
    HilbertTensor.lTensor ℌ (weylOp g).toLinearIsometry.toContinuousLinearMap
  have htarget : WithLp.toLp 2 (weylOp g ψ.1, L (totalAnnihilate ψ + tmulHilbert g ψ.1)) ∈
      (graphTotalAnnihilate ℌ : Set _) := by
    rw [← (isClosed_graphTotalAnnihilate (ℌ := ℌ)).closure_eq]
    rw [Metric.mem_closure_iff]
    intro ε hε
    let C : ℝ := ‖g‖ + 2
    have hC : 0 < C := by positivity
    obtain ⟨φ, hφ_mem, hφ1, hφ2⟩ :=
      dense_expVec_graphTotalAnnihilate ψ (ε / (2 * C)) (div_pos hε (by positivity))
    have hspan_eq : totalAnnihilate ⟨weylOp g φ, mem_totalAnnihilate_domain
          (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ_mem))⟩ =
        L (totalAnnihilate ⟨φ, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain hφ_mem)⟩ +
          tmulHilbert g φ) := totalAnnihilate_weylOp_span g hφ_mem
    refine ⟨WithLp.toLp 2 (weylOp g φ, totalAnnihilate ⟨weylOp g φ,
        mem_totalAnnihilate_domain
          (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ_mem))⟩),
      ⟨mem_totalAnnihilate_domain
        (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ_mem)), rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hnormL : ‖L‖ ≤ 1 := by
      refine (HilbertTensor.norm_mapCLM_le _ _).trans ?_
      calc ‖ContinuousLinearMap.id ℂ ℌ‖ * ‖(weylOp g).toLinearIsometry.toContinuousLinearMap‖
          ≤ 1 * 1 := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · exact (weylOp g).toLinearIsometry.norm_toContinuousLinearMap_le
        _ = 1 := one_mul 1
    have hd1 : ‖weylOp g ψ.1 - weylOp g φ‖ < ε / (2 * C) := by
      rw [← map_sub, (weylOp g).norm_map]; exact hφ1
    have hd2 : ‖L (totalAnnihilate ψ + tmulHilbert g ψ.1) -
        totalAnnihilate ⟨weylOp g φ, mem_totalAnnihilate_domain
          (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ_mem))⟩‖ ≤
        (1 + ‖g‖) * (ε / (2 * C)) := by
      rw [hspan_eq, ← map_sub]
      refine (ContinuousLinearMap.le_opNorm L _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) hnormL).trans ?_
      have hsub_eq : totalAnnihilate ψ + tmulHilbert g ψ.1 -
          (totalAnnihilate ⟨φ, mem_totalAnnihilate_domain (span_expVec_le_numFormDomain hφ_mem)⟩ +
            tmulHilbert g φ) =
          (totalAnnihilate ψ - totalAnnihilate ⟨φ, span_expVec_le_numFormDomain hφ_mem⟩) +
          tmulHilbert g (ψ.1 - φ) := by
        rw [tmulHilbert_sub_right]; abel
      rw [hsub_eq]
      calc ‖(totalAnnihilate ψ - totalAnnihilate ⟨φ, span_expVec_le_numFormDomain hφ_mem⟩) +
              tmulHilbert g (ψ.1 - φ)‖
          ≤ ‖totalAnnihilate ψ - totalAnnihilate ⟨φ, span_expVec_le_numFormDomain hφ_mem⟩‖ +
            ‖tmulHilbert g (ψ.1 - φ)‖ := norm_add_le _ _
        _ = ‖totalAnnihilate ψ - totalAnnihilate ⟨φ, span_expVec_le_numFormDomain hφ_mem⟩‖ +
            ‖g‖ * ‖ψ.1 - φ‖ := by rw [norm_tmulHilbert]
        _ ≤ ε / (2 * C) + ‖g‖ * (ε / (2 * C)) := by gcongr
        _ = (1 + ‖g‖) * (ε / (2 * C)) := by ring
    have hprod_le : ∀ (a₁ b₁ : FockSpace ℌ) (a₂ b₂ : HilbertTensor ℌ (FockSpace ℌ)),
        ‖WithLp.toLp 2 (a₁, a₂) - WithLp.toLp 2 (b₁, b₂)‖ ≤ ‖a₁ - b₁‖ + ‖a₂ - b₂‖ := by
      intro a₁ b₁ a₂ b₂
      have hsq : ‖WithLp.toLp 2 (a₁, a₂) - WithLp.toLp 2 (b₁, b₂)‖ ^ 2 =
          ‖a₁ - b₁‖ ^ 2 + ‖a₂ - b₂‖ ^ 2 := by
        simp [WithLp.prod_norm_sq_eq_of_L2]
      have hprod : 0 ≤ ‖a₁ - b₁‖ * ‖a₂ - b₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (WithLp.toLp 2 (a₁, a₂) - WithLp.toLp 2 (b₁, b₂)),
        norm_nonneg (a₁ - b₁), norm_nonneg (a₂ - b₂)]
    have htot := hprod_le (weylOp g ψ.1) (weylOp g φ)
      (L (totalAnnihilate ψ + tmulHilbert g ψ.1))
      (totalAnnihilate ⟨weylOp g φ, mem_totalAnnihilate_domain
        (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ_mem))⟩)
    calc ‖WithLp.toLp 2 (weylOp g ψ.1, L (totalAnnihilate ψ + tmulHilbert g ψ.1)) -
          WithLp.toLp 2 (weylOp g φ, totalAnnihilate ⟨weylOp g φ,
            mem_totalAnnihilate_domain
              (span_expVec_le_numFormDomain (weylOp_preserves_span_expVec g hφ_mem))⟩)‖
        ≤ ε / (2 * C) + (1 + ‖g‖) * (ε / (2 * C)) := by linarith
      _ = (ε / (2 * C)) * C := by dsimp only [C]; ring
      _ < (ε / (2 * C)) * (2 * C) := by
          refine mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε := by field_simp [hC.ne']
  obtain ⟨hmem, heq⟩ := htarget
  exact ⟨hmem, heq.symm⟩

theorem weylOp_mem_numFormDomain (g : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ numFormDomain ℌ) :
    weylOp g ψ ∈ numFormDomain ℌ :=
  (weylOp_mem_numFormDomain_and_totalAnnihilate g ⟨ψ, hψ⟩).1

theorem totalAnnihilate_weylOp (g : ℌ) (ψ : numFormDomain ℌ) :
    totalAnnihilate ⟨weylOp g ψ.1, weylOp_mem_numFormDomain g ψ.2⟩ =
      HilbertTensor.lTensor ℌ (weylOp g).toLinearIsometry.toContinuousLinearMap
        (totalAnnihilate ψ + tmulHilbert g ψ.1) :=
  (weylOp_mem_numFormDomain_and_totalAnnihilate g ψ).2

end WeylShifts

/-! ### Antiunitary involutions (conjugations) on Hilbert spaces -/

section Conjugation

/-- An antiunitary involution (conjugation) `J : ℌ ≃ₗᵢ⋆[ℂ] ℌ` with `J² = 1`. -/
structure Conjugation (ℌ : Type*) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] where
  toEquiv : ℌ ≃ₗᵢ⋆[ℂ] ℌ
  involutive : ∀ x, toEquiv (toEquiv x) = x

namespace Conjugation

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

@[simp]
lemma apply_apply (J : Conjugation ℌ) (x : ℌ) : J.toEquiv (J.toEquiv x) = x :=
  J.involutive x

@[simp]
lemma symm_eq (J : Conjugation ℌ) : J.toEquiv.symm = J.toEquiv := by
  ext x
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (J.involutive x).symm

@[simp]
lemma norm_map (J : Conjugation ℌ) (x : ℌ) : ‖J.toEquiv x‖ = ‖x‖ :=
  J.toEquiv.norm_map x

lemma inner_map_map (J : Conjugation ℌ) (x y : ℌ) :
    ⟪J.toEquiv x, J.toEquiv y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hre : (⟪J.toEquiv x, J.toEquiv y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
    have h1 := norm_add_sq (𝕜 := ℂ) (J.toEquiv x) (J.toEquiv y)
    have h2 := norm_add_sq (𝕜 := ℂ) x y
    rw [← map_add, J.toEquiv.norm_map, J.toEquiv.norm_map, J.toEquiv.norm_map] at h1
    simp only [RCLike.re_to_complex] at h1 h2
    linarith
  have him : (⟪J.toEquiv x, J.toEquiv y⟫_ℂ).im = -(⟪x, y⟫_ℂ).im := by
    have h1 := norm_add_sq (𝕜 := ℂ) (J.toEquiv x) (J.toEquiv (Complex.I • y))
    have h2 := norm_add_sq (𝕜 := ℂ) x (Complex.I • y)
    rw [← map_add, J.toEquiv.norm_map, J.toEquiv.norm_map, J.toEquiv.norm_map] at h1
    rw [map_smulₛₗ, Complex.conj_I, inner_smul_right] at h1
    rw [inner_smul_right] at h2
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.neg_im, Complex.I_im] at h1 h2
    linarith
  apply Complex.ext
  · rw [hre, ← inner_conj_symm, Complex.conj_re]
  · rw [him, ← inner_conj_symm, Complex.conj_im, neg_neg]

/-- A vector `x : ℌ` is `J`-real if `J x = x`. -/
def IsReal (J : Conjugation ℌ) (x : ℌ) : Prop :=
  J.toEquiv x = x

lemma inner_real_of_isReal (J : Conjugation ℌ) {x y : ℌ}
    (hx : J.IsReal x) (hy : J.IsReal y) :
    (⟪x, y⟫_ℂ).im = 0 := by
  have h : ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by
    calc ⟪x, y⟫_ℂ = ⟪J.toEquiv x, J.toEquiv y⟫_ℂ := by rw [hx, hy]
      _ = ⟪y, x⟫_ℂ := J.inner_map_map x y
  exact Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact h.symm)

end Conjugation

end Conjugation

end PauliFierzUV.Foundations.Fock
