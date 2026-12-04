# pauli-fierz-uv-lean

Complete [Lean 4](https://lean-lang.org/) / [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of two papers on the spinless Pauli–Fierz model in the
ultraviolet limit by S. Futakuchi:

- **Paper I**, [arXiv:2610.34122](https://arxiv.org/abs/2610.34122): *The sharp leading asymptotics of the self-energy of the
  spinless Pauli–Fierz model* — Theorem 1.1 (a)–(b), Corollary 1.2 (including uniform regimes
  (i)–(iii)), Corollary 8.4 (virial energy partition), and all supporting propositions, lemmas,
  appendices (including Appendix B sharp Nash minimizer and 27–29 digit enclosures, and Appendix C
  counterexample), and remarks.
- **Paper II**, [arXiv:2610.34125](https://arxiv.org/abs/2610.34125): *The effective mass of the Pauli–Fierz electron: a
  cutoff-independent lower bound and the breakdown of mass renormalization* — Lemma 1.1 (including
  `[1, ∞]`-valued `h`), Theorem 3.1, Theorem A (Corollaries 3.2 & 3.3), Remark 3.4 (ii), Theorem B
  (= Theorem 2.5), Corollary C (= Corollary 2.6), Theorem 2.1 (self-adjointness, diamagnetic
  inequality, ground-state existence and uniqueness), and all supporting Part I / Part II lemmas,
  propositions, and appendices.

The formalization follows the corrected versions of the papers (arXiv v3); v2 differs only in
corrections of intermediate steps, and the main results are unchanged.

**Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero floating-point arithmetic.**
Every model object (transverse 1-photon space, bosonic Fock space, sharp-cutoff vector potential,
full-space and Lee–Low–Pines fiber Pauli–Fierz Hamiltonians, self-adjointness via Friedrichs
extension, `inf σ(H) = formInf`, ground-state energy `E₀`, Lieb–Loss product-state energy `E_LL`,
effective mass `h_ls`, `m_eff`, `h(α, λ)`, and `ι_PF(α)`) is constructed concretely from Mathlib.
All cited external results used in the proofs (self-adjointness, Lee–Low–Pines fiber decomposition,
diamagnetic inequality, ground-state existence and uniqueness for the massless 3D model, sub-Gaussian
domination, sharp 3D Nash inequality, polynomial Markov inequality, Sobolev/Poincaré/magnetic
Neumann inequalities) are proved in-repo from first principles.

Every declaration in the library (`18,316` declarations across `171` `.lean` files, about `347,000` lines)
depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Main Theorems (`PauliFierzUV.Statements`)

All main statements are collected in [`PauliFierzUV/Statements/`](PauliFierzUV/Statements) as hypothesis-free `theorem`s in
physical units (with working-to-physical unit conversion theorems included), paired with explicit
non-vacuousness witnesses in [`PauliFierzUV/Statements/Witnesses.lean`](PauliFierzUV/Statements/Witnesses.lean).

### Concrete Model ([`PauliFierzUV/Statements/Model.lean`](PauliFierzUV/Statements/Model.lean))

| Object / Identity | Lean declarations | Paper reference |
|---|---|---|
| Transverse 1-photon & Fock space, measurable polarization-frame equivalence | `PFPhotonSpace`, `PFFockSpace`, `PFFullHilbert`, `pfFullHamiltonian_polEquiv`, `pfFiberHamiltonian_polEquiv` | Paper I §3.1; Paper II §2.1 |
| Sharp-cutoff vector potential & vacuum fluctuation | `sharpCutoffData`, `couplingVecFun`, `sum_norm_sq_couplingVec_sharpCutoffData` | Paper I eq. `eq:A`; Paper II §2.1 |
| Full-space PF Hamiltonian, domain, Friedrichs `inf σ = formInf`, charge-sign equivalence | `pfFullHamiltonian`, `pfHamiltonianI`, `pfFullHamiltonianII`, `infSpectrum_pfFullHamiltonian_eq_formInf`, `infSpectrum_pfFullHamiltonian_mem_realSpectrum`, `pfFullHamiltonian_domain_eq`, `pfFullHamiltonian_charge_sign` | Paper I §3.1, `rem:def`; Paper II §2.1 |
| Fiber PF Hamiltonian, LLP fiber decomposition, diamagnetic inequality, `E₀ = E(0)` | `pfFiberHamiltonian`, `infSpectrum_pfFiberHamiltonian_eq_formInf`, `pfFullHamiltonianII_fiber_decomposition`, `fiberGroundEnergy_diamagnetic`, `E0_full_eq_fiberGroundEnergy_zero` | Paper II eq. `eq:fiber`, `thm:facts(i)(ii)` |
| Ground-state existence, uniqueness, positivity, sub-Gaussian domination | `paperII_thm_facts`, `paperII_lem_subgauss` ([`PaperII/Model/CitedFacts.lean`](PauliFierzUV/PaperII/Model/CitedFacts.lean)) | Paper II `thm:facts(iii)`, `fact:gs`, `lem:subgauss` |
| Paper I & II observables | `E0`, `E_LL`, `F1`, `c_alpha`, `ell_I`, `Xi_I`, `fiberGroundEnergy`, `h_ls`, `m_eff`, `h_ratio`, `iotaPF` | Paper I §1, §3; Paper II §2.1–2.2 |

### Paper I ([arXiv:2610.34122](https://arxiv.org/abs/2610.34122)) — [`PauliFierzUV/Statements/PaperI.lean`](PauliFierzUV/Statements/PaperI.lean)

| Paper reference | Lean theorem(s) | Statement |
|---|---|---|
| Theorem 1.1 (a) [`thm:main`] | `paperI_theorem_1_1_a`, `paperI_theorem_1_1_a_pol` | Sharp upper bound `E₀ / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL / (c_α α^{2/7} Λ^{12/7}) ≤ 1 + ε₊(ℓ)` with `ε₊(ℓ) → 0` |
| Theorem 1.1 (b) [`thm:main`] | `paperI_theorem_1_1_b`, `paperI_theorem_1_1_b_pol` | Sharp lower bound `1 − ε ≤ E₀ / (c_α α^{2/7} Λ^{12/7})` for `ℓ ≥ ℓ₀`, `Ξ ≥ Ξ₀`, `log(2 + 4πα) ≤ κ₀ ℓ^{1/3}` |
| Corollary 1.2 [`cor:limit`] | `paperI_corollary_1_2`, `paperI_corollary_1_2_{i,ii,iii}` | Leading asymptotics under the general filter and uniform specializations (i) fixed `α`, (ii) `Λ^{-2/5+δ} ≤ α ≤ Λ^{1-δ}`, (iii) `0 < α ≤ α₂` |
| Corollary 8.4 [`cor:virial`] | `paperI_corollary_8_4` | Virial energy partition `⟨𝒯⟩ / E₀ → 5/7` and `⟨H_f⟩ / E₀ → 2/7` for approximate ground states |
| Prop. B.1 & App. A/C | [`PaperI/MinimizerProof.lean`](PauliFierzUV/PaperI/MinimizerProof.lean), [`PaperI/ConstantsEnclosure.lean`](PauliFierzUV/PaperI/ConstantsEnclosure.lean), [`PaperI/AppendixBH.lean`](PauliFierzUV/PaperI/AppendixBH.lean), [`PaperI/Counterexample.lean`](PauliFierzUV/PaperI/Counterexample.lean), [`PaperI/Remarks.lean`](PauliFierzUV/PaperI/Remarks.lean) | Sharp 3D Nash minimizer `F[1]`, 27–29 digit rational enclosures for `x₁, F[1], c_e, c_α`, Proposition A.1–A.2, Appendix C counterexample |

### Paper II ([arXiv:2610.34125](https://arxiv.org/abs/2610.34125)) — [`PauliFierzUV/Statements/PaperII.lean`](PauliFierzUV/Statements/PaperII.lean)

| Paper reference | Lean theorem(s) | Statement |
|---|---|---|
| Lemma 1.1 [`lem:LL-equivalence`] | `paperII_lemma_1_1_{i,ii,equiv}` | Solvability equivalence for `m h(Λ/m) = m_phys` for `[1, ∞]`-valued (`ENNReal`) functions `h` |
| Theorem 3.1 [`thm:partI`] | `paperII_theorem_3_1`, `paperII_theorem_3_1_strict`, `paperII_one_le_h_ls` | Global quadratic upper bound on `E(P) − E(0)`, cutoff-independent bound `h_ls ≥ 1 + 2x_K/(1 + ρ_K)`, strict `> 1` for `e ≠ 0` |
| Theorem A = Cor. 3.2 & Cor. 3.3 [`cor:partI-explicit`, `cor:partI-first-order`] | `paperII_corollary_3_2`, `paperII_corollary_3_3`, `paperII_theorem_A` | Explicit bound `h ≥ 1 + 0.3441α / (1 + 0.2985√α + 0.1252α)` for `Λ/m ≥ 1` and weak-coupling `liminf_{α→0⁺} (h−1)/α ≥ (8/3π) log(1 + λ/2)` |
| Remark 3.4 (ii) [`rem:partI-values`] | `paperII_remark_3_4_ii`, `paperII_remark_3_4_ii_enclosure` | Strong-coupling `liminf_{α→∞} h/√α ≥ (4/3π)√(6/π) ∈ (0.5865, 0.5866)` |
| Theorem B = Theorem 2.5 [`thm:main`] | `paperII_theorem_B`, `paperII_comp_to_physical` | For fixed `α > 0`: `h(α, λ)/λ → ∞`, `h(α, λ) ≥ λ^{8/7−ε}` for `λ ≥ λ_ε`, `ι_PF(α) > 0`, and `∃ λ_* ≥ 1` with `h ≥ λ` (`λ ≥ λ_*`) and `h ≥ λ_*⁻¹ λ` (`λ > 0`) (via Lemma 6.4 `lem:consumer` & Prop. 10.2 `prop:expect`) |
| Corollary C = Corollary 2.6 [`cor:LL`] | `paperII_corollary_C` | Breakdown of mass renormalization: no bare mass `m > 0` solves `m h(α, Λ/m) = m_phys` when `m_phys/Λ < ι_PF(α)`, forcing `Λ ≤ m_phys / ι_PF(α)` |

### Non-Vacuousness Witnesses ([`PauliFierzUV/Statements/Witnesses.lean`](PauliFierzUV/Statements/Witnesses.lean))

Concrete parameter witnesses and non-triviality proofs (`pfFullHamiltonian_nonzero_and_finite`,
`pfFiberHamiltonian_nonzero_and_finite`, `F1_and_c_alpha_pos_and_finite`, `witness_paperI_*`,
`witness_paperII_*`, including `[1, ∞]` witnesses attaining `⊤`) confirm that every main theorem's
premises are satisfiable and no definition degenerates to junk values.
[`PauliFierzUV/Statements/FreeFiberWitness.lean`](PauliFierzUV/Statements/FreeFiberWitness.lean) computes the free fiber energy exactly
(`E_{m,Λ,0}(P) = ‖P‖²/(2m)` for `‖P‖ ≤ m`) and proves `h_ls(m, Λ, 0) = 1`, so the effective mass
is not identically `⊤` and Theorem B is not trivially true.

## Building and Verification

Requirements: [elan](https://github.com/leanprover/elan). Toolchain and Mathlib versions are pinned
in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```bash
# Linux / macOS
lake exe cache get          # download prebuilt Mathlib (recommended)
lake build                  # build PauliFierzUV
./scripts/check_axioms.sh   # build + forbidden-keyword scan + axiom verification
```

(see [`scripts/check_axioms.sh`](scripts/check_axioms.sh))

```powershell
# Windows (PowerShell)
lake exe cache get
.\scripts\check_all.ps1     # build + forbidden-keyword scan + path hygiene + axiom verification
```

(see [`scripts/check_all.ps1`](scripts/check_all.ps1); CI: [`.github/workflows/lean.yml`](.github/workflows/lean.yml))

[`PauliFierzUV/Axioms.lean`](PauliFierzUV/Axioms.lean) runs explicit `#print axioms` on `208` public theorems (all main
statements, model theorems, witnesses, and core computational lemmas) and programmatically verifies
via `Lean.collectAxioms` that **every** declaration under `PauliFierzUV` (`18,316` declarations)
depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Versions

| | |
|---|---|
| Lean | [`leanprover/lean4:v4.35.0`](https://github.com/leanprover/lean4/releases/tag/v4.35.0) |
| Mathlib | [`v4.35.0`](https://github.com/leanprover-community/mathlib4/releases/tag/v4.35.0) (commit [`56a005855ea17e0b0958f73ec801ae140b0a1679`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679)) |

## Layout

```text
PauliFierzUV.lean                Root library barrel
PauliFierzUV/
  Common.lean                    EReal liminf helper
  Axioms.lean                    #print axioms (208) + programmatic collectAxioms check
  Foundations/
    Operators/                   Unbounded operators, quadratic forms, Friedrichs, CFC, perturbation,
                                 direct integrals, Chernoff product formula (9 files)
    Analysis/                    Sobolev H¹, Poincaré/Sobolev, Pólya–Szegő, sharp 3D Nash, Fourier,
                                 band-limited kernels, Legendre Markov, magnetic Neumann (21 files)
    Fock/                        Bosonic Fock space, CCR, dΓ, Weyl operators, transverse photon
                                 space, Bogoliubov transformations, coupled oscillators (11 files)
    MinimalCoupling/             Concrete full/fiber PF Hamiltonians, LLP fiber
                                 decomposition, Kato diamagnetic inequality (5 files)
    Gaussian/                    Wiener–Itô–Segal Q-space, positivity-preserving Γ(C), Chernoff
                                 PF semigroup, Faris ergodicity, sub-Gaussian domination, lattice
                                 compactness & massless 3D ground-state existence (14 files)
  Statements/                    Model, PaperI, PaperII, Witnesses, FreeFiberWitness (5 files)
  PaperI/                        Upper bound, periodization, block BO, Neumann lower bound,
                                 relative error, MainTheorem, Appendices A–C, Remarks (51 files)
  PaperII/                       MassRenormalization, Model/CitedFacts, PartI, PartII
                                 (estimators, Fock surgery, shell & mass events, Theorem B) (53 files)
scripts/
  check_axioms.sh                Bash build + forbidden-keyword + axiom check
  check_all.ps1                  PowerShell build + forbidden-keyword + hygiene + axiom check
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).

---

## 日本語の概要

論文 I（[arXiv:2610.34122](https://arxiv.org/abs/2610.34122)）と論文 II（[arXiv:2610.34125](https://arxiv.org/abs/2610.34125)）の**主定理およびそれらが依存する全ての結果**を、Lean 4 + Mathlib（`v4.35.0`）で完全に形式化し機械検証したリポジトリです。形式化は途中の段の誤りを直した版（arXiv v3）に従います（主定理は v2 と同じ）。

- **形式化の到達点**: 1 光子横波空間・Fock 空間・鋭い切断のベクトルポテンシャル・全空間およびファイバーの Pauli–Fierz ハミルトニアン・Friedrichs 拡大（$\inf\sigma(H)=\mathrm{formInf}$）・LLP ファイバー分解・反磁性不等式・3 次元無質量基底状態の存在と一意性・有効質量 $h(\alpha,\lambda)$ と $\iota_{\mathrm{PF}}(\alpha)$ を Mathlib から具体的に構成し、外部定理を一切公理化せずに自前で証明しました。
- **検証済み主定理**（[`PauliFierzUV/Statements/`](PauliFierzUV/Statements)）:
  - 論文 I: 定理 1.1 (a)・(b)、系 1.2（一般極限および一様特例 (i)–(iii)）、系 8.4（ビリアル配分）、付録 A・B（鋭い 3 次元 Nash 極小解と 27–29 桁の厳密有理囲い込み）・C（反例）と全番号付き結果。
  - 論文 II: 補題 1.1（$[1,\infty]$ 値 `ENNReal` 版）、定理 3.1、定理 A（系 3.2・系 3.3）、注意 3.4 (ii)、定理 B（定理 2.5）、系 C（系 2.6）、定理 2.1 および部 I・部 II の全番号付き結果・付録。
- **公理と健全性**: 全 171 ファイル・約 34.7 万行・18,316 宣言について `sorry`・`admit`・自作 `axiom`・`native_decide`・浮動小数点は一切なく、依存する公理は標準の `[propext, Classical.choice, Quot.sound]` の 3 つのみです（[`scripts/check_all.ps1`](scripts/check_all.ps1)・[`scripts/check_axioms.sh`](scripts/check_axioms.sh)・[`PauliFierzUV/Axioms.lean`](PauliFierzUV/Axioms.lean) で自動検証）。[`Statements/Witnesses.lean`](PauliFierzUV/Statements/Witnesses.lean) に全主定理の非空虚性・非自明性の具体例を収録しています。
