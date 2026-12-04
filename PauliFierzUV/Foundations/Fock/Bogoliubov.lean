import PauliFierzUV.Foundations.Fock.Bogoliubov.Basic
import PauliFierzUV.Foundations.Fock.Bogoliubov.QuadraticTools
import PauliFierzUV.Foundations.Fock.Bogoliubov.Oscillator
import PauliFierzUV.Foundations.Fock.Bogoliubov.ResolventTools

/-!
# Bogoliubov Transformations and Quadratic Bosonic Tools

Barrel module re-exporting the bosonic Bogoliubov theory and quadratic tools submodules:

- `PauliFierzUV.Foundations.Fock.Bogoliubov.Basic`: Conjugations, coordinate-free Hilbert–Schmidt
  operators via `HilbertTensor`, un-symmetrized pair creation/annihilation, Fock Weyl
  irreducibility, pair-exponential states, and general Hilbert–Schmidt Bogoliubov unitaries.
- `PauliFierzUV.Foundations.Fock.Bogoliubov.QuadraticTools`: Scalar shifts of self-adjoint
  operators, positive relatively form-bounded perturbations, unitary conjugation of closed forms,
  and exact `dΓ(A)` / field-operator exponential-vector pairings.
- `PauliFierzUV.Foundations.Fock.Bogoliubov.Oscillator`: Finite-dimensional coupled harmonic
  oscillator normal form `𝒰 (dΓ(ω) + ½ q · C q) 𝒰* = dΓ((ω² + C)^{1/2}) + ½ Tr((ω² + C)^{1/2} - ω)`.
- `PauliFierzUV.Foundations.Fock.Bogoliubov.ResolventTools`: Spectral-measure-free resolvent
  calculus for `T ≥ 0` (`sqrtOp`, `sqOp`, Löwner–Heinz monotonicity, Dunford–Balakrishnan integral
  identities, Yosida approximations, and monotone convergence of `dΓ(A_ε)` forms).
-/
