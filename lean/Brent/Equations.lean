import Brent.Coordinates
import Mathlib.Algebra.MvPolynomial.Basic

/-! The original cubic Brent equations in ordered tensor coordinates. -/
open scoped BigOperators

namespace Brent

variable (R α ι : Type*) [CommRing R] [DecidableEq α] [Fintype ι]

/-- The actual cubic equation, with output-entry convention matching §2. -/
noncomputable def equation (a b c : α × α) : MvPolynomial (Variable α ι) R :=
  (∑ s, MvPolynomial.X (s, Mode.u, a) * MvPolynomial.X (s, Mode.v, b) *
    MvPolynomial.X (s, Mode.w, c)) - MvPolynomial.C (matrixMultiplicationEntry R a b c)

end Brent
