import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Ring.Hom.Defs

/-! Scalar extension commutes with entrywise matrix negation. -/
namespace Brent.Paper2.MatrixScalarMap

variable {R S I J : Type*} [Ring R] [Ring S]

theorem map_neg (f : R →+* S) (A : Matrix I J R) :
    (-A).map f = -(A.map f) := by
  ext i j
  exact _root_.map_neg f (A i j)

end Brent.Paper2.MatrixScalarMap
