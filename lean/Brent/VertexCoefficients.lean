import Brent.Coordinates
import Mathlib.Data.Matrix.Basis

/-! Coordinate formulas for matrix-unit changes of basis, independent of
the dual-number families that integrate these first-order directions. -/
namespace Brent

namespace Decomposition

section VertexCoefficients

variable {R α ι : Type*} [CommRing R] [Fintype α] [DecidableEq α]

/-- The coordinate derivative of a single matrix-unit change of basis. -/
def vertexUnitCoefficient (d : Decomposition R α ι) (g : Fin 3) (i j : α)
    (s : ι) (m : Mode) (a b : α) : R :=
  match m with
  | .u => if g = 0 then (if a = j then d.u s (i, b) else 0)
          else if g = 1 then (if b = i then -d.u s (a, j) else 0) else 0
  | .v => if g = 1 then (if a = j then d.v s (i, b) else 0)
          else if g = 2 then (if b = i then -d.v s (a, j) else 0) else 0
  | .w => if g = 0 then (if a = i then -d.w s (j, b) else 0)
          else if g = 2 then (if b = j then d.w s (a, i) else 0) else 0

def vertexUnit (g h : Fin 3) (i j : α) : Matrix α α R :=
  if g = h then Matrix.single i j 1 else 0

end VertexCoefficients

end Decomposition

end Brent
