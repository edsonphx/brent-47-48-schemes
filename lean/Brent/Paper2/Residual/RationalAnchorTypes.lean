import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Rat.Init

/-! The original eight-dimensional rational anchor index, matrix, and
slice types, independent of graded recovery and finite pivot proofs. -/
namespace Brent.Paper2.Residual.RationalAnchor
abbrev I := Fin 8
abbrev M := Matrix I I Rat
abbrev Slices := I → M
end Brent.Paper2.Residual.RationalAnchor
