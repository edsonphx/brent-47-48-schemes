import Brent.Tensor
import Mathlib.Tactic.DeriveFintype

/-! Ordered factor modes, variables and tensor coordinates, independent of
the coordinate quotient, localization and adic completion. -/
namespace Brent

inductive Mode
  | u | v | w
  deriving DecidableEq, Fintype

/-- Variable coordinates are summand, mode, then matrix entry, in Appendix A.1 order. -/
abbrev Variable (α ι : Type*) := ι × Mode × (α × α)

/-- A row of the Brent system, in lexicographic tensor-coordinate order. -/
abbrev EquationIndex (α : Type*) := (α × α) × (α × α) × (α × α)

namespace Decomposition

variable {R α ι : Type*}

def coordinates (d : Decomposition R α ι) : Variable α ι → R
  | (s, .u, a) => d.u s a
  | (s, .v, a) => d.v s a
  | (s, .w, a) => d.w s a

end Decomposition

end Brent
