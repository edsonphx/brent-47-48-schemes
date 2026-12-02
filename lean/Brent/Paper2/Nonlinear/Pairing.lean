import Brent.Paper2.Nonlinear.PhysicalPairingAssembly
import Brent.Paper2.Nonlinear.Pairing0
import Brent.Paper2.Nonlinear.Pairing2
import Brent.Paper2.Nonlinear.Pairing3

namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

theorem block_pairing (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    lhs b h=rhs b h := by
  fin_cases h
  · exact pairing0 b u
  · rfl
  · exact pairing2 b u
  · exact pairing3 b u

/-- Assemble upper and conjugate lower blocks into the original
graded eight-by-eight identity, with the correct transpose swap
for odd slices. -/
theorem full_pairing (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    (D b h).transpose*Om b*R b 1=(D b 1).transpose*Om b*R b h := by
  exact full_pairing_of_blocks b h (block_pairing b u h)
    (block_pairing (flip b) u.flip h)

end Brent.Paper2.Nonlinear.PhysicalSource
