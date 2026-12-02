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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Assemble upper and conjugate lower blocks into the original
graded eight-by-eight identity, with the correct transpose swap
for odd slices. -/
theorem full_pairing (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    (D b h).transpose*Om b*R b 1=(D b 1).transpose*Om b*R b h := by
  ext i j
  have hu := congrArg (fun M : M4 (K := K) => M (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (block_pairing b u h)
  have hl := congrArg (fun M : M4 (K := K) => M (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (block_pairing (flip b) u.flip h)
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [D,Om,R,graded,lhs,rhs,leftBase,flip_twice,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] at hu hl ⊢ <;>
    first | exact hu | exact hl | rfl

end Brent.Paper2.Nonlinear.PhysicalSource
