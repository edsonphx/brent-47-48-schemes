import Brent.Paper2.Nonlinear.Pairing0
import Brent.Paper2.Nonlinear.Pairing2
import Brent.Paper2.Nonlinear.Pairing3
import Brent.Paper2.Nonlinear.ParityBlockAssembly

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

private theorem graded_assemble (b : Base K) (h : Fin 4)
    (B : Base K → Fin 4 → M4 (K := K)) :
    graded b h B=ParityBlockAssembly.assemble (fun g k i j =>
      if (g.val+k.val)%2=h.val/2 then
        B (if g=0 then b else flip b) h i j else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem assemble_transpose
    (B : Fin 2 → Fin 2 → M4 (K := K)) :
    (ParityBlockAssembly.assemble B).transpose=
      ParityBlockAssembly.assemble (fun g k => (B k g).transpose) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Assemble upper and conjugate lower blocks into the original
graded eight-by-eight identity, with the correct transpose swap
for odd slices. -/
theorem full_pairing (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    (D b h).transpose*Om b*R b 1=(D b 1).transpose*Om b*R b h := by
  have hu := block_pairing b u h
  have hl := block_pairing (flip b) u.flip h
  simp only [D,Om,R,graded_assemble,assemble_transpose,
    ParityBlockAssembly.assemble_mul]
  apply congrArg ParityBlockAssembly.assemble
  funext g k
  fin_cases h <;> fin_cases g <;> fin_cases k <;>
    simp [Fin.sum_univ_two,lhs,rhs,leftBase,flip_twice] at hu hl ⊢ <;>
    first | exact hu | exact hl | rfl

end Brent.Paper2.Nonlinear.PhysicalSource
