import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.Nonlinear.ParityBlockAssembly

/-! Assemble the original graded physical pairing from its two four-dimensional
blocks. Matrix multiplication stays at block level, preserving the source
coefficients and the transpose swap of the odd slices. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def gradedBlocks (b : Base K) (h : Fin 4)
    (B : Base K → Fin 4 → M4 (K := K)) :
    Fin 2 → Fin 2 → M4 (K := K) :=
  fun g k => if (g.val+k.val)%2=h.val/2 then
    B (if g.val=0 then b else flip b) h else 0

theorem graded_eq_assemble (b : Base K) (h : Fin 4)
    (B : Base K → Fin 4 → M4 (K := K)) :
    graded b h B=ParityBlockAssembly.assemble (gradedBlocks b h B) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [graded, gradedBlocks, ParityBlockAssembly.assemble] <;>
    split_ifs <;> rfl

private theorem transpose_assemble
    (B : Fin 2 → Fin 2 → M4 (K := K)) :
    (ParityBlockAssembly.assemble B).transpose =
      ParityBlockAssembly.assemble (fun g k => (B k g).transpose) := rfl

theorem full_pairing_of_blocks (b : Base K) (h : Fin 4)
    (hu : lhs b h=rhs b h) (hl : lhs (flip b) h=rhs (flip b) h) :
    (D b h).transpose*Om b*R b 1=(D b 1).transpose*Om b*R b h := by
  simp only [D, Om, R, graded_eq_assemble, transpose_assemble,
    ParityBlockAssembly.assemble_mul]
  apply congrArg ParityBlockAssembly.assemble
  funext g k
  fin_cases h <;> fin_cases g <;> fin_cases k <;>
    norm_num [gradedBlocks, Fin.sum_univ_two, lhs, rhs, leftBase,
      flip_twice] at hu hl ⊢ <;>
    first | exact hu | exact hl

end Brent.Paper2.Nonlinear.PhysicalSource
