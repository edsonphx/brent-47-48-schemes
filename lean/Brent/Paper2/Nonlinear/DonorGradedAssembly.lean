import Brent.Paper2.Nonlinear.DonorReferenceAlgebra
import Brent.Paper2.Nonlinear.DonorCofactorData
import Brent.Paper2.Nonlinear.PhysicalPairingAssembly

/-! Assemble the original donor cofactor word equality at the two
physical parity blocks. The four-dimensional matrices remain opaque. -/
namespace Brent.Paper2.Nonlinear.DonorAlgebra
open PhysicalSource DonorPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The two original source words, at b and its prescribed parity flip,
are exactly the two nonzero blocks of the full physical word. -/
theorem word_full_of_blocks (b : Base K) (h k : Fin 4)
    (hp : word b h k=word b k h)
    (hm : word (flip b) h k=word (flip b) k h) :
    P8 b h*J8 b*P8 b k=P8 b k*J8 b*P8 b h := by
  simp only [P8,J8,graded_eq_assemble,ParityBlockAssembly.assemble_mul]
  apply congrArg ParityBlockAssembly.assemble
  funext g l
  fin_cases h <;> fin_cases k <;> fin_cases g <;> fin_cases l <;>
    norm_num [gradedBlocks,Fin.sum_univ_two,word,next,flip_twice] at hp hm ⊢ <;>
    first | exact hp | exact hm | rfl

end Brent.Paper2.Nonlinear.DonorAlgebra
