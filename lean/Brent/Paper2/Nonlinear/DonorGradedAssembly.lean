import Brent.Paper2.Nonlinear.DonorReferenceAlgebra
import Brent.Paper2.Nonlinear.DonorCofactorData
import Brent.Paper2.Nonlinear.PhysicalPairingAssembly

/-! Assemble the original donor cofactor word equality at the two
physical parity blocks. The four-dimensional matrices remain opaque. -/
namespace Brent.Paper2.Nonlinear.DonorAlgebra
open PhysicalSource DonorPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

-- Perform the finite parity bookkeeping with abstract block functions.
-- The concrete donor entries and adjugate are not normalization inputs.
private theorem word_full_of_blocks_generic (b : Base K) (h k : Fin 4)
    (p : Base K → Fin 4 → M4 (K := K)) (j : Base K → M4 (K := K))
    (hp : p b h*j (next b h)*p (next b h) k =
      p b k*j (next b k)*p (next b k) h)
    (hm : p (flip b) h*j (next (flip b) h)*p (next (flip b) h) k =
      p (flip b) k*j (next (flip b) k)*p (next (flip b) k) h) :
    graded b h p * graded b 0 (fun x _ => j x) * graded b k p =
      graded b k p * graded b 0 (fun x _ => j x) * graded b h p := by
  simp only [graded_eq_assemble,ParityBlockAssembly.assemble_mul]
  apply congrArg ParityBlockAssembly.assemble
  funext g l
  have hdiv : h.val / 2 = if h.val < 2 then 0 else 1 := by
    split_ifs <;> omega
  have kdiv : k.val / 2 = if k.val < 2 then 0 else 1 := by
    split_ifs <;> omega
  by_cases hh : h.val < 2 <;> by_cases hk : k.val < 2
  all_goals
    simp only [next,hh,hk,if_true,if_false,flip_twice] at hp hm
    fin_cases g <;> fin_cases l <;>
      norm_num [gradedBlocks,Fin.sum_univ_two,hdiv,kdiv,hh,hk] <;>
      first | exact hp | exact hm | rfl

/-- The two original source words, at b and its prescribed parity flip,
are exactly the two nonzero blocks of the full physical word. -/
theorem word_full_of_blocks (b : Base K) (h k : Fin 4)
    (hp : word b h k=word b k h)
    (hm : word (flip b) h k=word (flip b) k h) :
    P8 b h*J8 b*P8 b k=P8 b k*J8 b*P8 b h := by
  exact word_full_of_blocks_generic b h k P
    (fun x => Spectral.CanonicalTargets.adj4 (P x 1)) hp hm

end Brent.Paper2.Nonlinear.DonorAlgebra
