import Brent.Paper2.Nonlinear.PhysicalReferenceMap

/-! The original weighted physical reference form, shared by its inverse
and singularity proofs without importing the affine inverse theorem tower. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualAffineInverse
open PhysicalSource PhysicalReference
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def Lfull (b : GraphBase K) (x : K) : M8 (K:=K) :=
  (refR b x).transpose*Om b.physical

end Brent.Paper2.Nonlinear.Receiving.ActualAffineInverse
