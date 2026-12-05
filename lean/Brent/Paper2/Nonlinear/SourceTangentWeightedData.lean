import Brent.Paper2.Nonlinear.SourceTangentAtZero

/-! Sparse coordinates for the original physical weighted source.
The diagonal and six alternating entries retain the source scale. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def weightedDiagonal (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal ![b.A,k b,b.A*k b,b.A+1]

def weightedEntries (b : Base K) : Fin 6 → K :=
  ![-4*(b.A+1)*k b*b.s*b.r,2*b.s*(b.T*b.r+1),
    -2*b.r*(b.A*b.s+b.T),-2*b.r*(b.A+b.T*b.s),
    -2*b.A*b.r*(b.T+b.r),b.r]

def weightedScalar (b : Base K) : K :=
  -EtaDivisionData.etaDen b/
    (64*b.A^2*b.T*(b.A+1)*k b*(b.s+b.r)*(b.s*b.r+1)*xN b)

def sparseWeighted (b : Base K) : M4 (K:=K) :=
  weightedScalar b •
    (weightedDiagonal b*SkewProduct.skew (weightedEntries b)*weightedDiagonal b)

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
