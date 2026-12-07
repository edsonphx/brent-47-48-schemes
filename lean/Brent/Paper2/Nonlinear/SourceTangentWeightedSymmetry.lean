import Brent.Paper2.Nonlinear.SourceTangentWeightedData

/-! The source scalar in the sparse weighted matrix is invariant under
the original simultaneous sign change of the two frame coordinates. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary
open EtaDivisionData EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem etaDen_flip (b : Base K) : etaDen (flip b) = -etaDen b := by
  rw [etaDen_factorization, etaDen_factorization]
  simp only [denominatorPiece10, denominatorPiece16, denominatorPiece17,
    denominatorPiece18, commonQuadratic, j5, j6, j12, j13, PhysicalSource.flip]
  ring

theorem weightedScalar_flip (b : Base K) :
    weightedScalar (flip b) = weightedScalar b := by
  unfold weightedScalar
  rw [etaDen_flip]
  change -(-etaDen b) /
      (64*b.A^2*b.T*(b.A+1)*k b*(-b.s+-b.r)*((-b.s)*(-b.r)+1)*xN b) = _
  have hd : 64*b.A^2*b.T*(b.A+1)*k b*(-b.s+-b.r)*((-b.s)*(-b.r)+1)*xN b =
      -(64*b.A^2*b.T*(b.A+1)*k b*(b.s+b.r)*(b.s*b.r+1)*xN b) := by ring
  rw [hd]
  simp only [neg_neg, div_neg, neg_div]

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
