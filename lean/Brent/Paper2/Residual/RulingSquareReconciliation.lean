import Brent.Paper2.Nonlinear.RulingDeterminant
import Brent.Paper2.Residual.ActualRulingDirection

/-! The independent square factorization and the graph-only ruling
direction give the same two-coordinate remainder. This file records the
exact polynomial identification, so the two certificates are not
competing definitions of the moving ruling. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingSquareReconciliation

open PhysicalSource SourceAlternating GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem n_eq (p : Base K) :
    RulingDirection.n p=(p.w+p.z)^2*RulingDeterminant.prototype1 p := by
  simp [RulingDirection.n,RulingDeterminant.prototype1,
    RulingDeterminant.graphSquare,xN,BN,PhysicalSource.L,G,G0,k,f,W]
  <;> ring

theorem d_eq (p : Base K) :
    RulingDirection.d p= -(p.w+p.z)^2*RulingDeterminant.prototype0 p := by
  simp [RulingDirection.d,RulingDeterminant.prototype0,
    RulingDeterminant.graphSquare,cgDen,xN,BN,PhysicalSource.L]
  <;> ring

theorem square_annihilator (p : Base K) :
    RulingDirection.n p*RulingDeterminant.remainder0 p+
      RulingDirection.d p*RulingDeterminant.remainder1 p=0 := by
  rw [n_eq,d_eq,RulingDeterminant.remainder0_factor,
    RulingDeterminant.remainder1_factor]
  ring

end Brent.Paper2.Nonlinear.Receiving.RulingSquareReconciliation
