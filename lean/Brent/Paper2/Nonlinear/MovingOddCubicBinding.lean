import Brent.Paper2.Nonlinear.OddJetCoefficients
import Brent.Paper2.Nonlinear.CrossBoundaryCoefficientJet

/-! The archive odd remainder and the moving cross remainder use
the same determinant cubic over dual numbers. This comparison keeps
the full reference and Gram inverse velocities, not only their
constant projections. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingOddCubicBinding
open PhysicalSource FirstJetPath CrossBoundary
open OddJetCoefficients OddJetClearing
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem reference_jet_binding (b : GraphBase K) (p l m : K) :
    refJet b p l m = movingR b l (rootDot p l m) := by
  rw [refJet, MovingPfaffianAdjugate.r_jet]
  rfl

theorem U_jet_binding (b : GraphBase K) (p l m : K) :
    Ujet b p l m = movingU b l (rootDot p l m) := by
  unfold Ujet Linv movingU
  simp only [ActualAffineInverse.Lfull, ActualDonorDivision.Lrow,
    Matrix.transpose_smul, Matrix.smul_mul]
  rfl

/-- Exact equality of the independently constructed nine cubic
coefficients, including every nilpotent component. -/
theorem cubic_jet_binding (b : GraphBase K) (p l m : K) :
    cubicJet b p l m = movingCubic b p l m := by
  unfold cubicJet movingCubic
  rw [reference_jet_binding, reference_jet_binding, U_jet_binding, U_jet_binding]
  rfl

end
end Brent.Paper2.Nonlinear.Receiving.MovingOddCubicBinding
