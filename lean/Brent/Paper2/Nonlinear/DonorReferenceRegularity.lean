import Brent.Paper2.Nonlinear.DonorReferenceAlgebra
import Brent.Paper2.Nonlinear.EvenBlockAlgebra
import Brent.Paper2.Nonlinear.SourceEvenDet

/-! The original donor reference determinant is regular whenever the
physical reference is regular. This scalar implication does not depend
on anchor transport or any donor commutation certificate. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualDonorUnits
open PhysicalSource CubicBalance
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem delta_of_reference (b : Base K) (u : UnitOpen b)
    (hd : (D b 1).det≠0) : DonorAlgebra.delta b≠0 := by
  have hb : block (D b 1) 0*block (inv (D b 1)) 0=1 := by
    rw [← block_mul _ _ (donor_even b 1 (by decide)),inv_right _ hd,block_one]
  have e := congrArg Matrix.det hb
  rw [Matrix.det_mul,Matrix.det_one,(block_donor b 1 (by decide)).1,
    SourceEvenDet.donor_factor b u 1,Matrix.det_smul,
    Matrix.det_mul,Matrix.det_mul] at e
  intro h
  change (DonorPolynomial.P b 1).det=0 at h
  simp [h] at e

end Brent.Paper2.Nonlinear.Receiving.ActualDonorUnits
