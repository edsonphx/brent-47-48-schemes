import Brent.Paper2.Nonlinear.ActualDonorUnits
import Brent.Paper2.Nonlinear.DonorIntertwinerReference

/-! The original donor intertwiner already certifies its reference
unit. Its nonzero upper block prevents the total certified inverse
from taking the singular zero value. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorIntertwinerUnits
open PhysicalSource CubicBalance
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The reduced donor determinant is therefore a consequence of the
physical exclusions and the existing intertwiner-block condition. -/
theorem delta_nonzero (b : GraphBase K) (u : UnitOpen b.physical)
    (h : (blockAt (intertwiner b) 0 1).det ≠ 0) :
    DonorAlgebra.delta b.physical ≠ 0 :=
  ActualDonorUnits.delta_of_reference b.physical u (reference_nonzero b h)

end Brent.Paper2.Nonlinear.Receiving.DonorIntertwinerUnits
