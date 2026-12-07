import Brent.Paper2.Nonlinear.DonorIntertwinerData
import Brent.Paper2.Nonlinear.RulingMatrixData
import Brent.Paper2.Nonlinear.PhysicalReferenceFormData
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.PhysicalReferenceUnits

/-! Original matrices and scalars shared by the physical cross chart and
its cubic proofs. The block, intertwiner, ruling matrix and weighted form
retain their existing low-level modules and qualified declaration names. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

namespace CubicBalance

theorem donorRefUnit (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) : (D b.physical 1).det≠0 := by
  have h := congrArg Matrix.det (DonorAlgebra.reference_right b.physical u hδ)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

end CubicBalance

namespace ActualDonorCancellation

def Ec (b : GraphBase K) : K := boundaryRow b (gauge b) 2 0

end ActualDonorCancellation

namespace ActualMixedCubic

def fixedPencil (b : GraphBase K) (p : K) : M8 (K:=K) :=
  D b.physical 1-p • D b.physical 0

end ActualMixedCubic

end Brent.Paper2.Nonlinear.Receiving
