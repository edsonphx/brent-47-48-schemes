import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.PhysicalReferenceUnits

/-! Original matrices and scalars appearing in the physical cross chart.
Their definitions are shared with the full cubic proofs. The donor
reference unit is obtained from the same original inverse certificate. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

namespace CubicBalance

def blockAt (A : M8 (K:=K)) (g h : Fin 2) : M4 (K:=K) :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

end CubicBalance

namespace CubicBalance

def intertwiner (b : GraphBase K) : M8 (K:=K) :=
  D b.physical 2*inv (D b.physical 1)

theorem donorRefUnit (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) : (D b.physical 1).det≠0 := by
  have h := congrArg Matrix.det (DonorAlgebra.reference_right b.physical u hδ)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

end CubicBalance

namespace ActualRulingRatio

def rulingMatrix (b : GraphBase K) : M2 (K:=K) :=
  let t := (gauge b).tg 1 1
  let e := -(gauge b).tg 1 0
  !![t,b.A*e;e,t-cg b.physical*e]

end ActualRulingRatio

namespace ActualAffineInverse

open PhysicalReference

def Lfull (b : GraphBase K) (x : K) : M8 (K:=K) :=
  (refR b x).transpose*Om b.physical

end ActualAffineInverse

namespace ActualDonorCancellation

def Ec (b : GraphBase K) : K := boundaryRow b (gauge b) 2 0

end ActualDonorCancellation

namespace ActualMixedCubic

def fixedPencil (b : GraphBase K) (p : K) : M8 (K:=K) :=
  D b.physical 1-p • D b.physical 0

end ActualMixedCubic

end Brent.Paper2.Nonlinear.Receiving
