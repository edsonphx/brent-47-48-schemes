import Brent.Paper2.Nonlinear.PhysicalCrossChartData
import Brent.Paper2.Nonlinear.PhysicalGraphGauge

/-! The original physical cross chart with its redundant matrix and
source-coordinate unit conditions derived from the weighted reference.
This construction does not depend on the cubic commutation proof. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
open PhysicalSource CubicBalance ActualDonorCancellation ActualMixedCubic
open PhysicalReference (refR rulingRatio)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

structure OpenChart (b : GraphBase K) (v : Input K) (l m : K) : Prop where
  graph : GraphReflection.GraphOpen b
  donor : DonorAlgebra.delta b.physical≠0
  intertwiner : (blockAt (CubicBalance.intertwiner b) 0 1).det≠0
  Qunit : (Q b).det≠0
  ruling : (ActualRulingRatio.rulingMatrix b).det≠0
  p0 : Receiving.ruling b (gauge b) 0≠0
  ec : Ec b≠0
  fixed : (fixedPencil b (rulingRatio b)).det≠0
  mobius : rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0
  distinct : l≠m
  sum : l+m= -cg b.physical-v.u*Receiving.ruling b (gauge b) 1
  prod : l*m=v.u*Receiving.ruling b (gauge b) 0-b.A
  gramL : (ActualAffineInverse.Lfull b l).det≠0
  gramR : (ActualAffineInverse.Lfull b m).det≠0

/-- The weighted reference already supplies its matrix unit. -/
theorem OpenChart.refL {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (refR b l).det≠0 :=
  PhysicalReference.reference_nonzero_of_gram b l o.gramL

theorem OpenChart.refR {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (PhysicalReference.refR b m).det≠0 :=
  PhysicalReference.reference_nonzero_of_gram b m o.gramR

/-- The reference factorization derives both shifted-pencil units. -/
theorem OpenChart.shiftL {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (shift (X b) l).det≠0 :=
  PhysicalReference.shift_nonzero_of_reference b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor) l o.gramL

theorem OpenChart.shiftR {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (shift (X b) m).det≠0 :=
  PhysicalReference.shift_nonzero_of_reference b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor) m o.gramR

theorem OpenChart.omega {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (Om b.physical).det≠0 :=
  PhysicalReference.omega_nonzero_of_gram b l o.gramL

/-- The regular weighted reference excludes the zero source coordinate. -/
theorem OpenChart.r {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : b.r≠0 :=
  PhysicalReference.r_nonzero_of_reference b l o.gramL

/-- The fixed receiver unit follows from the same reference factorization. -/
theorem OpenChart.receiver {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (R b.physical 1).det≠0 :=
  PhysicalReference.receiver_one_nonzero_of_reference b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor) l o.gramL

theorem OpenChart.swapped {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : OpenChart b v m l := by
  exact ⟨o.graph,o.donor,o.intertwiner,o.Qunit,o.ruling,o.p0,o.ec,
    o.fixed,o.mobius,o.distinct.symm,by simpa [add_comm] using o.sum,
    by simpa [mul_comm] using o.prod,o.gramR,o.gramL⟩

end Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
