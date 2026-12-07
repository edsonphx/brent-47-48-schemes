import Brent.Paper2.Nonlinear.PhysicalCrossChartData
import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.PhysicalEtaUnits
import Brent.Paper2.Nonlinear.PhysicalResolventUnits
import Brent.Paper2.Nonlinear.RulingMatrixUnits
import Brent.Paper2.Nonlinear.DonorIntertwinerUnits
import Brent.Paper2.Nonlinear.GraphMixingObstruction

/-! The original physical cross chart and its derived unit conditions,
independent of the downstream cubic and cross-remainder closure proofs.
The current chart derives donor, ruling, scalar, resolvent and eta units
as well as the reference and shifted-pencil units. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
open PhysicalSource CubicBalance ActualDonorCancellation ActualMixedCubic
open PhysicalReference (refR rulingRatio)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

structure OpenChart (b : GraphBase K) (v : Input K) (l m : K) : Prop where
  graph : GraphReflection.GraphOpen b
  intertwiner : (blockAt (CubicBalance.intertwiner b) 0 1).det≠0
  p0 : Receiving.ruling b (gauge b) 0≠0
  fixed : (fixedPencil b (rulingRatio b)).det≠0
  distinct : l≠m
  sum : l+m= -cg b.physical-v.u*Receiving.ruling b (gauge b) 1
  prod : l*m=v.u*Receiving.ruling b (gauge b) 0-b.A
  gramL : (ActualAffineInverse.Lfull b l).det≠0
  gramR : (ActualAffineInverse.Lfull b m).det≠0

/-- The existing intertwiner-block unit forces the original donor
reference determinant to be nonzero. -/
theorem OpenChart.donor {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : DonorAlgebra.delta b.physical≠0 :=
  DonorIntertwinerUnits.delta_nonzero b o.graph.physical o.intertwiner

/-- The defining ruling matrix is a unit on the original graph open. -/
theorem OpenChart.ruling {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (ActualRulingRatio.rulingMatrix b).det≠0 :=
  RulingMatrixUnits.determinant_nonzero b o.graph

/-- The actual boundary relation and its nonzero norm supply Ec. -/
theorem OpenChart.ec {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : Ec b≠0 :=
  (GraphMixingObstruction.actual_scalar_units b o.graph o.donor o.ruling o.p0).1

/-- The same exact norm supplies the original Mobius discriminant. -/
theorem OpenChart.mobius {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0 :=
  (GraphMixingObstruction.actual_scalar_units b o.graph o.donor o.ruling o.p0).2

/-- The existing ruling and its quadratic norm already force the actual
resolvent unit. No weighted-reference determinant is used in this deduction. -/
theorem OpenChart.Qunit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (Q b).det≠0 :=
  PhysicalResolventUnits.resolvent_nonzero b o.graph.physical o.donor
    o.intertwiner o.ruling o.p0 o.mobius

/-- The nonzero ruling pivot forces the unchanged archived eta denominator
to be a unit through the two actual donor determinant remainders. -/
theorem OpenChart.etaDen {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : EtaDivisionData.etaDen b.physical≠0 :=
  PhysicalEtaUnits.etaDen_nonzero b o.graph.physical o.donor
    (ActualRulingRatio.cgDen_ne b o.graph) o.p0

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
  exact ⟨o.graph,o.intertwiner,o.p0,
    o.fixed,o.distinct.symm,by simpa [add_comm] using o.sum,
    by simpa [mul_comm] using o.prod,o.gramR,o.gramL⟩

end Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
