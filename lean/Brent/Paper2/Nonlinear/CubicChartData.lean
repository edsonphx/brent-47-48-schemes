import Brent.Paper2.Nonlinear.CubicDeterminantCoefficients
import Brent.Paper2.Nonlinear.PhysicalReferenceMap
import Brent.Paper2.Nonlinear.EvenBlockAlgebra

/-! The original receiving chart and determinant coefficient data.
No donor commutation or cubic cancellation proof is imported here. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCubic
open PhysicalSource CubicBalance
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def difference (a b : CubicReduction.Coeff K) : CubicReduction.Coeff K :=
  ⟨a.c-b.c,a.d-b.d,a.cc-b.cc,a.cd-b.cd,a.dd-b.dd,
    a.ccc-b.ccc,a.ccd-b.ccd,a.cdd-b.cdd,a.ddd-b.ddd⟩

def detDiff (A : M8 (K:=K)) : K :=
  SmallDet.det4 (block A 0)-SmallDet.det4 (block A 1)

def chartConstant (b : GraphBase K) (l m : K) : M8 (K:=K) :=
  PhysicalReference.refR b m-PhysicalReference.refR b l

def chart (b : GraphBase K) (l m c d : K) : M8 (K:=K) :=
  chartConstant b l m+c • (-PhysicalReference.refU b l)+d • PhysicalReference.refU b m

def chartCoeff (b : GraphBase K) (l m : K) : CubicReduction.Coeff K :=
  difference
    (coeff (block (chartConstant b l m) 0)
      (block (-PhysicalReference.refU b l) 0) (block (PhysicalReference.refU b m) 0))
    (coeff (block (chartConstant b l m) 1)
      (block (-PhysicalReference.refU b l) 1) (block (PhysicalReference.refU b m) 1))

end Brent.Paper2.Nonlinear.Receiving.ActualCubic
