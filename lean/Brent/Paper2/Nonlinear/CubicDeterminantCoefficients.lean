import Brent.Paper2.Nonlinear.CubicCoefficientData
import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.SmallDet

/-! Original row-multilinear determinant coefficients, separated from
the physical chart and its inverse and unit hypotheses. -/
namespace Brent.Paper2.Nonlinear.Receiving
namespace ActualCubic
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rowDet (A B C : M4 (K:=K)) (r : Fin 4 → Fin 3) : K :=
  SmallDet.det4 (fun i j => if r i=0 then A i j else if r i=1 then B i j else C i j)

def coeff (A B C : M4 (K:=K)) : CubicReduction.Coeff K :=
  ⟨
    rowDet A B C ![1,0,0,0]+
      rowDet A B C ![0,1,0,0]+
      rowDet A B C ![0,0,1,0]+
      rowDet A B C ![0,0,0,1],
    rowDet A B C ![2,0,0,0]+
      rowDet A B C ![0,2,0,0]+
      rowDet A B C ![0,0,2,0]+
      rowDet A B C ![0,0,0,2],
    rowDet A B C ![1,1,0,0]+
      rowDet A B C ![1,0,1,0]+
      rowDet A B C ![0,1,1,0]+
      rowDet A B C ![1,0,0,1]+
      rowDet A B C ![0,1,0,1]+
      rowDet A B C ![0,0,1,1],
    rowDet A B C ![2,1,0,0]+
      rowDet A B C ![1,2,0,0]+
      rowDet A B C ![2,0,1,0]+
      rowDet A B C ![0,2,1,0]+
      rowDet A B C ![1,0,2,0]+
      rowDet A B C ![0,1,2,0]+
      rowDet A B C ![2,0,0,1]+
      rowDet A B C ![0,2,0,1]+
      rowDet A B C ![0,0,2,1]+
      rowDet A B C ![1,0,0,2]+
      rowDet A B C ![0,1,0,2]+
      rowDet A B C ![0,0,1,2],
    rowDet A B C ![2,2,0,0]+
      rowDet A B C ![2,0,2,0]+
      rowDet A B C ![0,2,2,0]+
      rowDet A B C ![2,0,0,2]+
      rowDet A B C ![0,2,0,2]+
      rowDet A B C ![0,0,2,2],
    rowDet A B C ![1,1,1,0]+
      rowDet A B C ![1,1,0,1]+
      rowDet A B C ![1,0,1,1]+
      rowDet A B C ![0,1,1,1],
    rowDet A B C ![2,1,1,0]+
      rowDet A B C ![1,2,1,0]+
      rowDet A B C ![1,1,2,0]+
      rowDet A B C ![2,1,0,1]+
      rowDet A B C ![1,2,0,1]+
      rowDet A B C ![2,0,1,1]+
      rowDet A B C ![0,2,1,1]+
      rowDet A B C ![1,0,2,1]+
      rowDet A B C ![0,1,2,1]+
      rowDet A B C ![1,1,0,2]+
      rowDet A B C ![1,0,1,2]+
      rowDet A B C ![0,1,1,2],
    rowDet A B C ![2,2,1,0]+
      rowDet A B C ![2,1,2,0]+
      rowDet A B C ![1,2,2,0]+
      rowDet A B C ![2,2,0,1]+
      rowDet A B C ![2,0,2,1]+
      rowDet A B C ![0,2,2,1]+
      rowDet A B C ![2,1,0,2]+
      rowDet A B C ![1,2,0,2]+
      rowDet A B C ![2,0,1,2]+
      rowDet A B C ![0,2,1,2]+
      rowDet A B C ![1,0,2,2]+
      rowDet A B C ![0,1,2,2],
    rowDet A B C ![2,2,2,0]+
      rowDet A B C ![2,2,0,2]+
      rowDet A B C ![2,0,2,2]+
      rowDet A B C ![0,2,2,2]⟩

/-- If both varying directions vanish, every original nonconstant
determinant coefficient is zero. -/
theorem coeff_zero_directions (A : M4 (K:=K)) :
    coeff A 0 0=⟨0,0,0,0,0,0,0,0,0⟩ := by
  simp [coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]


end ActualCubic

namespace CubicHomogeneousPolarization
open PhysicalSource ActualCubic
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def homogeneous (A B : M4 (K:=K)) : K :=
  (coeff A B 0).ccc

end CubicHomogeneousPolarization
end Brent.Paper2.Nonlinear.Receiving
