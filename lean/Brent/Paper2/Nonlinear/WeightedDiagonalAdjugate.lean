import Brent.Paper2.Nonlinear.SmallDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Cofactors of a row-weighted matrix with a diagonal subtraction.
The graph variables occur only in the row weights and diagonal terms;
all source cofactors and two-by-two minors remain factored. -/
namespace Brent.Paper2.Nonlinear.WeightedDiagonalAdjugate
noncomputable section
variable {R : Type*} [CommRing R]

abbrev M4 := Matrix (Fin 4) (Fin 4) R

def weighted (H : M4 (R := R)) (r d : Fin 4 → R) : M4 (R := R) :=
  fun i j => r i*H i j-if i=j then d i else 0

def otherPair : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  !![(0,0),(2,3),(1,3),(1,2);
     (2,3),(0,0),(0,3),(0,2);
     (1,3),(0,3),(0,0),(0,1);
     (1,2),(0,2),(0,1),(0,0)]

def mixedMinor (H : M4 (R := R)) (i j a : Fin 4) : R :=
  H i j*H a a-H i a*H a j

def diagonalCofactor (H : M4 (R := R)) (r d : Fin 4 → R) (i : Fin 4) : R :=
  let a := i.succAbove (0 : Fin 3)
  let b := i.succAbove (1 : Fin 3)
  let c := i.succAbove (2 : Fin 3)
  r a*r b*r c*H.adjugate i i-
    d a*r b*r c*SmallDet.principal2 H b c-
    d b*r a*r c*SmallDet.principal2 H a c-
    d c*r a*r b*SmallDet.principal2 H a b+
    d a*d b*r c*H c c+d a*d c*r b*H b b+d b*d c*r a*H a a-
    d a*d b*d c

def offDiagonalCofactor (H : M4 (R := R)) (r d : Fin 4 → R) (i j : Fin 4) : R :=
  let a := (otherPair i j).1
  let b := (otherPair i j).2
  r i*r a*r b*H.adjugate i j+
    d a*r i*r b*mixedMinor H i j b+
    d b*r i*r a*mixedMinor H i j a-
    d a*d b*r i*H i j

def cofactorExpansion (H : M4 (R := R)) (r d : Fin 4 → R) : M4 (R := R) :=
  fun i j => if i=j then diagonalCofactor H r d i else offDiagonalCofactor H r d i j

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The exact cofactor expansion keeps the source adjugate and minors separate
from the row weights and diagonal variables. -/
theorem weighted_adjugate (H : M4 (R := R)) (r d : Fin 4 → R) :
    (weighted H r d).adjugate=cofactorExpansion H r d := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [cofactorExpansion,diagonalCofactor,offDiagonalCofactor,otherPair]
    simp only [Matrix.adjugate_apply,← SmallDet.det4_eq,SmallDet.det4,
      Fin.sum_univ_succ]
    simp [SmallDet.det3,SmallDet.principal2,mixedMinor,weighted,
      Matrix.updateRow,Pi.single_apply,Matrix.submatrix_apply,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

end
end Brent.Paper2.Nonlinear.WeightedDiagonalAdjugate
