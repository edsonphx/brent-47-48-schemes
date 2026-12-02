import Brent.Paper2.ActualGraph
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact polynomial numerator and denominator along each coordinate
line through the actual marked reciprocal chart. The lines use the
parameter order A,T,t,r,v,k of verify_graph.py. -/
namespace Brent.Paper2.Graph.MarkedBaseLines
open Polynomial ActualGraph

abbrev P := Polynomial Rat
def mark : Fin 6 → Rat := ![1,1,1,1,0,-2]

noncomputable def line (j i : Fin 6) : P :=
  C (mark i) + if i=j then X else 0

noncomputable def lineZ (j : Fin 6) : P :=
  -2+line j 4^2*line j 5
noncomputable def lineQ (j : Fin 6) : P :=
  (line j 0+line j 1)^2
noncomputable def lineK (j : Fin 6) : P :=
  (line j 0+1)*(line j 0+line j 1^2)
noncomputable def linePencil (j : Fin 6) : P :=
  ((line j 1+1)*lineZ j+2*line j 1)*
    ((line j 1+1)*lineZ j+2)
noncomputable def lineG1 (j : Fin 6) : P :=
  lineQ j^2*lineZ j*linePencil j-
    4*line j 1*lineK j*lineQ j*lineZ j*(lineZ j+1)*line j 4*line j 5
noncomputable def lineG0 (j : Fin 6) : P :=
  4*line j 1*lineK j*lineQ j*lineZ j*(lineZ j+1)*line j 4*line j 5-
    16*line j 0*line j 1^2*lineK j*(lineZ j+1)^2*line j 5

noncomputable def num (j i : Fin 6) : P :=
  ![2*line j 0,line j 0*(1+line j 2*line j 3^2),-lineG0 j,
    line j 3,2*line j 0*line j 1*line j 2,line j 4] i
noncomputable def den (j i : Fin 6) : P :=
  ![1+line j 0,1+line j 0,lineG1 j,1,1+line j 0,1] i

def coordinate (j i : Fin 6) (x : Rat) : Rat :=
  mark i+if i=j then x else 0

theorem eval_line (j i : Fin 6) (x : Rat) :
    (line j i).eval x=coordinate j i x := by
  by_cases h : i=j <;> simp [line,coordinate,h]

theorem fraction_binding (j i : Fin 6) (x : Rat) :
    (num j i).eval x/(den j i).eval x =
      rawBase (coordinate j 0 x) (coordinate j 1 x)
        (coordinate j 2 x) (coordinate j 3 x)
        (coordinate j 4 x) (coordinate j 5 x) i := by
  fin_cases i <;>
    simp [num,den,rawBase,regC,regG1,regG0,regZ,q,κbase,pencil,
      lineG1,lineG0,lineQ,lineK,lineZ,linePencil,eval_line] <;> ring

noncomputable def slope (j i : Fin 6) : Rat :=
  ((num j i).derivative.eval 0*(den j i).eval 0-
    (num j i).eval 0*(den j i).derivative.eval 0)/((den j i).eval 0)^2

end Brent.Paper2.Graph.MarkedBaseLines
