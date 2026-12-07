import Brent.Paper2.CoreData.RelativeGradeBase
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Brent.Paper2.ActualCore.RelativeGrade

def M1 : Matrix (Fin 8) (Fin 8) Rat :=
  !![0,40584/42859,0,0,0,-25878125/672071979,0,2275/85718;
    34125/85718,0,0,0,0,25878125/672071979,0,-25878125/2319186208;
    0,0,0,0,-2275/85718,0,0,0;
    0,0,34125/85718,34125/85718,25878125/2319186208,0,25878125/1159593104,0;
    0,0,-15,0,0,0,0,0;
    34125/85718,40584/42859,0,0,0,0,0,-47043/171436;
    0,0,34125/85718,1046925156/97504225,47043/171436,0,-34125/85718,0;
    307762000/224023993,307762000/224023993,0,0,0,-307762000/224023993,0,0]

def d1 : Rat := 34125/85718

def w1 (g : Fin 2) (s : Fin 8) : Rat :=
  if g=0 then ![47043/4550,25878125/672071979,2275/85718,15,1,40584/42859,11375/27056,34125/85718] s
  else ![34125/85718,-40584/42859,-11375/27056,1,2275/85718,2275/85718,15,15] s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binding1 : ∀ g : Fin 2, ∀ s i : Fin 8,
    M1.mulVec (vec g s .v) i = w1 g s*vec g (swap g s) .v i := by decide +kernel

theorem square1_entries : ∀ i j : Fin 8,
    (M1*M1) i j=(d1 • (1 : Matrix (Fin 8) (Fin 8) Rat)) i j := by decide

theorem square1 : M1*M1=d1 • (1 : Matrix (Fin 8) (Fin 8) Rat) :=
  Matrix.ext square1_entries

theorem nonzero1 : d1≠0 := by decide

theorem trace1 : Matrix.trace M1=0 := by decide

end Brent.Paper2.ActualCore.RelativeGrade
