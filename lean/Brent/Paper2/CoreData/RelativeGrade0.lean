import Brent.Paper2.CoreData.RelativeGradeBase
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Brent.Paper2.ActualCore.RelativeGrade

def M0 : Matrix (Fin 8) (Fin 8) Rat :=
  !![0,0,-1721256327/32173310000,14599011/19798960,-1721256327/32173310000,0,0,0;
    0,0,0,0,0,1/15,0,0;
    256123/4949740,0,0,-14599011/19798960,-256123/4949740,0,0,0;
    5227/1237435,0,-245893761/56303292500,0,-573752109/152823222500,0,0,0;
    -297939/4949740,0,-297939/4949740,14599011/19798960,0,0,0,0;
    0,1721256327/32173310000,0,0,0,0,0,0;
    -71782391/32173310000,1721256327/32173310000,0,3517337159/128693240000,0,-36589/617500,36589/617500,71782391/229234833750;
    1721256327/32173310000,0,0,10552011477/128693240000,-1721256327/32173310000,-109767/617500,109767/617500,-36589/617500]

def d0 : Rat := 573752109/160866550000

def w0 (g : Fin 2) (s : Fin 8) : Rat :=
  if g=0 then ![-1721256327/32173310000,-1/15,1721256327/32173310000,1/15,-15681/227500,14599011/19798960,5227/1080625,-256123/4949740] s
  else ![1/15,1721256327/32173310000,1/15,1721256327/32173310000,1721256327/32173310000,1/15,1721256327/32173310000,1/15] s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binding0 : ∀ g : Fin 2, ∀ s i : Fin 8,
    M0.mulVec (vec g s .u) i = w0 g s*vec g (swap g s) .u i := by decide +kernel

theorem square0_entries : ∀ i j : Fin 8,
    (M0*M0) i j=(d0 • (1 : Matrix (Fin 8) (Fin 8) Rat)) i j := by decide

theorem square0 : M0*M0=d0 • (1 : Matrix (Fin 8) (Fin 8) Rat) :=
  Matrix.ext square0_entries

theorem nonzero0 : d0≠0 := by decide

theorem trace0 : Matrix.trace M0=0 := by decide

end Brent.Paper2.ActualCore.RelativeGrade
