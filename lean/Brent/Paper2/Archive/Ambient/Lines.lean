import Brent.Paper2.Archive.Ambient.Polynomial

/-! The 48 original shared projective lines from the recovered
incidence-source certificate. Numerators use denominator y on side
0 and x on side 1. The actual incidence graph is checked below. -/
namespace Brent.Paper2.Archive.AmbientChart
open scoped AmbientChart
open SparseRat TransportCheck

abbrev L := Fin 8 → Fin 4 → S

def l00 (x y : S) : L :=
  ![![y,0,y,0],![0,y,c (1/2)*y,c (-1/2)*y],
    ![0,y,y,0],![0,0,0,c (-1/2)*y],
    ![y,1-2*y,0,y],![y,2*x-1,x+y-1,-x],
    ![0,y,0,0],![y,x-y,0,0]]
def l01 (x y : S) : L :=
  ![![x-y,-y,y,0],![-2*x*(x-y),2*x*y,2*x*(x-y),2*x*(x+y-1)],
    ![x*(1-2*y),-x*y,2*x*y,0],![-x,0,x,x],![x,x,-x,x],
    ![x,0,0,0],![0,0,x,0],![0,0,0,-2*x]]
def l10 (x y : S) : L :=
  ![![0,y,-y,0],![y,0,0,y],![y,0,-y,y],![0,y,0,y],![0,y,-y,y],
    ![y,y-x,x-2*y,y-x],![x-1,y,1-y,x-1],![y,y-1,1-y,y-1]]
def l11 (x y : S) : L :=
  ![![x-2*y,x-y,-y,y-x],![x*(1-y),x*(1-x),x*(1-x),x*y],
    ![x*(1-y),x*(1-y),-x*y,x*(y-1)],![0,-x,-x,0],
    ![-x,0,0,x],![x,x,x,0],![0,x,0,-x],![x,x,0,-x]]
def l20 (x y : S) : L :=
  ![![y,0,0,0],![0,0,0,y],![0,y,0,0],![0,-y,y,0],
    ![0,0,y,-y],![y,0,1,-(y+1)],![y,1,0,-x],![y,-y,x,-x]]
def l21 (x y : S) : L :=
  ![![x,0,0,y],![0,x*x,x*(y+1),x],![x,-x*y,-x*y,0],
    ![0,x,0,0],![0,0,x,x],![x,x,x,x],![0,0,x,0],![x,0,0,0]]

def line0 (m : Fin 3) : L :=
  ![l00 (t 0) (t 1),l10 (t 2) (t 3),l20 (t 4) (t 5)] m
def line1 (m : Fin 3) : L :=
  ![l01 (t 0) (t 1),l11 (t 2) (t 3),l21 (t 4) (t 5)] m

def pairs (m : Fin 3) : Fin 32 → Fin 8 × Fin 8 :=
  ![![(0,1),(0,3),(0,4),(0,7),(1,2),(1,3),(1,4),(1,5),
      (2,0),(2,4),(2,5),(2,7),(3,0),(3,2),(3,5),(3,6),
      (4,1),(4,2),(4,3),(4,6),(5,0),(5,1),(5,2),(5,4),
      (6,3),(6,5),(6,6),(6,7),(7,0),(7,1),(7,6),(7,7)],
    ![(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,7),
      (2,0),(2,4),(2,5),(2,7),(3,0),(3,2),(3,6),(3,7),
      (4,3),(4,5),(4,6),(4,7),(5,0),(5,1),(5,5),(5,6),
      (6,0),(6,1),(6,2),(6,4),(7,1),(7,2),(7,3),(7,6)],
    ![(0,1),(0,3),(0,4),(0,6),(1,2),(1,3),(1,6),(1,7),
      (2,0),(2,4),(2,6),(2,7),(3,0),(3,2),(3,5),(3,7),
      (4,3),(4,4),(4,5),(4,7),(5,1),(5,2),(5,3),(5,5),
      (6,0),(6,1),(6,2),(6,6),(7,0),(7,1),(7,4),(7,5)]] m

def pairing (m : Fin 3) (i : Fin 32) : S :=
  sumFin fun j : Fin 4 => line0 m (pairs m i).1 j * line1 m (pairs m i).2 j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem incidence_checks : ∀ m : Fin 3, ∀ i : Fin 32, check (pairing m i)=true :=
  by decide +kernel

theorem incidence_identity (m : Fin 3) (i : Fin 32) :
    denote (pairing m i)=0 := zero_of_check _ (incidence_checks m i)

end Brent.Paper2.Archive.AmbientChart
