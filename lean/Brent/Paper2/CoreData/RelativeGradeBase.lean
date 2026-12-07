import Brent.Paper2.CoreData.RelativeAnchorTarget

/-! A reconstructed projective grading at the five moduli of the
relative source. The involutions become genuine split gradings only
after adjoining square roots. This is not a claim that the gauge is
the original rational graph gauge of the u=1 receiver. -/
namespace Brent.Paper2.ActualCore.RelativeGrade
open RelativeAnchorTarget

def swap (g : Fin 2) (s : Fin 8) : Fin 8 :=
  if g=0 then ![1,0,3,2,7,6,5,4] s else ![3,2,1,0,7,6,5,4] s

theorem swap_square : ∀ g : Fin 2, ∀ s : Fin 8, swap g (swap g s)=s := by decide

def vec (g : Fin 2) (s : Fin 8) (m : Mode) : Fin 8 → Rat :=
  fun i => factor (MarkedSpectral.orderedLabel g s,m,i)

end Brent.Paper2.ActualCore.RelativeGrade
