import Brent.Paper2.Nonlinear.PhysicalGraphCoordinates
import Brent.Paper2.GraphMatrixCoordinates
import Mathlib.Algebra.BigOperators.Fin

/-! Explicit lower four total slices after the common diagonal
gauge, including the fixed odd right sign. The upper four slices
are the original polynomial source. The graph shift acts only
on the two pairs of first-mode slices. -/
namespace Brent.Paper2.Nonlinear.OriginalTotal
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K]

def lowerRow (A T c : K) (h : Fin 4) : Fin 4 → K :=
  ![![1/4,0,-(A-T)/(4*c*(A+1)),T*(T+1)/(4*c*(A+T^2))],
    ![0,1/4,A*(T+1)/(4*c*(A+T^2)),T*(A+1)*(A-T)/(4*c*(A+T^2)^2)],
    ![1/4,0,(A+T)/(4*c*(A+1)),-T*(T-1)/(4*c*(A+T^2))],
    ![0,1/4,A*(T-1)/(4*c*(A+T^2)),T*(A+1)*(A+T)/(4*c*(A+T^2)^2)]] h

def lower (A T c : K) (h : Fin 4) : M8 (K := K) :=
  fun i j => if j.val=(i.val+4*(h.val/2))%8 then
    lowerRow A T c h (Fin.ofNat 4 i.val)
  else 0

def upper (b : Base K) (h : Fin 4) : M8 (K := K) :=
  graded b h H

def graphEven (A T c z y : K) : Matrix (Fin 2) (Fin 2) K :=
  z • MarkedGraph.rawP A T c+y • MarkedGraph.rawQ A T

def graphOdd (A T c z y : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => graphEven A T c z y i j*MarkedGraph.had A T i j/(z+1)

def graph (A T c z y : K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => if i.val/2=j.val/2 then
    (if i.val<2 then graphEven A T c z y else graphOdd A T c z y)
      (Fin.ofNat 2 i.val) (Fin.ofNat 2 j.val)
  else 0

def mix (V : Matrix (Fin 4) (Fin 4) K) (t : Fin 4 → M8 (K := K)) (h : Fin 4) : M8 (K := K) :=
  ∑ j : Fin 4,V h j • t j

def graphShift (A T c z y : K) (h : Fin 4) : M8 (K := K) :=
  mix (graph A T c z y) (lower A T c) h

def shiftFromPhysical (b : Base K) (h : Fin 4) : M8 (K := K) :=
  graded b h (fun t h => diag (E t h))

end Brent.Paper2.Nonlinear.OriginalTotal
