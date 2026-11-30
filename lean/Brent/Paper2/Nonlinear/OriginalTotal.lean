import Brent.Paper2.Nonlinear.OriginalFrames
import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.MarkedGraph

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

def lower (A T c : K) (h : Fin 4) : M8 :=
  fun i j => if j.val=(i.val+4*(h.val/2))%8 then
    lowerRow A T c h (Fin.ofNat 4 i.val)
  else 0

def upper (b : Base K) (h : Fin 4) : M8 :=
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

def mix (V : Matrix (Fin 4) (Fin 4) K) (t : Fin 4 → M8) (h : Fin 4) : M8 :=
  ∑ j : Fin 4,V h j • t j

def graphShift (A T c z y : K) (h : Fin 4) : M8 :=
  mix (graph A T c z y) (lower A T c) h

def shiftFromPhysical (b : Base K) (h : Fin 4) : M8 :=
  graded b h (fun t h => diag (E t h))

/-- Correct graph base conversion: y is the original graph
coordinate; w is the coefficient variable used by PhysicalSource. -/
def physicalBase (A T s r z y : K) : Base K :=
  ⟨A,T,s,r,z,4*A*T*y/(A+T)^2-z⟩

/-- Generic graph-shift identity. This is checked entrywise as a
rational identity, retaining all six independent base parameters.
The nonzero assumptions are precisely the generic denominator open. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem graph_shift_binding [CharZero K] (A T s r z y : K)
    (hA : A≠0) (hT : T≠0) (hA1 : A+1≠0)
    (hAT : A-T≠0) (hATp : A+T≠0) (hTp : T+1≠0)
    (hk : A+T^2≠0) (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0)
    (hy : y≠0) (hw : (physicalBase A T s r z y).w≠0)
    (hwz : (physicalBase A T s r z y).w+z≠0)
    (hG : G (physicalBase A T s r z y)≠0)
    (hc : ActualGraph.cgraph A T z y≠0) (hg : ActualGraph.g1 A T z y≠0)
    (h : Fin 4) :
    graphShift A T (ActualGraph.cgraph A T z y) z y h=
      shiftFromPhysical (physicalBase A T s r z y) h := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [graphShift,mix,graph,graphEven,graphOdd,lower,lowerRow,shiftFromPhysical,
      graded,diag,E,Eraw,columnSign,physicalBase,flip,MarkedGraph.rawP,MarkedGraph.rawQ,
      MarkedGraph.had,ActualGraph.cgraph,ActualGraph.g1,ActualGraph.g0,
      ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,
      G,G0,f,W,L,PhysicalSource.k,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.add_apply,Fin.sum_univ_four,smul_eq_mul] <;>
    field_simp [hA,hT,hA1,hAT,hATp,hTp,hk,hz,hz1,hz2,hy,hw,hwz,hG,hc,hg] <;> ring

end Brent.Paper2.Nonlinear.OriginalTotal
