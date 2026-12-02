import Brent.Paper2.Archive.Ambient.Lines

/-! The 32 exterior terms of the sparse source. All terms share
the same denominators in each mode. The third denominator includes
the nine original weight factors; hence the entries are polynomials. -/
namespace Brent.Paper2.Archive.AmbientChart
open scoped AmbientChart
open SparseRat SparsePullback TransportCheck

def exteriorLabels : Fin 32 → Fin 48 := ![0,1,2,4,5,6,7,9,10,12,13,15,17,19,20,22,23,25,26,28,29,30,32,35,36,38,40,41,42,44,45,46]
def coreLabels : Fin 16 → Fin 48 := ![3,8,11,14,16,18,21,24,27,31,33,34,37,39,43,47]

def lineIds : Fin 32 → Fin 6 → Fin 8 :=
  ![![0,0,0,0,0,0],
    ![1,1,1,1,1,1],
    ![2,2,2,2,2,2],
    ![3,3,3,3,3,3],
    ![4,1,4,4,1,4],
    ![5,2,5,5,2,5],
    ![2,4,3,2,4,3],
    ![6,5,1,6,5,1],
    ![5,1,3,5,1,3],
    ![6,3,2,6,3,2],
    ![7,6,2,7,6,2],
    ![6,4,4,6,4,4],
    ![4,6,0,4,6,0],
    ![5,6,6,5,6,6],
    ![0,1,2,0,1,2],
    ![4,3,5,4,3,5],
    ![1,3,6,1,3,6],
    ![0,5,6,0,5,6],
    ![3,7,7,3,7,7],
    ![1,2,0,1,2,0],
    ![7,7,5,7,7,5],
    ![1,4,7,1,4,7],
    ![3,2,4,3,2,4],
    ![2,7,6,2,7,6],
    ![4,5,7,4,5,7],
    ![5,0,7,5,0,7],
    ![6,7,0,6,7,0],
    ![0,4,5,0,4,5],
    ![2,0,1,2,0,1],
    ![7,0,4,7,0,4],
    ![7,5,3,7,5,3],
    ![3,6,1,3,6,1]]
def constants : Fin 32 → Fin 3 → Rat :=
  ![![-2,-2,1],
    ![4,2,1/2],
    ![-2,-2,-1],
    ![4,2,-1],
    ![2,2,1],
    ![-2,-2,1],
    ![-2,-2,-1],
    ![2,2,1/2],
    ![2,2,-1],
    ![-2,2,1],
    ![-2,2,-1],
    ![2,2,1],
    ![-2,2,1],
    ![2,2,1],
    ![2,2,1],
    ![-2,-2,1],
    ![-4,2,1],
    ![2,2,-1],
    ![-4,2,1/2],
    ![-4,2,1],
    ![2,-2,-1],
    ![-4,2,1/2],
    ![4,-2,1],
    ![2,-2,-1],
    ![2,2,1/2],
    ![-2,2,1/2],
    ![2,-2,1],
    ![2,-2,-1],
    ![-2,2,1/2],
    ![-2,-2,1],
    ![2,2,-1],
    ![4,2,1/2]]

def weightFactors : Fin 9 → S :=
  ![t 0,t 1,t 2,t 3,t 4,t 5,t 0+t 1-1,t 2-t 3-1,t 4-t 5-1]
def weightDen : S := prodFin weightFactors
def weightExcluded : Fin 32 → List (Fin 9) :=
  ![[],[],[1,3,5],[],[3],[7],[5],[1],[7],[1],[6],[],[4,6],[6,7,8],[2,5],[],[8],[2,8],[],[1,4],[],[5],[3],[8],[],[0,7],[1,4],[2,5],[0,3],[0,3],[],[6]]
def weightNumer : Fin 32 → S :=
  ![1,1,1,1,t 1,-1,1,t 5,-(t 1),1,1,1,t 0*t 5,t 1*t 3*t 5,t 4,1,-(t 3),-(t 3*t 4),1,t 0,1,t 3,1,-1,1,-(t 1*t 2),t 0*t 5,t 3*t 4,t 2,t 1*t 2,1,t 5]

def weightCleared (q : Fin 32) : S :=
  weightNumer q * product ((List.ofFn (fun i : Fin 9 => i)).filterMap
    (fun i => if i ∈ weightExcluded q then none else some (weightFactors i)))

def outDen : Fin 3 → S :=
  ![t 1*t 2,t 3*t 4,t 5*t 0*weightDen]

def outer (q : Fin 32) (m : Fin 3) (i : Fin 16) : S :=
  let a := Fin.ofNat 4 (i.val/4)
  let b := Fin.ofNat 4 i.val
  c (constants q m) *
  (if m=0 then line0 0 (lineIds q 0) a * line1 1 (lineIds q 1) b
   else if m=1 then line0 1 (lineIds q 2) a * line1 2 (lineIds q 3) b
   else line1 0 (lineIds q 5) a * line0 2 (lineIds q 4) b * weightCleared q)

theorem outDen_mark : ∀ m : Fin 3, mark (outDen m)≠0 := by decide +kernel
theorem label_partition : ∀ q : Fin 48,
    (∃ i, exteriorLabels i=q) ↔ ¬∃ j, coreLabels j=q := by decide
theorem exterior_injective : Function.Injective exteriorLabels := by decide
theorem core_injective : Function.Injective coreLabels := by decide

end Brent.Paper2.Archive.AmbientChart
