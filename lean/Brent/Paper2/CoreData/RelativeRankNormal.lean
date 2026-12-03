import Brent.Paper2.CoreData.RelativeTangentRank
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact first-mode rank-four normal constraints, restricted to
the four fixed-target tangent directions. No integration of a
normal vector is asserted. -/
namespace Brent.Paper2.ActualCore.RelativeTangent
open RelativeAnchorTarget

def A (g : Fin 2) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => factor (MarkedSpectral.orderedLabel g j,.u,i)

def velocity (k : Fin 4) (g : Fin 2) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => ∑ c : Fin 352,
    if AnchoredTangent.freeSlot c=(MarkedSpectral.orderedLabel g j,.u,i)
    then T c k else 0

def left (g : Fin 2) : Matrix (Fin 4) (Fin 8) Rat :=
  if g=0 then !![0,1,0,0,0,0,0,0;
    0,0,0,0,0,1,0,0;
    0,0,0,0,0,0,1,0;
    -57/8,0,0,2793/32,0,0,0,1] else !![1,0,0,0,0,0,0,0;
    0,0,1,0,0,0,0,0;
    0,0,0,1,0,0,0,0;
    0,0,0,0,1,0,0,0]

def right (g : Fin 2) : Matrix (Fin 8) (Fin 4) Rat :=
  if g=0 then (!![-4702253/512246,-57/8,-247487/31362,57/8,1,0,0,0;
    4106375/41816,2793/32,10590125/125448,-2793/32,0,1,0,0;
    -247487/31362,-57/8,-247487/31362,49/8,0,0,1,0;
    -216125/31362,-57/8,-216125/31362,49/8,0,0,0,1]).transpose
  else (!![57/8,216125/31362,-57/8,-247487/31362,1,0,0,0;
    -247487/31362,-5630329250/737681283,216125/31362,5630329250/737681283,0,1,0,0;
    49/8,216125/31362,-49/8,-247487/31362,0,0,1,0;
    -247487/31362,-15282322250/1721256327,216125/31362,15282322250/1721256327,0,0,0,1]).transpose

def normal (g : Fin 2) : Matrix (Fin 4 × Fin 4) (Fin 4) Rat :=
  fun ij k => (left g*velocity k g*right g) ij.1 ij.2

def covector (g : Fin 2) : Fin 4 → Rat :=
  if g=0 then ![247487/54112,8/171,0,-41111107/69246450]
  else ![0,0,2681451/91000,15681/13528]

def weights (g : Fin 2) : Fin 4 × Fin 4 → Rat :=
  fun ij => (if g=0 then ![0,0,1,216125/247487,-893817/989948,43797033/3959792,0,0,-893817/989948,0,-893817/989948,0,0,-131391099/3959792,0,0]
    else ![1,0,49/57,0,45500/47043,-45042634000/42047833131,0,0,4/57,0,4/57,0,0,0,45500/47043,-6434662000/5163768981]) (Fin.ofNat 16 (4*ij.1.val+ij.2.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem left_annihilates : ∀ g : Fin 2, ∀ i j, (left g*A g) i j=0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem right_annihilates : ∀ g : Fin 2, ∀ i j, (A g*right g) i j=0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normal_factor : ∀ g : Fin 2, ∀ ij k,
    normal g ij k=weights g ij*covector g k := by decide +kernel

theorem nonzero_covectors :
    covector 0 0≠0 ∧ covector 1 2≠0 := by decide

theorem nonzero_weights :
    weights 0 (0,2)=1 ∧
    weights 1 (0,0)=1 := by decide

end Brent.Paper2.ActualCore.RelativeTangent
