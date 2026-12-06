import Brent.Paper2.Residual.RationalNormalJacobian
import Brent.Paper2.Residual.RationalPhysicalJacobianData
import Brent.Paper2.Residual.RationalAnchorBasis

/-! Recover the rational normal by solving the original 64-coordinate
reference/generator linear system. Rather than embedding 164549
decimal characters of the archived solution, use its four free
residue coordinates as rational integers. This is a different
rational representative of the same mod-3943 tangent.
The total derivative and every required residue are checked exactly. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem normal_pivot_checked : ∀ i j : Fin 60,
    (inv normalPivot*normalPivot) i j=(1 : Matrix (Fin 60) (Fin 60) Rat) i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_reduced_residuals : ∀ i : Fin 144, jacobian.mulVec normalVector i=0 := by
  decide +kernel

/-- The original solved vector annihilates the original corrected residual,
using the exact coordinate-matrix representation of that same map. -/
theorem normal_residuals_zero (i : Fin 144) :
    residualOf normalVector i=0 := by
  rw [residualOf_eq_jacobian]
  exact all_reduced_residuals i

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem total_normal_zero : ∀ k i j : I, (normal 0 k+normal 1 k) i j=0 := by
  decide +kernel

def frameDerivative : Matrix (Fin 4) I Rat :=
  !![0,0,0,0,-83100732975/2298956558528,-1180501204389/2298956558528,0,0;
     0,0,0,0,-13735805875/2298956558528,83100732975/2298956558528,0,0;
     0,0,0,0,0,0,5540048865/236447107316,3534206169/168890790940;
     0,0,0,0,0,0,19833242375/472894214632,-70579824855/472894214632]

def velocity (g : Fin 2) (k : Fin 4) : M :=
  cache (normal 0 ⟨k.val,by omega⟩+
    if g=0 then 0 else ∑ l : I, frameDerivative k l • T 0 l)

local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def normalResidues : Fin 64 → F :=
  ![0,0,3740,1810,2355,784,575,2064,3911,3283,2373,2399,1682,176,413,2373,
    2869,355,575,1405,2957,915,3931,3482,1177,295,465,489,2390,2727,2010,3426,
    760,2947,551,267,2566,3661,937,2374,2621,82,624,1136,3882,499,2054,2602,
    2692,3421,1232,2887,1729,2620,892,2409,2903,3024,3128,242,188,3668,1024,2418]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem normal_vector_binding : ∀ i : Fin 64,
    RationalReduction.good (p:=3943) (normalVector i) ∧
      RationalReduction.red (p:=3943) (normalVector i)=normalResidues i := by
  unfold RationalReduction.good
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem velocity_binding : ∀ g : Fin 2, ∀ k : Fin 4, ∀ i j : I,
    RationalReduction.good (p:=3943) (velocity g k i j) ∧
      RationalReduction.red (p:=3943) (velocity g k i j)=ActualAnchor.velocity g k i j := by
  unfold RationalReduction.good
  decide +kernel

end Brent.Paper2.Residual.RationalAnchor
