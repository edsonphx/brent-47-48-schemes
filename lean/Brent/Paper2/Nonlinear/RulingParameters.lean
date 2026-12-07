import Brent.Paper2.Nonlinear.GraphGauge
import Brent.Paper2.Nonlinear.SmallDet
import Mathlib.Tactic.LinearCombination
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]
def block (m : M8 (K:=K)) (g : Fin 2) : M4 (K := K) :=
  fun i j => m (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))
def X (b : GraphBase K) : M8 (K := K) := cache (D b.physical 0*inv (D b.physical 1))
def Q (b : GraphBase K) : M8 (K := K) :=
  let x := X b
  cache (x*x-cg b.physical • x-b.A • (1 : M8 (K := K)))
def powers (A c : K) : Nat → K × K
  | 0 => (1,0)
  | n+1 => let v := powers A c n; (A*v.2,v.1-c*v.2)
def quarticRemainder (b : GraphBase K) : Fin 2 → K :=
  let a := -block (X b) 0
  fun j => ∑ i : Fin 5, SmallDet.coeff a i.val *
    (if j=0 then (powers b.A (cg b.physical) i.val).1 else (powers b.A (cg b.physical) i.val).2)
def ruling (b : GraphBase K) (g : Gauge K) : Fin 2 → K :=
  let b0 := g.tg 1 1
  let b1 := -g.tg 1 0
  (inv (!![b0,b.A*b1;b1,b0-cg b.physical*b1] : M2 (K := K))).mulVec (quarticRemainder b)
def boundaryVector (b : GraphBase K) (i : Fin 3) : M2 (K := K) :=
  if i=0 then !![1,-cg b.physical;0,-1] else if i=2 then !![0,-b.A;1,0] else 0
def boundaryRow (b : GraphBase K) (g : Gauge K) (i : Fin 3) : Fin 4 → K :=
  if i=1 then 0 else
  let Y := cache (g.V*g.J*boundaryVector b i)
  let beta := Y 0 1/g.B 0 1
  let alpha := Y 0 0-beta*g.B 0 0
  let ell := (2*alpha+b.z*g.h*beta/(b.z+1))/g.lv
  let N := (alpha+g.h*beta) • (1 : M2 (K := K))-((b.z+1)*beta) • g.Bo
  let Ao := cache (inv (g.Vo*g.J)*(g.lv⁻¹ • adj N-ell • g.Vo))
  ![ell,Ao 0 0,Ao 0 1,Ao 1 0]
def xi (b : GraphBase K) : Fin 3 → K := ![cg b.physical,1,b.A]
def mixing (b : GraphBase K) (g : Gauge K) (eta : Fin 3 → K) : Matrix (Fin 3) (Fin 4) K :=
  fun i j => boundaryRow b g i j+xi b i*(![0,eta 0,eta 1,eta 2] : Fin 4 → K) j
theorem mixing_boundary (b : GraphBase K) (g : Gauge K) (eta : Fin 3 → K)
    (a m d : K) (h : cg b.physical*a+m+b.A*d=0) (j : Fin 4) :
    (∑ i : Fin 3, (![a,m,d] : Fin 3 → K) i*mixing b g eta i j)=
    ∑ i : Fin 3, (![a,m,d] : Fin 3 → K) i*boundaryRow b g i j := by
  simp [mixing,xi,Fin.sum_univ_three]
  linear_combination (![0,eta 0,eta 1,eta 2] : Fin 4 → K) j*h
end Brent.Paper2.Nonlinear.Receiving
