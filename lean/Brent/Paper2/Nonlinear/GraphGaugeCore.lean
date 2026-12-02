import Brent.Paper2.Nonlinear.MatrixTwoByTwo
import Brent.Paper2.Nonlinear.GraphBaseCoordinates
import Brent.Paper2.GraphMatrixCoordinates
import Brent.Paper2.Residual.CertifiedInverse

/-! Original certified inverse and root-free graph gauge, separated
from the downstream eight-dimensional physical construction. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]
def cache {n m : Nat} (a : Matrix (Fin n) (Fin m) K) :
    Matrix (Fin n) (Fin m) K :=
  let v := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin m => a i j
  fun i j => (v.getD i.val #[]).getD j.val 0
theorem cache_eq {n m : Nat} (a : Matrix (Fin n) (Fin m) K) :
    cache a = a := by
  ext i j
  simp [cache,Array.getD,Fin.isLt]

def inv {n : Nat} (a : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Residual.InverseReplay.certified (cache a)

theorem inv_left {n : Nat} (a : Matrix (Fin n) (Fin n) K) (h : a.det≠0) :
    inv a*a=1 := by
  rw [inv,cache_eq]
  exact Residual.InverseReplay.certified_left a h

theorem inv_right {n : Nat} (a : Matrix (Fin n) (Fin n) K) (h : a.det≠0) :
    a*inv a=1 := by
  rw [inv,cache_eq]
  exact Residual.InverseReplay.certified_right a h

theorem inv_of_left {n : Nat} (a b : Matrix (Fin n) (Fin n) K) (h : b*a=1) :
    inv a=b := by
  rw [inv,cache_eq]
  exact Residual.InverseReplay.certified_of_left a b h

theorem inv_of_right {n : Nat} (a b : Matrix (Fin n) (Fin n) K) (h : a*b=1) :
    inv a=b := by
  rw [inv,cache_eq]
  exact Residual.InverseReplay.certified_of_right a b h
def GraphBase.c (b : GraphBase K) : K := ActualGraph.cgraph b.A b.T b.z b.y
structure Gauge (K : Type*) where
  B : Matrix (Fin 2) (Fin 2) K
  Bo : Matrix (Fin 2) (Fin 2) K
  V : Matrix (Fin 2) (Fin 2) K
  Vo : Matrix (Fin 2) (Fin 2) K
  J : Matrix (Fin 2) (Fin 2) K
  tg : Matrix (Fin 2) (Fin 2) K
  h : K
  d : K
  av : K
  bv : K
  lv : K
def gauge (b : GraphBase K) : Gauge K :=
  let A := b.A; let T := b.T; let z := b.z
  let Q := MarkedGraph.rawQ A T
  let P := MarkedGraph.rawP A T b.c
  let Y := cache (z • P+b.y • Q)
  let B := cache (Q*inv Y)
  let h := tr B
  let d := det B
  let den := 4*d*(z+1)^2-h*h*z*(z+2)
  let av := -2*d*(z+1)*(z+2)/den
  let bv := h*z*(z+2)/den
  let V := cache ((1+av) • (1 : M2 (K := K))+bv • B)
  let J : M2 (K := K) := !![0,-A;1,0]
  let e := av*av+h*av*bv+d*bv*bv
  let ea := 2*av+h*bv
  let eb := h*av+2*d*bv
  let ll := 1+2*av+h*bv
  let fa := z*((1+ea)*ll+2*(av+e))+2*(ll+e)+2*av*(2+ea)
  let fb := z*(eb*ll+h*(av+e))+2*av*(h+eb)
  let tg := cache (inv (V*J)*(fb • (1 : M2 (K := K))-fa • B))
  let Had := MarkedGraph.had A T
  let Bo := cache (Matrix.of (fun i j => Q i j*Had i j)*
    inv (Matrix.of (fun i j => Y i j*Had i j)))
  let lv := 1+2*av+z*h*bv/(z+1)
  let N := cache ((1+av+h*bv) • (1 : M2 (K := K))-((z+1)*bv) • Bo)
  let Vo := cache (lv⁻¹ • adj N)
  ⟨B,Bo,V,Vo,J,tg,h,d,av,bv,lv⟩
end Brent.Paper2.Nonlinear.Receiving
