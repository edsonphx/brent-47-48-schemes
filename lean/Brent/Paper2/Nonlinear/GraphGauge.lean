import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.VertexData
import Brent.Paper2.Residual.CertifiedInverse

/-! Root-free graph gauge from the original graph_regenerate.py.
The inverse evaluator uses a checked Gaussian fast path and an
adjugate fallback; its generic left/right inverse laws are proved. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]
abbrev M2 := Matrix (Fin 2) (Fin 2) K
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
def adj (a : M2 (K:=K)) : M2 (K:=K) := !![a 1 1,-a 0 1;-a 1 0,a 0 0]
def det (a : M2 (K:=K)) : K := a 0 0*a 1 1-a 0 1*a 1 0
def tr (a : M2 (K:=K)) : K := a 0 0+a 1 1
structure GraphBase (K : Type*) where
  A : K
  T : K
  s : K
  r : K
  z : K
  y : K
def GraphBase.physical (b : GraphBase K) : PhysicalSource.Base K :=
  OriginalTotal.physicalBase b.A b.T b.s b.r b.z b.y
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
  let V := cache ((1+av) • (1 : M2)+bv • B)
  let J : M2 := !![0,-A;1,0]
  let e := av*av+h*av*bv+d*bv*bv
  let ea := 2*av+h*bv
  let eb := h*av+2*d*bv
  let ll := 1+2*av+h*bv
  let fa := z*((1+ea)*ll+2*(av+e))+2*(ll+e)+2*av*(2+ea)
  let fb := z*(eb*ll+h*(av+e))+2*av*(h+eb)
  let tg := cache (inv (V*J)*(fb • (1 : M2)-fa • B))
  let Had := MarkedGraph.had A T
  let Bo := cache ((fun i j => Q i j*Had i j)*inv (fun i j => Y i j*Had i j))
  let lv := 1+2*av+z*h*bv/(z+1)
  let N := cache ((1+av+h*bv) • (1 : M2)-((z+1)*bv) • Bo)
  let Vo := cache (lv⁻¹ • adj N)
  ⟨B,Bo,V,Vo,J,tg,h,d,av,bv,lv⟩
def mix2 (a : M2 (K:=K)) (t : Fin 4 → M8 (K:=K)) (h : Fin 4) : M8 :=
  ∑ j : Fin 2,a (Fin.ofNat 2 h.val) j • t (Fin.ofNat 4 (2*(h.val/2)+j.val))
def blockdiag (a b : M2 (K:=K)) : M4 :=
  fun i j => if i.val/2=j.val/2 then
    (if i.val<2 then a else b) (Fin.ofNat 2 i.val) (Fin.ofNat 2 j.val) else 0
def vertexFrame (g : Gauge K) : M4 := blockdiag (g.V*g.J) (g.Vo*g.J)
def shiftInPhysical (b : GraphBase K) (g : Gauge K) (h : Fin 4) : M8 :=
  cache (mix2 (if h.val<2 then inv (g.V*g.J) else inv (g.Vo*g.J))
    (OriginalTotal.shiftFromPhysical b.physical) h)
end Brent.Paper2.Nonlinear.Receiving
