import Brent.Paper2.Nonlinear.RulingParameters
import Mathlib.Tactic.Abel

/-! Root-free receiving map (B) and the actual cubic. The correction
is a parameter until the full-field slot binding is established. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]
structure Input (K : Type*) where
  u : K
  a : K
  b : K
structure Source (K : Type*) where
  base : GraphBase K
  eta : Fin 3 → K
def S (s : Source K) (v : Input K) : M8 (K := K) :=
  let p := ruling s.base (gauge s.base)
  cache (Q s.base+v.u • (p 0 • (1 : M8 (K := K))-p 1 • X s.base))
def L (s : Source K) (v : Input K) : M8 (K := K) := cache (Q s.base*inv (S s v))
def mn (s : Source K) (v : Input K) : K :=
  let p := ruling s.base (gauge s.base)
  v.a*(-cg s.base.physical-v.u*p 1)+v.b*(v.u*p 0-s.base.A)
def oddMix (s : Source K) (v : Input K) : Fin 4 → K :=
  let mp := mixing s.base (gauge s.base) s.eta
  fun j => v.a*mp 0 j+mn s v*mp 1 j+v.b*mp 2 j
def qo (s : Source K) (v : Input K) : K := 1+oddMix s v 0
def receiving (s : Source K) (v : Input K) (h : Fin 4) : M8 (K := K) :=
  let b := s.base.physical
  let r := R b h
  let l := L s v
  let w := oddMix s v
  cache (r+if h=0 then l*(v.a • D b 0+mn s v • D b 1)
    else if h=1 then l*(v.b • D b 0-v.a • D b 1)
    else if h=2 then (qo s v)⁻¹ • (l*(w 1 • D b 2+w 2 • D b 3))
    else (qo s v)⁻¹ • (l*(w 3 • D b 2-w 1 • D b 3)))
def cubicMatrix (s : Source K) (v : Input K) : M8 (K := K) :=
  cache (S s v*R s.base.physical 1+Q s.base*(v.b • D s.base.physical 0-v.a • D s.base.physical 1))
def cubic (s : Source K) (v : Input K) : K :=
  let a := cubicMatrix s v
  SmallDet.det4 (block a 0)-SmallDet.det4 (block a 1)
def aggregate (s : Source K) (v : Input K) (g : Fin 2) (h : Fin 8) : M8 (K := K) :=
  let k := Fin.ofNat 4 h.val
  if g=0 then if h.val<4 then 0 else receiving s v k
  else if h.val<4 then D s.base.physical k
  else shiftInPhysical s.base (gauge s.base) k-receiving s v k
def total (s : Source K) (h : Fin 8) : M8 (K := K) :=
  let k := Fin.ofNat 4 h.val
  if h.val<4 then D s.base.physical k else shiftInPhysical s.base (gauge s.base) k
theorem total_identity (s : Source K) (v : Input K) (h : Fin 8) :
    aggregate s v 0 h+aggregate s v 1 h=total s h := by
  by_cases hh : h.val<4 <;> simp [aggregate,total,hh] <;> abel
/-- The graph multiplier is literally the identity wherever Q is
a unit. This uses the actual root-free source, with no root choice. -/
theorem S_graph_value (s : Source K) (v : Input K) (hu : v.u=0) :
    S s v=Q s.base := by
  simp [S,cache_eq,hu]

theorem L_graph_value (s : Source K) (v : Input K) (hu : v.u=0)
    (hQ : (Q s.base).det≠0) : L s v=1 := by
  rw [L,cache_eq,S_graph_value s v hu,inv_right _ hQ]

/-- At zero receiving coordinates the original receiver is recovered
even before restricting to the open determinant chart. -/
theorem receiving_zero_coordinates (s : Source K) (v : Input K)
    (ha : v.a=0) (hb : v.b=0) (h : Fin 4) :
    receiving s v h=R s.base.physical h := by
  have hmn : mn s v=0 := by simp [mn,ha,hb]
  have hw : ∀ j : Fin 4, oddMix s v j=0 := by
    intro j
    simp [oddMix,ha,hb,hmn]
  fin_cases h <;> simp [receiving,cache_eq,ha,hb,hmn,hw]

def sliceChange (t : Fin 8 → M8 (K:=K)) (h : Fin 8) : M8 (K := K) :=
  if h=6 then t 6+3 • t 7 else t h
end Brent.Paper2.Nonlinear.Receiving
