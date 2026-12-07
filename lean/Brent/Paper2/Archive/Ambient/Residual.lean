import Brent.Paper2.Archive.Ambient.Outer
import Brent.Paper2.Archive.Ambient.Embedding
import Brent.Paper2.Archive.Transport.Data

/-! Full cleared ambient residual. The sparse source uses target
scale 4. The order of all three coordinates is the archive order,
not the cyclic order of the fixed marked embedding. -/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat SparsePullback TransportCheck
open scoped AmbientChart BigOperators

def tensorEntry (i j k : Fin 16) : S :=
  if i.val%4=j.val/4 ∧ i.val/4=k.val/4 ∧ j.val%4=k.val%4
  then 4 else 0

def denominator : S := outDen 0*outDen 1*outDen 2

def residual (i j k : Fin 16) : S :=
  denominator*tensorEntry i j k -
    normal (sumFin fun q : Fin 32 => outer q 0 i*outer q 1 j*outer q 2 k)

def flatten0 (i j k : Fin 16) : S :=
  normal (sumFin fun a : Fin 8 => emb 0 i a * residual (pivots 0 a) j k)
def flatten1 (i j k : Fin 16) : S :=
  normal (sumFin fun a : Fin 8 => emb 1 j a * residual i (pivots 1 a) k)
def flatten2 (i j k : Fin 16) : S :=
  normal (sumFin fun a : Fin 8 => emb 2 k a * residual i j (pivots 2 a))

def flattenCheck (m : Fin 3) (i j k : Fin 16) : Bool :=
  eqCheck (embDen m*residual i j k) (![flatten0 i j k,flatten1 i j k,flatten2 i j k] m)

def projectedCheck (a b c : Fin 8) : Bool :=
  let e : Equation := (a,b,c)
  eqCheck (ActualTransport.actual.tensorDen e * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
    (denominator * ActualTransport.actual.tensorNum e)

theorem denominator_mark : mark denominator≠0 := by
  have hm (a b : S) : mark (a*b)=mark a*mark b := by
    rw [← eval_mark (a*b), denote_mulP, map_mul, eval_mark a, eval_mark b]
  rw [denominator, hm (outDen 0 * outDen 1) (outDen 2),
    hm (outDen 0) (outDen 1)]
  exact mul_ne_zero (mul_ne_zero (outDen_mark 0) (outDen_mark 1))
    (outDen_mark 2)

end Brent.Paper2.Archive.AmbientChart
