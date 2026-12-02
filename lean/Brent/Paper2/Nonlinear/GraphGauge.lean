import Brent.Paper2.Nonlinear.GraphGaugeCore
import Brent.Paper2.Nonlinear.OriginalFrames
import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.MarkedGraph
import Brent.Paper2.Nonlinear.MatrixTwoByTwo
import Brent.Paper2.Nonlinear.PhysicalGraphShiftData
import Brent.Paper2.Nonlinear.GraphBaseCoordinates
import Brent.Paper2.Nonlinear.VertexData
import Brent.Paper2.Residual.CertifiedInverse

/-! Root-free graph gauge from the original graph_regenerate.py.
The inverse evaluator uses a checked Gaussian fast path and an
adjugate fallback; its generic left/right inverse laws are proved. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]
def mix2 (a : M2 (K:=K)) (t : Fin 4 → M8 (K:=K)) (h : Fin 4) : M8 (K := K) :=
  ∑ j : Fin 2,a (Fin.ofNat 2 h.val) j • t (Fin.ofNat 4 (2*(h.val/2)+j.val))
def blockdiag (a b : M2 (K:=K)) : M4 (K := K) :=
  fun i j => if i.val/2=j.val/2 then
    (if i.val<2 then a else b) (Fin.ofNat 2 i.val) (Fin.ofNat 2 j.val) else 0
def vertexFrame (g : Gauge K) : M4 (K := K) := blockdiag (g.V*g.J) (g.Vo*g.J)
def shiftInPhysical (b : GraphBase K) (g : Gauge K) (h : Fin 4) : M8 (K := K) :=
  cache (mix2 (if h.val<2 then inv (g.V*g.J) else inv (g.Vo*g.J))
    (OriginalTotal.shiftFromPhysical b.physical) h)
end Brent.Paper2.Nonlinear.Receiving
