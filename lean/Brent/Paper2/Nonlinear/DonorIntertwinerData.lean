import Brent.Paper2.Nonlinear.GraphGaugeCore

/-! The original ordered matrix blocks and physical donor intertwiner. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicBalance
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def blockAt (A : M8 (K:=K)) (g h : Fin 2) : M4 (K:=K) :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

def intertwiner (b : GraphBase K) : M8 (K:=K) :=
  D b.physical 2*inv (D b.physical 1)

end Brent.Paper2.Nonlinear.Receiving.CubicBalance
