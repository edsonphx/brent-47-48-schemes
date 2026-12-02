import Brent.Paper2.Nonlinear.GraphGaugeCore

/-! The original two-by-two matrix defining the receiving ruling. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualRulingRatio
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rulingMatrix (b : GraphBase K) : M2 (K:=K) :=
  let t := (gauge b).tg 1 1
  let e := -(gauge b).tg 1 0
  !![t,b.A*e;e,t-cg b.physical*e]

end Brent.Paper2.Nonlinear.Receiving.ActualRulingRatio
