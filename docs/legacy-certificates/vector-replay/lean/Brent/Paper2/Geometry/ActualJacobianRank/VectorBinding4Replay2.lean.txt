import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding4Data

/-! Independent exact checkpoint checks 8 through 12; only these decisions are elaborated in this module. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding4

set_option maxHeartbeats 0 in
theorem step8 :
    block8.foldl (fun a p => a.set! p.1 p.2) state7 = state8 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step9 :
    block9.foldl (fun a p => a.set! p.1 p.2) state8 = state9 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step10 :
    block10.foldl (fun a p => a.set! p.1 p.2) state9 = state10 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step11 :
    block11.foldl (fun a p => a.set! p.1 p.2) state10 = state11 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step12 :
    block12.foldl (fun a p => a.set! p.1 p.2) state11 = Decoded.vector4 := by
  decide +kernel

end Binding4

end Brent.Paper2.ActualJacobianKernel
