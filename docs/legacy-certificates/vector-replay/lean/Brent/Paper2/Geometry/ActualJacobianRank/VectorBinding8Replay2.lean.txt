import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Data

/-! Independent exact checkpoint checks 9 through 13; only these decisions are elaborated in this module. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding8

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
    block12.foldl (fun a p => a.set! p.1 p.2) state11 = state12 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step13 :
    block13.foldl (fun a p => a.set! p.1 p.2) state12 = Decoded.vector8 := by
  decide +kernel

end Binding8

end Brent.Paper2.ActualJacobianKernel
