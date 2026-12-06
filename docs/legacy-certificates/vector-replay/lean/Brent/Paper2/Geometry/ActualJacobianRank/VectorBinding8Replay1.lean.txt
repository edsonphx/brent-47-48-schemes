import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Data

/-! Independent exact checkpoint checks 4 through 8; only these decisions are elaborated in this module. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding8

set_option maxHeartbeats 0 in
theorem step4 :
    block4.foldl (fun a p => a.set! p.1 p.2) state3 = state4 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step5 :
    block5.foldl (fun a p => a.set! p.1 p.2) state4 = state5 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step6 :
    block6.foldl (fun a p => a.set! p.1 p.2) state5 = state6 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step7 :
    block7.foldl (fun a p => a.set! p.1 p.2) state6 = state7 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step8 :
    block8.foldl (fun a p => a.set! p.1 p.2) state7 = state8 := by
  decide +kernel

end Binding8

end Brent.Paper2.ActualJacobianKernel
