import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding9Data

/-! Independent exact checkpoint checks 0 through 3; only these decisions are elaborated in this module. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding9

set_option maxHeartbeats 0 in
theorem step0 :
    block0.foldl (fun a p => a.set! p.1 p.2) (Array.replicate 2304 (0 : Int)) = state0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step1 :
    block1.foldl (fun a p => a.set! p.1 p.2) state0 = state1 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step2 :
    block2.foldl (fun a p => a.set! p.1 p.2) state1 = state2 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step3 :
    block3.foldl (fun a p => a.set! p.1 p.2) state2 = state3 := by
  decide +kernel

end Binding9

end Brent.Paper2.ActualJacobianKernel
