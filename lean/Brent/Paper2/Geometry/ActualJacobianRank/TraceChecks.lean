import Brent.Paper2.Geometry.ActualJacobianRank.TraceBinding

namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem steps : ∀ i : Fin 151,checkStep 3 original trace i=true := by
  rw [original_eq_cached, trace_eq_cached]
  decide +kernel

theorem pivots : ∀ i : Fin 151,checkPivot 3 trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem cover : ∀ i : Fin 151,checkCover trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem order : ∀ i : Fin 150,checkOrder trace i=true := by
  rw [trace_eq_cached]
  decide +kernel
end Brent.Paper2.ActualJacobianKernel
