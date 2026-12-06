import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Decode
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Replay0
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Replay1
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Replay2

/-! Assemble the original decoder equality from separately kernel-checked certificates. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding8

set_option maxHeartbeats 0 in
theorem checked : dense (8 : Fin 10) = Decoded.vector8 := by
  unfold dense
  rw [original_rows]
  simp only [List.foldl_append, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]

end Binding8

theorem decoded_binding_8 : dense (8 : Fin 10) = Decoded.vector8 :=
  Binding8.checked

end Brent.Paper2.ActualJacobianKernel
