import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding7Decode
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding7Replay0
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding7Replay1
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding7Replay2

/-! Assemble the original decoder equality from separately kernel-checked certificates. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding7

set_option maxHeartbeats 0 in
theorem checked : dense (7 : Fin 10) = Decoded.vector7 := by
  unfold dense
  rw [original_rows]
  simp only [List.foldl_append, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]

end Binding7

theorem decoded_binding_7 : dense (7 : Fin 10) = Decoded.vector7 :=
  Binding7.checked

end Brent.Paper2.ActualJacobianKernel
