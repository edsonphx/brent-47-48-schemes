import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding2Decode
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding2Replay0
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding2Replay1
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding2Replay2

/-! Assemble the original decoder equality from separately kernel-checked certificates. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding2

set_option maxHeartbeats 0 in
theorem checked : dense (2 : Fin 10) = Decoded.vector2 := by
  unfold dense
  rw [original_rows]
  simp only [List.foldl_append, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11]

end Binding2

theorem decoded_binding_2 : dense (2 : Fin 10) = Decoded.vector2 :=
  Binding2.checked

end Brent.Paper2.ActualJacobianKernel
