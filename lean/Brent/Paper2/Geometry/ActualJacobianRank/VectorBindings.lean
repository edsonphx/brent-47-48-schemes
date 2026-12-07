import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding0
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding1
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding2
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding3
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding4
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding5
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding6
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding7
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8
import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding9

namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dense_binding (i : Fin 10) : dense i = cachedDense i := by
  fin_cases i
  · exact decoded_binding_0
  · exact decoded_binding_1
  · exact decoded_binding_2
  · exact decoded_binding_3
  · exact decoded_binding_4
  · exact decoded_binding_5
  · exact decoded_binding_6
  · exact decoded_binding_7
  · exact decoded_binding_8
  · exact decoded_binding_9

end
end Brent.Paper2.ActualJacobianKernel
