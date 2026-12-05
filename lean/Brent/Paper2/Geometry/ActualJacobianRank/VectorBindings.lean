import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem decoded_binding_0 : dense (0 : Fin 10) = Decoded.vector0 := by
  decide +kernel

theorem decoded_binding_1 : dense (1 : Fin 10) = Decoded.vector1 := by
  decide +kernel

theorem decoded_binding_2 : dense (2 : Fin 10) = Decoded.vector2 := by
  decide +kernel

theorem decoded_binding_3 : dense (3 : Fin 10) = Decoded.vector3 := by
  decide +kernel

theorem decoded_binding_4 : dense (4 : Fin 10) = Decoded.vector4 := by
  decide +kernel

theorem decoded_binding_5 : dense (5 : Fin 10) = Decoded.vector5 := by
  decide +kernel

theorem decoded_binding_6 : dense (6 : Fin 10) = Decoded.vector6 := by
  decide +kernel

theorem decoded_binding_7 : dense (7 : Fin 10) = Decoded.vector7 := by
  decide +kernel

theorem decoded_binding_8 : dense (8 : Fin 10) = Decoded.vector8 := by
  decide +kernel

theorem decoded_binding_9 : dense (9 : Fin 10) = Decoded.vector9 := by
  decide +kernel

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
