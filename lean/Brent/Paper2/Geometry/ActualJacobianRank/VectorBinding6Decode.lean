import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding6Data

/-! Bind the sparse blocks to the original packed archive independently of the fold checks. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding6

set_option maxHeartbeats 0 in
theorem original_rows :
    decodeRow (6 : Fin 10) = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 := by
  decide +kernel

end Binding6

end Brent.Paper2.ActualJacobianKernel
