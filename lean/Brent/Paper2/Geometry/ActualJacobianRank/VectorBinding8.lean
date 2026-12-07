import Brent.Paper2.Geometry.ActualJacobianRank.VectorBinding8Decode
import Brent.Paper2.Geometry.ActualJacobianRank.VectorLinearDecode

/-! The original sparse row, its strictly increasing indices, and the exact
gap expansion are separately checked. The generic bridge retains the old
array-fold semantics without evaluating the array writes. -/
namespace Brent.Paper2.ActualJacobianKernel
namespace Binding8
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem ordered : orderedWithin 2304 0 (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13) = true := by
  decide +kernel

private theorem expanded :
    (expandGaps 2304 0 (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13)).toArray = Decoded.vector8 := by
  -- The kernel's array equality uses indexed access to the underlying lists.
  -- Compare the lists directly, then recover the same exact array equality.
  apply Array.toList_inj.mp
  change expandGaps 2304 0 (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13) = Decoded.vector8.toList
  decide +kernel

theorem checked : dense (8 : Fin 10) = Decoded.vector8 := by
  unfold dense
  rw [original_rows]
  exact (fold_eq_expand 2304 _ ordered).trans expanded

end Binding8

theorem decoded_binding_8 : dense (8 : Fin 10) = Decoded.vector8 :=
  Binding8.checked

end Brent.Paper2.ActualJacobianKernel
