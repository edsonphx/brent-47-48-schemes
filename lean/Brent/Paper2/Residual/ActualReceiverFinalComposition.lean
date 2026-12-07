import Brent.Paper2.Residual.ActualReceiverCyclic
import Brent.Paper2.Geometry.MovingCoreDimensionTransfer

/-! Composition from exact chart evaluations. Polynomial divisibility
is sufficient, but not necessary: the coefficient operator can instead
give a zero directly at the actual formal root. The two routes share the
same cyclicity and the same marked geometric descent. -/
namespace Brent.Paper2.Residual.ActualReceiverFinalComposition
open Nonlinear Receiving
open ActualReceiverRemainder (M value iRef ev N_value ref_nonzero cross_of_scaled_middle)
open ActualReceiverBlockCertificate
open ActualReceiverCyclic (remaining_cross)
noncomputable section

theorem commute_of_evaluated_block (i j : Fin 4)
    (hz : (blockNumerator i j).map ev=0) :
    Commute (value i*inv iRef) (value j*inv iRef) := by
  have he : (ActualReceiverAffine.N i).map ev*blockAdj referenceValue*
      (ActualReceiverAffine.N j).map ev=
      (ActualReceiverAffine.N j).map ev*blockAdj referenceValue*
      (ActualReceiverAffine.N i).map ev := by
    apply sub_eq_zero.mp
    simpa only [blockNumerator,Matrix.map_mul,Matrix.map_sub,
      blockAdj_map,referenceValue] using hz
  have hcross := cross_of_scaled_middle i j (blockAdj referenceValue)
    (block referenceValue 0).det
    (block_det_nonzero _ referenceValue_even ref_nonzero 0)
    (blockAdj_scaled _ referenceValue_even referenceValue_balanced ref_nonzero)
    he
  have hr := congrArg (fun X : M => X*inv iRef) hcross
  simpa only [mul_assoc] using hr

theorem receiving_of_two_commutes
    (h02 : Commute (value 0*inv iRef) (value 2*inv iRef))
    (h23 : Commute (value 2*inv iRef) (value 3*inv iRef)) :
    ActualPhysicalClosure.ReceivingCompatible :=
  ActualReceiverRemainder.receiving_of_commutes h02
    (remaining_cross h02 h23) h23

theorem receiving_of_evaluated_blocks
    (h02 : (blockNumerator 0 2).map ev=0)
    (h23 : (blockNumerator 2 3).map ev=0) :
    ActualPhysicalClosure.ReceivingCompatible :=
  receiving_of_two_commutes (commute_of_evaluated_block 0 2 h02)
    (commute_of_evaluated_block 2 3 h23)

theorem dimension_and_rank_of_two_commutes
    (h02 : Commute (value 0*inv iRef) (value 2*inv iRef))
    (h23 : Commute (value 2*inv iRef) (value 3*inv iRef)) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (receiving_of_two_commutes h02 h23)

theorem dimension_and_rank_of_evaluated_blocks
    (h02 : (blockNumerator 0 2).map ev=0)
    (h23 : (blockNumerator 2 3).map ev=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (receiving_of_evaluated_blocks h02 h23)

end
end Brent.Paper2.Residual.ActualReceiverFinalComposition
