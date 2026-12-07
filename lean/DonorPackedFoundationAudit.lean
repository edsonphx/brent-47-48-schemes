import Brent.Paper2.Nonlinear.DonorPackedFrame
import Brent.Paper2.Nonlinear.DonorPackedInventory

/-! Focused kernel controls. They are source candidates until this
audit and its exact dependency cone have actually passed. -/

namespace Brent.Paper2.Nonlinear.DonorPackedControls
open Brent.Paper2.Archive
open DonorPackedTree (Tree)
open SparseExpression (Expression)

def toy : Tree := .add
  (.leaf [DonorSparseInteger.mkTerm ⟨0,0,0,0,0,0⟩ 12])
  (.leaf [DonorSparseInteger.mkTerm ⟨0,0,1,0,0,0⟩ 12])

theorem slice_improves_mass :
    DonorPackedTree.mass toy = 24 ∧ DonorPackedSlice.bound toy = 12 := by
  decide +kernel

theorem content_reduces_radix :
    DonorPackedContent.positiveContent toy = 12 ∧ DonorPackedContent.bits toy = 1 := by
  decide +kernel

theorem positive_control :
    DonorPackedContent.check (.sub toy toy) = true := by
  decide +kernel

theorem negative_control :
    DonorPackedContent.check (.sub toy (DonorPackedTree.natural 1)) = false := by
  decide +kernel

-- z^15 and w have the same numerical encoding key. The output support
-- violates the width condition, so even a zero packed value is rejected.
def collision : Tree := .sub
  (.leaf [DonorSparseInteger.mkTerm ⟨0,0,15,0,0,0⟩ 1])
  (.leaf [DonorSparseInteger.mkTerm ⟨0,0,0,1,0,0⟩ 1])

theorem mixed_radix_collision_rejected :
    (DonorPackedTree.packedBits (DonorPackedContent.bits collision) collision).value = 0 ∧
      DonorPackedContent.check collision = false := by
  decide +kernel

theorem memo_positive :
    (DonorPackedDag.checkCached (.sub toy toy) []).1 = true := by
  decide +kernel

theorem memo_reuses_root :
    (DonorPackedDag.replay 4 toy (DonorPackedDag.replay 4 toy []).2).2.length =
      (DonorPackedDag.replay 4 toy []).2.length := by
  decide +kernel

theorem memo_hash_collision_rejected :
    (DonorPackedDag.lookup 4 (DonorPackedDag.fingerprint toy) toy
      [⟨4, DonorPackedDag.fingerprint toy, DonorPackedTree.one, ⟨0,0⟩⟩]).isNone = true := by
  decide +kernel

theorem source_positive :
    DonorPackedFrame.checkWithSlots [(0,0),(1,0)]
      (.add (.atom 0) (.atom 4)) (.add (.atom 4) (.atom 0)) = true := by
  decide +kernel

theorem complement_rejected :
    DonorPackedFrame.checkWithSlots [(0,0)]
      (.add .one (.atom 4)) .one = false := by
  decide +kernel

end Brent.Paper2.Nonlinear.DonorPackedControls

open Brent.Paper2.Nonlinear
#print axioms Brent.Paper2.Nonlinear.DonorPackedSoundness.key_injective_box
#print axioms Brent.Paper2.Nonlinear.DonorPackedSlice.bound_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedContent.coeff_dvd
#print axioms Brent.Paper2.Nonlinear.DonorPackedContent.zero_of_packed_content
#print axioms Brent.Paper2.Nonlinear.DonorPackedContent.evaluate_zero_of_check
#print axioms Brent.Paper2.Nonlinear.DonorPackedDag.lookup_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedDag.replay_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedFrame.checkSlotsMemo_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedFrame.equal_of_checkWithSlots
#print axioms Brent.Paper2.Nonlinear.DonorPackedInventory.slot_count
#print axioms Brent.Paper2.Nonlinear.DonorPackedInventory.slot_unique
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.slice_improves_mass
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.content_reduces_radix
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.positive_control
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.negative_control
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.mixed_radix_collision_rejected
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.memo_positive
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.memo_reuses_root
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.memo_hash_collision_rejected
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.source_positive
#print axioms Brent.Paper2.Nonlinear.DonorPackedControls.complement_rejected
