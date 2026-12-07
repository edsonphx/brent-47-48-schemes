import Brent.Paper2.Nonlinear.DonorPackedBatch
import Brent.Paper2.Nonlinear.DonorPackedInventory

/-! Small closed kernel controls for the flat global DAG, separate
from the potentially expensive original-residue certificate. -/
namespace Brent.Paper2.Nonlinear.DonorPackedGlobalControls
open Brent.Paper2.Archive
open DonorPackedTree (Tree)

def left : Tree := .leaf
  [DonorSparseInteger.mkTerm ⟨1,0,0,0,0,0⟩ 1,
   DonorSparseInteger.mkTerm ⟨1,0,1,0,0,0⟩ 1,
   DonorSparseInteger.mkTerm ⟨0,0,1,0,0,0⟩ 1]

def right : Tree := .leaf
  [DonorSparseInteger.mkTerm ⟨0,1,0,0,0,0⟩ 1,
   DonorSparseInteger.mkTerm ⟨0,1,0,1,0,0⟩ 1,
   DonorSparseInteger.mkTerm ⟨0,0,0,1,0,0⟩ 1]

def toy : Tree := .mul left right

theorem slice_bound_strict_improvement :
    DonorPackedSlice.bound toy = 3 ∧
      (DonorPackedGlobal.ofTree toy).bound = 2 := by
  decide +kernel

theorem all_roots_share_nodes :
    let s := DonorPackedGlobal.statistics [toy,toy,.sub toy toy]
    s.roots = 3 ∧ s.packedNodes = 4 ∧ s.largeMultiplications = 1 := by
  decide +kernel

theorem shared_positive :
    DonorPackedGlobal.checkForest [.sub toy toy,.sub toy toy] = true := by
  decide +kernel

theorem shared_negative :
    DonorPackedGlobal.checkForest [.sub toy toy,toy] = false := by
  decide +kernel

def collision : Tree := .sub
  (.leaf [DonorSparseInteger.mkTerm ⟨0,0,15,0,0,0⟩ 1])
  (.leaf [DonorSparseInteger.mkTerm ⟨0,0,0,1,0,0⟩ 1])

theorem packed_collision_rejected :
    DonorPackedGlobal.checkForest [collision] = false := by
  decide +kernel

theorem batch_positive :
    DonorPackedBatch.check
      [⟨[(0,0),(1,0)],.add (.atom 0) (.atom 4),.add (.atom 4) (.atom 0)⟩,
       ⟨[(0,0)],.multiply (.atom 0) (.atom 1),.multiply (.atom 1) (.atom 0)⟩]
    = true := by
  decide +kernel

theorem batch_complement_rejected :
    DonorPackedBatch.check
      [⟨[(0,0)],.add .one (.atom 4),.one⟩] = false := by
  decide +kernel

/-- The commuted physical products intern to the same node. -/
theorem canonical_mul_reuses_node :
    (DonorPackedGlobal.statistics [.mul left right,.mul right left]).packedNodes = 3 := by
  decide +kernel

theorem canonical_cancel :
    (DonorPackedCanonical.normalize (.sub toy toy)).2 = DonorPackedTree.zero := by
  decide +kernel

/-- Exercise reference counts without the canonical subtraction shortcut. -/
theorem live_repeated_operands :
    DonorPackedGlobal.checkForestLive [.sub toy toy,.sub toy toy] = true := by
  decide +kernel

theorem live_retains_only_root :
    let g := DonorPackedGlobal.topology [toy]
    match DonorPackedLive.run (DonorPackedFast.packing 4) g.2.toList
        ⟨#[],DonorPackedLive.referenceCounts g.1 g.2⟩ with
    | none => False
    | some s => (DonorPackedLive.lookup s.values 0).isNone = true ∧
      (DonorPackedLive.lookup s.values 1).isNone = true ∧
      (DonorPackedLive.lookup s.values 2).isSome = true := by
  decide +kernel

theorem invalid_reference_schedule_rejected :
    let g := DonorPackedGlobal.topology [toy]
    (DonorPackedLive.run (DonorPackedFast.packing 4) g.2.toList
      ⟨#[],Array.replicate g.2.size 0⟩).isNone = true := by
  decide +kernel

theorem fast_zero_offset :
    let p := DonorPackedFast.add 25 ⟨0,1000000⟩ ⟨7,3⟩
    p.value = 7 ∧ p.offset = 3 := by
  decide +kernel

theorem fast_signed_unit :
    let p := DonorPackedFast.mul ⟨-1,100⟩ ⟨7,5⟩
    p.value = -7 ∧ p.offset = 105 := by
  decide +kernel

/-- The source graph shares a whole repeated expression before any
coefficient-frame arithmetic is performed. -/
def sourceToy : Brent.Paper2.Archive.SparseExpression.Expression 6 :=
  .multiply (.add (.atom 0) (.atom 4)) (.add (.atom 1) (.atom 5))

theorem source_shared_topology :
    (DonorPackedSourceDag.topology [sourceToy,sourceToy]).2.size = 7 := by
  decide +kernel

theorem source_shared_replay :
    (DonorPackedSourceDag.compile [sourceToy,sourceToy]).isSome = true := by
  decide +kernel

theorem source_complete_frame :
    DonorPackedBatch.check
      [⟨[(0,0)],sourceToy,sourceToy⟩,
       ⟨[(0,0),(0,1),(1,0),(1,1)],sourceToy,sourceToy⟩] = true := by
  decide +kernel

theorem canonical_tie_control :
    (DonorPackedCanonical.mul (0,left) (0,right)).2 =
      (DonorPackedCanonical.mul (0,right) (0,left)).2 := by
  decide +kernel

/-- The distinct addition keys (0,0) and (4096,0) collide. Exact
lookup checks the graph, not merely the bucket number. -/
theorem index_collision_control :
    DonorPackedIndex.bucket (.add 0 0) =
      DonorPackedIndex.bucket (.add 4096 0) ∧
    let a := DonorPackedIndex.build DonorPackedSourceDag.unitAlgebra
      [left,right,.add left right,.add left right]
    a.1 = [0,1,2,2] ∧ a.2.size = 3 := by
  decide +kernel

theorem index_false_hint_rejected :
    let g : DonorPackedFlat.Graph Unit :=
      #[⟨.leaf [],()⟩,⟨.add 0 0,()⟩,⟨.add 4096 0,()⟩]
    DonorPackedIndex.scan g (.add 0 0) [2,100,1] = some 1 ∧
      DonorPackedIndex.scan g (.add 0 0) [2,100] = none := by
  decide +kernel

end Brent.Paper2.Nonlinear.DonorPackedGlobalControls

#print axioms Brent.Paper2.Nonlinear.DonorPackedFlat.intern_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedFlat.compileRoots_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedFlat.replayRoots_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedTight.bound_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobal.bound_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobal.checkForest_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedBatch.equal_of_check_get
#print axioms Brent.Paper2.Nonlinear.DonorPackedInventory.slot_count
#print axioms Brent.Paper2.Nonlinear.DonorPackedInventory.slot_unique
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.slice_bound_strict_improvement
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.all_roots_share_nodes
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.shared_positive
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.shared_negative
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.packed_collision_rejected
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.batch_positive
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.batch_complement_rejected

#print axioms Brent.Paper2.Nonlinear.DonorPackedLive.replay_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedCanonical.normalize_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedFast.fold_unpack
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobal.checkAt_sound_of_unpack
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobal.checkForestLive_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.canonical_mul_reuses_node
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.canonical_cancel
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.live_repeated_operands
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.live_retains_only_root
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.invalid_reference_schedule_rejected
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.fast_zero_offset
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.fast_signed_unit

#print axioms Brent.Paper2.Nonlinear.DonorPackedFlat.replayGraph_eraseValues
#print axioms Brent.Paper2.Nonlinear.DonorPackedSourceDag.compile_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedSourceDag.compileOne_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedBatch.prepare_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.source_shared_topology
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.source_shared_replay
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.source_complete_frame

#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.canonical_tie_control

#print axioms Brent.Paper2.Nonlinear.DonorPackedIndex.intern_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedIndex.build_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedIndex.replayRoots_sound
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.index_collision_control
#print axioms Brent.Paper2.Nonlinear.DonorPackedGlobalControls.index_false_hint_rejected
