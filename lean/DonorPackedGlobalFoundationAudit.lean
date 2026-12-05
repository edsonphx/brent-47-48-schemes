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
