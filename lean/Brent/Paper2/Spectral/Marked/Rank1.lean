import Brent.Paper2.Spectral.Marked.Recover1
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The concrete first-mode rank-four certificate of canonical group 1.
Both inequalities use explicit rectangular matrices; no SVD or
external determinant receipt is used. This is a statement about the
canonical mark, not about the entire moving receiving component. -/
namespace Brent.Paper2.MarkedSpectral
open Spectral

def rowSel1 : Matrix (Fin 4) (Fin 8) Rat :=
  fun i j => if j.val=i.val+4 then 1 else 0

def colSel1 : Matrix (Fin 8) (Fin 4) Rat :=
  fun i j => if i.val=j.val then 1 else 0

def pivotInv1 : Matrix (Fin 4) (Fin 4) Rat := !![1,0,1,0;0,1,0,1;0,1,0,-1;1,0,-1,0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem support1 :
    ∀ i j : Fin 8, ((rowSel1).transpose*(rowSel1*firstMatrix1)) i j =
      firstMatrix1 i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pivot1 :
    ∀ i j : Fin 4,
      (pivotInv1*(rowSel1*firstMatrix1*colSel1)) i j =
        (1 : Matrix (Fin 4) (Fin 4) Rat) i j := by decide +kernel

theorem first_rank1 : firstMatrix1.rank=4 := by
  have hs : rowSel1.transpose*(rowSel1*firstMatrix1)=firstMatrix1 :=
    Matrix.ext support1
  have hp : pivotInv1*(rowSel1*firstMatrix1*colSel1)=1 :=
    Matrix.ext pivot1
  apply le_antisymm
  · calc
      firstMatrix1.rank = (rowSel1.transpose*(rowSel1*firstMatrix1)).rank :=
        congrArg Matrix.rank hs.symm
      _ ≤ rowSel1.transpose.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 4 := by simpa using Matrix.rank_le_card_width rowSel1.transpose
  · calc
      4 = (pivotInv1*(rowSel1*firstMatrix1*colSel1)).rank := by
        rw [hp,Matrix.rank_one,Fintype.card_fin]
      _ ≤ (rowSel1*firstMatrix1*colSel1).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (rowSel1*firstMatrix1).rank := Matrix.rank_mul_le_left _ _
      _ ≤ firstMatrix1.rank := Matrix.rank_mul_le_right _ _

theorem flatten_rank1 : (PairedFrames.flatten firstMatrix1 B1 C1).rank=4 := by
  apply le_antisymm
  · rw [← first_rank1]
    exact Matrix.rank_mul_le_left _ _
  · calc
      4 = firstMatrix1.rank := first_rank1.symm
      _ = (PairedFrames.flatten firstMatrix1 B1 C1 *
          PairedFrames.pairDual BInv1 (↑rightUnit1⁻¹ : Matrix (Fin 8) (Fin 8) Rat)).rank :=
        congrArg Matrix.rank recover_first1.symm
      _ ≤ _ := Matrix.rank_mul_le_left _ _

end Brent.Paper2.MarkedSpectral
