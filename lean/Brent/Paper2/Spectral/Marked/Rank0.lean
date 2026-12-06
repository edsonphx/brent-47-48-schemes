import Brent.Paper2.Spectral.Marked.Recover0
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The concrete first-mode rank-four certificate of canonical group 0.
Both inequalities use explicit rectangular matrices; no SVD or
external determinant receipt is used. This is a statement about the
canonical mark, not about the entire moving receiving component. -/
namespace Brent.Paper2.MarkedSpectral
open Spectral

def rowSel0 : Matrix (Fin 4) (Fin 8) Rat :=
  fun i j => if j.val=i.val+0 then 1 else 0

def colSel0 : Matrix (Fin 8) (Fin 4) Rat :=
  fun i j => if i.val=j.val then 1 else 0

def pivotInv0 : Matrix (Fin 4) (Fin 4) Rat := !![-1,0,1,0;1,0,1,0;0,1,0,-1;0,1,0,1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem support0 :
    ∀ i j : Fin 8, ((rowSel0).transpose*(rowSel0*firstMatrix0)) i j =
      firstMatrix0 i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pivot0 :
    ∀ i j : Fin 4,
      (pivotInv0*(rowSel0*firstMatrix0*colSel0)) i j =
        (1 : Matrix (Fin 4) (Fin 4) Rat) i j := by decide +kernel

theorem first_rank0 : firstMatrix0.rank=4 := by
  have hs : rowSel0.transpose*(rowSel0*firstMatrix0)=firstMatrix0 :=
    Matrix.ext support0
  have hp : pivotInv0*(rowSel0*firstMatrix0*colSel0)=1 :=
    Matrix.ext pivot0
  apply le_antisymm
  · calc
      firstMatrix0.rank = (rowSel0.transpose*(rowSel0*firstMatrix0)).rank :=
        congrArg Matrix.rank hs.symm
      _ ≤ rowSel0.transpose.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 4 := by simpa using Matrix.rank_le_card_width rowSel0.transpose
  · calc
      4 = (pivotInv0*(rowSel0*firstMatrix0*colSel0)).rank := by
        rw [hp,Matrix.rank_one,Fintype.card_fin]
      _ ≤ (rowSel0*firstMatrix0*colSel0).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (rowSel0*firstMatrix0).rank := Matrix.rank_mul_le_left _ _
      _ ≤ firstMatrix0.rank := Matrix.rank_mul_le_right _ _

theorem flatten_rank0 : (PairedFrames.flatten firstMatrix0 B0 C0).rank=4 := by
  apply le_antisymm
  · rw [← first_rank0]
    exact Matrix.rank_mul_le_left _ _
  · calc
      4 = firstMatrix0.rank := first_rank0.symm
      _ = (PairedFrames.flatten firstMatrix0 B0 C0 *
          PairedFrames.pairDual BInv0 (↑rightUnit0⁻¹ : Matrix (Fin 8) (Fin 8) Rat)).rank :=
        congrArg Matrix.rank recover_first0.symm
      _ ≤ _ := Matrix.rank_mul_le_left _ _

end Brent.Paper2.MarkedSpectral
