import Brent.Paper2.Residual.RationalAnchorPowerReduction
import Brent.Paper2.Residual.ActualAnchorSchurData

/-! The original rational receiving Schur pivot reduces entrywise through
its unchanged receiving-slice binding. No rational determinant is replayed. -/
namespace Brent.Paper2.Residual.RationalAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def schurRows : Fin 4 → I := ![4,5,6,7]
def schurCols : Fin 4 → Fin 64 := ![0,1,4,5]

def flatten (t : Slices) : Matrix I (Fin 64) Rat :=
  fun k l => t k (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)

def schurPivot := (flatten (T 0)).submatrix schurRows schurCols

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem schur_pivot_binding : ∀ i j : Fin 4,
    RationalReduction.good (p:=3943) (schurPivot i j) ∧
      RationalReduction.red (p:=3943) (schurPivot i j)=ActualAnchor.schurPivot i j := by
  intro i j
  exact RationalAnchorReduction.slice_binding 0 (schurRows i)
    (Fin.ofNat 8 ((schurCols j).val/8)) (Fin.ofNat 8 (schurCols j).val)

end Brent.Paper2.Residual.RationalAnchor
