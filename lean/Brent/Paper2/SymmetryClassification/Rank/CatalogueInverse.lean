import Brent.Paper2.MinorRank
import Brent.Paper2.SymmetryClassification.Rank.CatalogueBase
import Brent.Paper2.PackedRightInverse

/-! A right inverse of a selected original orbit minor proves rank 141.
The upper bound is the row count. No elimination trace is evaluated. -/
namespace Brent.Paper2.SymmetryClassification.Rank
open Brent.PackedRank Brent.Paper2.Orbit

def catalogueMinorRow (p : PInt) (dir : Fin 141 → Generator 48)
    (cols : Fin 141 → Fin 2304) (i : Fin 141) : SparseRow.Row :=
  SparseRow.ofIndexed fun k : Fin 141 =>
    (k.val, orbitRows p dir i ((variableNumber 48).symm (cols k)))

theorem catalogueMinorRow_entry (p : PInt) (dir : Fin 141 → Generator 48)
    (cols : Fin 141 → Fin 2304) (i k : Fin 141) :
    SparseRow.coefficient k.val (catalogueMinorRow p dir cols i) =
      orbitRows p dir i ((variableNumber 48).symm (cols k)) := by
  rw [catalogueMinorRow, SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

theorem orbit_mod3_of_inverse (p : PInt) (dir : Fin 141 → Generator 48)
    (cols : Fin 141 → Fin 2304) (w : RightInverse.Witness 141 141 141)
    (h : ∀ i, RightInverse.checkRow 3 (catalogueMinorRow p dir cols) w i = true) :
    ((orbitRows p dir).map (Int.castRingHom (ZMod 3))).rank = 141 := by
  let M := (orbitRows p dir).map (Int.castRingHom (ZMod 3))
  let A := M.submatrix id (fun k => (variableNumber 48).symm (cols k))
  have hl := RightInverse.rank_lower (p:=3) (by decide) (Equiv.refl (Fin 141))
    (catalogueMinorRow p dir cols) w h
  have he : (fun i : Fin 141 => SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 141 => ((Equiv.refl (Fin 141)) k).val)
      (catalogueMinorRow p dir cols i)) = A.row := by
    funext i k
    rw [SparseRow.decode, catalogueMinorRow_entry] <;> rfl
  rw [he, ← Matrix.rank_eq_finrank_span_row] at hl
  have hm : 141 ≤ M.rank :=
    hl.trans (rank_submatrix_le_of_maps M id (fun k => (variableNumber 48).symm (cols k)))
  exact le_antisymm (by simpa using Matrix.rank_le_card_height M) hm

end Brent.Paper2.SymmetryClassification.Rank
