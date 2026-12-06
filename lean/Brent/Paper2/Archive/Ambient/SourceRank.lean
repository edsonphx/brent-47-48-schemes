import Brent.Paper2.MinorRank
import Brent.Paper2.Archive.Ambient.SourceInverse.Checked
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralMarks
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralLine0
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralLine1
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralLine2
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralLine3
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralLine4
import Brent.Paper2.Archive.Ambient.SourceInverse.IntegralLine5

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

private theorem source_line_integral (j : Fin 6) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    (lineDerivative j s m i).den = 1 := by
  fin_cases j
  · exact source_line_integral_0 s m i
  · exact source_line_integral_1 s m i
  · exact source_line_integral_2 s m i
  · exact source_line_integral_3 s m i
  · exact source_line_integral_4 s m i
  · exact source_line_integral_5 s m i

theorem source_integral : ∀ j : Fin 499, ∀ k : Fin 2304,
    (sourceEntry j k).den = 1 := by
  intro j k
  unfold sourceEntry
  dsimp only
  split_ifs <;> first | exact source_sym_integral _ _ _ _ | exact source_line_integral _ _ _ _ | exact source_core_integral _ _ _ _

/-- Full row rank follows from the original selected 499-square minor. -/
theorem source_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i : Fin 499 => fun k : Fin 2304 => (red (sourceEntry i k) : ZMod 3))))=499 := by
  let M : Matrix (Fin 499) (Fin 2304) (ZMod 3) := fun i k => (red (sourceEntry i k) : ZMod 3)
  let A := M.submatrix id sourceInverseCol
  have h := RightInverse.rank_lower (p:=3) (by decide) (Equiv.refl (Fin 499))
    sourceMinorRow sourceInverseWitness source_inverse_checked
  have he : (fun i : Fin 499 => Brent.SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 499 => ((Equiv.refl (Fin 499)) k).val) (sourceMinorRow i)) = A.row := by
    funext i k
    rw [Brent.SparseRow.decode,sourceMinorRow_entry] <;> rfl
  rw [he, ← Matrix.rank_eq_finrank_span_row] at h
  have hm : 499 ≤ M.rank := h.trans (rank_submatrix_le_of_maps M id sourceInverseCol)
  change Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range M.row)) = 499
  rw [← Matrix.rank_eq_finrank_span_row]
  exact le_antisymm (by simpa using Matrix.rank_le_card_height M) hm

end Brent.Paper2.Archive.AmbientChart.Differential
