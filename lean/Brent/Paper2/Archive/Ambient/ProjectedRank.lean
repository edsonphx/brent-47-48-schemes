import Brent.Paper2.MinorRank
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Checked

/-! A lower bound from the actual selected 1805-square minor. The matching
upper bound follows from the 499-dimensional source and exact annihilation
in NormalAnnihilation, not from replaying a global elimination trace. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

theorem normal_mod3_ge :
    1805 ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i : Fin 2304 => Brent.SparseRow.decode (K:=ZMod 3)
        (fun k : Fin 4096 => k.val) (normalRow i)))) := by
  let M : Matrix (Fin 2304) (Fin 4096) (ZMod 3) :=
    fun i k => (normalInt i k : ZMod 3)
  let A := M.submatrix normalInverseRows normalInverseCols
  have h := RightInverse.rank_lower (p:=3) (by decide) (Equiv.refl (Fin 1805))
    normalMinorRow normalInverseWitness normal_inverse_checked
  have he : (fun i : Fin 1805 => Brent.SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 1805 => ((Equiv.refl (Fin 1805)) k).val) (normalMinorRow i)) =
      A.row := by
    funext i k
    rw [Brent.SparseRow.decode,normalMinorRow_entry] <;> rfl
  rw [he, ← Matrix.rank_eq_finrank_span_row] at h
  have hm : 1805 ≤ M.rank :=
    h.trans (rank_submatrix_le_of_maps M normalInverseRows normalInverseCols)
  have he' : (fun i : Fin 2304 => Brent.SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 4096 => k.val) (normalRow i)) = M.row := by
    funext i k
    rw [Brent.SparseRow.decode,normalRow,Brent.SparseRow.coefficient_ofIndexed]
    simp [M,normalInt,Fin.val_inj]
  rw [he',← Matrix.rank_eq_finrank_span_row]
  exact hm

end Brent.Paper2.Archive.AmbientChart.Differential
