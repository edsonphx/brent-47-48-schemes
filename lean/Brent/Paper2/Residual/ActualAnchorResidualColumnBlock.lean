import Brent.Paper2.Residual.ActualAnchorResidualColumnModel
import Mathlib.Tactic.FinCases

/-! Bounded certificates for the original 9 by 64 by 84 H coefficients.
Each block checks twelve columns against the existing literal matrix,
after replacing the costly physical reference inverses by already
certified small matrices. No external proof oracle is used. -/
namespace Brent.Paper2.Residual.ActualAnchorResidualData
open ActualAnchor

def columnBlockIndex (b : Fin 7) (r : Fin 12) : Fin 84 :=
  ⟨12*b.val+r.val, by omega⟩

abbrev ColumnBlockCertificate (g : Fin 9) (b : Fin 7) : Prop :=
  ∀ (r : Fin 12) (i : Fin 64),
    columnModel g (columnBlockIndex b r) i =
      columnMatrix g i (columnBlockIndex b r)

theorem columnBlockIndex_complete (e : Fin 84) :
    ∃ (b : Fin 7) (r : Fin 12), columnBlockIndex b r = e := by
  refine ⟨⟨e.val/12, by have := e.isLt; omega⟩,
    ⟨e.val%12, Nat.mod_lt _ (by decide)⟩, ?_⟩
  apply Fin.ext
  change 12*(e.val/12)+e.val%12=e.val
  omega

end Brent.Paper2.Residual.ActualAnchorResidualData
