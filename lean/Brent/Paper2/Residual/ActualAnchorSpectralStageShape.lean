import Brent.Paper2.Residual.ActualAnchorSpectralStageData

/-! Every packed intermediate state has the original forty-six rows and
ninety-two columns, independently of its numerical entries. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralElimination
set_option Elab.async false

@[simp] theorem rowsOfPacked_size (rows : Array Nat) :
    (rowsOfPacked rows).size = 46 := by
  unfold rowsOfPacked
  rw [List.size_toArray, List.length_ofFn]

@[simp] theorem rowsOfPacked_row_size (rows : Array Nat) (i : Fin 46) :
    ((rowsOfPacked rows).getD i.val #[]).size = 92 := by
  simp only [rowsOfPacked, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
    List.size_toArray, List.length_ofFn]

end Brent.Paper2.Residual.ActualAnchorSpectralElimination
