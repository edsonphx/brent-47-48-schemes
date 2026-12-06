import Brent.Paper2.Residual.ActualAnchorJacobianData

/-! The original augmented minor shares its leading block with the original
physical minor. Only its final column and final row require new entry checks. -/
namespace Brent.Paper2.Residual.ActualAnchor

/-- The leading block is the original selected physical minor. -/
theorem augmented_top_left (i j : Fin 172) :
    augmentedMinor i.castSucc j.castSucc = physicalMinor i j := by
  simp only [augmentedMinor, physicalMinor, cache_eq, Matrix.submatrix_apply,
    id_eq, augmentedPhysical, Fin.val_castSucc, dif_pos i.isLt, physicalCols]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem augmented_last_column : ∀ i : Fin 172,
    augmentedMinor i.castSucc (Fin.last 172) =
      lit i.castSucc (Fin.last 172) := by
  simp only [augmentedMinor, cache_eq, Matrix.submatrix_apply, augmentedPhysical,
    Fin.val_castSucc, Fin.isLt, dif_pos, physicalJac_entry]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem augmented_last_row : ∀ j : Fin 173,
    augmentedMinor (Fin.last 172) j = lit (Fin.last 172) j := by
  simp only [augmentedMinor, cache_eq, Matrix.submatrix_apply, augmentedPhysical,
    Fin.val_last, dif_neg (Nat.lt_irrefl 172)]
  decide +kernel

/-- Reuse the physical block binding and check only the original border. -/
theorem augmented_eq_lit_of_physical (h : physicalMinor = litTop) :
    augmentedMinor = lit := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases (augmented_last_row j) (fun i => ?_) i
  refine Fin.lastCases (augmented_last_column i) (fun j => ?_) j
  change augmentedMinor i.castSucc j.castSucc = litTop i j
  rw [augmented_top_left, h]

end Brent.Paper2.Residual.ActualAnchor
