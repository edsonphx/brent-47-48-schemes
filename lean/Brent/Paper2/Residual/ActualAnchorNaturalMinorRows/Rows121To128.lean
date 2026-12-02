import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 121 through 128. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_121 : ∀ j : Fin 172,
    value 121 j % 3943 = if (121 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_122 : ∀ j : Fin 172,
    value 122 j % 3943 = if (122 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_123 : ∀ j : Fin 172,
    value 123 j % 3943 = if (123 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_124 : ∀ j : Fin 172,
    value 124 j % 3943 = if (124 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_125 : ∀ j : Fin 172,
    value 125 j % 3943 = if (125 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_126 : ∀ j : Fin 172,
    value 126 j % 3943 = if (126 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_127 : ∀ j : Fin 172,
    value 127 j % 3943 = if (127 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_128 : ∀ j : Fin 172,
    value 128 j % 3943 = if (128 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_121_128 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 121)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 121)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 121)) j % 3943 = if (Fin.ofNat 172 (k.val + 121)) = j then 1 else 0) (row_121 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 122)) j % 3943 = if (Fin.ofNat 172 (k.val + 122)) = j then 1 else 0) (row_122 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 123)) j % 3943 = if (Fin.ofNat 172 (k.val + 123)) = j then 1 else 0) (row_123 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 124)) j % 3943 = if (Fin.ofNat 172 (k.val + 124)) = j then 1 else 0) (row_124 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 125)) j % 3943 = if (Fin.ofNat 172 (k.val + 125)) = j then 1 else 0) (row_125 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 126)) j % 3943 = if (Fin.ofNat 172 (k.val + 126)) = j then 1 else 0) (row_126 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 127)) j % 3943 = if (Fin.ofNat 172 (k.val + 127)) = j then 1 else 0) (row_127 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 128)) j % 3943 = if (Fin.ofNat 172 (k.val + 128)) = j then 1 else 0) (row_128 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
