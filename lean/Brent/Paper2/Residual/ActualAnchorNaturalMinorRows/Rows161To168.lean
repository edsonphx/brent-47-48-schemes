import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 161 through 168. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_161 : ∀ j : Fin 172,
    value 161 j % 3943 = if (161 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_162 : ∀ j : Fin 172,
    value 162 j % 3943 = if (162 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_163 : ∀ j : Fin 172,
    value 163 j % 3943 = if (163 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_164 : ∀ j : Fin 172,
    value 164 j % 3943 = if (164 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_165 : ∀ j : Fin 172,
    value 165 j % 3943 = if (165 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_166 : ∀ j : Fin 172,
    value 166 j % 3943 = if (166 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_167 : ∀ j : Fin 172,
    value 167 j % 3943 = if (167 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_168 : ∀ j : Fin 172,
    value 168 j % 3943 = if (168 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_161_168 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 161)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 161)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 161)) j % 3943 = if (Fin.ofNat 172 (k.val + 161)) = j then 1 else 0) (row_161 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 162)) j % 3943 = if (Fin.ofNat 172 (k.val + 162)) = j then 1 else 0) (row_162 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 163)) j % 3943 = if (Fin.ofNat 172 (k.val + 163)) = j then 1 else 0) (row_163 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 164)) j % 3943 = if (Fin.ofNat 172 (k.val + 164)) = j then 1 else 0) (row_164 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 165)) j % 3943 = if (Fin.ofNat 172 (k.val + 165)) = j then 1 else 0) (row_165 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 166)) j % 3943 = if (Fin.ofNat 172 (k.val + 166)) = j then 1 else 0) (row_166 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 167)) j % 3943 = if (Fin.ofNat 172 (k.val + 167)) = j then 1 else 0) (row_167 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 168)) j % 3943 = if (Fin.ofNat 172 (k.val + 168)) = j then 1 else 0) (row_168 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
