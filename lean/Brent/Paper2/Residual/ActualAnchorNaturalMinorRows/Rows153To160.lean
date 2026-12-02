import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 153 through 160. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_153 : ∀ j : Fin 172,
    value 153 j % 3943 = if (153 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_154 : ∀ j : Fin 172,
    value 154 j % 3943 = if (154 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_155 : ∀ j : Fin 172,
    value 155 j % 3943 = if (155 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_156 : ∀ j : Fin 172,
    value 156 j % 3943 = if (156 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_157 : ∀ j : Fin 172,
    value 157 j % 3943 = if (157 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_158 : ∀ j : Fin 172,
    value 158 j % 3943 = if (158 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_159 : ∀ j : Fin 172,
    value 159 j % 3943 = if (159 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_160 : ∀ j : Fin 172,
    value 160 j % 3943 = if (160 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_153_160 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 153)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 153)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 153)) j % 3943 = if (Fin.ofNat 172 (k.val + 153)) = j then 1 else 0) (row_153 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 154)) j % 3943 = if (Fin.ofNat 172 (k.val + 154)) = j then 1 else 0) (row_154 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 155)) j % 3943 = if (Fin.ofNat 172 (k.val + 155)) = j then 1 else 0) (row_155 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 156)) j % 3943 = if (Fin.ofNat 172 (k.val + 156)) = j then 1 else 0) (row_156 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 157)) j % 3943 = if (Fin.ofNat 172 (k.val + 157)) = j then 1 else 0) (row_157 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 158)) j % 3943 = if (Fin.ofNat 172 (k.val + 158)) = j then 1 else 0) (row_158 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 159)) j % 3943 = if (Fin.ofNat 172 (k.val + 159)) = j then 1 else 0) (row_159 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 160)) j % 3943 = if (Fin.ofNat 172 (k.val + 160)) = j then 1 else 0) (row_160 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
