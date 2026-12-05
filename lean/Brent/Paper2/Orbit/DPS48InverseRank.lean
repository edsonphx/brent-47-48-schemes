import Brent.Paper2.Orbit.InverseCertificates.DPS48

/-! Exact modular orbit rank through the sparse inverse certificate. -/
namespace Brent.Paper2.Orbit.DPS48

theorem rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (fun i : Fin 141 => fun x : V48 => (rowInt i x : ZMod 3)))) = 141 := by
  have h := Brent.PackedRank.RightInverse.rank_lower (p := 3) (by decide)
    (variableNumber 48) original InverseCertificates.DPS48.witness
    InverseCertificates.DPS48.checked
  have he : (fun i : Fin 141 => SparseRow.decode (K := ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (original i)) =
      fun i x => (rowInt i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,original_entry]
  rw [he] at h
  let N : Matrix (Fin 141) V48 (ZMod 3) := fun i x => (rowInt i x : ZMod 3)
  have hu : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (fun i : Fin 141 => fun x : V48 => (rowInt i x : ZMod 3)))) ≤ 141 := by
    have hu := Matrix.rank_le_card_height N
    rw [Matrix.rank_eq_finrank_span_row,Fintype.card_fin] at hu
    exact hu
  exact le_antisymm hu h

end Brent.Paper2.Orbit.DPS48
