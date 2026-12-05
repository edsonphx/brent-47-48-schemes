import Brent.Paper2.RestrictedDimensions.RankInput
import Brent.Paper2.PackedRightInverse

/-! Exact right-inverse rank certificate for the original selected restricted
Jacobian. The characteristic-zero transport in RankInput is unchanged. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.PackedRank

theorem inverse_witness_rank (i : Fin 2) (c : Fin 4) (w : MinorWitness)
    (t : RightInverse.Witness 551 551 551)
    (hc : ∀ j, RightInverse.checkRow 3 (w.original i c) t j = true) :
    ((intJac i c).submatrix w.var w.eqn |>.map (Int.castRingHom (ZMod 3))).rank = 551 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height
      ((intJac i c).submatrix w.var w.eqn |>.map (Int.castRingHom (ZMod 3)))
  · rw [Matrix.rank_eq_finrank_span_row]
    have h := RightInverse.rank_lower (p := 3) (by decide) (Equiv.refl (Fin 551))
      (w.original i c) t hc
    have he : (fun j : Fin 551 => SparseRow.decode (K:=ZMod 3)
        (fun k : Fin 551 => ((Equiv.refl (Fin 551)) k).val) (w.original i c j)) =
        ((intJac i c).submatrix w.var w.eqn |>.map (Int.castRingHom (ZMod 3))).row := by
      funext j k
      exact minorOriginal_entry i c w.var w.eqn j k
    rw [he] at h
    exact h

end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.inverse_witness_rank
