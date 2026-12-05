import Brent.Paper2.PackedTrace

/-! Bounded lookup and decoding of untrusted packed rank witnesses.
The soundness boundary remains PackedRank.rank_of_checks. -/
namespace Brent.Paper2.RankWitness
open Brent.PackedRank

def get64 {α : Type*} (a : Array (Array α)) (i : Nat) (d : α) : α :=
  (a.getD (i / 64) #[]).getD (i % 64) d

-- Fourteen bits per operation: twelve for the row, two for the scalar.
def decodeOps {n : Nat} [NeZero n] : Nat → Nat → List (Fin n × Fin 3)
  | 0, _ => []
  | count+1, code =>
    (Fin.ofNat n (code % 4096), Fin.ofNat 3 ((code / 4096) % 4)) ::
      decodeOps count (code >>> 14)

-- Each kernel decision checks a bounded block, including harmless wrapped
-- entries in the final block. Every actual index is covered.
theorem all_of_blocks {n : Nat} [NeZero n] (f : Fin n → Bool) (m : Nat)
    (hm : n ≤ 64*m)
    (h : ∀ b : Fin m, ∀ j : Fin 64,
      f (Fin.ofNat n (64*b.val+j.val)) = true) :
    ∀ i, f i = true := by
  intro i
  have hil := i.isLt
  let b : Fin m := ⟨i.val / 64, by omega⟩
  let j : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat n (64*b.val+j.val) = i := by
    apply Fin.ext
    change (64*(i.val/64)+i.val%64)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b j

end Brent.Paper2.RankWitness
