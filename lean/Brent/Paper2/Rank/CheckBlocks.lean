import Brent.Paper2.Rank.WitnessData

namespace Brent.Paper2.RankWitness

/-- Eight-row closed decisions, assembled without replaying the 64-row block. -/
theorem all_of_blocks8 {n : Nat} [NeZero n] (f : Fin n → Bool) (m : Nat)
    (hm : n ≤ 8*m)
    (h : ∀ b : Fin m, ∀ j : Fin 8,
      f (Fin.ofNat n (8*b.val+j.val)) = true) :
    ∀ i, f i = true := by
  intro i
  have hil := i.isLt
  let b : Fin m := ⟨i.val / 8, by omega⟩
  let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat n (8*b.val+j.val) = i := by
    apply Fin.ext
    change (8*(i.val/8)+i.val%8)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b j

end Brent.Paper2.RankWitness
