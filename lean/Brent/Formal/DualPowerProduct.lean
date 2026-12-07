import Mathlib.Algebra.DualNumber

/-! The second component of a product of a noncommutative dual-number power
and a reference factor satisfies a left recurrence. Bounded recurrence
uniqueness permits finite power tables without asserting periodicity. -/
namespace Brent.Formal.DualPowerProduct

variable {A : Type*} [Semiring A]

theorem snd_power_mul_succ (G H : DualNumber A) (n : Nat) :
    (G^(n+1)*H).snd =
      G.snd*(G.fst^n*H.fst)+G.fst*(G^n*H).snd := by
  rw [pow_succ',mul_assoc,DualNumber.snd_mul,
    TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow]
  exact add_comm _ _

theorem snd_power_mul_of_recurrence
    (G H : DualNumber A) (D : Nat → A) (N : Nat)
    (h0 : H.snd=D 0)
    (hs : ∀ n, n<N →
      G.snd*(G.fst^n*H.fst)+G.fst*D n=D (n+1)) :
    ∀ n, n≤N → (G^n*H).snd=D n := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [pow_zero,one_mul] using h0
  | succ n ih =>
    intro hn
    have hn' : n<N := Nat.lt_of_succ_le hn
    rw [snd_power_mul_succ,ih (Nat.le_of_lt hn')]
    exact hs n hn'

end Brent.Formal.DualPowerProduct
