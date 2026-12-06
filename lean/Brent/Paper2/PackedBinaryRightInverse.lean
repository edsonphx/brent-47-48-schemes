import Brent.Paper2.PackedRightInverse

/-! Single-word binary specialization of the generic sparse right-inverse checker.
The equivalence is independent of the supplied witness, including repeated
source coordinates, even coefficients, and entries outside the declared width. -/
namespace Brent.PackedRank.RightInverse

def applyBinary {w : Nat} (B : Fin w → Row) : SparseRow.Row → Nat
  | [] => 0
  | (j,c)::xs =>
    if hj : j < w then
      if c % (2 : Int) = 1 then
        (B ⟨j,hj⟩).one ^^^ applyBinary B xs
      else applyBinary B xs
    else applyBinary B xs

theorem applySparse_two_eq {w : Nat} (B : Fin w → Row) (xs : SparseRow.Row) :
    applySparse 2 (fun j => normalize 2 (B j)) xs = ⟨applyBinary B xs, 0⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨j,c⟩
    by_cases hj : j < w
    · have hlo := Int.emod_nonneg c (by decide : (2 : Int) ≠ 0)
      have hhi := Int.emod_lt_of_pos c (by decide : (0 : Int) < 2)
      have hc : c % (2 : Int) = 0 ∨ c % (2 : Int) = 1 := by omega
      rcases hc with h | h <;>
        simp [applySparse, applyBinary, hj, digit, h, normalize, add, scale, zero, ih]
    · simp [applySparse, applyBinary, hj, ih]

def checkRowBinary {n w r : Nat} (source : Fin n → SparseRow.Row)
    (t : Witness n w r) (i : Fin r) : Bool :=
  decide (applyBinary t.raw (source (t.select i)) = 2^i.val)

theorem checkRow_of_binary {n w r : Nat} (source : Fin n → SparseRow.Row)
    (t : Witness n w r) (i : Fin r)
    (h : checkRowBinary source t i = true) : checkRow 2 source t i = true := by
  unfold checkRowBinary at h
  have he := of_decide_eq_true h
  unfold checkRow
  rw [applySparse_two_eq, he] <;> simp [singleton]

end Brent.PackedRank.RightInverse
