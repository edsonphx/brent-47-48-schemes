import Brent.Paper2.PackedRightInverse

/-! A row-span certificate complements a right inverse. The checked identity
C * B = A proves an upper bound on rank; B consists of selected original rows.
All cached packed rows must first be bound to their exact original rows. -/
namespace Brent.PackedRank.RowSpan
open scoped BigOperators

def checkRow {n r : Nat} (rows : Fin n → Row) (select : Fin r → Fin n)
    (coeff : Fin n → SparseRow.Row) (i : Fin n) : Bool :=
  decide (RightInverse.applySparse 3 (fun j => rows (select j)) (coeff i) = rows i)

theorem rank_upper {n w r : Nat} (source : Fin n → SparseRow.Row)
    (rows : Fin n → Row) (select : Fin r → Fin n) (coeff : Fin n → SparseRow.Row)
    (hrows : ∀ i, rows i = pack 3 (source i))
    (h : ∀ i, checkRow rows select coeff i = true) :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i => SparseRow.decode (K := ZMod 3) (fun k : Fin w => k.val) (source i)))) ≤ r := by
  let M : Matrix (Fin n) (Fin w) (ZMod 3) :=
    fun i k => (SparseRow.coefficient k.val (source i) : ZMod 3)
  let B : Matrix (Fin r) (Fin w) (ZMod 3) := M.submatrix select id
  let C : Matrix (Fin n) (Fin r) (ZMod 3) :=
    fun i j => (SparseRow.coefficient j.val (coeff i) : ZMod 3)
  have hB : ∀ j, (rows (select j)).Valid := by
    intro j
    rw [hrows]
    exact valid_pack 3 _
  have heq : M = C * B := by
    ext i k
    have he : RightInverse.applySparse 3 (fun j => rows (select j)) (coeff i) = rows i :=
      of_decide_eq_true (h i)
    have hv := congrArg (fun a : Row => value 3 a k.val) he
    change value 3 (RightInverse.applySparse 3 (fun j => rows (select j)) (coeff i)) k.val =
      value 3 (rows i) k.val at hv
    rw [RightInverse.applySparse_value (by decide : (3 : Nat) = 2 ∨ 3 = 3) _ hB] at hv
    simp only [hrows, value_pack (by decide : (3 : Nat) = 2 ∨ 3 = 3)] at hv
    simpa [M,C,B,Matrix.mul_apply] using hv.symm
  have hr : M.rank ≤ r := by
    rw [heq]
    exact (Matrix.rank_mul_le_right C B).trans (by simpa using Matrix.rank_le_card_height B)
  rw [Matrix.rank_eq_finrank_span_row] at hr
  exact hr

end Brent.PackedRank.RowSpan
