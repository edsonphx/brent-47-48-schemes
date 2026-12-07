import Brent.Paper2.Archive.SparseRat

/-! Materialize finite exponent functions without changing a sparse polynomial.
This identity permits small, independently checked arithmetic checkpoints. -/
namespace Brent.Paper2.Archive.SparseRat

def exponentTable {n : Nat} (e : Fin n → Nat) : Fin n → Nat :=
  fun i => (List.ofFn e).getD i.val 0

theorem exponentTable_eq {n : Nat} (e : Fin n → Nat) : exponentTable e = e := by
  funext i
  simp only [exponentTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]

def tableExponents {n : Nat} (p : Sparse n) : Sparse n :=
  p.map (fun t => (exponentTable t.1,t.2))

theorem tableExponents_eq {n : Nat} (p : Sparse n) : tableExponents p = p := by
  simp only [tableExponents, exponentTable_eq, Prod.eta]
  exact List.map_id p

theorem eq_of_tableExponents {n : Nat} (p q : Sparse n)
    (h : tableExponents p = q) : p = q :=
  (tableExponents_eq p).symm.trans h

end Brent.Paper2.Archive.SparseRat
