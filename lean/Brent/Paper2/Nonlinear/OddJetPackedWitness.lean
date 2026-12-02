import Brent.Paper2.Nonlinear.CrossRulingReferenceStructure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic

/-! Packed natural witnesses over `ZMod 1021`, for any square size.

Row `i` of a packed table is one natural number whose base-1024 digit `j`
is entry `(i, j)`. A left-inverse product is checked as natural dot products
reduced modulo 1021, which the kernel evaluates with big-number arithmetic
instead of field operations on matrix entries. This is the
`CrossFirstPackedWitness` construction with the size as a parameter. -/

namespace Brent.Paper2.Nonlinear.OddJetPacked
open CrossRuling (F M)
open scoped BigOperators

def naturalEntry (rows : Array Nat) (i j : Nat) : Nat :=
  (rows.getD i 0 >>> (10 * j)) % 1024

def matrixOfRows {n : Nat} (rows : Array Nat) : M n :=
  fun i j => (naturalEntry rows i.val j.val : F)

def naturalProduct {n : Nat} (left right : Array Nat) (i j : Fin n) : Nat :=
  ∑ k : Fin n, naturalEntry left i.val k.val * naturalEntry right k.val j.val

theorem product_eq_cast {n : Nat} (left right : Array Nat) (i j : Fin n) :
    (matrixOfRows (n := n) left * matrixOfRows right) i j =
      (naturalProduct left right i j : F) := by
  simp only [Matrix.mul_apply, matrixOfRows, naturalProduct, Nat.cast_sum, Nat.cast_mul]

theorem row_of_natural_residue {n : Nat} (left right : Array Nat) (i : Fin n)
    (h : ∀ j : Fin n, naturalProduct left right i j % 1021 = if i = j then 1 else 0) :
    ∀ j : Fin n, (matrixOfRows (n := n) left * matrixOfRows right) i j = (1 : M n) i j := by
  intro j
  rw [product_eq_cast, ← ZMod.natCast_mod, h j]
  split_ifs with hij
  · simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply, hij]

end Brent.Paper2.Nonlinear.OddJetPacked
