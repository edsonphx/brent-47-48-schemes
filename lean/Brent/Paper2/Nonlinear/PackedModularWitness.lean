import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic

/-! Packed natural witnesses over `ZMod p`, for any modulus and square size.

Row `i` of a packed table is one natural number whose base-1024 digit `j`
is entry `(i, j)`. A left-inverse product is checked as natural dot products
reduced modulo `p`, which the kernel evaluates with big-number arithmetic
instead of field operations on matrix entries. This is the
`CrossFirstPackedWitness` construction with the modulus and size as
parameters. -/

namespace Brent.Paper2.Nonlinear.PackedModular
open scoped BigOperators

def naturalEntry (rows : Array Nat) (i j : Nat) : Nat :=
  (rows.getD i 0 >>> (10 * j)) % 1024

def matrixOfRows {n : Nat} (p : Nat) (rows : Array Nat) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (naturalEntry rows i.val j.val : ZMod p)

def naturalProduct {n : Nat} (left right : Array Nat) (i j : Fin n) : Nat :=
  ∑ k : Fin n, naturalEntry left i.val k.val * naturalEntry right k.val j.val

theorem product_eq_cast {p n : Nat} (left right : Array Nat) (i j : Fin n) :
    (matrixOfRows (n := n) p left * matrixOfRows (n := n) p right) i j =
      (naturalProduct left right i j : ZMod p) := by
  simp only [Matrix.mul_apply, matrixOfRows, naturalProduct, Nat.cast_sum, Nat.cast_mul]

theorem row_of_natural_residue {p n : Nat} (left right : Array Nat) (i : Fin n)
    (h : ∀ j : Fin n, naturalProduct left right i j % p = if i = j then 1 else 0) :
    ∀ j : Fin n, (matrixOfRows (n := n) p left * matrixOfRows (n := n) p right) i j =
      (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j := by
  intro j
  rw [product_eq_cast, ← ZMod.natCast_mod, h j]
  split_ifs with hij
  · simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply, hij]

end Brent.Paper2.Nonlinear.PackedModular
