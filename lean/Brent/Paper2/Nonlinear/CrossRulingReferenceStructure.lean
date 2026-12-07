import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The original graph-rank reference types and parity extraction.

These declarations retain their original names, dimensions and block order.
Separating the structure from the physical inverse construction permits exact
polynomial checks of its reference tables with a small dependency cone.
-/
namespace Brent.Paper2.Nonlinear.CrossRuling

abbrev F := ZMod 1021

abbrev M (n : Nat) := Matrix (Fin n) (Fin n) F

def block (a : M 8) (g : Fin 2) : M 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

structure Ref where
  r : M 8
  u : M 8
  j0 : M 8
  j1 : M 8
  s : F
  b : F

end Brent.Paper2.Nonlinear.CrossRuling
