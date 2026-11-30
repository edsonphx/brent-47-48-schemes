import Brent.CoordinateRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs

/-! The tables below are decoded from inputs.npz, Git blob
b00224274744026baf7c77c0269a24f91e623108, in summand/mode/row-major
order. DPS48 has integral tensor target 16 T. No tensor correctness or
rank is asserted on the authority of the generator. -/
namespace Brent.Paper2

abbrev Vertex := Fin 4
abbrev Term47 := Fin 47
abbrev Term48 := Fin 48
abbrev MatEntry := Vertex × Vertex

def entryIndex (a : MatEntry) : Nat := 4 * a.1.val + a.2.val

def factorIndex (s : Nat) (m : Mode) (a : MatEntry) : Nat :=
  48 * s + (match m with | .u => 0 | .v => 16 | .w => 32) + entryIndex a

def ofTable {r : Nat} (table : Array Int) : Decomposition Int Vertex (Fin r) where
  u s a := table.getD (factorIndex s.val .u a) 0
  v s a := table.getD (factorIndex s.val .v a) 0
  w s a := table.getD (factorIndex s.val .w a) 0

inductive BinaryPoint
  | at47 | km47 | c3 | c4 | c5 | gamma47B
  deriving DecidableEq, Fintype


end Brent.Paper2
