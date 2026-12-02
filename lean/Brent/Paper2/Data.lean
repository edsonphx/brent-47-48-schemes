import Brent.Paper2.Data.AT47
import Brent.Paper2.Data.KM47
import Brent.Paper2.Data.C3
import Brent.Paper2.Data.C4
import Brent.Paper2.Data.C5
import Brent.Paper2.Data.Gamma47B
import Brent.Paper2.Data.DPS48

namespace Brent.Paper2

def binaryTable : BinaryPoint → Array Int
  | .at47 => at47Table
  | .km47 => km47Table
  | .c3 => c3Table
  | .c4 => c4Table
  | .c5 => c5Table
  | .gamma47B => gamma47BTable

def binaryInt (p : BinaryPoint) : Decomposition Int Vertex Term47 :=
  ofTable (binaryTable p)

def binary (p : BinaryPoint) : Decomposition (ZMod 2) Vertex Term47 :=
  (binaryInt p).map (Int.castRingHom (ZMod 2))

def dps48Int : Decomposition Int Vertex Term48 := ofTable dps48Table

def dps48 (K : Type*) [Field K] : Decomposition K Vertex Term48 where
  u s a := dps48Int.u s a
  v s a := dps48Int.v s a
  w s a := (dps48Int.w s a : K) / 16

theorem variable_count_47 : Fintype.card (Variable Vertex Term47) = 2256 := by
  norm_num [Variable,Vertex,Term47,Fintype.card_prod,show Fintype.card Mode = 3 by decide]
theorem variable_count_48 : Fintype.card (Variable Vertex Term48) = 2304 := by
  norm_num [Variable,Vertex,Term48,Fintype.card_prod,show Fintype.card Mode = 3 by decide]
theorem equation_count : Fintype.card (EquationIndex Vertex) = 4096 := by
  norm_num [EquationIndex,Vertex,Fintype.card_prod]

end Brent.Paper2
