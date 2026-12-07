import Brent.Paper2.Residual.ActualAnchorMatrixOperations
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Prime

/-! Original physical coefficients and cyclic power matrices at the modular
anchor. All definitions are unchanged; the slice certificate remains in
ActualAnchorPhysicalData. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def coefficient (g : Fin 2) (k : I) (l : Fin 4) : F :=
  (if g=0 then (!![0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;1,0,0,0;
      1706,1682,2052,615;1,0,0,0;592,1282,198,1025] : Matrix I (Fin 4) F)
   else !![439,195,3227,1408;3447,779,2784,2004;1882,1188,3493,248;
      3931,2452,101,3699;1,0,0,0;2630,2064,3437,370;1,0,0,0;1422,3052,2850,2520]) k l

def ref (g : Fin 2) : M := T g 4
def gen (g : Fin 2) : M := cache (T g 6*inverse (ref g))
def powerBasis (g : Fin 2) (k : I) : M := cache (gen g ^ k.val*ref g)
def sliceFromBasis (g : Fin 2) (k : I) : M :=
  cache (∑ l : Fin 4, coefficient g k l •
    powerBasis g (Fin.ofNat 8 (2*l.val+parity k)))

end Brent.Paper2.Residual.ActualAnchor
