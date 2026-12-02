import Brent.Paper2.Residual.ActualAnchorPhysicalData
import Brent.Paper2.Residual.ActualAnchorSchurComplement
import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Prime

/-! The original modular physical Jacobian, selected minors and literal witnesses.
Every qualified definition and formula is preserved from ActualAnchorPhysical.
The entry and determinant certificates remain in that facade. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def retained : Fin 6 → I := ![0,1,2,3,5,7]
def basisDerivative (g : Fin 2) (dR dG : M) : Nat → M
  | 0 => dR
  | n+1 => cache (dG*powerBasis g (Fin.ofNat 8 n)+gen g*basisDerivative g dR dG n)

def direction (g : Fin 2) (j : Fin 88) (k : I) : M :=
  if j.val<64 then
    let dR : M := if j.val<32 then elementary 0 (Fin.ofNat 32 j.val) else 0
    let dG : M := if j.val<32 then 0 else elementary 1 (Fin.ofNat 32 j.val)
    cache (∑ l : Fin 4, coefficient g k l • basisDerivative g dR dG (2*l.val+parity k))
  else if k=retained (Fin.ofNat 6 ((j.val-64)/4)) then
    powerBasis g (Fin.ofNat 8 (2*((j.val-64)%4)+parity k))
  else 0

def physicalJac : Matrix (Fin 256) (Fin 176) F :=
  let a := Array.ofFn fun j : Fin 176 =>
    let d := Array.ofFn (direction (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val))
    Array.ofFn fun i : Fin 256 =>
      let k : I := Fin.ofNat 8 (i.val/32)
      let l : Fin 32 := Fin.ofNat 32 i.val
      (d.getD k.val 0) (row l) (col (parity k) l)
  fun i j => (a.getD j.val #[]).getD i.val 0

def physicalCols (i : Fin 172) : Fin 176 := ⟨i.val,by omega⟩
def physicalMinor := cache (physicalJac.submatrix selected physicalCols)

def augmentedPhysical : Matrix (Fin 173) (Fin 176) F :=
  fun i j => if h : i.val<172 then physicalJac (selected ⟨i.val,h⟩) j
    else if j.val<88 then schurDerivative (direction 0 (Fin.ofNat 88 j.val)) 0 2 else 0

def augmentedMinor : Matrix (Fin 173) (Fin 173) F :=
  cache (augmentedPhysical.submatrix id (fun i => ⟨i.val,by omega⟩))

/-! ### Certified determinants -/

/-- The witness table as the augmented minor over `F`. -/
def lit : Matrix (Fin 173) (Fin 173) F :=
  fun i j => (((PhysicalWitness.minorCols.getD j.val #[]).getD i.val 0 : Nat) : F)

/-- The leading block of the witness table. -/
def litTop : Matrix (Fin 172) (Fin 172) F := lit.submatrix Fin.castSucc Fin.castSucc

def leftInverse : Matrix (Fin 172) (Fin 172) F :=
  fun i k => (((PhysicalWitness.leftRows.getD i.val #[]).getD k.val 0 : Nat) : F)

def borderSolution : Matrix (Fin 172) (Fin 1) F :=
  fun i _ => ((PhysicalWitness.borderValues.getD i.val 0 : Nat) : F)

end Brent.Paper2.Residual.ActualAnchor
