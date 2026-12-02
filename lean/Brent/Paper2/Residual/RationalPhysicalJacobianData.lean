import Brent.Paper2.Residual.RationalAnchorCyclicData
import Brent.Paper2.Residual.ActualAnchorJacobianData

/-! Original rational physical Jacobian and its selected minor.
The formulas and all qualified names are unchanged; determinant and
reduction certificates remain in the facade. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving (cache)

def retained := ActualAnchor.retained

def basisDerivative (g : Fin 2) (dR dG : M) : Nat → M
  | 0 => dR
  | n+1 => cache (dG*basis g (Fin.ofNat 8 n)+gen g*basisDerivative g dR dG n)

def direction (g : Fin 2) (j : Fin 88) (k : I) : M :=
  if j.val<64 then
    let dR : M := if j.val<32 then elementary 0 (Fin.ofNat 32 j.val) else 0
    let dG : M := if j.val<32 then 0 else elementary 1 (Fin.ofNat 32 j.val)
    cache (∑ l : Fin 4, coefficients g k l • basisDerivative g dR dG (2*l.val+parity k))
  else if k=retained (Fin.ofNat 6 ((j.val-64)/4)) then
    basis g (Fin.ofNat 8 (2*((j.val-64)%4)+parity k))
  else 0

def physicalJac : Matrix (Fin 256) (Fin 176) Rat :=
  let a := Array.ofFn fun j : Fin 176 =>
    let d := Array.ofFn (direction (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val))
    Array.ofFn fun i : Fin 256 =>
      let k : I := Fin.ofNat 8 (i.val/32)
      let l : Fin 32 := Fin.ofNat 32 i.val
      (d.getD k.val 0) (row l) (col (parity k) l)
  fun i j => (a.getD j.val #[]).getD i.val 0

def physicalCols (i : Fin 172) : Fin 176 := ⟨i.val,by omega⟩
def physicalMinor := cache (physicalJac.submatrix ActualAnchor.selected physicalCols)


end Brent.Paper2.Residual.RationalAnchor
