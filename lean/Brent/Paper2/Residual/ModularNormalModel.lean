import Brent.Paper2.Residual.RationalNormalData
import Brent.Paper2.Residual.ActualCyclicBasis
import Brent.Paper2.Residual.ActualCyclicPair

/-! The finite-field image of the original normal residual construction.
Every cyclic matrix and coefficient is the original modular anchor datum.
The paired inverse is represented by its established exact left inverse. -/
namespace Brent.Paper2.Residual.ModularNormalModel
open scoped BigOperators
open ActualAnchor (F I M)
open Brent.Paper2.Spectral.TransferJacobian (row col)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def sign (g : Fin 2) : F := if g=0 then 1 else -1

def unpack (e : Nat) (v : Fin 32 → F) : M :=
  fun i j => if (i.val/4+j.val/4)%2=e
    then v (Fin.ofNat 32 (4*i.val+j.val%4)) else 0

def dRef (v : Fin 64 → F) : M :=
  unpack 0 (fun i => v ⟨i.val,by omega⟩)

def dRawGen (v : Fin 64 → F) : M :=
  unpack 1 (fun i => v ⟨32+i.val,by omega⟩)

def dGen (v : Fin 64 → F) (g : Fin 2) : M :=
  ActualAnchor.cache ((sign g) •
    ((dRawGen v-ActualAnchor.gen g*dRef v)*ActualAnchor.inverse (ActualAnchor.ref g)))

def dBasis (v : Fin 64 → F) (g : Fin 2) : Nat → M
  | 0 => sign g • dRef v
  | k+1 => ActualAnchor.cache
      (dGen v g*ActualAnchor.powerBasis g (Fin.ofNat 8 k)+
        ActualAnchor.gen g*dBasis v g k)

def rawVelocity (v : Fin 64 → F) (g : Fin 2) (k : I) : M :=
  ActualAnchor.cache (∑ j : Fin 4, ActualAnchor.coefficient g k j •
    dBasis v g (2*j.val+ActualAnchor.parity k))

def totalDelta (v : Fin 64 → F) (k : I) : Fin 32 → F :=
  fun i => (rawVelocity v 0 k+rawVelocity v 1 k)
    (row i) (col (ActualAnchor.parity k) i)

def pairBasis (e : Nat) : Matrix (Fin 32) I F :=
  fun i j => ActualAnchor.powerBasis (Fin.ofNat 2 (j.val/4))
    (Fin.ofNat 8 (2*(Fin.ofNat 4 j.val).val+e)) (row i) (col e i)

def correction (v : Fin 64 → F) (k : I) : I → F :=
  (ActualCyclicPair.leftInverse (ActualCyclicBasis.grade k)).mulVec
    (fun j => -totalDelta v k (ActualCyclicPair.rowIndex j))

def residualOf (v : Fin 64 → F) (i : Fin 144) : F :=
  let k := ActualAnchor.retained (Fin.ofNat 6 (i.val/24))
  let j : Fin 32 := ⟨8+i.val%24,by omega⟩
  totalDelta v k j+(pairBasis (ActualAnchor.parity k)).mulVec (correction v k) j

def coordinate (i : Fin 64) : Fin 64 → F := fun j => if i=j then 1 else 0

def jacobian : Matrix (Fin 144) (Fin 64) F :=
  let a := Array.ofFn fun j : Fin 64 => Array.ofFn (residualOf (coordinate j))
  fun i j => (a.getD j.val #[]).getD i.val 0

def pivot : Matrix (Fin 60) (Fin 60) F :=
  ActualAnchor.cache
    (jacobian.submatrix RationalAnchor.normalRows RationalAnchor.normalCols)

theorem jacobian_entry (i : Fin 144) (j : Fin 64) :
    jacobian i j=residualOf (coordinate j) i := by
  simp [jacobian,Array.getD,Fin.isLt]

end Brent.Paper2.Residual.ModularNormalModel
