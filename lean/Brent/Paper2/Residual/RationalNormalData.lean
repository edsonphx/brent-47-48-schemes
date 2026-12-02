import Brent.Paper2.Residual.RationalPhysicalJacobianData

/-! The unchanged rational normal construction at the original selected anchor.
The free coordinates and ordered sixty-coordinate solve are retained exactly;
this provider separates those definitions from their numerical certificates. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving

def sign (g : Fin 2) : Rat := if g=0 then 1 else -1

def dRef (v : Fin 64 → Rat) : M :=
  unpack 0 (fun i => v ⟨i.val,by omega⟩)

def dRawGen (v : Fin 64 → Rat) : M :=
  unpack 1 (fun i => v ⟨32+i.val,by omega⟩)

def dGen (v : Fin 64 → Rat) (g : Fin 2) : M :=
  cache ((sign g) • ((dRawGen v-gen g*dRef v)*inv (ref g)))

def dBasis (v : Fin 64 → Rat) (g : Fin 2) : Nat → M
  | 0 => sign g • dRef v
  | k+1 => cache (dGen v g*basis g (Fin.ofNat 8 k)+gen g*dBasis v g k)

def rawVelocity (v : Fin 64 → Rat) (g : Fin 2) (k : I) : M :=
  cache (∑ j : Fin 4, coefficients g k j • dBasis v g (2*j.val+parity k))

def totalDelta (v : Fin 64 → Rat) (k : I) : Fin 32 → Rat :=
  packed (parity k) (rawVelocity v 0 k+rawVelocity v 1 k)

def correction (v : Fin 64 → Rat) (k : I) : Fin 8 → Rat :=
  (inv (pairPivot (parity k))).mulVec (fun j => -totalDelta v k (pairRows j))

def velocityOf (v : Fin 64 → Rat) (g : Fin 2) (k : I) : M :=
  if k=4 ∨ k=6 then rawVelocity v g k else
  cache (rawVelocity v g k+
    ∑ j : Fin 4, correction v k (Fin.ofNat 8 (4*g.val+j.val)) •
      basis g (Fin.ofNat 8 (2*j.val+parity k)))

def residualOf (v : Fin 64 → Rat) (i : Fin 144) : Rat :=
  let k := retained (Fin.ofNat 6 (i.val/24))
  let j : Fin 32 := ⟨8+i.val%24,by omega⟩
  totalDelta v k j+(pairBasis (parity k)).mulVec (correction v k) j

def coordinate (i : Fin 64) : Fin 64 → Rat := fun j => if i=j then 1 else 0

def jacobian : Matrix (Fin 144) (Fin 64) Rat :=
  let a := Array.ofFn fun j : Fin 64 => Array.ofFn (residualOf (coordinate j))
  fun i j => (a.getD j.val #[]).getD i.val 0

def normalRows : Fin 60 → Fin 144 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,
    24,25,26,27,96,97,98,99,32,33,34,35,36,37,38,39,40,41,42,43,
    56,57,58,59,48,49,50,51,52,53,54,55,44,45,100,101]

def normalCols (i : Fin 60) : Fin 64 := ⟨i.val,by omega⟩

def freeCols (i : Fin 4) : Fin 64 := ⟨60+i.val,by omega⟩

def freeValues : Fin 4 → Rat := ![188,3668,1024,2418]

def normalPivot : Matrix (Fin 60) (Fin 60) Rat :=
  cache (jacobian.submatrix normalRows normalCols)

def rhs : Fin 60 → Rat :=
  -(jacobian.submatrix normalRows freeCols).mulVec freeValues

def normalVector : Fin 64 → Rat :=
  let a := Array.ofFn ((inv normalPivot).mulVec rhs)
  fun i => if i.val<60 then a.getD i.val 0 else freeValues (Fin.ofNat 4 i.val)

def normal (g : Fin 2) : Slices := fun k => cache (velocityOf normalVector g k)

end Brent.Paper2.Residual.RationalAnchor
