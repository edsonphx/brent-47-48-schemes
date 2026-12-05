import Brent.Paper2.Residual.RationalAnchorSlices
import Brent.Paper2.Residual.ActualAnchorCyclicData
import Brent.Paper2.Spectral.TransferJacobian

/-! Original rational cyclic coordinates, separated from their closed
replay certificates. Every definition retains its established name and
formula. The selected receiving input remains the original u=1 anchor. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving

def parity := ActualAnchor.parity
def packed (e : Nat) (A : M) (i : Fin 32) : Rat := A (row i) (col e i)
def unpack (e : Nat) (v : Fin 32 → Rat) : M :=
  fun i j => if (i.val/4+j.val/4)%2=e then v (Fin.ofNat 32 (4*i.val+j.val%4)) else 0

def ref (g : Fin 2) : M := T g 4
def gen (g : Fin 2) : M := cache (T g 6*inv (ref g))
def basis (g : Fin 2) (k : I) : M := cache (gen g^k.val*ref g)

def basisPacked (g : Fin 2) (e : Nat) : Matrix (Fin 32) (Fin 4) Rat :=
  fun i j => packed e (basis g (Fin.ofNat 8 (2*j.val+e))) i

def firstRows (i : Fin 4) : Fin 32 := ⟨i.val,by omega⟩
def basisPivot (g : Fin 2) (e : Nat) : Matrix (Fin 4) (Fin 4) Rat :=
  (basisPacked g e).submatrix firstRows id
def coefficients (g : Fin 2) (k : I) : Fin 4 → Rat :=
  (inv (basisPivot g (parity k))).mulVec (fun i => packed (parity k) (T g k) (firstRows i))

def fromBasis (g : Fin 2) (k : I) : M :=
  cache (∑ j : Fin 4, coefficients g k j • basis g (Fin.ofNat 8 (2*j.val+parity k)))

def pairBasis (e : Nat) : Matrix (Fin 32) (Fin 8) Rat :=
  fun i j => basisPacked (Fin.ofNat 2 (j.val/4)) e i (Fin.ofNat 4 j.val)
def pairRows (i : Fin 8) : Fin 32 := ⟨i.val,by omega⟩
def pairPivot (e : Nat) : Matrix (Fin 8) (Fin 8) Rat :=
  (pairBasis e).submatrix pairRows id

end Brent.Paper2.Residual.RationalAnchor
