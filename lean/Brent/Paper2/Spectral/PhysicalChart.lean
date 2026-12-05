import Brent.Paper2.Spectral.Marked.Group0
import Brent.Paper2.Spectral.Marked.Group1
import Brent.FamilyTangents

/-! Reconstructed graded 88-coordinate chart for each aggregate.
The polynomial parameterization is valid over every commutative ring.
The selected references are linear combinations, not additional coordinates. -/
namespace Brent.Paper2.Spectral.PhysicalChart
open scoped BigOperators

abbrev I := Fin 8
abbrev K := Fin 32
abbrev V := Fin 88
abbrev G := Fin 2

def parity (k : I) : Nat := (k.val/2)%2
def row (j : K) : I := Fin.ofNat 8 (j.val/4)
def col (e : Nat) (j : K) : I :=
  Fin.ofNat 8 (j.val%4+4*((j.val/16+e)%2))

def graded {R : Type*} [Zero R] (e : Nat) (x : K → R) : Matrix I I R :=
  fun i j => if (i.val/4+j.val/4)%2=e then
    x (Fin.ofNat 32 (4*i.val+j.val%4)) else 0

def refIndex (g : G) : I := Fin.ofNat 8 (4*g.val)
def genIndex (g : G) : I := Fin.ofNat 8 (4*g.val+2)

def retained (g : G) : Fin 6 → I :=
  if g=0 then ![1,3,4,5,6,7] else ![0,1,2,3,5,7]

variable {R : Type*} [CommRing R]

def ref (x : V → R) : Matrix I I R :=
  graded 0 (fun j => x (Fin.ofNat 88 j.val))

def gen (x : V → R) : Matrix I I R :=
  graded 1 (fun j => x (Fin.ofNat 88 (32+j.val)))

def coeff (x : V → R) (l : Fin 6) (j : Fin 4) : R :=
  x (Fin.ofNat 88 (64+4*l.val+j.val))

def polySlice (g : G) (x : V → R) (l : Fin 6) : Matrix I I R :=
  (∑ j : Fin 4, coeff x l j • (gen x)^(2*j.val+parity (retained g l)))*ref x

def other (g : G) (x : V → R) (k : I) : Matrix I I R :=
  ∑ l : Fin 6, if retained g l=k then polySlice g x l else 0

def slice (g : G) (x : V → R) (k : I) : Matrix I I R :=
  if k=refIndex g then ref x-2 • other g x (k+1)
  else if k=genIndex g then gen x*ref x-3 • other g x (k+1)
  else other g x k

def pair (x : Fin 176 → R) (g : G) : V → R :=
  fun i => x (Fin.ofNat 176 (88*g.val+i.val))

def total (x : Fin 176 → R) (e : Fin 256) : R :=
  let k : I := Fin.ofNat 8 (e.val/32)
  let j : K := Fin.ofNat 32 e.val
  (slice 0 (pair x 0) k+slice 1 (pair x 1) k) (row j) (col (parity k) j)

def jet (x : Fin 176 → R) (j : Fin 176) : Fin 176 → DualNumber R :=
  fun i => ⟨x i,if i=j then 1 else 0⟩

def jacobian (x : Fin 176 → R) : Matrix (Fin 256) (Fin 176) R :=
  fun e j => (total (jet x j) e).snd

end Brent.Paper2.Spectral.PhysicalChart
