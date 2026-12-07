import Brent.Paper2.Nonlinear.SmallDetCore

/-! The original block and Kronecker conventions, and their quartic
divided-difference projector, over an arbitrary commutative ring. -/
namespace Brent.Paper2.Nonlinear.CrossPolynomialOperator
open scoped BigOperators

abbrev M (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R

variable {R : Type*} [CommRing R]

def block (a : M R 8) (g : Fin 2) : M R 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

def kron (a b : M R 4) : M R 16 := fun i j =>
  a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 (j.val/4))*
  b (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

def other (g : Fin 2) : Fin 2 := if g=0 then 1 else 0

def projector (h j : M R 8) (g : Fin 2) : M R 16 :=
  let a := h*j
  let ap := block a g
  let am := block a (other g)
  let L := kron ap 1
  let D := kron 1 am.transpose
  let C4 : M R 16 := ∑ i : Fin 4,L^i.val*D^(3-i.val)
  (C4+∑ k : Fin 3,
    (SmallDet.coeff ap (k.val+1)) •
      (∑ i : Fin 3,if i.val≤k.val then
        L^i.val*D^(k.val-i.val) else 0))*kron 1 (block j (other g)).transpose

end Brent.Paper2.Nonlinear.CrossPolynomialOperator
