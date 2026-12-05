import Brent.Paper2.Residual.CommutatorVariation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel

/-! Explicit linearization of the two spectral equations.
Independent of the historical row/column numbering. -/
namespace Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Residual
open Brent.Paper2.Residual.NormalizedTotal

variable {R : Type*} [CommRing R]
abbrev I := Fin 8
abbrev M (R : Type*) := Matrix I I R

def dfirst (X Z dX dZ : M R) : M R :=
  bracket dX Z+bracket X dZ

def dsecond (a b c X Z dX dZ : M R) : M R :=
  bracket a dZ+bracket dX c+dZ*b*X+Z*b*dX-dX*b*Z-X*b*dZ

theorem first_expansion (X Z dX dZ : M R) (t : R) :
    bracket (X+t • dX) (Z+t • dZ)=
      bracket X Z+t • dfirst X Z dX dZ+(t*t) • bracket dX dZ := by
  simp only [bracket,dfirst,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,smul_add,smul_sub,smul_smul]
  abel

theorem second_expansion (a b c X Z dX dZ : M R) (t : R) :
    CommutatorVariation.transfer a b c (X+t • dX) (Z+t • dZ)=
      CommutatorVariation.transfer a b c X Z+
        t • dsecond a b c X Z dX dZ+(t*t) • (dZ*b*dX-dX*b*dZ) := by
  simp only [CommutatorVariation.transfer,dsecond,bracket,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,smul_smul]
  abel

def row (i : Fin 32) : I := Fin.ofNat 8 (i.val/4)
def col (e : Nat) (i : Fin 32) : I :=
  Fin.ofNat 8 (i.val%4+4*((i.val/16+e)%2))

def elementary (e : Nat) (k : Fin 32) : M R :=
  fun i j => if i=row k ∧ j=col e k then 1 else 0

def jac (a b c X Z : M R) : Matrix (Fin 64) (Fin 64) R :=
  fun i j =>
    let k := Fin.ofNat 32 j.val
    let dX := if j.val<32 then elementary 1 k else 0
    let dZ := if j.val<32 then 0 else elementary 0 k
    let r := Fin.ofNat 32 i.val
    if i.val<32 then dfirst X Z dX dZ (row r) (col 1 r)
    else dsecond a b c X Z dX dZ (row r) (col 0 r)

end Brent.Paper2.Spectral.TransferJacobian
