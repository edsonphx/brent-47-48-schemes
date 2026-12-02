import Brent.Paper2.Residual.GradedSpectralCoordinates
import Brent.Paper2.Nonlinear.EtaArchive
import Brent.Paper2.Residual.ActualAnchorPhysical
import Brent.Paper2.Residual.RationalReduction

/-! Exact rational physical coordinates, reconstructed from the
receiving map at the original u=1 anchor. The first four packed
rows are the basis pivots in all four grade/group choices. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving
abbrev M := Matrix I I Rat
abbrev Slices := I → M
abbrev F := ActualAnchor.F
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩

def parity := ActualAnchor.parity
def T (g : Fin 2) : Slices :=
  fun k => cache (anchorAggregate g k)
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reference_units : ∀ g : Fin 2, ∀ i j : I,
    (inv (ref g)*ref g) i j=(1 : M) i j := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_units : ∀ g e : Fin 2, ∀ i j : Fin 4,
    (inv (basisPivot g e.val)*basisPivot g e.val) i j=
      (1 : Matrix (Fin 4) (Fin 4) Rat) i j := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_binding : ∀ g : Fin 2, ∀ k i j : I,
    fromBasis g k i j=T g k i j := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient_reduction : ∀ g : Fin 2, ∀ k : I, ∀ j : Fin 4,
    RationalReduction.good (p:=3943) (coefficients g k j) ∧
      RationalReduction.red (p:=3943) (coefficients g k j)=ActualAnchor.coefficient g k j := by decide

def pairBasis (e : Nat) : Matrix (Fin 32) (Fin 8) Rat :=
  fun i j => basisPacked (Fin.ofNat 2 (j.val/4)) e i (Fin.ofNat 4 j.val)
def pairRows (i : Fin 8) : Fin 32 := ⟨i.val,by omega⟩
def pairPivot (e : Nat) : Matrix (Fin 8) (Fin 8) Rat :=
  (pairBasis e).submatrix pairRows id

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pair_units : ∀ e : Fin 2, ∀ i j : I,
    (inv (pairPivot e.val)*pairPivot e.val) i j=(1 : M) i j := by decide

end Brent.Paper2.Residual.RationalAnchor
