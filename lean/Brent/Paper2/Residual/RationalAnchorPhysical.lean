import Brent.Paper2.Residual.RationalAnchorCoefficient

namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving (cache)
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩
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


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_binding : ∀ i j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.physicalMinor i j := by decide

theorem physical_minor_ne_zero : physicalMinor.det≠0 :=
  RationalReduction.det_nonzero_of_binding _ _ physical_minor_binding ActualAnchor.physical_minor_ne_zero

def schurRows : Fin 4 → I := ![4,5,6,7]
def schurCols : Fin 4 → Fin 64 := ![0,1,4,5]

def flatten (t : Slices) : Matrix I (Fin 64) Rat :=
  fun k l => t k (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)

def schurPivot := (flatten (T 0)).submatrix schurRows schurCols
def schurDerivative (d : Slices) : Matrix I (Fin 64) Rat :=
  let A := flatten (T 0)
  let V := flatten d
  let B := inverse schurPivot
  V-V.submatrix id schurCols*B*A.submatrix schurRows id-
    A.submatrix id schurCols*B*V.submatrix schurRows id+
    A.submatrix id schurCols*B*V.submatrix schurRows schurCols*B*A.submatrix schurRows id


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem schur_pivot_binding : ∀ i j : Fin 4,
    RationalReduction.good (p:=3943) (schurPivot i j) ∧
      RationalReduction.red (p:=3943) (schurPivot i j)=ActualAnchor.schurPivot i j := by decide

theorem schur_pivot_nonzero : schurPivot.det≠0 := by
  apply RationalReduction.det_nonzero_of_binding _ _ schur_pivot_binding
  rw [ActualAnchor.schur_minor]
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem normal_schur_binding :
    RationalReduction.good (p:=3943) (schurDerivative normalReceiver 0 2) ∧
      RationalReduction.red (p:=3943) (schurDerivative normalReceiver 0 2)=2831 := by decide

theorem normal_schur_nonzero : schurDerivative normalReceiver 0 2≠0 := by
  intro hz
  have h := normal_schur_binding.2
  rw [hz] at h
  have h0 : RationalReduction.red (p:=3943) 0=0 := by decide
  rw [h0] at h
  exact (by decide : (0 : F)≠2831) h

end Brent.Paper2.Residual.RationalAnchor
