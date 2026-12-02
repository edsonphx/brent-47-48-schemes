import Brent.Paper2.Residual.ActualAnchorGroups
import Brent.Census.Minors
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Actual 172-pivot and 173-augmented physical Jacobians at u=1.
The parity coefficients and selected columns are recomputed from
the recovered original anchor. Independent replay gives determinant
2776 for the first minor and normal derivative 2831 modulo 3943.
All assertions in this file concern the actual modular anchor. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def coefficient (g : Fin 2) (k : I) (l : Fin 4) : F :=
  (if g=0 then (!![0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;1,0,0,0;
      1706,1682,2052,615;1,0,0,0;592,1282,198,1025] : Matrix I (Fin 4) F)
   else !![439,195,3227,1408;3447,779,2784,2004;1882,1188,3493,248;
      3931,2452,101,3699;1,0,0,0;2630,2064,3437,370;1,0,0,0;1422,3052,2850,2520]) k l

def ref (g : Fin 2) : M := T g 4
def gen (g : Fin 2) : M := cache (T g 6*inverse (ref g))
def powerBasis (g : Fin 2) (k : I) : M := cache (gen g ^ k.val*ref g)
def sliceFromBasis (g : Fin 2) (k : I) : M :=
  cache (∑ l : Fin 4, coefficient g k l •
    powerBasis g (Fin.ofNat 8 (2*l.val+parity k)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem slice_binding : ∀ g : Fin 2, ∀ k i j : I,
    sliceFromBasis g k i j=T g k i j := by decide +kernel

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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_inverse_entries : ∀ i j : Fin 172,
    (inverse physicalMinor*physicalMinor) i j=(1 : Matrix (Fin 172) (Fin 172) F) i j := by decide +kernel

theorem physical_minor_ne_zero : physicalMinor.det≠0 := by
  apply Residual.InverseReplay.det_nonzero
  rw [← inverse_eq]
  exact Matrix.ext physical_inverse_entries

def schurRows : Fin 4 → I := ![4,5,6,7]
def schurCols : Fin 4 → Fin 64 := ![0,1,4,5]

def flatten (t : Slices) : Matrix I (Fin 64) F :=
  fun k l => t k (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)

def schurPivot := (flatten (T 0)).submatrix schurRows schurCols
def schurDerivative (d : Slices) : Matrix I (Fin 64) F :=
  let A := flatten (T 0)
  let V := flatten d
  let B := inverse schurPivot
  V-V.submatrix id schurCols*B*A.submatrix schurRows id-
    A.submatrix id schurCols*B*V.submatrix schurRows id+
    A.submatrix id schurCols*B*V.submatrix schurRows schurCols*B*A.submatrix schurRows id

theorem schur_minor : schurPivot.det=1629 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem normal_derivative : schurDerivative normalReceiver 0 2=2831 := by decide +kernel

def augmentedPhysical : Matrix (Fin 173) (Fin 176) F :=
  fun i j => if h : i.val<172 then physicalJac (selected ⟨i.val,h⟩) j
    else if j.val<88 then schurDerivative (direction 0 (Fin.ofNat 88 j.val)) 0 2 else 0

def augmentedMinor : Matrix (Fin 173) (Fin 173) F :=
  cache (augmentedPhysical.submatrix id (fun i => ⟨i.val,by omega⟩))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem augmented_inverse_entries : ∀ i j : Fin 173,
    (inverse augmentedMinor*augmentedMinor) i j=(1 : Matrix (Fin 173) (Fin 173) F) i j := by decide +kernel

theorem augmented_minor_ne_zero : augmentedMinor.det≠0 := by
  apply Residual.InverseReplay.det_nonzero
  rw [← inverse_eq]
  exact Matrix.ext augmented_inverse_entries

end Brent.Paper2.Residual.ActualAnchor
