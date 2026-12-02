import Brent.Paper2.Residual.RationalPhysicalJacobianReduction
import Brent.Paper2.Residual.RationalPhysicalJacobianData
import Brent.Paper2.Residual.RationalAnchorCoefficient

namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving (cache)
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩


/-! The rational minor is reduced entrywise and compared with the literal
modular table `ActualAnchor.litTop`, which `ActualAnchor.physical_eq_litTop`
identifies with the modular physical minor. The kernel checks eight rows at a
time instead of evaluating all 172 rows in the elaborator with `decide`. -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_0 : ∀ i : Fin 172, i.val / 8 = 0 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_1 : ∀ i : Fin 172, i.val / 8 = 1 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_2 : ∀ i : Fin 172, i.val / 8 = 2 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_3 : ∀ i : Fin 172, i.val / 8 = 3 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_4 : ∀ i : Fin 172, i.val / 8 = 4 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_5 : ∀ i : Fin 172, i.val / 8 = 5 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_6 : ∀ i : Fin 172, i.val / 8 = 6 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_7 : ∀ i : Fin 172, i.val / 8 = 7 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_8 : ∀ i : Fin 172, i.val / 8 = 8 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_9 : ∀ i : Fin 172, i.val / 8 = 9 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_10 : ∀ i : Fin 172, i.val / 8 = 10 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_11 : ∀ i : Fin 172, i.val / 8 = 11 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_12 : ∀ i : Fin 172, i.val / 8 = 12 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_13 : ∀ i : Fin 172, i.val / 8 = 13 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_14 : ∀ i : Fin 172, i.val / 8 = 14 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_15 : ∀ i : Fin 172, i.val / 8 = 15 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_16 : ∀ i : Fin 172, i.val / 8 = 16 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_17 : ∀ i : Fin 172, i.val / 8 = 17 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_18 : ∀ i : Fin 172, i.val / 8 = 18 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_19 : ∀ i : Fin 172, i.val / 8 = 19 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_20 : ∀ i : Fin 172, i.val / 8 = 20 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem physical_minor_rows_21 : ∀ i : Fin 172, i.val / 8 = 21 → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j := by
  intro i _ j
  have h := RationalAnchorReduction.physicalMinor_binding i j
  rwa [ActualAnchor.physical_eq_litTop] at h

theorem physical_minor_rows : ∀ b, b < 22 → ∀ i : Fin 172, i.val / 8 = b → ∀ j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.litTop i j
  | 0, _ => physical_minor_rows_0
  | 1, _ => physical_minor_rows_1
  | 2, _ => physical_minor_rows_2
  | 3, _ => physical_minor_rows_3
  | 4, _ => physical_minor_rows_4
  | 5, _ => physical_minor_rows_5
  | 6, _ => physical_minor_rows_6
  | 7, _ => physical_minor_rows_7
  | 8, _ => physical_minor_rows_8
  | 9, _ => physical_minor_rows_9
  | 10, _ => physical_minor_rows_10
  | 11, _ => physical_minor_rows_11
  | 12, _ => physical_minor_rows_12
  | 13, _ => physical_minor_rows_13
  | 14, _ => physical_minor_rows_14
  | 15, _ => physical_minor_rows_15
  | 16, _ => physical_minor_rows_16
  | 17, _ => physical_minor_rows_17
  | 18, _ => physical_minor_rows_18
  | 19, _ => physical_minor_rows_19
  | 20, _ => physical_minor_rows_20
  | 21, _ => physical_minor_rows_21
  | b+22, h => absurd h (by omega)

theorem physical_minor_binding : ∀ i j : Fin 172,
    RationalReduction.good (p:=3943) (physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (physicalMinor i j)=ActualAnchor.physicalMinor i j := by
  intro i j
  rw [ActualAnchor.physical_eq_litTop]
  exact physical_minor_rows (i.val / 8) (by have := i.isLt; omega) i rfl j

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
      RationalReduction.red (p:=3943) (schurPivot i j)=ActualAnchor.schurPivot i j := by decide +kernel

theorem schur_pivot_nonzero : schurPivot.det≠0 := by
  apply RationalReduction.det_nonzero_of_binding _ _ schur_pivot_binding
  rw [ActualAnchor.schur_minor]
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem normal_schur_binding :
    RationalReduction.good (p:=3943) (schurDerivative normalReceiver 0 2) ∧
      RationalReduction.red (p:=3943) (schurDerivative normalReceiver 0 2)=2831 := by decide +kernel

theorem normal_schur_nonzero : schurDerivative normalReceiver 0 2≠0 := by
  intro hz
  have h := normal_schur_binding.2
  rw [hz] at h
  have h0 : RationalReduction.red (p:=3943) 0=0 := by decide
  rw [h0] at h
  exact (by decide : (0 : F)≠2831) h

end Brent.Paper2.Residual.RationalAnchor
