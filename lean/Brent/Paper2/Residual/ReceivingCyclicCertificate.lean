import Brent.Paper2.Residual.ActualAnchorInputData
import Brent.Paper2.Residual.GradedSpectralCoordinates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Prime

/-! Finite nonvanishing certificates for the unchanged original receiving
generator at u=1. The first odd slice is recovered from the original
slice change before normalizing by the second even receiving slice.
The Krylov table is checked by seven row recurrences, without evaluating
nested matrix powers or a determinant during a closed computation. -/
namespace Brent.Paper2.Residual.ReceivingCyclicCertificate
open ActualAnchor (F M T)
open RelativeSpectralCoordinates (krylov)
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def reference : M := T 0 5

def referenceInverse : M :=
  !![781,356,3117,1012,0,0,0,0;
    246,1454,2413,2241,0,0,0,0;
    1068,457,2818,1859,0,0,0,0;
    736,1040,3941,3646,0,0,0,0;
    0,0,0,0,1988,666,3618,90;
    0,0,0,0,3275,674,3474,3753;
    0,0,0,0,1708,3041,3679,3852;
    0,0,0,0,2078,1332,72,798]

def generator : M := (T 0 6-(3 : F) • T 0 7)*referenceInverse

def powerRows : M :=
  !![1,0,0,0,0,0,0,0;
    0,0,0,0,2617,1048,29,897;
    2053,1833,578,2174,0,0,0,0;
    0,0,0,0,642,3683,2850,339;
    1506,2207,212,3044,0,0,0,0;
    0,0,0,0,2091,2296,259,1781;
    2539,294,3771,1911,0,0,0,0;
    0,0,0,0,2552,2200,3935,1892]

def powerRowsInverse : M :=
  !![1,0,0,0,0,0,0,0;
    1829,0,127,0,2745,0,3856,0;
    3638,0,499,0,2812,0,2965,0;
    1683,0,1447,0,1630,0,3433,0;
    0,1102,0,1556,0,2088,0,1939;
    0,1855,0,2321,0,2686,0,1328;
    0,2136,0,3901,0,2879,0,3185;
    0,1384,0,2513,0,2317,0,1858]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reference_left_inverse : referenceInverse*reference=1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem reference_det_ne_zero : reference.det≠0 :=
  Matrix.det_ne_zero_of_left_inverse reference_left_inverse

theorem reference_inverse_eq : reference⁻¹=referenceInverse :=
  Matrix.inv_eq_left_inv reference_left_inverse

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem initial_row : ∀ j : Fin 8, powerRows 0 j=(1 : M) 0 j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row_recurrence : ∀ i : Fin 7, ∀ j : Fin 8,
    powerRows i.succ j=(powerRows*generator) i.castSucc j := by
  intro i
  fin_cases i <;> decide +kernel

/-- The checked row recurrence reconstructs the original ordered Krylov
matrix; no change of cyclic row, generator or reference is involved. -/
theorem krylov_binding : krylov generator=powerRows := by
  have h : ∀ k : Fin 8, ∀ j : Fin 8,
      (generator^k.val) 0 j=powerRows k j := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro j
      simpa only [Fin.val_zero,pow_zero] using (initial_row j).symm
    | succ k ih =>
      intro j
      rw [Fin.val_succ,pow_succ,Matrix.mul_apply]
      calc
        _ = (powerRows*generator) k.castSucc j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl (fun l _ =>
            congrArg (fun x : F => x*generator l j) (ih l))
        _ = powerRows k.succ j := (row_recurrence k j).symm
  exact Matrix.ext h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem krylov_left_inverse : powerRowsInverse*krylov generator=1 := by
  rw [krylov_binding]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem krylov_det_ne_zero : (krylov generator).det≠0 :=
  Matrix.det_ne_zero_of_left_inverse krylov_left_inverse

end Brent.Paper2.Residual.ReceivingCyclicCertificate
