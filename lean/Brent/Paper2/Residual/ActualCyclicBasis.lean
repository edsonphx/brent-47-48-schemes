import Brent.Paper2.Residual.ActualAnchorSliceBinding
import Brent.Paper2.Spectral.TransferJacobian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! The four original cyclic coefficient pivots are nonsingular.
Small explicit inverse witnesses certify the selected rows. The
original slice identity then determines the existing coefficient table. -/
namespace Brent.Paper2.Residual.ActualCyclicBasis
open scoped BigOperators
open ActualAnchor
open Brent.Paper2.Spectral.TransferJacobian (row col)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def rowIndex (i : Fin 4) : Fin 32 := ⟨i.val,by omega⟩

def grade (k : I) : Fin 2 := ⟨ActualAnchor.parity k,by
  unfold ActualAnchor.parity
  omega⟩

def pivot (g e : Fin 2) : Matrix (Fin 4) (Fin 4) F :=
  fun i j => ActualAnchor.powerBasis g (Fin.ofNat 8 (2*j.val+e.val))
    (row (rowIndex i)) (col e.val (rowIndex i))

def leftInverse (g e : Fin 2) : Matrix (Fin 4) (Fin 4) F :=
  if g=0 then
    if e=0 then
      !![3400,3915,1403,3461;
      714,3061,3664,1564;
      2022,2150,3216,775;
      810,3929,362,1673]
    else
      !![869,2135,607,1084;
      500,2862,140,1300;
      256,613,1113,1026;
      3792,3772,662,630]
  else
    if e=0 then
      !![213,1046,1724,1290;
      1212,3438,778,2724;
      1986,1745,1805,2547;
      3422,1821,661,2498]
    else
      !![2057,655,1113,2238;
      1694,2111,3620,3620;
      1548,1045,555,2492;
      1573,1225,3001,998]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem left_inverse (g e : Fin 2) :
    leftInverse g e * pivot g e = 1 := by
  -- Share the original inverse and powers across the rows of each pivot.
  fin_cases g <;> fin_cases e <;> apply Matrix.ext <;> decide +kernel

theorem det_ne_zero (g e : Fin 2) : (pivot g e).det≠0 :=
  Matrix.det_ne_zero_of_left_inverse (left_inverse g e)

theorem coefficient_equation (g : Fin 2) (k : I) :
    (pivot g (grade k)).mulVec (ActualAnchor.coefficient g k)=
      fun i => ActualAnchor.T g k (row (rowIndex i))
        (col (ActualAnchor.parity k) (rowIndex i)) := by
  funext i
  have h := ActualAnchor.slice_binding g k
    (row (rowIndex i)) (col (ActualAnchor.parity k) (rowIndex i))
  simp only [ActualAnchor.sliceFromBasis,ActualAnchor.cache_eq,
    Finset.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  change (∑ l : Fin 4,
    ActualAnchor.powerBasis g (Fin.ofNat 8 (2*l.val+ActualAnchor.parity k))
      (row (rowIndex i)) (col (ActualAnchor.parity k) (rowIndex i)) *
        ActualAnchor.coefficient g k l)=_
  calc
    _ = ∑ l : Fin 4, ActualAnchor.coefficient g k l *
        ActualAnchor.powerBasis g (Fin.ofNat 8 (2*l.val+ActualAnchor.parity k))
          (row (rowIndex i)) (col (ActualAnchor.parity k) (rowIndex i)) :=
      Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    _ = _ := h

theorem inverse_coefficient (g : Fin 2) (k : I) :
    ((pivot g (grade k))⁻¹).mulVec
      (fun i => ActualAnchor.T g k (row (rowIndex i))
        (col (ActualAnchor.parity k) (rowIndex i)))=
      ActualAnchor.coefficient g k := by
  rw [← coefficient_equation g k,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero g (grade k))),
    Matrix.one_mulVec]

end Brent.Paper2.Residual.ActualCyclicBasis
