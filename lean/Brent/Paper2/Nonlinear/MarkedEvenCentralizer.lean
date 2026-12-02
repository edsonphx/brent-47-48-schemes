import Brent.Paper2.Nonlinear.SquareCommute
import Brent.Paper2.Nonlinear.MarkedOddNumerator

/-! development contributor: the even marked centralizer has an actual four-power
basis. Full marked cross compatibility therefore forces the second
square commutation, without assuming the odd commutator.
The anchor determinant is a rational nonvanishing check, not a
specialization-based assertion of generic vanishing. -/
namespace Brent.Paper2.Nonlinear.MarkedEvenCentralizer
open scoped BigOperators
open Residual Receiving RelativeSpectralCoordinates
open RelativeSourceSubstitution (ctx)
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentChart
open MarkedDescentFinal
open ActualReceiverCyclic (gen gen_grade)
open ActualReceiverRemainder (value iRef iRef_nonzero)
open MarkedCyclicClosure (slice defect)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

def evenKrylov {F : Type*} [CommRing F]
    (T : Matrix (Fin 8) (Fin 8) F) : Matrix (Fin 4) (Fin 4) F :=
  fun i j => (T^i.val) 0 (Fin.ofNat 8 j.val)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem even_anchor_nonzero : (evenKrylov Z0).det ≠ 0 := by
  decide +kernel

theorem even_regular : RegularAt.MatAt ctx (evenKrylov Z) (evenKrylov Z0) :=
  fun i j => matrix_pow_regular ctx Z_regular i.val 0 (Fin.ofNat 8 j.val)

theorem even_nonzero : (evenKrylov Z).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx even_regular even_anchor_nonzero)).ne_zero

theorem Z_grade : Graded 0 Z :=
  MarkedCyclicClosure.slice_grade 0

theorem Z_pow_grade (n : Nat) : Graded 0 (Z^n) := by
  induction n with
  | zero => simpa using (graded_one (K:=FormalField))
  | succ n ih =>
    rw [pow_succ]
    exact graded_mul ih Z_grade

def rowMatrix (T : FM) : Matrix (Fin 4) (Fin 4) FormalField :=
  fun _ j => T 0 (Fin.ofNat 8 j.val)

/-- The even part of the cyclic centralizer is spanned by the actual
marked even slice. This uses only its nonzero four-row determinant
and the independently certified cyclicity of the odd generator. -/
theorem even_centralizer_polynomial (hZ : Commute gen Z)
    (T : FM) (hT : Commute gen T) (hg : Graded 0 T) :
    ∃ c : Fin 4 → FormalField, T=∑ i : Fin 4,c i • Z^i.val := by
  let L := evenKrylov Z
  let c : Fin 4 → FormalField := fun i => (rowMatrix T*inv L) 0 i
  let P : FM := ∑ i : Fin 4,c i • Z^i.val
  have hmul : (rowMatrix T*inv L)*L=rowMatrix T := by
    rw [mul_assoc,inv_left L even_nonzero,mul_one]
  have hP : Commute gen P := by
    show gen*P=P*gen
    simp only [P,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hZ.pow_right i.val).eq]
  have hp : Graded 0 P :=
    graded_sum Finset.univ _ (fun i _ => graded_smul (Z_pow_grade i.val) (c i))
  have hr (j : Fin 4) : P 0 (Fin.ofNat 8 j.val)=T 0 (Fin.ofNat 8 j.val) := by
    have h := congrFun (congrFun hmul 0) j
    simpa only [P,c,L,rowMatrix,evenKrylov,Matrix.mul_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using h
  have hz : rowData (T-P) 0=0 := by
    funext i
    change T 0 (Fin.ofNat 8 i.val)-P 0 (Fin.ofNat 8 i.val)=0
    rw [hr i,sub_self]
  have hrow (j : Fin 8) : T 0 j=P 0 j :=
    sub_eq_zero.mp (row_zero_of_grade (T-P) 0 (graded_sub hg hp) hz j)
  refine ⟨c,?_⟩
  exact eq_of_cyclic_row gen 1 1 T P (by simp) (by simp)
    ActualReceiverCyclic.cyclic (by simpa using hT) (by simpa using hP) hrow

theorem square_polynomial_of_single_axis (ha : WeightedCyclicCompletion.SingleAxis) :
    ∃ c : Fin 4 → FormalField, gen^2=∑ i : Fin 4,c i • Z^i.val :=
  even_centralizer_polynomial
    (SquareCommute.first_commute_of_single_axis ha) (gen^2)
    ((Commute.refl gen).pow_right 2) (graded_pow gen gen_grade 2)

/-- Descend either physical cross equation independently. The odd
commutator is not used. -/
theorem Z_commute_odd_of_cross (h : Fin 2)
    (hc : CommutatorIdentities.cross Hm Jl (N h)=0) :
    Commute Z (value (ActualNumerators.oddIndex h)*inv iRef) :=
  MarkedDescentFinal.descend_commute 0 (ActualNumerators.oddIndex h)
    (MarkedDescentFinal.original_cross_of_reduced h hc)

theorem square_second_of_cross (hx : CrossZeros) :
    Commute (gen^2) (slice 3) := by
  have ha : WeightedCyclicCompletion.SingleAxis := hx.1 0 0
  obtain ⟨c,hc⟩ := square_polynomial_of_single_axis ha
  have hZC : Commute Z (slice 3) :=
    Z_commute_odd_of_cross 1 (cross_left hx 1)
  rw [hc]
  show _*_=_*_
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,(hZC.pow_left i.val).eq]

/-- Full cross compatibility and four original marked scalar row
entries now suffice. No generic odd coefficient kernel or ruling
closure is required. -/
theorem dimension_rank_of_cross_second_row (hx : CrossZeros)
    (hr : rowData (defect 3) 0=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  SquareCommute.dimension_rank_of_axis_square_second
    (hx.1 0 0) (square_second_of_cross hx) hr

end
end Brent.Paper2.Nonlinear.MarkedEvenCentralizer
