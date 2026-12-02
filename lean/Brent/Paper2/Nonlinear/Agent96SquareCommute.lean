import Brent.Paper2.Nonlinear.Agent76FinalClosureSquareRow
import Brent.Paper2.Nonlinear.Agent66CompletionSingleAxis

/-! Agent 60: exact physical square blocks and independent first
cross descent. The first square commutation and its four row
conditions follow from the single cross axis, with no odd compatibility
assumption. The second square commutation remains a physical obligation.
No numerical vanishing is used. -/
namespace Brent.Paper2.Nonlinear.Agent96SquareCommute
open Residual Receiving
open ActualReceiverCyclic (gen gen_grade ref_grade)
open ActualReceiverRemainder (M value iRef iRef_nonzero)
open Agent76FinalClosure (slice defect)
open CubicBalance (blockAt blockAt_mul off_zero even_inv)
open RelativeSpectralCoordinates (Graded rowData)
noncomputable section

/-- Actual inverse reference is even. -/
theorem inverse_even : CubicBalance.even (inv iRef) := by
  apply even_inv _ _ iRef_nonzero
  intro i j h
  apply ref_grade i j
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- The normalized generator's off-diagonal factors are the actual
receiving blocks times the appropriate inverse reference block. -/
theorem gen_block (g h : Fin 2) :
    blockAt gen g h=blockAt (value 2) g h*block (inv iRef) h := by
  unfold gen
  rw [blockAt_mul]
  fin_cases h
  · rw [off_zero _ inverse_even 1 0 (by decide),mul_zero,add_zero]
    rfl
  · rw [off_zero _ inverse_even 0 1 (by decide),mul_zero,zero_add]
    rfl

theorem gen_diagonal_zero (g : Fin 2) : blockAt gen g g=0 := by
  ext i j
  unfold blockAt
  apply gen_grade
  fin_cases g <;> fin_cases i <;> fin_cases j <;> decide

/-- No diagonal entries of a general commutator are assumed zero.
This is the exact square of the actual odd normalized generator,
using its established grading. -/
theorem gen_square_block (g : Fin 2) :
    block (gen^2) g=
      (blockAt (value 2) g (CrossPolynomialOperator.other g)*
        block (inv iRef) (CrossPolynomialOperator.other g))*
      (blockAt (value 2) (CrossPolynomialOperator.other g) g*
        block (inv iRef) g) := by
  change blockAt (gen^2) g g=_
  rw [pow_two,blockAt_mul]
  fin_cases g
  · rw [gen_diagonal_zero 0,zero_mul,zero_add,gen_block,gen_block]
    rfl
  · rw [gen_diagonal_zero 1,mul_zero,add_zero,gen_block,gen_block]
    rfl

theorem gen_square_off (g h : Fin 2) (hne : g≠h) :
    blockAt (gen^2) g h=0 := by
  rw [pow_two,blockAt_mul]
  fin_cases g <;> fin_cases h
  · exact (hne rfl).elim
  · rw [gen_diagonal_zero 0,gen_diagonal_zero 1,zero_mul,mul_zero,add_zero]
  · rw [gen_diagonal_zero 0,gen_diagonal_zero 1,mul_zero,zero_mul,add_zero]
  · exact (hne rfl).elim

end

section MarkedCross
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentChart
open Agent33MarkedDescentFinal
open Receiving.ActualCrossQuotient
local instance : DecidableEq Extension := Classical.decEq _

/-- The first physical cross relation alone gives the original
even/odd commutation; unlike the existing two-commutator theorem,
there is no hypothesis on the marked odd numerator. -/
theorem original_first_of_cross
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0) :
    Commute (V 0*Fref) (V 2*Fref) := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
  let B := N 0*Fref
  have hFI : Fref*Iref=1 := inv_left _ Iref_nonzero
  have hIF : Iref*Fref=1 := inv_right _ Iref_nonzero
  have hH : H=W+(emm-ell) • (1 : Agent33MarkedDescentField.M) := by
    dsimp [H,W]
    rw [← even_binding.1,← even_binding.2,Matrix.add_mul,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,hIF]
    module
  have hWJ : W*J=ql • (1 : Agent33MarkedDescentField.M) := by
    dsimp [W,J]
    calc
      _ = Hl*(Fref*Iref)*Jl := by noncomm_ring
      _ = _ := by rw [hFI,mul_one,inverse_left.1]
  have hJW : J*W=ql • (1 : Agent33MarkedDescentField.M) := by
    dsimp [J,W]
    calc
      _ = Iref*(Jl*Hl)*Fref := by noncomm_ring
      _ = _ := by rw [inverse_left.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  have hTriple (X Y : Agent33MarkedDescentField.M) :
      (X*Fref)*(Iref*Jl)*(Y*Fref)=(X*Jl*Y)*Fref := by
    calc
      _ = (X*(Fref*Iref)*Jl*Y)*Fref := by noncomm_ring
      _ = _ := by rw [hFI,mul_one]
  have hx : CommutatorIdentities.cross H J B=0 := by
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [hTriple,he,sub_self]
  have hb := Agent46FinalTheorem.single_cross W H J B ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW hx
  have hW : W=V 0*Fref+ell • (1 : Agent33MarkedDescentField.M) := by
    dsimp [W]
    rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,hIF]
  have hB : B=qoActual • (V 2*Fref) := by
    simpa [B,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : Agent33MarkedDescentField.M => X*Fref) (odd_binding_actual 0)
  have he := hb.eq
  rw [hW,hB] at he
  simp only [Matrix.mul_smul,Matrix.smul_mul] at he
  have he := cancel_scalar _ qo_nonzero _ _ he
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at he
  exact add_right_cancel he

theorem first_commute_of_single_axis (ha : Agent66Completion.SingleAxis) :
    Commute gen (slice 0) :=
  (descend_commute 0 2 (original_first_of_cross
    (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha)))).symm

theorem first_square_of_single_axis (ha : Agent66Completion.SingleAxis) :
    Commute (gen^2) (slice 0) :=
  (first_commute_of_single_axis ha).pow_left 2

/-- Mixed route: the entire first square-row branch is eliminated
by the first cross family. Only the second square and four second
row entries survive; neither ordinary odd compatibility nor the
second cross family is assumed. -/
theorem dimension_rank_of_axis_square_second
    (ha : Agent66Completion.SingleAxis)
    (hs : Commute (gen^2) (slice 3))
    (hr : rowData (defect 3) 0=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 := by
  have h23 := Agent76FinalClosure.commute_of_square_graded_row
    gen (slice 3) 0 ActualReceiverCyclic.cyclic
    Agent76FinalClosure.defect3_grade hs hr
  exact ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    (first_commute_of_single_axis ha).symm h23

end MarkedCross
end Brent.Paper2.Nonlinear.Agent96SquareCommute
