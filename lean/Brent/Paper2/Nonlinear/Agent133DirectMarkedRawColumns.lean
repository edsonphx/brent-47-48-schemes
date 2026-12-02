import Brent.Paper2.Nonlinear.Agent105MarkedDefectClosure

/-! Agent 97: raw marked affine-pencil certificates. Right cyclicity
eliminates an entire parity-allowed column of either original
degree-at-most-five block numerator, without a second cofactor. -/
namespace Brent.Paper2.Nonlinear.Agent133DirectMarked
open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeSpectralCoordinates (Graded graded_mul graded_sub graded_smul krylov krylov_regular det_unit_of_regular)
open ActualReceiverRemainder (M value iRef iRef_nonzero left left_nonzero scalar scalar_nonzero ev eval_dvd)
open ActualReceiverCyclic (anchorReference anchor_reference_nonzero ref_regular ref_grade)
open ActualReceiverBlockCertificate (blockNumerator)
open ActualReceiverAffine (cubic)
open Agent76FinalClosure (slice defect)
open Agent97SquareRows (q q_nonzero)
noncomputable section

def rightSlice (i : Fin 4) : M := inv iRef * value i
def rightGen : M := rightSlice 2
def rightAnchor : Matrix (Fin 8) (Fin 8) Rat :=
  inv anchorReference * receiving anchorSource anchorInput 2

theorem right_regular : RegularAt.MatAt ctx rightGen rightAnchor :=
  RegularAt.matrix_mul ctx
    (RegularAt.matrix_inv ctx ref_regular anchor_reference_nonzero)
    (RelativeAggregateRegular.receiving_regular 2)

/-- Packed anchor replay (undo sliceChange at 6) gives determinant
3513 modulo 3943. The Lean check is directly over Rat. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem right_anchor_cyclic : (krylov rightAnchor).det ≠ 0 := by
  decide

theorem right_cyclic : IsUnit (krylov rightGen) :=
  det_unit_of_regular ctx (krylov_regular ctx right_regular) right_anchor_cyclic

theorem right_grade (i : Fin 4) : Graded (i.val/2) (rightSlice i) := by
  unfold rightSlice
  have h := graded_mul (RelativeActualPair.graded_inv_even iRef ref_grade iRef_nonzero)
    (RelativeActualPair.receiving_grade i)
  rwa [show (0+i.val/2)%2=i.val/2 by omega] at h

def rightDefect (i : Fin 4) : M :=
  rightGen * rightSlice i - rightSlice i * rightGen

theorem right_defect_grade (i : Fin 4) :
    Graded ((1+i.val/2)%2) (rightDefect i) := by
  have hG : Graded 1 rightGen := right_grade 2
  have h := graded_mul (right_grade i) hG
  rw [Nat.add_comm (i.val/2) 1] at h
  exact graded_sub (graded_mul hG (right_grade i)) h

theorem right_defect_binding (i : Fin 4) :
    iRef * rightDefect i = defect i * iRef := by
  rw [Agent97SquareRows.raw_defect]
  unfold rightDefect rightGen rightSlice
  calc
    _ = (iRef*inv iRef)*value 2*inv iRef*value i -
        (iRef*inv iRef)*value i*inv iRef*value 2 := by noncomm_ring
    _ = _ := by simp only [inv_right _ iRef_nonzero,one_mul]

def rawWeight (i : Fin 4) : K := scalar 2 * (q * scalar i)

theorem rawWeight_nonzero (i : Fin 4) : rawWeight i ≠ 0 :=
  mul_ne_zero (scalar_nonzero 2) (mul_ne_zero q_nonzero (scalar_nonzero i))

/-- Exact evaluation of the original polynomial; neither left
adjugation nor an extra polynomial cofactor is necessary. -/
theorem raw_eval (i : Fin 4) :
    (blockNumerator 2 i).map ev =
      rawWeight i • ((left*iRef)*rightDefect i) := by
  rw [Agent97SquareRows.numerator_exact, ← right_defect_binding i, ← mul_assoc] <;> rfl

theorem left_grade : Graded 0 left := by
  intro a b h
  apply CubicBalance.even_S actualSource actualInput
    RelativeActualPair.donor_det_nonzero a b
  intro hab
  apply h
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem raw_eval_grade (i : Fin 4) :
    Graded ((1+i.val/2)%2) ((blockNumerator 2 i).map ev) := by
  rw [raw_eval]
  have h := graded_mul (graded_mul left_grade ref_grade) (right_defect_grade i)
  have hi : (1+i.val/2)%2<2 := Nat.mod_lt _ (by decide)
  rw [show ((0+0)%2+(1+i.val/2)%2)%2=(1+i.val/2)%2 by omega] at h
  exact graded_smul h _

/-- Only 28 scalar divisibilities of each raw numerator remain.
The omitted column is recovered by exact trace moments at the actual
marked root, not by modular samples or generic square compatibility. -/
theorem right_commute_of_raw_columns (i : Fin 4)
    (hc : ∀ a b : Fin 8, b ≠ 0 →
      (a.val/4+b.val/4)%2=(1+i.val/2)%2 →
      cubic ∣ blockNumerator 2 i a b) :
    Commute rightGen (rightSlice i) := by
  apply Agent105MarkedDefectClosure.commute_of_other_columns _ _ right_cyclic
  intro a b hb
  change rightDefect i a b=0
  let P := left*iRef
  have hP : P.det≠0 := by
    dsimp [P]
    rw [Matrix.det_mul]
    exact mul_ne_zero left_nonzero iRef_nonzero
  have hz (k : Fin 8) : ((blockNumerator 2 i).map ev) k b=0 := by
    by_cases hg : (k.val/4+b.val/4)%2=(1+i.val/2)%2
    · exact eval_dvd _ (hc k b hb hg)
    · exact raw_eval_grade i k b hg
  have hcol (k : Fin 8) : (P*rightDefect i) k b=0 := by
    have he := congrFun (congrFun (raw_eval i) k) b
    change _ = rawWeight i * (P*rightDefect i) k b at he
    rw [hz k] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (rawWeight_nonzero i)
  have hzero : (inv P*(P*rightDefect i)) a b=0 := by
    rw [Matrix.mul_apply]
    simp [hcol]
  rwa [← mul_assoc,inv_left _ hP,one_mul] at hzero

theorem original_commute_of_raw_columns (i : Fin 4)
    (hc : ∀ a b : Fin 8, b ≠ 0 →
      (a.val/4+b.val/4)%2=(1+i.val/2)%2 →
      cubic ∣ blockNumerator 2 i a b) :
    Commute ActualReceiverCyclic.gen (slice i) := by
  have hd : rightDefect i=0 :=
    sub_eq_zero.mpr (right_commute_of_raw_columns i hc).eq
  have he : defect i*iRef=0 := by
    rw [← right_defect_binding i,hd,mul_zero]
  have hz := congrArg (fun A : M => A*inv iRef) he
  rw [mul_assoc,inv_right _ iRef_nonzero,mul_one,zero_mul] at hz
  exact sub_eq_zero.mp hz

end
end Brent.Paper2.Nonlinear.Agent133DirectMarked
