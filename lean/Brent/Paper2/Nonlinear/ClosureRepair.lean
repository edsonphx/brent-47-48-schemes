import Brent.Paper2.Nonlinear.MarkedDefectClosure
import Brent.Paper2.Nonlinear.MarkedEvenCentralizer

/-! development contributor: replace the second polynomial block cofactor by a
constant rational column gauge. Its conjugated generator has exactly
the original cyclic anchor, so no additional determinant replay or
physical vanishing hypothesis is needed. The 28 remaining scalar
polynomials involve only one block adjugate (degree at most five).
The polynomial divisibilities themselves remain open. -/
namespace Brent.Paper2.Nonlinear.ClosureRepair
open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeSpectralCoordinates (Graded graded_mul krylov krylov_regular det_unit_of_regular)
open ActualReceiverRemainder (M PM ev iRef iRef_nonzero eval_dvd)
open ActualReceiverCyclic (gen gen_regular ref_regular ref_grade anchorReference
  anchorGenerator anchor_reference_nonzero anchor_cyclic)
open MarkedCyclicClosure (slice defect defect3_grade)
open SquareRows (clearedMatrix clearedMatrix_eval weight weight_nonzero)
open ActualReceiverAffine (cubic)
noncomputable section

abbrev RM := Matrix (Fin 8) (Fin 8) Rat

/-- This is a rational constant, not the inverse at the unknown
receiving root. -/
def anchorInvLift : M :=
  fun i j => ctx.emb (MvPowerSeries.C ((inv anchorReference) i j))

theorem anchorInvLift_regular :
    RegularAt.MatAt ctx anchorInvLift (inv anchorReference) := by
  intro i j
  refine ⟨MvPowerSeries.C ((inv anchorReference) i j),rfl,?_⟩
  change MvPowerSeries.constantCoeff (MvPowerSeries.C ((inv anchorReference) i j))=_
  exact MvPowerSeries.constantCoeff_C _

theorem anchor_inverse_grade : Graded 0 (inv anchorReference) := by
  intro i j hij
  have h := RegularAt.matrix_inv ctx ref_regular anchor_reference_nonzero i j
  have hz := RelativeActualPair.graded_inv_even iRef ref_grade iRef_nonzero i j hij
  obtain ⟨r,hr,hm⟩ := h
  have hr0 : r=0 := RegularAt.zero_lift ctx (hr.trans hz)
  simpa only [hr0,map_zero] using hm.symm

theorem anchorInvLift_grade : Graded 0 anchorInvLift := by
  intro i j hij
  simp only [anchorInvLift,anchor_inverse_grade i j hij,map_zero]

def rightGauge : M := iRef*anchorInvLift

theorem rightGauge_grade : Graded 0 rightGauge :=
  graded_mul ref_grade anchorInvLift_grade

theorem rightGauge_regular : RegularAt.MatAt ctx rightGauge (1 : RM) := by
  have h := RegularAt.matrix_mul ctx ref_regular anchorInvLift_regular
  rw [inv_right _ anchor_reference_nonzero] at h
  exact h

theorem rightGauge_nonzero : rightGauge.det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx rightGauge_regular (by simp))).ne_zero

def conjugate (A : M) : M := inv rightGauge*A*rightGauge

theorem conjugate_gen_regular :
    RegularAt.MatAt ctx (conjugate gen) anchorGenerator := by
  have h := RegularAt.matrix_inv ctx rightGauge_regular
    (show (1 : RM).det≠0 by simp)
  have h1 : inv (1 : RM)=1 := Receiving.inv_of_left _ _ (by simp)
  rw [h1] at h
  have he := RegularAt.matrix_mul ctx
    (RegularAt.matrix_mul ctx h gen_regular) rightGauge_regular
  simpa only [conjugate,one_mul,mul_one] using he

theorem conjugate_cyclic : IsUnit (krylov (conjugate gen)) :=
  det_unit_of_regular ctx (krylov_regular ctx conjugate_gen_regular) anchor_cyclic

/-- The evaluated commutator is conjugated by the same column
gauge. Thus the trace-moment elimination applies to the omitted
column in the new basis. -/
theorem conjugate_defect :
    conjugate gen*conjugate (slice 3)-conjugate (slice 3)*conjugate gen=
      inv rightGauge*(defect 3*rightGauge) := by
  unfold conjugate defect
  calc
    _ = inv rightGauge*(gen*(rightGauge*inv rightGauge)*slice 3-
        slice 3*(rightGauge*inv rightGauge)*gen)*rightGauge := by noncomm_ring
    _ = _ := by
      simp only [inv_right _ rightGauge_nonzero,mul_one,mul_assoc]

theorem commute_of_right_columns
    (h : ∀ i j : Fin 8, j≠0 → (defect 3*rightGauge) i j=0) :
    Commute gen (slice 3) := by
  have hc := MarkedDefectClosure.commute_of_other_columns
    (conjugate gen) (conjugate (slice 3)) conjugate_cyclic (by
      intro i j hj
      rw [conjugate_defect,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [h k j hj,mul_zero])
  have hz := sub_eq_zero.mpr hc.eq
  rw [conjugate_defect] at hz
  have he : defect 3 =
      rightGauge*(inv rightGauge*(defect 3*rightGauge))*inv rightGauge := by
    calc
      _ = (rightGauge*inv rightGauge)*defect 3*(rightGauge*inv rightGauge) := by
        rw [inv_right _ rightGauge_nonzero,one_mul,mul_one]
      _ = _ := by noncomm_ring
  rw [hz,mul_zero,zero_mul] at he
  exact sub_eq_zero.mp he

/-- Only the first block cofactor remains. The additional matrix
is constant in the pencil variable and is an embedded rational
matrix, not a polynomial cofactor or an unknown root evaluation. -/
def reducedPolynomial : PM :=
  clearedMatrix 3*anchorInvLift.map (Polynomial.C : K →+* Polynomial K)

theorem reducedPolynomial_eval :
    reducedPolynomial.map ev=weight 3 • (defect 3*rightGauge) := by
  have ha : (anchorInvLift.map (Polynomial.C : K →+* Polynomial K)).map ev=
      anchorInvLift := by
    ext i j
    simp [Matrix.map_apply,ev]
  rw [reducedPolynomial,Matrix.map_mul,clearedMatrix_eval,ha,
    Matrix.smul_mul,mul_assoc] <;> rfl

def ReducedCertificate : Prop :=
  ∀ i j : Fin 8, j≠0 → (i.val/4+j.val/4)%2=0 →
    cubic∣reducedPolynomial i j

theorem commute_of_reduced_certificate (h : ReducedCertificate) :
    Commute gen (slice 3) := by
  apply commute_of_right_columns
  intro i j hj
  by_cases hg : (i.val/4+j.val/4)%2=0
  · have hv := eval_dvd _ (h i j hj hg)
    have he := congrFun (congrFun reducedPolynomial_eval i) j
    change ev (reducedPolynomial i j)=weight 3*(defect 3*rightGauge) i j at he
    rw [hv] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (weight_nonzero 3)
  · exact graded_mul defect3_grade rightGauge_grade i j hg

theorem defect1_of_reduced_certificate
    (ha : WeightedCyclicCompletion.SingleAxis) (h : ReducedCertificate) :
    MarkedOdd.defect1=0 := by
  have hz := (SquareCommute.first_commute_of_single_axis ha).symm
  exact (MarkedDefect1.defect1_iff_original_commute hz).mpr
    (commute_of_reduced_certificate h)

theorem dimension_rank_of_reduced_certificate
    (ha : WeightedCyclicCompletion.SingleAxis) (h : ReducedCertificate) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    (SquareCommute.first_commute_of_single_axis ha).symm
    (commute_of_reduced_certificate h)

/-! Exact counterexample to removing the four marked odd rows
from the two-cross/square criterion using grading and cyclicity
alone. The cycle is 0,4,1,5,2,6,3,7,0. Its square is cyclic on the
first parity block. The two odd matrices share their even
centralizer but do not commute with each other. -/
def testG : RM := fun i j =>
  if j.val=(if i.val<4 then i.val+4 else (i.val+1)%4) then 1 else 0
def testZ : RM := testG^2
def testC : RM := fun i j =>
  if i.val<4 then testG i j else 2*testG i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_square_not_enough :
    Graded 1 testG ∧ Graded 0 testZ ∧ Graded 1 testC ∧
    (krylov testG).det≠0 ∧
    (MarkedEvenCentralizer.evenKrylov testZ).det≠0 ∧
    Commute testG testZ ∧ Commute testZ testC ∧
    ¬Commute testG testC := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · simpa only [testZ,pow_two] using
      (graded_mul (show Graded 1 testG by decide) (show Graded 1 testG by decide))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (Commute.refl testG).pow_right 2
  · change testZ*testC=testC*testZ
    decide +kernel
  · intro h
    have he := congrFun (congrFun h.eq 0) 1
    have hn : (testG*testC) 0 1≠(testC*testG) 0 1 := by decide +kernel
    exact hn he

end
end Brent.Paper2.Nonlinear.ClosureRepair
