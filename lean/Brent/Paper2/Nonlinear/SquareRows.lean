import Brent.Paper2.Nonlinear.MarkedCyclicClosureSquareRow
import Brent.Paper2.Residual.ActualReceiverBlockCertificate

/-! development contributor. Exact transport of the eight marked row coordinates to
the affine physical cofactor pencil. Remove the left gauge before
taking the first row. No generic vanishing is asserted. -/
namespace Brent.Paper2.Nonlinear.SquareRows
open scoped BigOperators
open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeSpectralCoordinates (Graded graded_mul rowData row_zero_of_grade)
open MarkedCyclicClosure (slice defect defect0_grade defect3_grade)
open ActualReceiverCyclic (gen ref_grade gen_regular anchorGenerator anchorReference ref_regular anchor_reference_nonzero)
open ActualReceiverRemainder (M PM value iRef iRef_nonzero left left_nonzero scalar scalar_nonzero ev N_value ref_inverse ref_nonzero eval_dvd)
open ActualReceiverAffine (N cubic)
open ActualReceiverBlockCertificate (blockAdj blockAdj_map blockAdj_scaled blockNumerator referenceValue referenceValue_even referenceValue_balanced block_det_nonzero)
noncomputable section

def q : K := (Receiving.block referenceValue 0).det
theorem q_nonzero : q ≠ 0 :=
  block_det_nonzero _ referenceValue_even ref_nonzero 0

theorem raw_defect (i : Fin 4) :
    defect i*iRef = value 2*inv iRef*value i-value i*inv iRef*value 2 := by
  simp only [defect,gen,slice,sub_mul,mul_assoc,inv_left _ iRef_nonzero,mul_one]

theorem triple (i j : Fin 4) :
    ((N i).map ev)*blockAdj referenceValue*((N j).map ev) =
      (scalar i*(q*scalar j)) • (left*(value i*inv iRef*value j)) := by
  rw [blockAdj_scaled _ referenceValue_even referenceValue_balanced ref_nonzero]
  change ((N i).map ev)*(q • inv ((N 1).map ev))*((N j).map ev)=_
  rw [ref_inverse]
  simp only [N_value,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  calc
    (left*value i)*(inv iRef*inv left)*(left*value j) =
        left*(value i*inv iRef*(inv left*left)*value j) := by noncomm_ring
    _ = left*(value i*inv iRef*value j) := by
      rw [inv_left _ left_nonzero,mul_one]

theorem numerator_exact (i : Fin 4) :
    (blockNumerator 2 i).map ev =
      (scalar 2*(q*scalar i)) • (left*(defect i*iRef)) := by
  simp only [blockNumerator,Matrix.map_sub,Matrix.map_mul,blockAdj_map]
  change ((N 2).map ev)*blockAdj referenceValue*((N i).map ev)-
    ((N i).map ev)*blockAdj referenceValue*((N 2).map ev)=_
  rw [triple 2 i,triple i 2,
    show scalar i*(q*scalar 2)=scalar 2*(q*scalar i) by ring,
    ← smul_sub,← Matrix.mul_sub,← raw_defect i]

/-- The left gauge is constant in the last pencil variable. -/
def clearedMatrix (i : Fin 4) : PM :=
  left.adjugate.map (Polynomial.C : K →+* Polynomial K)*blockNumerator 2 i

def weight (i : Fin 4) : K := (scalar 2*(q*scalar i))*left.det

theorem weight_nonzero (i : Fin 4) : weight i≠0 :=
  mul_ne_zero (mul_ne_zero (scalar_nonzero 2)
    (mul_ne_zero q_nonzero (scalar_nonzero i))) left_nonzero

theorem clearedMatrix_eval (i : Fin 4) :
    (clearedMatrix i).map ev=weight i • (defect i*iRef) := by
  have hc : (left.adjugate.map (Polynomial.C : K →+* Polynomial K)).map ev =
      left.adjugate := by
    ext a b
    simp [Matrix.map_apply,ev]
  rw [clearedMatrix,Matrix.map_mul,hc,numerator_exact,Matrix.mul_smul,
    ← mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul,smul_smul]
  rfl

/-- Actual eight polynomials: i=0,e=1 gives columns 4..7;
i=3,e=0 gives columns 0..3. -/
def rowPolynomial (i : Fin 4) (e : Fin 2) (j : Fin 4) : Polynomial K :=
  clearedMatrix i 0 (Fin.ofNat 8 (j.val+4*e.val))

theorem rowPolynomial_eval (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    ev (rowPolynomial i e j) =
      weight i * rowData (defect i*iRef) e j := by
  have h := congrFun (congrFun (clearedMatrix_eval i) 0)
    (Fin.ofNat 8 (j.val+4*e.val))
  simpa only [rowPolynomial,rowData,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] using h

theorem row_mul_reference_iff (A : M) (e : Fin 2) (hg : Graded e.val A) :
    rowData (A*iRef) e=0 ↔ rowData A e=0 := by
  have he : (e.val+0)%2=e.val := by
    have h := e.isLt
    omega
  have hgrade : Graded e.val (A*iRef) := by
    have h := graded_mul hg ref_grade
    rwa [he] at h
  constructor
  · intro h
    have hz := row_zero_of_grade (A*iRef) e hgrade h
    have hA : A=(A*iRef)*inv iRef := by
      rw [mul_assoc,inv_right _ iRef_nonzero,mul_one]
    funext j
    change A 0 (Fin.ofNat 8 (j.val+4*e.val))=0
    calc
      _ = ((A*iRef)*inv iRef) 0 (Fin.ofNat 8 (j.val+4*e.val)) :=
        congrFun (congrFun hA 0) _
      _ = 0 := by rw [Matrix.mul_apply]; simp [hz]
  · intro h
    have hz := row_zero_of_grade A e hg h
    funext j
    change (A*iRef) 0 (Fin.ofNat 8 (j.val+4*e.val))=0
    rw [Matrix.mul_apply]
    simp [hz]

theorem row_iff_eval (i : Fin 4) (e : Fin 2) (hg : Graded e.val (defect i)) :
    rowData (defect i) e=0 ↔ ∀ j : Fin 4, ev (rowPolynomial i e j)=0 := by
  rw [← row_mul_reference_iff _ e hg]
  constructor
  · intro h j
    rw [rowPolynomial_eval,h,Pi.zero_apply,mul_zero]
  · intro h
    funext j
    have hj := h j
    rw [rowPolynomial_eval] at hj
    exact (mul_eq_zero.mp hj).resolve_left (weight_nonzero i)

theorem row0_of_divisibility
    (h : ∀ j : Fin 4, cubic∣rowPolynomial 0 1 j) :
    rowData (defect 0) 1=0 :=
  (row_iff_eval 0 1 defect0_grade).mpr (fun j => eval_dvd _ (h j))

theorem row3_of_divisibility
    (h : ∀ j : Fin 4, cubic∣rowPolynomial 3 0 j) :
    rowData (defect 3) 0=0 :=
  (row_iff_eval 3 0 defect3_grade).mpr (fun j => eval_dvd _ (h j))

def anchorSlice (i : Fin 4) : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput i*inv anchorReference

def anchorDefect (i : Fin 4) : Matrix (Fin 8) (Fin 8) Rat :=
  anchorGenerator*anchorSlice i-anchorSlice i*anchorGenerator

theorem slice_regular (i : Fin 4) :
    RegularAt.MatAt ctx (slice i) (anchorSlice i) :=
  RegularAt.matrix_mul ctx (RelativeAggregateRegular.receiving_regular i)
    (RegularAt.matrix_inv ctx ref_regular anchor_reference_nonzero)

theorem defect_regular (i : Fin 4) :
    RegularAt.MatAt ctx (defect i) (anchorDefect i) :=
  RegularAt.matrix_sub ctx (RegularAt.matrix_mul ctx gen_regular (slice_regular i))
    (RegularAt.matrix_mul ctx (slice_regular i) gen_regular)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Exact rational residue checks, not a claim of formal vanishing. -/
theorem anchor_row0 (j : Fin 4) : rowData (anchorDefect 0) 1 j=0 := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_row3 (j : Fin 4) : rowData (anchorDefect 3) 0 j=0 := by
  fin_cases j <;> decide +kernel

theorem actual_row0_at_mark (j : Fin 4) :
    RegularAt.At ctx (rowData (defect 0) 1 j) 0 := by
  rw [← anchor_row0 j]
  exact defect_regular 0 0 (Fin.ofNat 8 (j.val+4))

theorem actual_row3_at_mark (j : Fin 4) :
    RegularAt.At ctx (rowData (defect 3) 0 j) 0 := by
  rw [← anchor_row3 j]
  exact defect_regular 3 0 (Fin.ofNat 8 j.val)

end
end Brent.Paper2.Nonlinear.SquareRows
