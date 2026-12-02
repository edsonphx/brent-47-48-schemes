import Brent.Paper2.Nonlinear.Agent100FinalProof
import Brent.Paper2.Nonlinear.Agent95MarkedDefect1

/-! Agent 111: constructive marked odd functional calculus.
The polynomial is recovered from the actual odd row before any
commutation of the second odd slice is assumed. The existing even centralizer basis supplies square commutation
from marked cross compatibility, without a new Krylov determinant. The remaining physical equalities are
not inferred from the rational nonvanishing certificates. -/
namespace Brent.Paper2.Nonlinear.Agent147CentralizerClosure
open scoped BigOperators
open Residual Receiving RelativeSpectralCoordinates
open RelativeSourceSubstitution (ctx)
open Agent33MarkedDescentField (FormalField)
open Agent33MarkedDescentFinal (FM RM Z Z0 Z_regular)
open Agent72MarkedOdd (B C defect1)
noncomputable section
local instance : DecidableEq FormalField := Classical.decEq _

abbrev M4 := Matrix (Fin 4) (Fin 4) FormalField

/-- Four odd rows of the actual mixed polynomial algebra.
Unlike a centralizer reconstruction using C itself, this basis
depends only on Z and the first odd generator B. -/
def oddBasis : M4 :=
  fun i j => (Z^i.val*B) 0 (Fin.ofNat 8 (j.val+4))

def oddBasis0 : Matrix (Fin 4) (Fin 4) Rat :=
  fun i j => (Z0^i.val*ActualReceiverCyclic.anchorGenerator) 0
    (Fin.ofNat 8 (j.val+4))

theorem oddBasis_regular : RegularAt.MatAt ctx oddBasis oddBasis0 :=
  fun i j => RegularAt.matrix_mul ctx (matrix_pow_regular ctx Z_regular i.val)
    ActualReceiverCyclic.gen_regular 0 (Fin.ofNat 8 (j.val+4))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem oddBasis_anchor_nonzero : oddBasis0.det ≠ 0 := by
  decide

theorem oddBasis_nonzero : oddBasis.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx oddBasis_regular oddBasis_anchor_nonzero)).ne_zero

def oddRow (T : FM) : M4 :=
  fun _ j => T 0 (Fin.ofNat 8 (j.val+4))

/-- Explicit coefficient vector, over the original marked field. -/
def coeff (i : Fin 4) : FormalField :=
  (oddRow C*inv oddBasis) 0 i

def candidate : FM :=
  ∑ i : Fin 4, coeff i • (Z^i.val*B)

theorem B_grade : Graded 1 B := ActualReceiverCyclic.gen_grade

theorem C_grade : Graded 1 C := Agent76FinalClosure.slice_grade 3

theorem candidate_grade : Graded 1 candidate := by
  exact graded_sum Finset.univ _ (fun i _ =>
    graded_smul (graded_mul (Agent100FinalProof.Z_pow_grade i.val)
      B_grade) (coeff i))

/-- The original four entries are matched identically, independently
of whether the second odd slice belongs to the centralizer. -/
theorem candidate_row (j : Fin 4) :
    candidate 0 (Fin.ofNat 8 (j.val+4)) =
      C 0 (Fin.ofNat 8 (j.val+4)) := by
  have h : (oddRow C*inv oddBasis)*oddBasis=oddRow C := by
    rw [mul_assoc,inv_left _ oddBasis_nonzero,mul_one]
  have he := congrFun (congrFun h 0) j
  simpa only [candidate,coeff,oddBasis,oddRow,Matrix.mul_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using he

theorem difference_row : rowData (C-candidate) 1=0 := by
  funext j
  change C 0 (Fin.ofNat 8 (j.val+4)) -
    candidate 0 (Fin.ofNat 8 (j.val+4))=0
  rw [candidate_row,sub_self]

theorem difference_row_full (j : Fin 8) :
    (C-candidate) 0 j=0 :=
  row_zero_of_grade _ 1 (graded_sub C_grade candidate_grade)
    difference_row j

theorem candidate_commutes_B (hZB : Commute Z B) : Commute B candidate := by
  show B*candidate=candidate*B
  simp only [candidate,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h := (hZB.pow_left i.val).eq
  rw [← mul_assoc B (Z^i.val) B,← h]

theorem candidate_commutes_Z (hZB : Commute Z B) : Commute Z candidate := by
  show Z*candidate=candidate*Z
  simp only [candidate,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun T : FM => coeff i • T)
    (((Commute.refl Z).pow_right i.val).mul_right hZB).eq

/-- Exact constructive centralizer characterization.
The coefficients were computed independently of the odd commutator.
No second cross, square, or weighted-cyclicity assumption is used. -/
theorem odd_polynomial_iff (hZB : Commute Z B) :
    Commute B C ↔ C=candidate := by
  constructor
  · intro hBC
    exact eq_of_cyclic_row B 1 1 C candidate (by simp) (by simp)
      ActualReceiverCyclic.cyclic (by simpa using hBC)
      (by simpa using candidate_commutes_B hZB)
      (fun j => sub_eq_zero.mp (difference_row_full j))
  · intro h
    rw [h]
    exact candidate_commutes_B hZB

/-- The first marked cross alone puts the square of B in the even
polynomial algebra. No ordered-root cross coefficient is required. -/
theorem square_polynomial (hZB : Commute Z B) :
    ∃ c : Fin 4 → FormalField, B^2=∑ i : Fin 4,c i • Z^i.val :=
  Agent100FinalProof.even_centralizer_polynomial hZB.symm (B^2)
    ((Commute.refl B).pow_right 2) (graded_pow B B_grade 2)

/-- The square commutation follows from the two marked cross
identities, not from an independent square certificate. -/
theorem square_commutes_C (hZB : Commute Z B) (hZC : Commute Z C) :
    Commute (B^2) C := by
  obtain ⟨c,hc⟩ := square_polynomial hZB
  rw [hc]
  show _*_=_*_
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,(hZC.pow_left i.val).eq]

/-- Bind the polynomial reconstruction residual to the exact four
entries used by the existing marked square-row certificate. -/
theorem residual_row_eq (hZB : Commute Z B) :
    rowData (B*(C-candidate)) 0 =
      rowData (Agent76FinalClosure.defect 3) 0 := by
  have hmul : B*(C-candidate)-(B*C-C*B)=(C-candidate)*B := by
    rw [Matrix.mul_sub,Matrix.sub_mul,(candidate_commutes_B hZB).eq]
    abel
  funext j
  let k : Fin 8 := Fin.ofNat 8 j.val
  have hz : ((C-candidate)*B) 0 k=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [difference_row_full i,zero_mul]
  have h := congrFun (congrFun hmul 0) k
  rw [hz,Matrix.sub_apply] at h
  exact sub_eq_zero.mp h

/-- Four original marked row entries suffice after both marked
cross identities. No generic odd kernel, independent square premise,
or new mixed Krylov determinant is needed. -/
theorem odd_polynomial_of_four_entries (hZB : Commute Z B)
    (hZC : Commute Z C)
    (h : rowData (B*(C-candidate)) 0=0) : C=candidate := by
  apply (odd_polynomial_iff hZB).mp
  apply Agent76FinalClosure.commute_of_square_graded_row B C 0
    ActualReceiverCyclic.cyclic Agent76FinalClosure.defect3_grade
    (square_commutes_C hZB hZC)
  exact (residual_row_eq hZB).symm.trans h

/-- In the canonical frontier's own marked field, the remaining
odd equation is exactly equality with the independently recovered
four-term polynomial. -/
theorem defect1_iff_polynomial (hZB : Commute Z B) :
    defect1=0 ↔ C=candidate :=
  (Agent95MarkedDefect1.defect1_iff_original_commute hZB).trans
    (odd_polynomial_iff hZB)

end
end Brent.Paper2.Nonlinear.Agent147CentralizerClosure
