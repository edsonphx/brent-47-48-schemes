import Brent.Paper2.Nonlinear.Agent100FinalProof
import Brent.Paper2.Nonlinear.Agent95MarkedDefect1

/-! Agent 111: constructive marked odd functional calculus.
The polynomial is recovered from the actual odd row before any
commutation of the second odd slice is assumed. The mixed Krylov
basis propagates the two parity rows using Z, without an independent
square-commutation premise. The remaining physical equalities are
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
  (Matrix.isUnit_iff_isUnit_det.mp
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
  apply graded_sum Finset.univ
  intro i _
  exact graded_smul (graded_mul (Agent100FinalProof.Z_pow_grade i.val)
    B_grade) (coeff i)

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

/-- Mixed Krylov rows: the first four have even support and the
last four have odd support. This is an actual marked basis, with
the anchor used only to establish its invertibility. -/
def mixedKrylov : FM :=
  fun i j => if i.val<4 then (Z^i.val) 0 j
    else (Z^(i.val%4)*B) 0 j

def mixedKrylov0 : RM :=
  fun i j => if i.val<4 then (Z0^i.val) 0 j
    else (Z0^(i.val%4)*ActualReceiverCyclic.anchorGenerator) 0 j

theorem mixed_regular : RegularAt.MatAt ctx mixedKrylov mixedKrylov0 := by
  intro i j
  by_cases hi : i.val<4
  · simpa only [mixedKrylov,mixedKrylov0,if_pos hi] using
      matrix_pow_regular ctx Z_regular i.val 0 j
  · simpa only [mixedKrylov,mixedKrylov0,if_neg hi] using
      RegularAt.matrix_mul ctx (matrix_pow_regular ctx Z_regular (i.val%4))
        ActualReceiverCyclic.gen_regular 0 j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixed_anchor_nonzero : mixedKrylov0.det ≠ 0 := by
  decide

theorem mixed_unit : IsUnit mixedKrylov :=
  det_unit_of_regular ctx mixed_regular mixed_anchor_nonzero

/-- The mixed basis replaces propagation by powers of B² with
propagation by Z. No square commutation is assumed or asserted. -/
theorem mixed_row_zero (D : FM) (hZB : Commute Z B)
    (hZD : Commute Z D) (hr : ∀ j : Fin 8, D 0 j=0)
    (hs : ∀ j : Fin 8, (B*D) 0 j=0) : D=0 := by
  have hprop (T : FM) (h : Commute Z T)
      (ht : ∀ j : Fin 8, T 0 j=0) (n : Nat) (j : Fin 8) :
      (Z^n*T) 0 j=0 := by
    rw [(h.pow_left n).eq,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [ht k,zero_mul]
  have hk : mixedKrylov*D=0 := by
    ext i j
    by_cases hi : i.val<4
    · simpa only [Matrix.mul_apply,mixedKrylov,if_pos hi,
        Matrix.zero_apply] using hprop D hZD hr i.val j
    · have h := hprop (B*D) (hZB.mul_right hZD) hs (i.val%4) j
      rw [← mul_assoc] at h
      simpa only [Matrix.mul_apply,mixedKrylov,if_neg hi,
        Matrix.zero_apply] using h
  obtain ⟨U,hU⟩ := mixed_unit
  have h := congrArg (fun X : FM => (↑U⁻¹ : FM)*X) hk
  rw [← hU,← mul_assoc,Units.inv_mul,one_mul,mul_zero] at h
  exact h

/-- Four remaining scalar entries after the second cross is known.
Their vanishing is NOT assumed from a rational anchor. This is a
functional-calculus certificate for the actual C, not a new final
dimension theorem or a replacement for the physical cross proof. -/
theorem odd_polynomial_of_four_entries (hZB : Commute Z B)
    (hZC : Commute Z C)
    (h : rowData (B*(C-candidate)) 0=0) : C=candidate := by
  apply sub_eq_zero.mp
  apply mixed_row_zero (C-candidate) hZB
    (hZC.sub_right (candidate_commutes_Z hZB)) difference_row_full
  exact row_zero_of_grade _ 0
    (graded_mul B_grade (graded_sub C_grade candidate_grade)) h

/-- In the canonical frontier's own marked field, the remaining
odd equation is exactly equality with the independently recovered
four-term polynomial. -/
theorem defect1_iff_polynomial (hZB : Commute Z B) :
    defect1=0 ↔ C=candidate :=
  (Agent95MarkedDefect1.defect1_iff_original_commute hZB).trans
    (odd_polynomial_iff hZB)

end
end Brent.Paper2.Nonlinear.Agent147CentralizerClosure
