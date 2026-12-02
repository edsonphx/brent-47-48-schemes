import Brent.Paper2.Nonlinear.Agent97SquareRows
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Agent 94. Four marked entries with a four-dimensional, rather
than eight-dimensional, left cofactor. The identity uses the actual
receiving cubic through the balanced reference cofactor. It does not
assert that the resulting four polynomial remainders vanish. -/
namespace Brent.Paper2.Nonlinear.Agent130MarkedRows
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (actualSource actualInput block4)
open RelativeSpectralCoordinates (rowData)
open ActualReceiverRemainder (left left_nonzero iRef scalar scalar_nonzero ev eval_dvd)
open ActualReceiverAffine (cubic)
open ActualReceiverBlockCertificate (blockNumerator block_det_nonzero)
open Agent76FinalClosure (defect defect3_grade)
open Agent97SquareRows (q q_nonzero numerator_exact row_mul_reference_iff)
noncomputable section

abbrev M4 := Matrix (Fin 4) (Fin 4) K
abbrev P4 := Matrix (Fin 4) (Fin 4) (Polynomial K)

def leftBlock : M4 := Receiving.block left 0

theorem left_even : CubicBalance.even left :=
  CubicBalance.even_S actualSource actualInput RelativeActualPair.donor_det_nonzero

theorem leftBlock_nonzero : leftBlock.det ≠ 0 :=
  block_det_nonzero left left_even left_nonzero 0

/-- Project before multiplying by the left cofactor. All operations
in this expression after projection are on four-dimensional matrices. -/
def smallNumerator : P4 :=
  (leftBlock.adjugate.map (Polynomial.C : K →+* Polynomial K)) *
    block4 (blockNumerator 2 3) 0

def entry (j : Fin 4) : Polynomial K := smallNumerator 0 j

def smallWeight : K := (scalar 2 * (q * scalar 3)) * leftBlock.det

theorem smallWeight_nonzero : smallWeight ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (scalar_nonzero 2) (mul_ne_zero q_nonzero (scalar_nonzero 3)))
    leftBlock_nonzero

/-- The exact original cubic-root evaluation, using only the upper
left cofactor. In particular no determinant of an eight-dimensional
left gauge is needed for these four entries. -/
theorem smallNumerator_eval :
    smallNumerator.map ev =
      smallWeight • Receiving.block (defect 3 * iRef) 0 := by
  have hc : (leftBlock.adjugate.map (Polynomial.C : K →+* Polynomial K)).map ev =
      leftBlock.adjugate := by
    ext i j
    simp [Matrix.map_apply, ev]
  have hb : (block4 (blockNumerator 2 3) 0).map ev =
      Receiving.block ((blockNumerator 2 3).map ev) 0 := rfl
  rw [smallNumerator, Matrix.map_mul, hc, hb, numerator_exact,
    CubicBalance.block_smul, CubicBalance.block_mul _ _ left_even,
    Matrix.mul_smul, ← mul_assoc]
  change (scalar 2 * (q * scalar 3)) •
      ((leftBlock.adjugate * leftBlock) *
        Receiving.block (defect 3 * iRef) 0) = _
  rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul, smul_smul] <;> rfl

theorem entry_eval (j : Fin 4) :
    ev (entry j) = smallWeight * rowData (defect 3 * iRef) 0 j := by
  have h := congrFun (congrFun smallNumerator_eval 0) j
  simpa only [entry, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Receiving.block, rowData, Fin.val_zero, mul_zero, zero_add, add_zero] using h

/-- The four reduced polynomials are exactly equivalent to the
original marked row condition, not just sufficient at a sample. -/
theorem four_entries_iff :
    rowData (defect 3) 0 = 0 ↔ ∀ j : Fin 4, ev (entry j) = 0 := by
  rw [← row_mul_reference_iff _ 0 defect3_grade]
  constructor
  · intro h j
    rw [entry_eval, h, Pi.zero_apply, mul_zero]
  · intro h
    funext j
    have hj := h j
    rw [entry_eval] at hj
    exact (mul_eq_zero.mp hj).resolve_left smallWeight_nonzero

theorem row_of_four_divisibilities
    (h : ∀ j : Fin 4, cubic ∣ entry j) :
    rowData (defect 3) 0 = 0 :=
  four_entries_iff.mpr (fun j => eval_dvd _ (h j))

/-- Polynomial off-diagonal extraction does not require a field
structure on the polynomial ring. -/
def pencilBlock (P : ActualReceiverRemainder.PM) (g h : Fin 2) : P4 :=
  fun i j => P (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

open ActualReceiverAffine (N)
open ActualReceiverRemainder (M PM N_value value)
open ActualReceiverBlockCertificate (blockAdj blockAdj_map blockAdj_even
  blockAdj_diagonal)
open CubicBalance (blockAt blockAt_mul off_zero)

theorem pencilBlock_eval (P : PM) (g h : Fin 2) :
    (pencilBlock P g h).map ev = blockAt (P.map ev) g h := rfl

theorem odd_value_diag (h : Fin 4) (hh : h.val / 2 = 1) (g : Fin 2) :
    block (value h) g = 0 := by
  ext i j
  change value h (Fin.ofNat 8 (4*g.val+i.val))
    (Fin.ofNat 8 (4*g.val+j.val)) = 0
  apply RelativeActualPair.receiving_grade h
  rw [hh]
  fin_cases g <;> fin_cases i <;> fin_cases j <;> decide

theorem odd_pencil_diag (h : Fin 4) (hh : h.val / 2 = 1) (g : Fin 2) :
    blockAt ((N h).map ev) g g = 0 := by
  change block ((N h).map ev) g = 0
  rw [N_value, CubicBalance.block_smul,
    CubicBalance.block_mul _ _ left_even, odd_value_diag h hh g,
    mul_zero, smul_zero]

/-- Only one of the two parity paths contributes to the upper block
of the actual odd-even-odd product. -/
theorem upper_triple (U J V : M)
    (hU : blockAt U 0 0 = 0) (hJ : CubicBalance.even J) :
    block (U*J*V) 0 =
      blockAt U 0 1 * block J 1 * blockAt V 1 0 := by
  change blockAt (U*J*V) 0 0 = _
  rw [blockAt_mul, blockAt_mul U J 0 0, blockAt_mul U J 0 1]
  simp only [hU, off_zero J hJ 1 0 (by decide),
    zero_mul, mul_zero, zero_add, add_zero]
  <;> rfl

/-- Explicit four-block polynomial. The reference cofactor now has
only one block: the lower four-by-four affine reference pencil.
No full eight-by-eight polynomial matrix product is required. -/
def oddUpper : P4 :=
  pencilBlock (N 2) 0 1 * (block4 (N 1) 1).adjugate *
      pencilBlock (N 3) 1 0 -
    pencilBlock (N 3) 0 1 * (block4 (N 1) 1).adjugate *
      pencilBlock (N 2) 1 0

theorem oddUpper_eval :
    oddUpper.map ev = block ((blockNumerator 2 3).map ev) 0 := by
  have hb : (block4 (N 1) 1).map ev = block ((N 1).map ev) 1 := rfl
  have ha : (block4 (N 1) 1).adjugate.map ev =
      (block ((N 1).map ev) 1).adjugate := by
    rw [← hb]
    simp only [Matrix.adjugate_map]
  simp only [oddUpper, blockNumerator, Matrix.map_sub, Matrix.map_mul,
    pencilBlock_eval, blockAdj_map, CubicBalance.block_sub, ha]
  rw [upper_triple _ _ _ (odd_pencil_diag 2 (by decide) 0) (blockAdj_even _),
    upper_triple _ _ _ (odd_pencil_diag 3 (by decide) 0) (blockAdj_even _)]
  simp only [blockAdj_diagonal]

def compactNumerator : P4 :=
  leftBlock.adjugate.map (Polynomial.C : K →+* Polynomial K) * oddUpper

def compactEntry (j : Fin 4) : Polynomial K := compactNumerator 0 j

theorem compactNumerator_eval :
    compactNumerator.map ev =
      smallWeight • block (defect 3 * iRef) 0 := by
  rw [← smallNumerator_eval]
  simp only [compactNumerator, smallNumerator, Matrix.map_mul, oddUpper_eval]
    <;> rfl

theorem compactEntry_eval (j : Fin 4) :
    ev (compactEntry j) = smallWeight * rowData (defect 3 * iRef) 0 j := by
  have h := congrFun (congrFun compactNumerator_eval 0) j
  simpa only [compactEntry, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Receiving.block, rowData, Fin.val_zero, mul_zero, zero_add, add_zero] using h

/-- Nonzeroness of the actual formal polynomial follows from the
existing exact simple-root calculation, not from a generic sample
of any of the four vanishing identities. -/
theorem cubic_nonzero : cubic ≠ 0 := by
  intro hz
  have hp : RelativeReceivingRoot.p = 0 := by
    ext n
    apply RelativeSourceSubstitution.ctx.inj
    have he := congrArg (fun f : Polynomial K => f.coeff n) hz
    simpa [ActualReceiverAffine.cubic, Polynomial.coeff_map] using he
  have hm := RelativeReceivingRoot.p_mark
  rw [hp, Polynomial.map_zero] at hm
  have hd := RelativeReceivingRoot.anchor_derivative_nonzero
  rw [← hm, Polynomial.derivative_zero, Polynomial.eval_zero] at hd
  exact hd rfl

/-- Compute the four entries in the original receiving polynomial
quotient, before applying the marked evaluation. -/
def reducedEntry (j : Fin 4) : Polynomial K := compactEntry j % cubic

theorem reducedEntry_degree (j : Fin 4) :
    (reducedEntry j).degree < cubic.degree :=
  Polynomial.degree_mod_lt _ cubic_nonzero

theorem reducedEntry_eval (j : Fin 4) :
    ev (reducedEntry j) = ev (compactEntry j) := by
  have h := congrArg ev (EuclideanDomain.div_add_mod (compactEntry j) cubic)
  simpa only [reducedEntry, map_add, map_mul,
    show ev cubic = 0 from ActualReceiverAffine.cubic_eval_zero,
    mul_zero, zero_mul, zero_add] using h

/-- Exact entry-by-entry equality in the original marked field after
polynomial quotient reduction. -/
theorem reducedEntry_binding (j : Fin 4) :
    ev (reducedEntry j) =
      smallWeight * rowData (defect 3 * iRef) 0 j := by
  rw [reducedEntry_eval, compactEntry_eval]

theorem row_of_reduced_entries
    (h : ∀ j : Fin 4, reducedEntry j = 0) :
    rowData (defect 3) 0 = 0 := by
  apply (row_mul_reference_iff _ 0 defect3_grade).mp
  funext j
  have hj := reducedEntry_binding j
  rw [h j, map_zero] at hj
  exact (mul_eq_zero.mp hj.symm).resolve_left smallWeight_nonzero

end
end Brent.Paper2.Nonlinear.Agent130MarkedRows
