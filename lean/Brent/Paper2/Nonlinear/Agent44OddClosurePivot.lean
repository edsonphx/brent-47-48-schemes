import Brent.Paper2.Nonlinear.Agent44OddClosureRuling

/-! Raw K3/K2 ruling numerators versus the common c²d-pivot
remainder. The cubic axes are unchanged; the quadratic axes
carry an exact correction that must not be silently dropped. -/
namespace Brent.Paper2.Nonlinear.Agent44OddClosure
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.ActualCrossReduction
open Receiving.ActualCubic
open Receiving.ActualOddRulingDegree (cubicAxis quadraticAxis cubicAxis_coeff
  quadraticAxis_coeff oddRightCoeff right_cubic_axis right_quadratic_axis)
open Receiving.Agent29FinalRemainder (coefficient reduced unreduced)
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (physical)
open Agent30OddRankPolynomial (rulingM)
open CrossPolynomialOperator (block)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

def rawPivot {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (b : GraphBase L) (v : Input L) (l m : L) (ch : Fin 2) :
    Matrix (Fin 8) (Fin 8) L :=
  fun i j => (unreduced b v l m ch i j).ccd

theorem cubic_left_unchanged {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    {b : GraphBase L} {v : Input L} {l m : L} (o : OpenChart b v l m) :
    coefficient b v l m 0 5=cubicAxis b v l m := by
  ext i j
  have h := (cubic_coeffs o).1
  rw [cubicAxis_coeff]
  change (reduced b v l m 0 i j).ccc=(unreduced b v l m 0 i j).ccc
  simp [reduced,CubicReduction.reduce,CubicReduction.subtractMultiple,h]

theorem cubic_right_unchanged {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    {b : GraphBase L} {v : Input L} {l m : L} (o : OpenChart b v l m) :
    coefficient b v l m 1 5=cubicAxis b v m l := by
  ext i j
  rw [← right_cubic_axis b v l m o.distinct i j]
  change (reduced b v l m 1 i j).ddd=(unreduced b v l m 1 i j).ddd
  have h := (cubic_coeffs o).2.1
  simp [reduced,CubicReduction.reduce,CubicReduction.subtractMultiple,h]

/-- No quadratic raw-to-reduced equality is assumed: the scalar
subtracted from the original c² coefficient is exhibited exactly. -/
theorem quadratic_left_correction {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (b : GraphBase L) (v : Input L) (l m : L) :
    coefficient b v l m 0 2 =
      quadraticAxis b v l m -
        ((chartCoeff b l m).cc/(chartCoeff b l m).ccd) • rawPivot b v l m 0 := by
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,quadraticAxis_coeff]
  change (reduced b v l m 0 i j).cc=
    (unreduced b v l m 0 i j).cc-
      ((chartCoeff b l m).cc/(chartCoeff b l m).ccd)*
        (unreduced b v l m 0 i j).ccd
  simp only [reduced,CubicReduction.reduce,CubicReduction.subtractMultiple,div_eq_mul_inv]
  ring

theorem quadratic_right_correction {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    {b : GraphBase L} {v : Input L} {l m : L} (o : OpenChart b v l m) :
    coefficient b v l m 1 4 =
      quadraticAxis b v m l -
        ((chartCoeff b l m).dd/(chartCoeff b l m).ccd) • rawPivot b v l m 1 := by
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,← right_quadratic_axis b v l m o.distinct i j]
  change (reduced b v l m 1 i j).dd=
    (unreduced b v l m 1 i j).dd-
      ((chartCoeff b l m).dd/(chartCoeff b l m).ccd)*
        (unreduced b v l m 1 i j).ccd
  simp only [reduced,CubicReduction.reduce,CubicReduction.subtractMultiple,div_eq_mul_inv]
  ring

def weightedDifference (quadratic : Bool)
    (A B : Matrix (Fin 8) (Fin 8) K) (g : Fin 2) :
    Matrix (Fin 4) (Fin 4) K :=
  rulingM physical false quadratic g*block A g-
    rulingM physical true quadratic g*block B g

def actualInput : Input K := Agent34PhysicalUnits.orderedInput 0 0

def pivotCorrection (g : Fin 2) : Matrix (Fin 4) (Fin 4) K :=
  let q := chartCoeff base firstRoot secondRoot
  (q.cc/q.ccd) •
    (rulingM physical false true g*block (rawPivot base actualInput firstRoot secondRoot 0) g)-
  (q.dd/q.ccd) •
    (rulingM physical true true g*block (rawPivot base actualInput firstRoot secondRoot 1) g)

/-- All cubic ruling rows use the raw K3 coefficients literally;
no contribution from the common subtraction pivot remains. -/
theorem cubic_row_exact (i : Fin 32) :
    let g := Fin.ofNat 2 (i.val/16)
    let r := Fin.ofNat 4 (i.val/4)
    let c := Fin.ofNat 4 i.val
    (∑ j : Fin 448,vector j*Agent30OddRankPolynomial.rulingRow physical false i j)=
      weightedDifference false
        (cubicAxis base actualInput firstRoot secondRoot)
        (cubicAxis base actualInput secondRoot firstRoot) g r c := by
  dsimp only
  rw [actual_ruling_contraction]
  simp only [leftSlot,rightSlot,if_false,actualCoefficients,weightedDifference]
  rw [cubic_left_unchanged (Agent34PhysicalUnits.actual_openChart 0 0),
    cubic_right_unchanged (Agent34PhysicalUnits.actual_openChart 0 0)]
  rfl

private theorem block_sub' (A B : Matrix (Fin 8) (Fin 8) K) (g : Fin 2) :
    block (A-B) g=block A g-block B g := by
  ext i j
  rfl

private theorem block_smul' (a : K) (A : Matrix (Fin 8) (Fin 8) K) (g : Fin 2) :
    block (a • A) g=a • block A g := by
  ext i j
  rfl

theorem quadratic_gap (g : Fin 2) :
    weightedDifference true (actualCoefficients 0 2) (actualCoefficients 1 4) g=
      weightedDifference true (quadraticAxis base actualInput firstRoot secondRoot)
        (quadraticAxis base actualInput secondRoot firstRoot) g-pivotCorrection g := by
  unfold actualCoefficients
  rw [quadratic_left_correction,quadratic_right_correction
    (Agent34PhysicalUnits.actual_openChart 0 0)]
  simp only [weightedDifference,pivotCorrection,block_sub',block_smul',
    Matrix.mul_sub,Matrix.mul_smul,actualInput]
  abel

/-- Exact actual equation required by the quadratic ruling rows:
the weighted raw K2 difference must equal the pivot correction.
This is stronger than using raw K2 proportionality alone. -/
theorem quadratic_row_exact (i : Fin 32) :
    let g := Fin.ofNat 2 (i.val/16)
    let r := Fin.ofNat 4 (i.val/4)
    let c := Fin.ofNat 4 i.val
    (∑ j : Fin 448,vector j*Agent30OddRankPolynomial.rulingRow physical true i j)=
      (weightedDifference true (quadraticAxis base actualInput firstRoot secondRoot)
        (quadraticAxis base actualInput secondRoot firstRoot) g-pivotCorrection g) r c := by
  dsimp only
  rw [actual_ruling_contraction]
  change (weightedDifference true (actualCoefficients 0 2)
    (actualCoefficients 1 4) (Fin.ofNat 2 (i.val/16)))
      (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 i.val)=_
  rw [quadratic_gap]

end
end Brent.Paper2.Nonlinear.Agent44OddClosure
