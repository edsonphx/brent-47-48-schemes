import Brent.Paper2.Nonlinear.SmallDetCore
import Brent.Paper2.Nonlinear.OddRulingReferenceBlocks
import Mathlib.Tactic.ReduceModChar

/-! The exact determinant cubic of the original odd reference pair.

This identity is proved for arbitrary coordinates in the original residue
field. It is not inferred from the archived sample points, and it asserts
no lifting of a residue-field equality to characteristic zero.
-/
namespace Brent.Paper2.Nonlinear.OddRulingCubicCertificate
open OddRuling
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The determinant cubic at the original ordered roots 1 and 803. -/
def referenceCubic (c d : F) : F :=
  104*c^2*d+477*c*d^2+263*c*d-107*c+257*d

/-- The five-term cubic is bound to the original Gaussian references. -/
theorem original_cubic (c d : F) :
    SmallDet.det4 (block (rightRef.r+d • rightRef.u-
      (leftRef.r+c • leftRef.u)) 0) -
    SmallDet.det4 (block (rightRef.r+d • rightRef.u-
      (leftRef.r+c • leftRef.u)) 1) = referenceCubic c d := by
  have : CharP F 1013 := inferInstance
  rw [OddRulingReferenceBlocks.difference_even,
    OddRulingReferenceBlocks.difference_odd]
  simp only [SmallDet.det4,Fin.sum_univ_four]
  norm_num [SmallDet.det3,Matrix.submatrix_apply,Matrix.cons_val,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_two,Matrix.cons_val_three,
    Fin.succAbove,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.lt_def,Fin.succ,Fin.ofNat,
    referenceCubic]
  all_goals reduce_mod_char! <;> ring_nf <;> reduce_mod_char!

end Brent.Paper2.Nonlinear.OddRulingCubicCertificate
