import Brent.Paper2.Nonlinear.SmallDetCore
import Brent.Paper2.Nonlinear.CrossRulingReferenceBlocks
import Mathlib.Tactic.ReduceModChar

/-! The exact determinant cubic of the original graph-rank reference pair.

The coefficients are elements of the residue field used by the existing
rank witness. The identity holds for arbitrary residue-field coordinates;
it is not inferred from the archived sample points. The original-reference
binding is established separately in
`CrossRulingCubicCertificate`, using `CrossRankReferenceCertificates`.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingCubicCertificate
open CrossRuling
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The determinant difference for the original root order 837, 849. -/
def referenceCubic (c d : F) : F :=
  124*c^2*d-140*c*d^2+453*c*d+48*c-375*d

/-- An exact polynomial identity before selecting any witness point. -/
theorem reference_cubic (c d : F) :
    SmallDet.det4 (block (reference849.r+d • reference849.u-
      (reference837.r+c • reference837.u)) 0) -
    SmallDet.det4 (block (reference849.r+d • reference849.u-
      (reference837.r+c • reference837.u)) 1) = referenceCubic c d := by
  have : CharP F 1021 := inferInstance
  rw [CrossRulingReferenceBlocks.difference_even,
    CrossRulingReferenceBlocks.difference_odd]
  simp only [SmallDet.det4,Fin.sum_univ_four]
  norm_num [SmallDet.det3,Matrix.submatrix_apply,Matrix.cons_val,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_two,Matrix.cons_val_three,
    Fin.succAbove,
    Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.lt_def,Fin.succ,Fin.ofNat,referenceCubic]
  all_goals reduce_mod_char! <;> ring_nf <;> reduce_mod_char!

theorem reference837_determinant : SmallDet.det4 (block reference837.r 0)=182 := by
  rw [CrossRulingReferenceBlocks.reference837_r_even]
  decide +kernel

theorem reference849_determinant : SmallDet.det4 (block reference849.r 0)=19 := by
  rw [CrossRulingReferenceBlocks.reference849_r_even]
  decide +kernel

end Brent.Paper2.Nonlinear.CrossRulingCubicCertificate
