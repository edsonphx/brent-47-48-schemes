import Brent.Paper2.Nonlinear.CrossRulingCubicPolynomial
import Brent.Paper2.Nonlinear.CrossRankReferenceNormalization

/-! The determinant cubic is bound to the original physical reference
construction in both root orders, with all original archived sample
points and affine-unit conditions checked from its polynomial formula.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingCubicCertificate
open CrossRuling
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Reversing the two roots exchanges the two affine coordinates. -/
theorem swapped_reference_cubic (c d : F) :
    SmallDet.det4 (block (reference837.r+d • reference837.u-
      (reference849.r+c • reference849.u)) 0) -
    SmallDet.det4 (block (reference837.r+d • reference837.u-
      (reference849.r+c • reference849.u)) 1) = referenceCubic d c := by
  have hneg : reference837.r+d • reference837.u-
      (reference849.r+c • reference849.u) =
      -(reference849.r+c • reference849.u-
        (reference837.r+d • reference837.u)) := (neg_sub _ _).symm
  rw [hneg]
  have hblock (V : M 8) (g : Fin 2) : block (-V) g = -(block V g) := rfl
  simp only [hblock,SmallDet.det4_eq,Matrix.det_neg,Fintype.card_fin]
  norm_num
  simpa only [SmallDet.det4_eq] using reference_cubic d c

/-- Polynomial normal form for the unchanged two original reference orders. -/
theorem original_cubic (o : Fin 2) (c d : F) :
    let a := leftRef o
    let b := rightRef o
    SmallDet.det4 (block (b.r+d • b.u-(a.r+c • a.u)) 0)-
      SmallDet.det4 (block (b.r+d • b.u-(a.r+c • a.u)) 1) =
        if o=0 then referenceCubic c d else referenceCubic d c := by
  dsimp only
  fin_cases o
  · simpa only [leftRef_table,rightRef_table,if_pos rfl] using reference_cubic c d
  · simpa only [leftRef_table,rightRef_table,
      show (1 : Fin 2)≠0 by decide,if_false] using swapped_reference_cubic c d

private theorem reference_points_zero : ∀ i : Fin 20,
    referenceCubic (points 0 i).1 (points 0 i).2=0 ∧
      1+592*(points 0 i).1+664*(points 0 i).1*(points 0 i).1≠0 ∧
      1+359*(points 0 i).2+933*(points 0 i).2*(points 0 i).2≠0 := by
  decide +kernel

private theorem reference_points_one : ∀ i : Fin 20,
    referenceCubic (points 1 i).2 (points 1 i).1=0 ∧
      1+359*(points 1 i).1+933*(points 1 i).1*(points 1 i).1≠0 ∧
      1+592*(points 1 i).2+664*(points 1 i).2*(points 1 i).2≠0 := by
  decide +kernel

/-- Every archived point satisfies the actual determinant cubic and
both original affine-unit conditions. No matrix inverse is recomputed
inside the forty point checks. -/
theorem original_points (o : Fin 2) (i : Fin 20) :
    let a := leftRef o
    let b := rightRef o
    let c := (points o i).1
    let d := (points o i).2
    SmallDet.det4 (block (b.r+d • b.u-(a.r+c • a.u)) 0)-
      SmallDet.det4 (block (b.r+d • b.u-(a.r+c • a.u)) 1)=0 ∧
      1+a.s*c+a.b*c*c≠0 ∧ 1+b.s*d+b.b*d*d≠0 := by
  dsimp only
  fin_cases o
  · simp only [Fin.mk_zero,leftRef_table,rightRef_table,if_true,reference_cubic]
    exact reference_points_zero i
  · simp only [Fin.mk_one,leftRef_table,rightRef_table,
      show (1 : Fin 2)≠0 by decide,if_false,swapped_reference_cubic]
    exact reference_points_one i

end Brent.Paper2.Nonlinear.CrossRulingCubicCertificate
