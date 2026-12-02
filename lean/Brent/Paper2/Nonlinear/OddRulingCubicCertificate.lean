import Brent.Paper2.Nonlinear.OddRulingCubicPolynomial

/-! Exact sample and boundary certificates for the original odd reference
pair. The matrix cubic and original inverse-derived scalars are certified
before any sample is selected, so each sample requires only scalar arithmetic.
-/
namespace Brent.Paper2.Nonlinear.OddRulingCubicCertificate
open OddRuling
open OddRulingReferenceBlocks

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private theorem scalar_points : ∀ i : Fin 12,
    referenceCubic (points i).1 (points i).2=0 ∧
      1+551*(points i).1+568*(points i).1*(points i).1≠0 ∧
      1+734*(points i).2+876*(points i).2*(points i).2≠0 := by
  decide +kernel

private theorem scalar_boundary_points : ∀ i : Fin 2,
    (referenceCubic (boundaryPoints i).1 (boundaryPoints i).2=0 ∧
      1+551*(boundaryPoints i).1+568*(boundaryPoints i).1*(boundaryPoints i).1≠0 ∧
      1+734*(boundaryPoints i).2+876*(boundaryPoints i).2*(boundaryPoints i).2≠0) ∧
      1+359*(boundaryPoints i).1+955*(boundaryPoints i).2=0 := by
  decide +kernel

/-- Every original odd sample satisfies the determinant cubic and both units. -/
theorem original_points (i : Fin 12) :
    let c := (points i).1
    let d := (points i).2
    SmallDet.det4 (block (rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)) 0)-
      SmallDet.det4 (block (rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)) 1)=0 ∧
      1+leftRef.s*c+leftRef.b*c*c≠0 ∧ 1+rightRef.s*d+rightRef.b*d*d≠0 := by
  dsimp only
  rw [original_cubic,left_scalars.1,left_scalars.2,right_scalars.1,right_scalars.2]
  exact scalar_points i

/-- Both original boundary points also satisfy the original linear equation. -/
theorem original_boundary_points (i : Fin 2) :
    let c := (boundaryPoints i).1
    let d := (boundaryPoints i).2
    (SmallDet.det4 (block (rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)) 0)-
      SmallDet.det4 (block (rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)) 1)=0 ∧
      1+leftRef.s*c+leftRef.b*c*c≠0 ∧ 1+rightRef.s*d+rightRef.b*d*d≠0) ∧
      1+OddRuling.el*c+OddRuling.em*d=0 := by
  dsimp only
  rw [original_cubic,left_scalars.1,left_scalars.2,right_scalars.1,right_scalars.2,
    boundary_scalars.1,boundary_scalars.2]
  exact scalar_boundary_points i

end Brent.Paper2.Nonlinear.OddRulingCubicCertificate
