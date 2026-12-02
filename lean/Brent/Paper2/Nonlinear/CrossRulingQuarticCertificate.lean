import Brent.Paper2.Nonlinear.CrossRulingQuarticPolynomial
import Brent.Paper2.Nonlinear.CrossRulingCubicCertificate

/-! Exact parity-quartic certificates for the original physical reference
construction and its forty archived graph-rank samples.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingQuarticCertificate
open CrossRuling CrossRulingCubicCertificate
open scoped BigOperators

/-- The certificate is bound to the original physical reference construction
in both root orders, including its original Gaussian inverse. -/
theorem original_reference_quartics (o : Fin 2) (c d : F) :
    let a := leftRef o
    let b := rightRef o
    SmallDet.det4 (block (b.r+d • b.u-(a.r+c • a.u)) 0)-
      SmallDet.det4 (block (b.r+d • b.u-(a.r+c • a.u)) 1)=0 →
    (∀ i : Fin 5,
      SmallDet.coeff (block ((b.r+d • b.u)*(a.j0+c • a.j1)) 0) i.val=
        SmallDet.coeff (block ((b.r+d • b.u)*(a.j0+c • a.j1)) 1) i.val) ∧
    (∀ i : Fin 5,
      SmallDet.coeff (block ((a.r+c • a.u)*(b.j0+d • b.j1)) 0) i.val=
        SmallDet.coeff (block ((a.r+c • a.u)*(b.j0+d • b.j1)) 1) i.val) := by
  dsimp only
  fin_cases o
  · simp only [Fin.mk_zero,leftRef_table,rightRef_table,if_true]
    intro h
    have hc : referenceCubic c d=0 := (reference_cubic c d).symm.trans h
    simpa only [rightProduct,leftProduct] using parity_quartics_of_cubic c d hc
  · simp only [Fin.mk_one,leftRef_table,rightRef_table,
      show (1 : Fin 2)≠0 by decide,if_false]
    intro h
    have hc : referenceCubic d c=0 := (swapped_reference_cubic c d).symm.trans h
    have hq := parity_quartics_of_cubic d c hc
    exact ⟨by simpa only [leftProduct] using hq.2,
      by simpa only [rightProduct] using hq.1⟩

/-- Both complete characteristic quartics agree at all forty archived
points as a consequence of the determinant-cubic certificate. -/
theorem original_point_quartics (o : Fin 2) (i : Fin 20) :
    let a := leftRef o
    let b := rightRef o
    let c := (points o i).1
    let d := (points o i).2
    (∀ k : Fin 5,
      SmallDet.coeff (block ((b.r+d • b.u)*(a.j0+c • a.j1)) 0) k.val=
        SmallDet.coeff (block ((b.r+d • b.u)*(a.j0+c • a.j1)) 1) k.val) ∧
    (∀ k : Fin 5,
      SmallDet.coeff (block ((a.r+c • a.u)*(b.j0+d • b.j1)) 0) k.val=
        SmallDet.coeff (block ((a.r+c • a.u)*(b.j0+d • b.j1)) 1) k.val) :=
  original_reference_quartics o (points o i).1 (points o i).2
    (original_points o i).1

end Brent.Paper2.Nonlinear.CrossRulingQuarticCertificate
