import Brent.Paper2.Nonlinear.CrossRulingCubicCertificate

/-! Exact nonvanishing of the original determinant cubic at the same
axis point used in polynomial rank transfer. Both ordered roots use
their original computed references; the checked cubic formula reduces
the last calculation to two residue-field scalars.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingCubicNonvanishing
open CrossRuling CrossRulingCubicCertificate

/-- The two original root orders give the exact nonzero values 48
and 646 at the unchanged point `(1,0)`. -/
theorem original_axis_cubic_value (o : Fin 2) :
    let a := leftRef o
    let b := rightRef o
    SmallDet.det4 (block (b.r+(0 : F) • b.u-(a.r+(1 : F) • a.u)) 0)-
      SmallDet.det4 (block (b.r+(0 : F) • b.u-(a.r+(1 : F) • a.u)) 1)=
        if o=0 then (48 : F) else 646 := by
  dsimp only
  rw [original_cubic o 1 0]
  fin_cases o <;> decide +kernel

/-- This is the original nonzero-polynomial witness used by the
characteristic-zero coefficient-rank transfer argument. -/
theorem original_axis_cubic_nonzero (o : Fin 2) :
    let a := leftRef o
    let b := rightRef o
    SmallDet.det4 (block (b.r+(0 : F) • b.u-(a.r+(1 : F) • a.u)) 0)-
      SmallDet.det4 (block (b.r+(0 : F) • b.u-(a.r+(1 : F) • a.u)) 1)≠0 := by
  dsimp only
  rw [original_axis_cubic_value]
  fin_cases o <;> decide +kernel

end Brent.Paper2.Nonlinear.CrossRulingCubicNonvanishing
