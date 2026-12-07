import Brent.Paper2.Residual.ActualAnchorResidualReferences
import Brent.Paper2.Residual.ActualAnchorResidualColumnData

/-! Restore the original Hcol after binding its seven reference matrices.
Only the previously certified literal matrix values are evaluated by the
following column certificates. -/
namespace Brent.Paper2.Residual.ActualAnchorResidualData
open ActualAnchor ActualAnchorSpectralData Brent.Paper2.Spectral
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def columnModel (g : Fin 9) (e : Fin 84) : Fin 64 → F :=
  let E := combine g (error e)
  let a := coefficient g 0
  let b := coefficient g 1
  let c := coefficient g 2
  let X := coefficient g 3
  let Z := coefficient g 4
  let u := (E 1-a*E 0)*referenceInverse g 0
  let v := (E 2-b*E 0)*referenceInverse g 0
  let w := (E 3-c*E 0)*referenceInverse g 0
  let L := commDiff a c u w-X*commDiff b c v w+Z*commDiff b a v u
  let K := -(L*reference g 5)
  let L2 := bracket u Z+bracket X w+Z*v*X-X*v*Z
  let B := -(K*reference g 6)-(if moving g then 0 else L2)
  entry K B

theorem Hcol_eq_model (g : Fin 9) (e : Fin 84) :
    Hcol g (group g) e=columnModel g e := by
  simp only [Hcol, columnModel, ActualAnchor.cache_eq, a_binding, b_binding, c_binding,
    X_binding, Z_binding, Yinv_binding, Cinv_binding, D_binding]

theorem H_entry (g : Fin 9) (i : Fin 64) (e : Fin 84) :
    H g (group g) i e=columnModel g e i := by
  simp [H, Array.getD, Fin.isLt, Hcol_eq_model]

end Brent.Paper2.Residual.ActualAnchorResidualData
