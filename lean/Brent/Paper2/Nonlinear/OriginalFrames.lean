import Brent.Paper2.Nonlinear.OriginalFrameData
import Brent.Paper2.CoreData.Section
import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic

/-! Bind the original frame moduli to the unchanged ordered core section.
The explicit frames and their exact marked certificates are available
independently from `OriginalFrameData`. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
variable {K : Type*} [Field K]

noncomputable def sectionFactor [CharZero K] (v : Moduli K) (s : Fin 16) (m : Brent.Mode) (i : Fin 8) : K :=
  let x : Core.FactorSlot := (s,m,i)
  let ev := MvPolynomial.eval₂Hom (algebraMap Rat K) (sectionBase v)
  ev (ActualCore.num x)/ev (ActualCore.den x)

end Brent.Paper2.Nonlinear.OriginalFrames
