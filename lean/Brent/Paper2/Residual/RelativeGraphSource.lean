import Brent.Paper2.Residual.RelativeGraphSourceCore
import Brent.Paper2.Residual.RelativeSourceSubstitution

/-! Construct the reference and moving graph points in the SAME
nine-variable fraction field as the centered pair substitution.
The common modulus is the exact lift of the six-variable rational
expression, not a separate constant or an approximate series.
The graph equation is solved by the existing all-orders simple-root
theorem. All graph-shift denominator exclusions are proved at the
actual rational anchor and lifted through regularity. -/
namespace Brent.Paper2.Residual.RelativeGraphSource

open MvPowerSeries Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx baseIn baseMap)
open Receiving (GraphBase)
open Graph.RelativeFormalLift (graphEquation)

noncomputable section

/-- The reference target's packed entries really are its original
fraction-field total, mapped into the same field as the moving pair. -/
theorem packed_reference (i : Fin 256) :
    ctx.emb (baseMap (RelativeTarget.packed i))=
      let k := Fin.ofNat 8 (i.val/32)
      let j := Fin.ofNat 32 i.val
      fieldMap (RelativeTarget.totalField k
        (Spectral.TransferJacobian.row j)
        (Spectral.TransferJacobian.col (RationalAnchor.parity k) j)) := by
  unfold RelativeTarget.packed
  rw [← fieldMap_base,RelativeTarget.liftTotal_emb]

end
end Brent.Paper2.Residual.RelativeGraphSource
