import Brent.Paper2.Residual.RelativeGraphSourceCore
import Brent.Paper2.Residual.RelativeSourceSubstitution

/-! Reexport the original graph source and bind its reference total to the
packed coordinates of the full relative chart. -/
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
