import Brent.Paper2.Nonlinear.TangentPolynomialCertificate
import Brent.Paper2.Nonlinear.TangentPolarReduction

namespace Brent.Paper2.Nonlinear.TangentPolarReduction

open Receiving PhysicalSource
open Receiving.ActualAffineInverse Receiving.ActualOddRulingDegree
open Receiving.SourceAffineBinding Receiving.LeftScalar3
open Receiving.TangentPolynomialCertificate Receiving.TangentPolarReduction
open OddRankSource (K base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

/-- The reduction retains the original marked source and selected
formal root, together with its original ordered companion. -/
theorem marked_same_reference :
    polar (padj (Gfull base firstRoot)*Lfull base firstRoot)
      (receiverPart (EtaArchive.actualSource base))
      (resolvedNumerator base firstRoot secondRoot)=
      pg base firstRoot •
        polarWord base firstRoot secondRoot (receiverPart (EtaArchive.actualSource base)) := by
  let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  exact same_reference_polar base o.graph firstRoot secondRoot _
    (OrderedCoverPhysicalUnits.donor_reference 0)
    OddGraphPhysicalUnits.genericLrow_nonzero o.r
    OddGraphPhysicalUnits.generic_eta_den_nonzero o.shiftL

end
end Brent.Paper2.Nonlinear.TangentPolarReduction
