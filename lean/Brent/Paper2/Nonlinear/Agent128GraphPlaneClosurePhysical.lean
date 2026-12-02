import Brent.Paper2.Nonlinear.Agent128GraphPlaneClosureEvaluation
import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen

/-! The pole-safe evaluation in the two actual graph fields. All fixed
source units, root relations and the reduction pivot are discharged by
the existing physical graph certificates. Only the moved plane open
and its actual cubic equation remain. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
open PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualNumerators ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankPhysical (physicalBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (Agent31GraphRankLocal.L o) := Classical.decEq _

theorem physical_plane_chart (a t : Agent31GraphRankLocal.L o) :
    OpenChart (physicalBase o) (planeInput (physicalBase o) a t)
      (graphRoot o) (graphOther o) :=
  Agent57GraphAxis.physical_graph_chart o
    (planeInput (physicalBase o) a t).a (planeInput (physicalBase o) a t).b

theorem physical_plane_left_eval (a t : Agent31GraphRankLocal.L o)
    (hu : planeD (physicalBase o) a t≠0)
    (ht : planeDt (physicalBase o) a t≠0)
    (hp : planePhi (physicalBase o) a t=0)
    (hg : GraphOpen (movedBase (physicalBase o) a t))
    (hd : (D (movedBase (physicalBase o) a t).physical 1).det≠0)
    (hq : AffineReferenceInverse.q (refS (physicalBase o) (graphRoot o))
      (refB (physicalBase o) (graphRoot o))
      ((planeInput (physicalBase o) a t).a+
        (planeInput (physicalBase o) a t).b*graphRoot o)≠0)
    (h : Fin 2) :
    let b := physicalBase o
    let v := planeInput b a t
    evalFive (leftMatrix b v (graphRoot o) (graphOther o) h)
      (v.a+v.b*graphRoot o) (v.a+v.b*graphOther o)=0 := by
  exact graph_plane_left_remainder_cleared (physicalBase o) a t
    (graphRoot o) (graphOther o) (physical_plane_chart o a t)
    hu ht hp hg (ActualDonorUnits.delta_of_reference _ hg.physical hd)
    hq (Agent52GraphPivot.graph_ccd_nonzero o)
    (Agent57GraphAxis.physical_graph_receiver o) h

end
end Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
