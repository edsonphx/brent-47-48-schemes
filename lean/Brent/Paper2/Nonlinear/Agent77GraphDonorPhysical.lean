import Brent.Paper2.Nonlinear.Agent77GraphDonorReduction

/-! Explicit graph scalar and specialization of the two-cross reduction
to the two actual characteristic-zero graph components. All chart units
and the common pivot are supplied by the existing physical certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent77GraphDonor
open PhysicalSource ActualDonorCancellation ActualNumerators ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1 refB rulingRatio)
open FirstJetPhysical (q0)
noncomputable section

section Scalar
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem graph_Ec (b : GraphBase K) (u : GraphReflection.GraphOpen b) :
    Ec b=b.A*(q0 b-1) := by
  have h := congrArg (fun t : K => b.A*t) (FirstJetPath.qo0_binding b u)
  change b.A*(1+b.A⁻¹*Ec b)=b.A*q0 b at h
  rw [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ u.physical.A,one_mul] at h
  linear_combination h

theorem graph_mixRight_scalar (b : GraphBase K) (l m : K) (hne : l≠m) :
    mixRight (EtaArchive.actualSource b) l m 0=(Ec b-l*Ea b)/(m-l) := by
  have h := congrFun (mix_swap (EtaArchive.actualSource b) l m hne) 0
  rw [← h,mixLeft_scalar]
  rw [show l-m= -(m-l) by ring,div_neg]
  ring

/-- The physical odd coefficient in the pivot correction is an
explicit graph scalar; neither eta nor an independent slope occurs. -/
theorem graph_mixRight_closed {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m) :
    mixRight (EtaArchive.actualSource b) l m 0=
      b.A*(q0 b-1)*(1+rulingRatio b*l)/(m-l) := by
  have hr := actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  have he : Ea b= -(rulingRatio b*Ec b) := by linear_combination hr
  rw [graph_mixRight_scalar b l m o.distinct,he,graph_Ec b o.graph]
  ring

end Scalar

section Physical
open Agent27RankSource (K)
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankLocal (L)
open Agent57GraphAxis
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _

/-- No extra field-level regularity assumption remains in the
two-cross expression on either actual ordered graph component.
The expression is not asserted to be zero. -/
theorem physical_graph_axis_reduction (o : Fin 2) (a d : L o) (h : Fin 2) :
    let b := physicalBase o
    let l := graphRoot o
    let m := graphOther o
    leftMatrix b ⟨0,a,d⟩ l m h 0=
      CommutatorIdentities.cross
        (refR b m-(b.A*(q0 b-1)*(1+rulingRatio b*l)/(m-l)/refB b m) • refU b m)
        (refJ1 b l) (R b.physical (oddIndex h))+
      m • CommutatorIdentities.cross (R b.physical 1) (refJ0 b l)
        (Ba b h+(l*q0 b) • ActualDonorCompatibility.extra b (oddIndex h)) := by
  dsimp only
  let c := physical_graph_chart o a d
  rw [graph_axis_two_crosses c (physical_graph_receiver o)
    (physical_graph_omega o) (Agent52GraphPivot.graph_ccd_nonzero o) h,
    graph_mixRight_closed c]

end Physical
end
end Brent.Paper2.Nonlinear.Receiving.Agent77GraphDonor
