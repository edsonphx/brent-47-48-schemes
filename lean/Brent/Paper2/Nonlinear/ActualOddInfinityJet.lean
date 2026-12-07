import Brent.Paper2.Nonlinear.MovingOddCoefficientLift
import Brent.Paper2.Nonlinear.OddClosureEvaluation
import Brent.Paper2.Nonlinear.GraphBoundaryCubic
import Brent.Paper2.Nonlinear.OddGraphJetRows

/-! The actual infinity equations retain the motion of both mixing
weights. Their full jet follows from the original generic infinity
identity through the injective regular localization. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddInfinityJet
open scoped BigOperators
open PhysicalSource CrossBoundary OddInterior OddJetCoefficients
open MovingReferenceTransport ModularRegularAt
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open RegularOrderedRootJet (localJet)
open GraphRankOdd (graphOddData)
open GraphRankOddOperator (row)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem actual_full_infinity (i : Fin 64) :
    (∑ j : Fin 448,graphPacked b p l m j*
      OddJetCoefficient.evalRow (mixRightJet b p l m 0)
        (-mixLeftJet b p l m 0) i j true)=0 := by
  obtain ⟨v,hve,hvj⟩ := MovingOddCoefficientLift.packed_lift o
  let C := ctx o
  let f := localJet o
  let a := lift C (mixing_left_regular o 0)
  let e := lift C (mixing_right_regular o 0)
  have ha : emb o a=OddRankActual.aLeft := lift_emb C (mixing_left_regular o 0)
  have he : emb o e=OddRankActual.aRight := lift_emb C (mixing_right_regular o 0)
  have haj : f a=mixLeftJet b p l m 0 := by
    change transport C f (mixing_left_regular o 0)=_
    rw [mixing_left_transport,CrossComplement.graph_ratio o]
  have hej : f e=mixRightJet b p l m 0 := by
    change transport C f (mixing_right_regular o 0)=_
    rw [mixing_right_transport,CrossComplement.graph_ratio o]
  have hz : (∑ j : Fin 448,v j*OddJetCoefficient.evalRow e (-a) i j true)=0 := by
    apply emb_inj o
    simp only [map_sum,map_mul,OddJetCoefficient.map_evalRow,map_neg,map_zero,
      hve,ha,he]
    exact OddClosure.infinity_eval i
  have ht := congrArg f hz
  simp only [map_sum,map_mul,OddJetCoefficient.map_evalRow,map_neg,map_zero,
    hvj,haj,hej] at ht
  rwa [CrossComplement.graph_ratio o] at ht

theorem infinity_weight_value (i : Fin 64) (j : Fin 448) :
    (OddJetCoefficient.evalRow (mixRightJet b p l m 0)
      (-mixLeftJet b p l m 0) i j true).fst=
      OddJetCoefficient.evalRow (GraphRankBoundary.em o) (-GraphRankBoundary.el o)
        i j true := by
  change jetFst (OddJetCoefficient.evalRow _ _ i j true)=_
  rw [OddJetCoefficient.map_evalRow,map_neg,mixLeftJet_fst,mixRightJet_fst,
    ← GraphBoundaryIdentities.em_physical,← GraphBoundaryIdentities.el_physical]

theorem derivative_eval
    (hconstant : ∀ t,(graphPacked b p l m t).fst=0) (i : Fin 64) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      OddJetCoefficient.evalRow (GraphRankBoundary.em o) (-GraphRankBoundary.el o)
        i j true)=0 := by
  have ht := OddGraphJetRows.tangent_sum (graphPacked b p l m)
    (fun j => OddJetCoefficient.evalRow (mixRightJet b p l m 0)
      (-mixLeftJet b p l m 0) i j true) hconstant (actual_full_infinity o i)
  simp only [infinity_weight_value] at ht
  have hv (j : Fin 448) : (graphPacked b p l m j).snd=
      GraphRankElimination.oddDerivative o j := congrFun (graphPacked_snd b p l m) j
  simpa only [hv] using ht

theorem derivative_rows
    (hconstant : ∀ t,(graphPacked b p l m t).fst=0)
    (i : Fin 328) (hi : 168≤i.val) (hj : i.val<232) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*row (graphOddData o) 0 0 i j)=0 := by
  have h104 : ¬i.val<104 := by omega
  have h168 : ¬i.val<168 := by omega
  simp only [row,if_neg h104,if_neg h168,if_pos hj]
  exact derivative_eval o hconstant (Fin.ofNat 64 (i.val-168))

end
end Brent.Paper2.Nonlinear.Receiving.ActualOddInfinityJet
