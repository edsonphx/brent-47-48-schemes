import Brent.Paper2.Nonlinear.MovingOddReducedCoefficientTransport
import Brent.Paper2.Nonlinear.GraphOddConstantClosure

/-! The actual infinity equations are lifted from the original
generic physical remainder before differentiating.  The scalar
weights and the common cubic pivot retain their derivatives; their
product-rule terms vanish only with the proved constant odd vector. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddInfinityRows
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open CrossComplement (graph_ratio)
open RegularOrderedRootJet (localJet)
open ModularRegularAt MovingReferenceTransport
open OddInterior
open GraphRankOdd (graphOddData)
open GraphRankOddOperator (row)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

/-- Every infinity row is a full dual identity at the physical
moving pair of mixing coefficients. -/
theorem actual_infinity_jet_rows (i : Fin 64) :
    (∑ j : Fin 448,graphPacked b p l m j*
      OddJetCoefficient.evalRow (BoundaryJet.eJet o) (-BoundaryJet.aJet o) i j true)=0 := by
  obtain ⟨w,hwe,hwj⟩ := MovingOddReducedCoefficientTransport.packed_lift o
  let a := lift (ctx o) (mixing_left_regular o 0)
  let e := lift (ctx o) (mixing_right_regular o 0)
  have hae : emb o a=OddRankActual.aLeft := lift_emb (ctx o) (mixing_left_regular o 0)
  have hee : emb o e=OddRankActual.aRight := lift_emb (ctx o) (mixing_right_regular o 0)
  have haj : localJet o a=BoundaryJet.aJet o := by
    change transport (ctx o) (localJet o) (mixing_left_regular o 0)=_
    rw [mixing_left_transport,graph_ratio]
    rfl
  have hej : localJet o e=BoundaryJet.eJet o := by
    change transport (ctx o) (localJet o) (mixing_right_regular o 0)=_
    rw [mixing_right_transport,graph_ratio]
    rfl
  have hz : (∑ j : Fin 448,w j*OddJetCoefficient.evalRow e (-a) i j true)=0 := by
    apply emb_inj o
    simp only [map_sum,map_mul,map_zero,hwe,OddJetCoefficient.map_evalRow,
      map_neg,hae,hee]
    exact OddClosure.infinity_eval i
  have ht := congrArg (localJet o) hz
  simpa only [map_sum,map_mul,map_zero,hwj,OddJetCoefficient.map_evalRow,
    map_neg,haj,hej] using ht

/-- All 64 actual infinity derivative rows, with no external
constant-vector or infinity hypothesis. -/
theorem actual_infinity_derivative_eval (i : Fin 64) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      OddJetCoefficient.evalRow (GraphRankBoundary.em o)
        (-GraphRankBoundary.el o) i j true)=0 := by
  have hz := congrArg (BoundaryJet.tangentHom (A:=L o)) (actual_infinity_jet_rows o i)
  rw [map_sum,map_zero] at hz
  have he (j : Fin 448) :
      BoundaryJet.tangentHom (graphPacked b p l m j*
        OddJetCoefficient.evalRow (BoundaryJet.eJet o) (-BoundaryJet.aJet o) i j true)=
      GraphRankElimination.oddDerivative o j*
        OddJetCoefficient.evalRow (GraphRankBoundary.em o)
          (-GraphRankBoundary.el o) i j true := by
    have hr := OddJetCoefficient.map_evalRow jetFst
      (BoundaryJet.eJet o) (-BoundaryJet.aJet o) i j true
    change (OddJetCoefficient.evalRow (BoundaryJet.eJet o)
      (-BoundaryJet.aJet o) i j true).fst=
        OddJetCoefficient.evalRow (BoundaryJet.eJet o).fst
          (-BoundaryJet.aJet o).fst i j true at hr
    have hj := congrFun (graphPacked_snd b p l m) j
    change (graphPacked b p l m j).snd=GraphRankElimination.oddDerivative o j at hj
    change (graphPacked b p l m j*OddJetCoefficient.evalRow
      (BoundaryJet.eJet o) (-BoundaryJet.aJet o) i j true).snd=_
    simp only [DualNumber.snd_mul,smul_eq_mul,
      GraphOddConstantClosure.actual_packed_constant_zero o j,
      zero_mul,zero_add,hr,hj,TrivSqZeroExt.fst_neg,
      OddBoundaryJet.e_value,OddBoundaryJet.a_value]
    exact mul_comm _ _
  simpa only [he] using hz

theorem actual_infinity_derivative_rows (i : Fin 328)
    (hi : 168≤i.val) (hj : i.val<232) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      row (graphOddData o) 0 0 i j)=0 := by
  have h0 : ¬i.val<104 := by omega
  have h1 : ¬i.val<168 := by omega
  simp only [row,if_neg h0,if_neg h1,if_pos hj]
  exact actual_infinity_derivative_eval o (Fin.ofNat 64 (i.val-168))

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddInfinityRows
