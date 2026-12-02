import Brent.Paper2.Nonlinear.Agent31GraphRankOddOperator

/-! The full 448-column graph-first-jet kernel over the actual graph
component. All modular reference equalities, coefficient-ring
injectivity and rank assertions are constructed, not premises. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankOdd
open scoped BigOperators
open MvPolynomial
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankCross ModularRegularAt
open Agent31GraphRankBoundary (el em d0 d1 bs bt)
open Agent31GraphRankOddOperator (Data polyRow polyEquation)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def graphOddData : Data (L o) :=
  let a := graphData o
  ⟨⟨a.left,a.right,sourceOm o,Agent31GraphRankJet.p o,
    graphRoot o,graphOther o,el o,em o,d0 o,d1 o,bs o,bt o⟩,
    a.diagonalC,a.diagonalD⟩

theorem omega_binding :
    MatAt (context o) (sourceOm o) CrossRuling.Om := by
  intro i j
  rw [← Agent27RankReference.omega_all_entries i j]
  exact sourceOm_regular o i j

theorem lift_odd_data :
    ∃ a : Data (Agent31GraphRankLocal.R o),
      a.map (embed o)=graphOddData o ∧
      a.map (residue o)=Agent31GraphRankOddOperator.witness o := by
  obtain ⟨A,hA,hA'⟩ := lift_data o
  obtain ⟨om,hom,hom'⟩ := matrix_lift (context o) (omega_binding o)
  obtain ⟨p,hp,hp'⟩ := Agent31GraphRankJet.p_regular o
  obtain ⟨l,hl,hl'⟩ := root_regular o
  obtain ⟨m,hm,hm'⟩ := other_regular o
  obtain ⟨a,ha,ha'⟩ := Agent31GraphRankBoundary.el_regular o
  obtain ⟨b,hb,hb'⟩ := Agent31GraphRankBoundary.em_regular o
  obtain ⟨u,hu,hu'⟩ := Agent31GraphRankBoundary.d0_regular o
  obtain ⟨v,hv,hv'⟩ := Agent31GraphRankBoundary.d1_regular o
  obtain ⟨s,hs,hs'⟩ := Agent31GraphRankBoundary.bs_regular o
  obtain ⟨t,ht,ht'⟩ := Agent31GraphRankBoundary.bt_regular o
  refine ⟨⟨⟨A.left,A.right,om,p,l,m,a,b,u,v,s,t⟩,
    A.diagonalC,A.diagonalD⟩,?_,?_⟩
  · change Data.mk (Agent30OddRankPolynomial.Data.mk
      (A.left.map (embed o)) (A.right.map (embed o)) (om.map (embed o))
      ((context o).emb p) ((context o).emb l) ((context o).emb m)
      ((context o).emb a) ((context o).emb b) ((context o).emb u)
      ((context o).emb v) ((context o).emb s) ((context o).emb t))
      (embed o A.diagonalC) (embed o A.diagonalD)=_
    rw [hom,hp,hl,hm,ha,hb,hu,hv,hs,ht]
    have hL := congrArg CrossPolynomialOperator.Data.left hA
    have hM := congrArg CrossPolynomialOperator.Data.right hA
    have hC := congrArg CrossPolynomialOperator.Data.diagonalC hA
    have hD := congrArg CrossPolynomialOperator.Data.diagonalD hA
    change A.left.map (embed o)=(graphData o).left at hL
    change A.right.map (embed o)=(graphData o).right at hM
    change embed o A.diagonalC=(graphData o).diagonalC at hC
    change embed o A.diagonalD=(graphData o).diagonalD at hD
    rw [hL,hM,hC,hD]
    rfl
  · change Data.mk (Agent30OddRankPolynomial.Data.mk
      (A.left.map (residue o)) (A.right.map (residue o)) (om.map (residue o))
      ((context o).mark p) ((context o).mark l) ((context o).mark m)
      ((context o).mark a) ((context o).mark b) ((context o).mark u)
      ((context o).mark v) ((context o).mark s) ((context o).mark t))
      (residue o A.diagonalC) (residue o A.diagonalD)=_
    rw [hom',hp',hl',hm',ha',hb',hu',hv',hs',ht']
    have hL := congrArg CrossPolynomialOperator.Data.left hA'
    have hM := congrArg CrossPolynomialOperator.Data.right hA'
    have hC := congrArg CrossPolynomialOperator.Data.diagonalC hA'
    have hD := congrArg CrossPolynomialOperator.Data.diagonalD hA'
    change A.left.map (residue o)=(CrossPolynomialOperator.witness o).left at hL
    change A.right.map (residue o)=(CrossPolynomialOperator.witness o).right at hM
    change residue o A.diagonalC=(CrossPolynomialOperator.witness o).diagonalC at hC
    change residue o A.diagonalD=(CrossPolynomialOperator.witness o).diagonalD at hD
    rw [hL,hM,hC,hD]
    rfl

/-- Exact rank descent for the derivative system. The only hypothesis
is the actual polynomial identities on the cubic, boundary quadratic
and constant constraint rows. The unknown vector is arbitrary in the
graph field: it need not be regular at the modular mark. -/
theorem graph_odd_derivative_kernel (v : Fin 448 → L o)
    (hv : ∀ i, polyEquation (graphOddData o) i ∣
      ∑ j : Fin 448,v j • polyRow (graphOddData o) i j) : v=0 := by
  obtain ⟨a,he,hm⟩ := lift_odd_data o
  apply Agent31GraphRankOddOperator.kernel o (residue o) (embed o)
    (embed_inj o) a hm v
  intro i
  simpa only [Agent31GraphRankOddOperator.map_polyEquation,
    Agent31GraphRankOddOperator.map_polyRow,he] using hv i

/-- The common lift gives all archived rows, not just the chosen
minor. The residue evaluations alone prove no characteristic-zero
coefficient vanishing. -/
theorem all_archived_rows :
    ∃ a : Data (Agent31GraphRankLocal.R o),
      a.map (embed o)=graphOddData o ∧
      ∀ i : Fin 1536, ∀ j : Fin 448,
        eval (Agent31GraphRankOddOperator.point o i)
          (MvPolynomial.map (residue o)
            (polyRow a (Agent31GraphRankOddOperator.rowIndex i) j))=
          OddJet.operator o i j := by
  obtain ⟨a,he,hm⟩ := lift_odd_data o
  refine ⟨a,he,?_⟩
  intro i j
  rw [Agent31GraphRankOddOperator.point,Agent31GraphRankOddOperator.eval_row,hm,
    Agent31GraphRankOddOperator.witness_row,OddJetCoefficient.witness_operator]

end
end Brent.Paper2.Nonlinear.Agent31GraphRankOdd
