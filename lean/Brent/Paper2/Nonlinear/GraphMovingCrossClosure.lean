import Brent.Paper2.Nonlinear.GraphMarkedCrossClosure
import Brent.Paper2.Nonlinear.MovingReducedCoefficientTransport
import Brent.Paper2.Nonlinear.DerivativeClosureQuotient

/-! The complete moving cross equations follow from the original
characteristic-zero coefficient identities.  The regular coefficient
lift retains the common pivot and all nilpotent components before
any cubic quotient or boundary evaluation is chosen. -/
namespace Brent.Paper2.Nonlinear.GraphMovingCrossClosure
open Receiving PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open ActualGenericCrossRows MovingReducedCoefficientTransport
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open RegularOrderedRootJet (localJet)
open CrossPolynomialOperator
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Both complete original cross families, before marked specialization. -/
theorem actual_generic_cross_coefficients (h s : Fin 2) (k : Fin 5) :
    coefficients RankSource.base (OrderedCoverPhysicalUnits.orderedInput 0 0)
      RankSource.firstRoot RankSource.secondRoot h s k=0 := by
  apply zero_of_packed (OrderedCoverPhysicalUnits.actual_openChart 0 0) h
  exact WeightedCyclicCompletion.odd_vector_zero_of_axis h
    (GraphMarkedCrossClosure.actual_odd_axis 0 h)

theorem actual_generic_cross_zeros : MarkedDescentChart.CrossZeros := by
  constructor
  · intro h k
    simpa only [coefficients,if_pos rfl] using
      actual_generic_cross_coefficients h 0 k
  · intro h k
    simpa only [coefficients,show (1 : Fin 2)≠0 by decide,if_false] using
      actual_generic_cross_coefficients h 1 k

private def five {R : Type*} (n : CubicReduction.Coeff R) : Fin 5 → R :=
  ![n.c,n.d,n.cc,n.cd,n.dd]

private theorem five_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : CubicReduction.Coeff R) (k : Fin 5) :
    f (five n k)=five (CubicReduction.mapCoeff f n) k := by
  fin_cases k <;> rfl

/-- Every retained coefficient vanishes as a full dual number. -/
theorem actual_moving_five_zero (o h s : Fin 2) (i j : Fin 8) (k : Fin 5) :
    SingleAxisJet.fiveDual (movingReduced (physicalBase o)
      (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o) h s i j) k=0 := by
  obtain ⟨n,hne,hnj⟩ := reduced_coefficient_lift o h s i j
  have hg : five (genericReduced h s i j) k=0 := by
    have hz := congrArg (fun M => M i j) (actual_generic_cross_coefficients h s k)
    by_cases hs : s=0 <;>
      simpa only [genericReduced,coefficients,hs,if_true,if_false,
        leftMatrix,rightMatrix,fiveVector,five,Matrix.zero_apply] using hz
  have he : RankSource.emb o (five n k)=0 := by
    rw [five_map,hne,hg]
  have hn : five n k=0 := by
    apply (RankSource.ctx o).inj
    simpa only [map_zero] using he
  have hj : localJet o (five n k)=
      SingleAxisJet.fiveDual (movingReduced (physicalBase o)
        (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o) h s i j) k := by
    rw [five_map,hnj]
    rfl
  rw [← hj,hn,map_zero]

/-- The whole reduced cross polynomial is zero after arbitrary base
change from the actual dual coefficient ring. -/
theorem actual_moving_reduced_eval_zero (o : Fin 2)
    {R : Type*} [CommRing R] (f : DualNumber (L o) →+* R)
    (c d : R) (h s : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (CubicReduction.mapCoeff f
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j)) c d=0 := by
  let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o) h s i j
  have h0 : n.c=0 := actual_moving_five_zero o h s i j 0
  have h1 : n.d=0 := actual_moving_five_zero o h s i j 1
  have h2 : n.cc=0 := actual_moving_five_zero o h s i j 2
  have h3 : n.cd=0 := actual_moving_five_zero o h s i j 3
  have h4 : n.dd=0 := actual_moving_five_zero o h s i j 4
  obtain ⟨h5,h6,h7,h8⟩ := GraphOddSlice.actual_reduced_degree o h s i j
  change CubicReduction.eval (CubicReduction.mapCoeff f n) c d=0
  simp only [CubicReduction.eval,CubicReduction.mapCoeff,h0,h1,h2,h3,h4,
    h5,h6,h7,h8,map_zero,zero_mul,zero_add]

/-- Both original moving cross identities hold in any specified
quotient annihilating the actual moving determinant cubic. -/
theorem actual_mapped_crosses (o : Fin 2)
    {R : Type*} [CommRing R] (f : SingleAxisJet.JP (L o) →+* R)
    (hz : f (polyCubic (JetSpectral.movingData (physicalBase o)
      (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)))=0)
    (h : Fin 2) :
    let b := physicalBase o
    let p := rulingRatio b
    let l := graphRoot o
    let m := graphOther o
    let a := ((JetSpectral.movingData b p l m).map
      (MvPolynomial.C : DualNumber (L o) →+* SingleAxisJet.JP (L o))).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    let N := (DerivativeClosure.polynomialOdd b p l m h).map f
    CommutatorIdentities.cross (H a.right d) (J a.left c) N=0 ∧
      CommutatorIdentities.cross (H a.left c) (J a.right d) N=0 := by
  let b := physicalBase o
  let p := rulingRatio b
  let l := graphRoot o
  let m := graphOther o
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have he := DerivativeClosure.mapped_actual_crosses f op
    (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
    (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o) hz h
  have hn (s : Fin 2) : DerivativeClosure.mappedReduced f b p l m h s=0 := by
    ext i j
    unfold DerivativeClosure.mappedReduced
    have hp : DerivativeClosure.coefficientPoly (movingReduced b p l m h s i j)=0 :=
      actual_moving_reduced_eval_zero o MvPolynomial.C
        (MvPolynomial.X 0) (MvPolynomial.X 1) h s i j
    rw [hp,map_zero]
    rfl
  dsimp only
  exact ⟨he.1.symm.trans (hn 0),he.2.symm.trans (hn 1)⟩

end
end Brent.Paper2.Nonlinear.GraphMovingCrossClosure
