import Brent.Paper2.Nonlinear.ActualGraphCrossClosure
import Brent.Paper2.Nonlinear.PfaffianReferenceJetTransport
import Brent.Paper2.Nonlinear.DerivativeClosureQuotient
import Brent.Paper2.Nonlinear.OddJetSlotBinding

/-! Both closed characteristic-zero cross families transport to the
entire moving cubic, not just to its graph point. The regular ring is
embedded injectively before the nilpotent specialization is taken. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingGraphCrossClosure
open PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open MovingReducedCoefficientTransport DerivativeRepair DerivativeClosure
open PfaffianReferenceJetTransport OddInterior OddJetCoefficients
open CrossPolynomialOperator JetSpectral
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open RegularOrderedRootJet (localJet)
open PhysicalReference (rulingRatio)
noncomputable section

theorem coefficient_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (CubicReduction.mapCoeff f) := by
  intro a b h
  cases a
  cases b
  simp only [CubicReduction.mapCoeff,CubicReduction.Coeff.mk.injEq] at h ⊢
  exact ⟨hf h.1,hf h.2.1,hf h.2.2.1,hf h.2.2.2.1,
    hf h.2.2.2.2.1,hf h.2.2.2.2.2.1,hf h.2.2.2.2.2.2.1,
    hf h.2.2.2.2.2.2.2.1,hf h.2.2.2.2.2.2.2.2⟩

local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem generic_reduced_zero (h s : Fin 2) (i j : Fin 8) :
    genericReduced h s i j=zeroCoeff RankSource.K := by
  let hx := ActualGraphCrossClosure.actual_cross_zeros o
  let op := OrderedCoverPhysicalUnits.actual_openChart 0 0
  have hk (k : Fin 5) : fiveVector (genericReduced h s i j) k=0 := by
    fin_cases s
    · exact congrArg (fun M : Matrix (Fin 8) (Fin 8) RankSource.K => M i j) (hx.1 h k)
    · exact congrArg (fun M : Matrix (Fin 8) (Fin 8) RankSource.K => M i j) (hx.2 h k)
  have hd : Five (genericReduced h s i j) := by
    fin_cases s
    · exact left_five op OrderedCoverPhysicalUnits.actual_ccd_nonzero h i j
    · exact right_five op OrderedCoverPhysicalUnits.actual_ccd_nonzero h i j
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  rcases hd with ⟨h5,h6,h7,h8⟩
  cases genericReduced h s i j
  simp_all [fiveVector,zeroCoeff]

/-- Every coefficient, including every mixed cubic coefficient,
vanishes in the full dual ring. -/
theorem actual_reduced_zero (h s : Fin 2) (i j : Fin 8) :
    movingReduced b p l m h s i j=zeroCoeff (DualNumber (L o)) := by
  obtain ⟨n,hne,hnj⟩ := reduced_coefficient_lift o h s i j
  have hn : n=zeroCoeff (Local o) := by
    apply coefficient_map_injective (emb o) (emb_inj o)
    rw [hne,generic_reduced_zero o]
    simp only [CubicReduction.mapCoeff,zeroCoeff,map_zero]
  rw [← hnj,hn]
  simp only [CubicReduction.mapCoeff,zeroCoeff,map_zero]

section Target
variable {A : Type*} [CommRing A]

def polynomialEval (f : DualNumber (L o) →+* A) (c d : A) :
    SingleAxisJet.JP (L o) →+* A := MvPolynomial.eval₂Hom f ![c,d]

theorem polynomialEval_coeff (f : DualNumber (L o) →+* A) (c d : A)
    (n : CubicReduction.Coeff (DualNumber (L o))) :
    polynomialEval o f c d (coefficientPoly n)=
      CubicReduction.eval (CubicReduction.mapCoeff f n) c d := by
  simp [polynomialEval,coefficientPoly,CubicReduction.eval,CubicReduction.mapCoeff]

theorem polynomialEval_odd (f : DualNumber (L o) →+* A) (c d : A) (h : Fin 2) :
    (polynomialOdd b p l m h).map (polynomialEval o f c d)=
      jetAffine f (physicalOddAffine b p l m h) c d := by
  have hs := OddJetSlotBinding.moving_affine_binding b p l m (GraphRankLocal.distinct o) h
  simp only [polynomialOdd,ringAffine,Matrix.map_add,Matrix.map_smul]
  simp [polynomialEval,Matrix.map_map,← hs,jetAffine,Matrix.map_apply]

theorem mapped_reduced_zero (f : SingleAxisJet.JP (L o) →+* A) (h s : Fin 2) :
    mappedReduced f b p l m h s=0 := by
  ext i j
  simp [mappedReduced,actual_reduced_zero o,coefficientPoly,
    zeroCoeff,CubicReduction.mapCoeff,CubicReduction.eval]

/-- Both cross equations on any target of the actual moving cubic.
This applies to its formal quotient and its finite boundary algebra. -/
theorem actual_cross_on_cubic (f : DualNumber (L o) →+* A) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (cubicJet b p l m)) c d=0)
    (h : Fin 2) :
    CommutatorIdentities.cross
      (H ((graphReference b p m l).map f) d)
      (J ((graphReference b p l m).map f) c)
      (jetAffine f (physicalOddAffine b p l m h) c d)=0 ∧
    CommutatorIdentities.cross
      (H ((graphReference b p l m).map f) c)
      (J ((graphReference b p m l).map f) d)
      (jetAffine f (physicalOddAffine b p l m h) c d)=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  let ev := polynomialEval o f c d
  have hpoly : ev (polyCubic (movingData b p l m))=0 := by
    rw [SingleAxisJet.moving_cubic_polynomial_binding b op.graph.physical op.donor
      op.Qunit op.intertwiner p l m op.distinct (GraphAxis.physical_graph_sum o)
      (GraphAxis.physical_graph_prod o) op.gramL op.gramR]
    rw [polynomialEval_coeff,← cubicJet_moving]
    exact hz
  have hc := mapped_actual_crosses ev op (GraphAxis.physical_graph_receiver o)
    (GraphAxis.physical_graph_omega o) (GraphAxis.physical_graph_sum o)
    (GraphAxis.physical_graph_prod o) hpoly h
  dsimp only at hc
  rw [mapped_reduced_zero o ev h 0,mapped_reduced_zero o ev h 1] at hc
  have he (X : Matrix (Fin 8) (Fin 8) (DualNumber (L o))) :
      (X.map (MvPolynomial.C : DualNumber (L o) →+* SingleAxisJet.JP (L o))).map ev=
        X.map f := by
    ext i j
    simp [ev,polynomialEval,Matrix.map_apply]
  have hr (R : Ref (DualNumber (L o))) :
      (R.map (MvPolynomial.C : DualNumber (L o) →+* SingleAxisJet.JP (L o))).map ev=
        R.map f := by
    cases R
    simp [Ref.map,he,ev,polynomialEval]
  simp only [movingData,Data.map,hr,polynomialEval_odd] at hc
  have hx : ev (MvPolynomial.X 0)=c := by simp [ev,polynomialEval]
  have hy : ev (MvPolynomial.X 1)=d := by simp [ev,polynomialEval]
  rw [hx,hy] at hc
  rw [actual_graph_reference_left,actual_graph_reference_right]
  exact ⟨hc.1.symm,hc.2.symm⟩

end Target
end
end Brent.Paper2.Nonlinear.Receiving.MovingGraphCrossClosure
