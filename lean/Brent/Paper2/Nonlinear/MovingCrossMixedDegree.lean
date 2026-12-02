import Brent.Paper2.Nonlinear.MovingOddCoefficientTransport
import Brent.Paper2.Nonlinear.MovingCubicIdentity
import Brent.Paper2.Nonlinear.Agent143DerivativeDescentGraph

/-! Exact closure of the actual mixed cubic tangent. The original
characteristic-zero cross ratio and cubic ratio are transported through
the same regular coefficient ring, including every inverse and root
velocity. No scalar computation at the marked point proves a zero. -/
namespace Brent.Paper2.Nonlinear.MovingReferenceTransport
open Receiving Receiving.FirstJetPath Receiving.Agent26CrossBoundary
open Receiving.ActualNumerators Receiving.ActualCrossReduction
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open Agent2RegularRootJet (localJet)
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def AffineLift (A : Fin 3 → Matrix (Fin 8) (Fin 8) K)
    (AJ : Fin 3 → Jet8 (L o)) : Prop :=
  ∃ M : Fin 3 → Matrix (Fin 8) (Fin 8) (Local o),
    (∀ k, (M k).map (emb o)=A k) ∧ (∀ k, (M k).map (localJet o)=AJ k)

private theorem reference_affine_lifts {x : K} {a : E}
    (hx : At (ctx o) x a) (h : Agent27RankReference.RefAt o x a)
    (haR : (PhysicalReference.refR anchor a).det≠0)
    (haL : ((PhysicalReference.refR anchor a).transpose*
      PhysicalSource.Om anchor.physical).det≠0)
    (z w : L o)
    (hxjet : transport (ctx o) (localJet o) hx=
      rootJet (PhysicalReference.rulingRatio (physicalBase o)) z w)
    (hzR : (PhysicalReference.refR (physicalBase o) z).det≠0)
    (hzL : ((PhysicalReference.refR (physicalBase o) z).transpose*
      PhysicalSource.Om (physicalBase o).physical).det≠0) (right : Bool) :
    AffineLift o (evenAffine base x right)
      (movingEvenAffine (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
        z w right) ∧
    AffineLift o (inverseAffine base x right)
      (movingInverseAffine (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
        z w right) := by
  let C := ctx o
  let f := localJet o
  let dz := rootDot (PhysicalReference.rulingRatio (physicalBase o)) z w
  obtain ⟨R,hRe,_⟩ := matrix_lift C h.r
  obtain ⟨U,hUe,_⟩ := matrix_lift C h.u
  obtain ⟨J,hJe,_⟩ := matrix_lift C h.j0
  obtain ⟨V,hVe,_⟩ := matrix_lift C h.j1
  have hRj : R.map f=movingR (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.r R hRe]
    exact reference_transport o hx h z dz hxjet
  have hUj : U.map f=movingU (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.u U hUe]
    exact direction_transport o hx h haL z dz hxjet hzL
  have hJj : J.map f=movingJ0 (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.j0 J hJe]
    exact inverse_transport o hx h haR z dz hxjet hzR
  have hVj : V.map f=movingJ1 (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.j1 V hVe]
    exact (inverse_slope_transport o hx h haR haL z dz hxjet hzR hzL).2
  constructor
  · refine ⟨![R,if right then 0 else U,if right then U else 0],?_,?_⟩
    · intro k
      cases right <;> fin_cases k <;>
        simp [evenAffine,hRe,hUe]
    · intro k
      cases right <;> fin_cases k <;>
        simp [movingEvenAffine,hRj,hUj,dz]
  · refine ⟨![J,if right then 0 else V,if right then V else 0],?_,?_⟩
    · intro k
      cases right <;> fin_cases k <;>
        simp [inverseAffine,hJe,hVe]
    · intro k
      cases right <;> fin_cases k <;>
        simp [movingInverseAffine,hJj,hVj,dz]

def genericRaw (h s : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  if s=0 then crossCoeff (EtaArchive.actualSource base)
    (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot h i j
  else Worker10.rightCross (EtaArchive.actualSource base)
    (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot h i j

/-- The complete original raw cross polynomial has a lift with the
prescribed moving coefficients, in either chart and either odd slice. -/
theorem raw_coefficient_lift (h s : Fin 2) (i j : Fin 8) :
    ∃ n : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) n=genericRaw h s i j ∧
      CubicReduction.mapCoeff (localJet o) n=
        movingRaw (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) h s i j := by
  let op := Receiving.Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  obtain ⟨⟨EL,hELe,hELj⟩,⟨JL,hJLe,hJLj⟩⟩ := reference_affine_lifts o
    (first_regular o) (Agent27RankReference.left_regular o)
    (by fin_cases o <;> decide) (by fin_cases o <;> decide)
    _ _ (left_root_transport o) op.refL op.gramL false
  obtain ⟨⟨ER,hERe,hERj⟩,⟨JR,hJRe,hJRj⟩⟩ := reference_affine_lifts o
    (Agent27RankReference.second_regular o) (Agent27RankReference.right_regular o)
    (by fin_cases o <;> decide) (by fin_cases o <;> decide)
    _ _ (right_root_transport o) op.refR op.gramR true
  obtain ⟨O,hOe,hOj⟩ := odd_affine_lift o h
  by_cases hs : s=0
  · refine ⟨ringComm ER JL O i j,?_,?_⟩
    · rw [ringComm_map]
      simp only [hERe,hJLe,hOe,genericRaw,hs,if_true]
      rfl
    · rw [ringComm_map]
      simp only [hERj,hJLj,hOj,movingRaw,hs,if_true]
  · refine ⟨ringComm EL JR O i j,?_,?_⟩
    · rw [ringComm_map]
      simp only [hELe,hJRe,hOe,genericRaw,hs,if_false]
      rfl
    · rw [ringComm_map]
      simp only [hELj,hJRj,hOj,movingRaw,hs,if_false]

/-- The original field identities imply this denominator-free mixed
relation. It is valid before graph specialization. -/
theorem generic_mixed_relation (h s : Fin 2) (i j : Fin 8) :
    (genericRaw h s i j).cdd*(ActualCubic.chartCoeff base firstRoot secondRoot).ccd=
      (genericRaw h s i j).ccd*(ActualCubic.chartCoeff base firstRoot secondRoot).cdd := by
  let op := Agent34PhysicalUnits.actual_openChart 0 0
  let q := ActualCubic.chartCoeff base firstRoot secondRoot
  let a := mixLeft (EtaArchive.actualSource base) firstRoot secondRoot 0
  let b := mixRight (EtaArchive.actualSource base) firstRoot secondRoot 0
  have hq : q.ccd*b=q.cdd*a := (cubic_coeffs op).2.2
  have hn : (genericRaw h s i j).ccd*b=(genericRaw h s i j).cdd*a := by
    by_cases hs : s=0
    · simpa only [genericRaw,hs,if_true] using cross_ratio op h i j
    · simpa only [genericRaw,hs,if_false] using right_ratio op h i j
  apply mul_right_cancel₀ (mix_nonzero op).2
  change (genericRaw h s i j).cdd*q.ccd*b=(genericRaw h s i j).ccd*q.cdd*b
  linear_combination (genericRaw h s i j).cdd*hq-q.cdd*hn

/-- The mixed degree relation holds as a complete dual identity.
In particular it includes the derivative of both cubic coefficients. -/
theorem actual_mixed_relation (h s : Fin 2) (i j : Fin 8) :
    let n := movingRaw (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) h s i j
    let q := movingCubic (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)
    n.cdd*q.ccd=n.ccd*q.cdd := by
  obtain ⟨n,hne,hnj⟩ := raw_coefficient_lift o h s i j
  obtain ⟨q,hqe,hqj⟩ := MovingCubicIdentity.cubic_regular_lift o
  have he : n.cdd*q.ccd=n.ccd*q.cdd := by
    apply emb_inj o
    simp only [map_mul]
    change (CubicReduction.mapCoeff (emb o) n).cdd*
        (CubicReduction.mapCoeff (emb o) q).ccd=
      (CubicReduction.mapCoeff (emb o) n).ccd*
        (CubicReduction.mapCoeff (emb o) q).cdd
    rw [hne,hqe]
    exact generic_mixed_relation h s i j
  have hj := congrArg (localJet o) he
  simp only [map_mul] at hj
  change (CubicReduction.mapCoeff (localJet o) n).cdd*
      (CubicReduction.mapCoeff (localJet o) q).ccd=
    (CubicReduction.mapCoeff (localJet o) n).ccd*
      (CubicReduction.mapCoeff (localJet o) q).cdd at hj
  rw [hnj,hqj] at hj
  exact hj

/-- The actual reduced opposite mixed coefficient vanishes in the
dual ring, with no mixed-tangent premise and for every matrix entry. -/
theorem actual_reduced_mixed_zero (h s : Fin 2) (i j : Fin 8) :
    (movingReduced (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) h s i j).cdd=0 := by
  have he := congrArg CubicReduction.Coeff.ccd
    (movingCubic_fst (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o))
  change (movingCubic (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o)).ccd.fst=
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd at he
  have hq : (movingCubic (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)).ccd.fst≠0 :=
    he.symm ▸ Receiving.Agent52GraphPivot.graph_ccd_nonzero o
  exact (Receiving.Agent143DerivativeDescent.reduceJet_cdd_iff _ _ hq).mpr
    (actual_mixed_relation o h s i j)

/-- This is the previously outstanding mixed tangent in the graph
derivative route. It holds without a parity restriction. -/
theorem actual_mixed_tangent (s : Fin 2) (i j : Fin 8) :
    (movingReduced (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) 0 s i j).cdd.snd=0 := by
  rw [actual_reduced_mixed_zero o]
  rfl

end
end Brent.Paper2.Nonlinear.MovingReferenceTransport
