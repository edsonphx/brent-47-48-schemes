import Brent.Paper2.Nonlinear.MovingReferenceTransport
import Brent.Paper2.Nonlinear.Agent37CubicIdentityClosure

/-! The two mixed determinant identities on the actual moving graph.
The identities are transported from the original characteristic-zero
ordered chart through its regular coefficient ring. Both root and
reference-inverse velocities are retained. -/
namespace Brent.Paper2.Nonlinear.MovingCubicIdentity
open Receiving Receiving.Agent26CrossBoundary Receiving.Agent59JetSpectral
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open Agent2RegularRootJet (localJet)
open MovingReferenceTransport ModularRegularAt
open PhysicalReference (refR refU refB rulingRatio)
noncomputable section

section Coefficients
variable {R S : Type*} [CommRing R] [CommRing S]

def referenceCubic (Rl Ul Rm Um : Matrix (Fin 8) (Fin 8) R) :
    CubicReduction.Coeff R :=
  ringDiff
    (ringDetCoeff (CrossPolynomialOperator.block (Rm-Rl) 0)
      (CrossPolynomialOperator.block (-Ul) 0) (CrossPolynomialOperator.block Um 0))
    (ringDetCoeff (CrossPolynomialOperator.block (Rm-Rl) 1)
      (CrossPolynomialOperator.block (-Ul) 1) (CrossPolynomialOperator.block Um 1))

theorem referenceCubic_map (f : R →+* S)
    (Rl Ul Rm Um : Matrix (Fin 8) (Fin 8) R) :
    CubicReduction.mapCoeff f (referenceCubic Rl Ul Rm Um)=
      referenceCubic (Rl.map f) (Ul.map f) (Rm.map f) (Um.map f) := by
  simp only [referenceCubic,ringDiff_map,ringDetCoeff_map,
    CrossPolynomialOperator.map_block,Matrix.map_sub,Matrix.map_neg]
end Coefficients

local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- A single coefficient object lifts both the original generic cubic
and the actual moving cubic. No unrelated polynomial is substituted. -/
theorem cubic_regular_lift :
    ∃ q : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) q=
        ActualCubic.chartCoeff base firstRoot secondRoot ∧
      CubicReduction.mapCoeff (localJet o) q=
        movingCubic (physicalBase o) (rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) := by
  let C := ctx o
  let f := localJet o
  let hl := Agent27RankReference.left_regular o
  let hm := Agent27RankReference.right_regular o
  obtain ⟨Rl,hRl,_⟩ := matrix_lift C hl.r
  obtain ⟨Ul,hUl,_⟩ := matrix_lift C hl.u
  obtain ⟨Rm,hRm,_⟩ := matrix_lift C hm.r
  obtain ⟨Um,hUm,_⟩ := matrix_lift C hm.u
  refine ⟨referenceCubic Rl Ul Rm Um,?_,?_⟩
  · rw [referenceCubic_map,hRl,hUl,hRm,hUm]
    rfl
  · rw [referenceCubic_map,
      ← transportMatrix_of_lift C f hl.r Rl hRl,
      ← transportMatrix_of_lift C f hl.u Ul hUl,
      ← transportMatrix_of_lift C f hm.r Rm hRm,
      ← transportMatrix_of_lift C f hm.u Um hUm,
      reference_transport o (first_regular o) hl _ _ (left_root_transport o),
      reference_transport o (Agent27RankReference.second_regular o) hm _ _
        (right_root_transport o),
      (actual_direction_pair o).1,(actual_direction_pair o).2]
    rfl

/-- C195-E holds as an exact dual-number identity for both root orders.
These are actual first-order scalar identities, with no tangent premise. -/
theorem actual_mixed_cubic_identities :
    let b := physicalBase o
    let p := rulingRatio b
    let l := graphRoot o
    let m := graphOther o
    let q := movingCubic b p l m
    q.cdd=movingB b m (rootDot p m l)*q.c ∧
    q.ccd=movingB b l (rootDot p l m)*q.d := by
  dsimp only
  let C := ctx o
  let f := localJet o
  let hl := Agent27RankReference.left_regular o
  let hm := Agent27RankReference.right_regular o
  let BL := lift C hl.b
  let BM := lift C hm.b
  let op := Receiving.Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  have hBL : f BL=movingB (physicalBase o) (graphRoot o)
      (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)) :=
    quadratic_scalar_transport o (first_regular o) hl
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (left_root_transport o) op.refL op.gramL
  have hBM : f BM=movingB (physicalBase o) (graphOther o)
      (rootDot (rulingRatio (physicalBase o)) (graphOther o) (graphRoot o)) :=
    quadratic_scalar_transport o (Agent27RankReference.second_regular o) hm
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (right_root_transport o) op.refR op.gramR
  obtain ⟨q,hqe,hqf⟩ := cubic_regular_lift o
  have hfield := Receiving.Agent37CubicIdentity.actual_cubic_identity_both_of_open
    (Agent34PhysicalUnits.actual_openChart 0 0)
  have heL : q.cdd=BM*q.c := by
    apply emb_inj o
    rw [map_mul]
    change (CubicReduction.mapCoeff (emb o) q).cdd=
      emb o BM*(CubicReduction.mapCoeff (emb o) q).c
    rw [hqe,show emb o BM=refB base secondRoot from lift_emb C hm.b]
    exact hfield.1
  have heR : q.ccd=BL*q.d := by
    apply emb_inj o
    rw [map_mul]
    change (CubicReduction.mapCoeff (emb o) q).ccd=
      emb o BL*(CubicReduction.mapCoeff (emb o) q).d
    rw [hqe,show emb o BL=refB base firstRoot from lift_emb C hl.b]
    exact hfield.2
  constructor
  · have ht := congrArg f heL
    rw [map_mul] at ht
    change (CubicReduction.mapCoeff f q).cdd=
      f BM*(CubicReduction.mapCoeff f q).c at ht
    rw [hqf,hBM] at ht
    exact ht
  · have ht := congrArg f heR
    rw [map_mul] at ht
    change (CubicReduction.mapCoeff f q).ccd=
      f BL*(CubicReduction.mapCoeff f q).d at ht
    rw [hqf,hBL] at ht
    exact ht

end
end Brent.Paper2.Nonlinear.MovingCubicIdentity
