import Brent.Paper2.Nonlinear.Agent51GraphBoundaryCubic
import Brent.Paper2.Nonlinear.Agent32OddInteriorGraph

/-! Ring-generic simple-root deformation of the physical boundary
quadratic and exact evaluation of the 64 graph boundary jet rows.
The boundary algebra need not be a field or split over L. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open scoped BigOperators
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankBoundary (bs bt d0 d1)
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankElimination (boundaryQuadratic boundaryNumerator oddDerivative)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

section Dual
variable {R S : Type*} [CommRing R] [CommRing S]

def dualMap (f : R →+* S) : DualNumber R →+* DualNumber S where
  toFun a := ⟨f a.fst,f a.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro a b; ext <;> simp
  map_mul' := by
    intro a b
    ext <;> simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

def dualFst : DualNumber R →+* R where
  toFun a := a.fst
  map_one' := rfl
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := rfl
  map_add' := by intro a b; rfl

def dualSnd : DualNumber R →+ R where
  toFun a := a.snd
  map_zero' := rfl
  map_add' := by intro a b; rfl

theorem dual_mul_tangent (a b : DualNumber R) (hb : b.fst=0) :
    (a*b).snd=a.fst*b.snd := by
  simp [DualNumber.snd_mul,smul_eq_mul,hb]

end Dual

def boundarySlope : GraphBoundary o := 2*graphZ o+ofGraph o (bs o)

theorem boundary_slope_square :
    boundarySlope o^2=ofGraph o ((bs o)^2-4*bt o) := by
  unfold boundarySlope
  simp only [map_sub,map_pow,map_mul,map_ofNat]
  linear_combination 4*graph_z_relation o

def slopeInverse : GraphBoundary o :=
  boundarySlope o*ofGraph o (((bs o)^2-4*bt o)⁻¹)

theorem slope_inverse : boundarySlope o*slopeInverse o=1 := by
  unfold slopeInverse
  rw [← mul_assoc,← pow_two,boundary_slope_square,← map_mul,
    mul_inv_cancel₀ (Agent31GraphRankBoundary.boundary_discriminant_ne o),map_one]

theorem slope_unit : IsUnit (boundarySlope o) :=
  isUnit_iff_exists_inv.mpr ⟨slopeInverse o,slope_inverse o⟩

def rootJet (sd td : L o) : DualNumber (GraphBoundary o) :=
  ⟨graphZ o,-slopeInverse o*(ofGraph o sd*graphZ o+ofGraph o td)⟩

/-- Exact first-order root of z²+s z+t with prescribed variations
of the physical quadratic coefficients. -/
theorem rootJet_relation (sd td : L o) :
    rootJet o sd td ^ 2+
      dualMap (ofGraph o) (⟨bs o,sd⟩ : DualNumber (L o))*rootJet o sd td+
      dualMap (ofGraph o) (⟨bt o,td⟩ : DualNumber (L o))=0 := by
  ext
  · change graphZ o^2+ofGraph o (bs o)*graphZ o+ofGraph o (bt o)=0
    exact graph_z_relation o
  · change _ = 0
    simp only [pow_two,rootJet,dualMap,TrivSqZeroExt.snd_add,
      DualNumber.snd_mul,smul_eq_mul]
    have h := slope_inverse o
    unfold boundarySlope at h
    linear_combination -(ofGraph o sd*graphZ o+ofGraph o td)*h

def secondJet (sd td d0d d1d : L o) : DualNumber (GraphBoundary o) :=
  dualMap (ofGraph o) (⟨d0 o,d0d⟩ : DualNumber (L o))+
    dualMap (ofGraph o) (⟨d1 o,d1d⟩ : DualNumber (L o))*rootJet o sd td

theorem secondJet_value (sd td d0d d1d : L o) :
    (secondJet o sd td d0d d1d).fst=graphSecond o := rfl

theorem boundary_eval (v : Fin 448 → L o) (i : Fin 64) :
    AdjoinRoot.mk (boundaryQuadratic o) (boundaryNumerator o v i)=
      ∑ j : Fin 448,ofGraph o (v j)*
        OddJetCoefficient.evalRow (graphZ o) (graphSecond o) i j false := by
  rw [boundaryNumerator,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Agent31GraphRankElimination.boundaryRow,
    OddJetCoefficient.map_evalRow,map_add,map_mul]
  rfl

/-- Differentiate all 64 boundary evaluation equations at the
moving roots. The term differentiating the evaluation row itself
vanishes only after the constant coefficient vector vanishes. -/
theorem boundary_rows_of_jet
    (w : Fin 448 → DualNumber (L o))
    (c d : DualNumber (GraphBoundary o))
    (hc : c.fst=graphZ o) (hd : d.fst=graphSecond o)
    (hw : ∀ j,(w j).fst=0)
    (hz : ∀ i : Fin 64, ∑ j : Fin 448,
      OddJetCoefficient.evalRow c d i j false*dualMap (ofGraph o) (w j)=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (fun j => (w j).snd) i)=0 := by
  intro i
  have h := congrArg (dualSnd (R:=GraphBoundary o)) (hz i)
  rw [map_sum,map_zero] at h
  have hsum : (∑ j : Fin 448,dualSnd
      (OddJetCoefficient.evalRow c d i j false*dualMap (ofGraph o) (w j)))=
      ∑ j : Fin 448,ofGraph o (w j).snd*
        OddJetCoefficient.evalRow (graphZ o) (graphSecond o) i j false := by
    apply Finset.sum_congr rfl
    intro j _
    change (OddJetCoefficient.evalRow c d i j false*
      dualMap (ofGraph o) (w j)).snd=_
    rw [dual_mul_tangent _ _ (by change ofGraph o (w j).fst=0; rw [hw,map_zero])]
    have he := OddJetCoefficient.map_evalRow
      (dualFst (R:=GraphBoundary o)) c d i j false
    change (OddJetCoefficient.evalRow c d i j false).fst=
      OddJetCoefficient.evalRow c.fst d.fst i j false at he
    rw [he,hc,hd]
    change _*ofGraph o (w j).snd=_
    exact mul_comm _ _
  rw [boundary_eval,← hsum]
  exact h

/-- Same theorem for the actual packed physical odd coefficient jet,
using the original Agent28 derivative vector without reindexing. -/
theorem actual_boundary_rows_of_jet
    (c d : DualNumber (GraphBoundary o))
    (hc : c.fst=graphZ o) (hd : d.fst=graphSecond o)
    (hw : ∀ j,(Receiving.Agent32OddInterior.graphPacked
      (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o) j).fst=0)
    (hz : ∀ i : Fin 64, ∑ j : Fin 448,
      OddJetCoefficient.evalRow c d i j false*
        dualMap (ofGraph o) (Receiving.Agent32OddInterior.graphPacked
          (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o) j)=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 := by
  have h := boundary_rows_of_jet o _ c d hc hd hw hz
  rw [Receiving.Agent32OddInterior.graphPacked_snd] at h
  exact h
end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
