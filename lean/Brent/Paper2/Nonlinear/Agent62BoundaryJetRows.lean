import Brent.Paper2.Nonlinear.Agent62BoundaryJetLift
import Brent.Paper2.Nonlinear.Agent44OddClosureEvaluation

/-! The boundary evaluation rows are differentiated in the actual
quadratic algebra. The chain-rule term from moving c,d is removed
only under the independently required constant-vector vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent62BoundaryJet
open scoped BigOperators
open Agent27RankGraph Agent31GraphRankLocal
open Agent51GraphBoundary Agent31GraphRankElimination
open Agent31GraphRankBoundary (d0 d1)
open Receiving.Agent32OddInterior (graphPacked graphPacked_snd)
open Agent31GraphRankPhysical (physicalBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def packed : Fin 448 → DualNumber (L o) :=
  graphPacked (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o)

theorem packed_tangent (j : Fin 448) : (packed o j).snd=oddDerivative o j :=
  congrFun (graphPacked_snd (physicalBase o) (Agent31GraphRankJet.p o)
    (graphRoot o) (graphOther o)) j

theorem boundary_row_value (i : Fin 64) (j : Fin 448) :
    AdjoinRoot.mk (boundaryQuadratic o) (boundaryRow o i j)=
      OddJetCoefficient.evalRow (graphZ o) (graphSecond o) i j false := by
  rw [boundaryRow,OddJetCoefficient.map_evalRow]
  simp [graphZ,graphSecond,ofGraph,AdjoinRoot.mk_C,AdjoinRoot.mk_X]

theorem boundary_numerator_value (i : Fin 64) :
    AdjoinRoot.mk (boundaryQuadratic o) (boundaryNumerator o (oddDerivative o) i)=
      ∑ j : Fin 448,ofGraph o (oddDerivative o j)*
        OddJetCoefficient.evalRow (graphZ o) (graphSecond o) i j false := by
  simp only [boundaryNumerator,map_sum,map_mul,AdjoinRoot.mk_C,
    boundary_row_value]
  rfl

def movingRow (c d : BJ o) (i : Fin 64) : BJ o :=
  ∑ j : Fin 448,liftCoeffs o (packed o j)*OddJetCoefficient.evalRow c d i j false

def tangentHom {A : Type*} [CommRing A] : DualNumber A →+ A where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl

theorem moving_row_derivative (c d : BJ o)
    (hc : c.fst=graphZ o) (hd : d.fst=graphSecond o)
    (h0 : ∀ j,(packed o j).fst=0) (i : Fin 64) :
    (movingRow o c d i).snd=
      AdjoinRoot.mk (boundaryQuadratic o) (boundaryNumerator o (oddDerivative o) i) := by
  rw [boundary_numerator_value]
  change tangentHom (movingRow o c d i)=_
  rw [movingRow,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hr := OddJetCoefficient.map_evalRow (valueHom (A:=BA o)) c d i j false
  change (OddJetCoefficient.evalRow c d i j false).fst=
    OddJetCoefficient.evalRow c.fst d.fst i j false at hr
  rw [hc,hd] at hr
  change (liftCoeffs o (packed o j)*OddJetCoefficient.evalRow c d i j false).snd=_
  simp [DualNumber.snd_mul,smul_eq_mul,liftCoeffs,dualMap,h0 j,packed_tangent,hr,
    mul_comm]

/-- This is precisely the finiteBoundary premise of
Agent31GraphRankElimination.actual_odd_derivative_zero.
The two full moving commutators must still supply movingRow=0. -/
theorem finite_boundary_derivative_rows (c d : BJ o)
    (hc : c.fst=graphZ o) (hd : d.fst=graphSecond o)
    (h0 : ∀ j,(packed o j).fst=0)
    (h : ∀ i : Fin 64,movingRow o c d i=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 := by
  intro i
  rw [← moving_row_derivative o c d hc hd h0 i,h i]
  rfl

end
end Brent.Paper2.Nonlinear.Agent62BoundaryJet
