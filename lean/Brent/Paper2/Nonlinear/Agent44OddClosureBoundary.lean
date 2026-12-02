import Brent.Paper2.Nonlinear.Agent44OddClosureEvaluation
import Brent.Paper2.Nonlinear.Agent30OddRankCentralizer

/-! The physical receiving cubic on the actual finite-boundary line
is precisely a scalar multiple of the monic boundary quadratic.
This is an exact polynomial identity over the characteristic-zero
generic field, not an inference from modular points. -/
namespace Brent.Paper2.Nonlinear.Agent44OddClosure
open scoped BigOperators
open Receiving PhysicalSource CubicBalance ActualCubic ActualNumerators
open Receiving.ActualCrossReduction Receiving.ActualCrossQuotient
open Receiving.Agent29FinalBoundary
open Receiving.Agent29FinalBoundaryTransfer
open Agent30OddRankSource (K base firstRoot secondRoot ctx)
open Agent30OddRankActual (physical aLeft aRight boundaryS boundaryT)
open Agent30OddRankBoundary (GenericBoundary genericQuadratic)
open Agent30OddRankCentralizer (secondGeneric)
open Agent30OddRankElimination (boundaryNumerator boundaryRow)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

def boundaryCubic : Polynomial K :=
  CubicReduction.eval (CubicReduction.mapCoeff Polynomial.C
    (chartCoeff base firstRoot secondRoot)) Polynomial.X
    (Polynomial.C physical.d0+Polynomial.C physical.d1*Polynomial.X)

theorem boundary_q2_ne : q2 (actualValue base firstRoot secondRoot)≠0 :=
  ne_of_at (ctx ())
    (coefficients_regular (ctx ()) (Agent30OddRankInterfaces.referenceAt ())).2.2
    witness_q2_nonzero

theorem boundaryCubic_eval (x : K) :
    boundaryCubic.eval x=actualValue base firstRoot secondRoot x := by
  let v := Agent34PhysicalUnits.orderedInput 0 0
  let s := EtaArchive.actualSource base
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  let y := partner aLeft aRight x
  have he := chart_expansion s v firstRoot secondRoot x y
    o.graph.physical o.donor o.intertwiner
    (S_factor s v firstRoot secondRoot o.sum o.prod)
    o.shiftL o.shiftR o.gramL o.gramR
  change detDiff (chart base firstRoot secondRoot x y)=
    CubicReduction.eval (chartCoeff base firstRoot secondRoot) x y at he
  have hv : actualValue base firstRoot secondRoot x=
      detDiff (chart base firstRoot secondRoot x y) := rfl
  have hy : physical.d0+physical.d1*x=y :=
    (partner_affine aLeft aRight x).symm
  rw [hv,he]
  simp [boundaryCubic,CubicReduction.eval,CubicReduction.mapCoeff,hy]

/-- Exact normalized boundary relation. Polynomial extensionality
is used over ALL elements of the infinite characteristic-zero field;
the only finite evaluations are those in the already proved
degree-two interpolation identity. -/
theorem boundaryCubic_factor :
    boundaryCubic=Polynomial.C (q2 (actualValue base firstRoot secondRoot)/2)*
      genericQuadratic := by
  apply Polynomial.funext
  intro x
  rw [boundaryCubic_eval]
  have h := actual_interpolation (Agent34PhysicalUnits.actual_openChart 0 0) x
  simp [genericQuadratic,BoundaryQuadraticRankTransfer.quad,boundaryS,boundaryT]
  field_simp [boundary_q2_ne]
  linear_combination q2 (actualValue base firstRoot secondRoot)*h

def boundaryOf : K →+* GenericBoundary := AdjoinRoot.of genericQuadratic
def boundaryX : GenericBoundary := AdjoinRoot.root genericQuadratic

/-- The actual receiving cubic vanishes in the entire quadratic
algebra, without a field structure or any choice of one residue. -/
theorem boundary_cubic_zero :
    CubicReduction.eval (CubicReduction.mapCoeff boundaryOf
      (chartCoeff base firstRoot secondRoot)) boundaryX secondGeneric=0 := by
  have h := congrArg (AdjoinRoot.mk genericQuadratic) boundaryCubic_factor
  have hq : AdjoinRoot.mk genericQuadratic genericQuadratic=0 :=
    (Agent30OddRankBoundary.generic_zero_iff _).2 dvd_rfl
  rw [map_mul,hq,mul_zero] at h
  simpa [boundaryCubic,CubicReduction.eval,CubicReduction.mapCoeff,
    boundaryOf,boundaryX,secondGeneric,AdjoinRoot.mk_C,AdjoinRoot.mk_X] using h

theorem boundary_eval_binding (i : Fin 64) (j : Fin 448) :
    AdjoinRoot.mk genericQuadratic (boundaryRow i j)=
      OddJetCoefficient.evalRow boundaryX secondGeneric i j false := by
  rw [boundaryRow,OddJetCoefficient.map_evalRow]
  simp [boundaryX,secondGeneric,AdjoinRoot.mk_C,AdjoinRoot.mk_X]

/-- Identify the finite-boundary operator's row numerator with
the corresponding entry of the actual seven-coefficient physical
numerator in the true quadratic algebra. -/
theorem boundary_row_binding (g ch : Fin 2) (e : Fin 16) :
    AdjoinRoot.mk genericQuadratic (boundaryNumerator vector (evalIndex g ch e))=
      Receiving.Agent29FinalRemainder.liftSeven boundaryOf base
        (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot ch
        boundaryX secondGeneric
        (Receiving.Agent28OddJetCoefficients.physIndex g (Fin.ofNat 4 (e.val/4)))
        (Receiving.Agent28OddJetCoefficients.physIndex g (Fin.ofNat 4 e.val)) := by
  simp only [boundaryNumerator,map_sum,map_mul,AdjoinRoot.mk_C,boundary_eval_binding]
  change (∑ j : Fin 448,boundaryOf (vector j)*
    OddJetCoefficient.evalRow boundaryX secondGeneric (evalIndex g ch e) j false)=_
  rw [eval_contraction]
  simp [selectedMon,vector_entry,Receiving.Agent29FinalRemainder.liftSeven,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm]

theorem boundary_physical_binding (g ch : Fin 2) (e : Fin 16) :
    AdjoinRoot.mk genericQuadratic (boundaryNumerator vector (evalIndex g ch e))=
      CommutatorIdentities.odd
        (liftAffine boundaryOf
          (oddAffine (EtaArchive.actualSource base) (Agent34PhysicalUnits.orderedInput 0 0)
            firstRoot secondRoot 0) boundaryX secondGeneric)
        (liftAffine boundaryOf
          (oddAffine (EtaArchive.actualSource base) (Agent34PhysicalUnits.orderedInput 0 0)
            firstRoot secondRoot 1) boundaryX secondGeneric)
        (liftAffine boundaryOf
          (Receiving.Agent29FinalRemainder.inverseSlots base firstRoot secondRoot ch)
          boundaryX secondGeneric)
        (Receiving.Agent28OddJetCoefficients.physIndex g (Fin.ofNat 4 (e.val/4)))
        (Receiving.Agent28OddJetCoefficients.physIndex g (Fin.ofNat 4 e.val)) := by
  rw [boundary_row_binding,← Receiving.Agent29FinalRemainder.physical_lift
    boundaryOf (Agent34PhysicalUnits.actual_openChart 0 0)
    Agent34PhysicalUnits.actual_ccd_nonzero (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0) ch boundaryX secondGeneric boundary_cubic_zero]

end
end Brent.Paper2.Nonlinear.Agent44OddClosure
