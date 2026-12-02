import Brent.Paper2.Nonlinear.Agent38ComplementBindingGauge
import Brent.Paper2.Nonlinear.CrossCommonPivotSwap
import Brent.Paper2.Nonlinear.Agent37CubicIdentityClosure

/-! The actual C195-G common polynomial, evaluated at either
physical root, with the original common cubic pivot. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualMixedCubic ActualAffineInverse ActualDonorCancellation ActualCrossReduction ActualNumerators
open PhysicalReference (refB rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem blockF_unit (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (x : K) (hx : (shift (X b) x).det≠0) (g : Fin 2) :
    blockF b x g≠0 :=
  block_det_ne _ (shift_even b hd x) hx g

/-- Both the Omega unit and the C195-E coefficient identity follow
from the actual open chart and its proved determinant identities. -/
theorem actual_axis_archive_of_open {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    blockF b l g • blockAt
      (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k =
      archiveExpression (actualAxisData b h g k) l m := by
  have hO : (Om b.physical).det≠0 := by
    intro hz
    apply o.gramL
    rw [ActualAffineInverse.Lfull,Matrix.det_mul,hz,mul_zero]
  have hC195E := Agent37CubicIdentity.actual_cubic_identity o hR hO
  let d := actualAxisData b h g k
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hKe := fixedK_even b hd hR hO
  have hK := fixedK_unit b hd o.Qunit hR hO
  have hOe := omega_even b.physical
  have hf (x : K) : (shifted d x).det=blockF b x g := by
    change (block (X b) g+x • (1 : M4 (K:=K))).det=blockF b x g
    rw [← shifted_block] <;> rfl
  have hfr (x : K) : (shiftedR d x).det=blockF b x k := by
    change (block (X b) k+x • (1 : M4 (K:=K))).det=blockF b x k
    rw [← shifted_block] <;> rfl
  have hcommon (x : K) : blockF b x g=blockF b x k := by
    have hh := blockF_common b o.graph.physical hd hR hO x
    fin_cases g <;> fin_cases k <;> simp_all
  rw [actual_gauged_axis o h g k hR hO he hq hC195E,← hf l]
  apply gauge_to_archive
  · exact o.distinct
  · rw [hf]; exact blockF_unit b hd l o.shiftL g
  · rw [hfr]; exact blockF_unit b hd l o.shiftL k
  · rw [hf]; exact blockF_unit b hd m o.shiftR g
  · rw [hfr]; exact blockF_unit b hd m o.shiftR k
  · rw [hf,hfr]; exact hcommon l
  · rw [hf,hfr]; exact hcommon m
  · exact inv_right _ (block_det_ne _ hOe hO g)
  · exact inv_right _ (block_det_ne _ hKe hK g)
  · exact inv_left _ (block_det_ne _ hKe hK k)
  · exact actual_intertwiner o h g k
  · rw [hf]
    exact rho_refB b o.graph.physical l hd hc o.r hR hO o.refL o.gramL g
  · rw [hf l,hf m]
    exact actual_archive_subtraction_scalar o hR hO g

/-- Historical signature retained for existing consumers. -/
theorem actual_axis_archive {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hC195E : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c) :
    blockF b l g • blockAt
      (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k =
      archiveExpression (actualAxisData b h g k) l m :=
  actual_axis_archive_of_open o h g k hR he hq

def actualAxisFactor (b : GraphBase K) (x : K) (g : Fin 2) : K :=
  rulingD (rulingRatio b) x * blockF b x g

theorem actualAxisFactor_unit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (g : Fin 2) :
    actualAxisFactor b l g≠0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  exact mul_ne_zero
    (rulingD_ne b (rulingRatio b) l m
      (actual_ruling_roots b v l m o.p0 o.sum o.prod).1 o.mobius)
    (blockF_unit b hd l o.shiftL g)

/-- Exact polynomial evaluation of the actual axis. The C195-E
scalar relation and Omega unit are derived, not assumed. -/
theorem actualCommonPoly_eval_left_of_open {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      actualAxisFactor b l g • blockAt
        (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k := by
  have hO : (Om b.physical).det≠0 := by
    intro hz
    apply o.gramL
    rw [ActualAffineInverse.Lfull,Matrix.det_mul,hz,mul_zero]
  rw [actualCommonPoly_archive o hR hO h g k,
    ← actual_axis_archive_of_open o h g k hR he hq,
    smul_smul] <;> rfl

/-- Compatibility signature; both extra premises are discharged above. -/
theorem actualCommonPoly_eval_left {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hC195E : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      actualAxisFactor b l g • blockAt
        (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k :=
  actualCommonPoly_eval_left_of_open o h g k hR he hq

/-- The original right axis uses the SAME c²d pivot as the left
axis. The exact common-pivot comparison is required before applying
the opposite root evaluation. -/
theorem actualCommonPoly_eval_right_of_open {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=
      actualAxisFactor b m g • blockAt
        (Om b.physical*(rightMatrix b v l m h 1*fixedGauge b)) g k := by
  have hq' : (ActualCubic.chartCoeff b m l).ccd≠0 := by
    rw [CrossCommonPivotSwap.chartCoeff_swap o]
    exact CrossCommonPivotSwap.cdd_unit o hq
  rw [CrossCommonPivotSwap.right_axis_is_swapped_left o hq h]
  exact actualCommonPoly_eval_left_of_open o.swapped h g k hR he hq'

/-- Compatibility signature; the swapped C195-E identity is derived. -/
theorem actualCommonPoly_eval_right {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hC195E : (ActualCubic.chartCoeff b m l).cdd=
      refB b l*(ActualCubic.chartCoeff b m l).c) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=
      actualAxisFactor b m g • blockAt
        (Om b.physical*(rightMatrix b v l m h 1*fixedGauge b)) g k :=
  actualCommonPoly_eval_right_of_open o h g k hR he hq

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
