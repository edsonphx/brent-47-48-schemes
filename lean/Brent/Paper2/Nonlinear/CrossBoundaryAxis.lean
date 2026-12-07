import Brent.Paper2.Nonlinear.ActualCrossReduction
import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.RulingDegree

/-! C195-G: the pure-axis coefficients of the actual reduced cross
numerator. The subtraction uses the existing common c²d pivot.
No vanishing of the reduced coefficient is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossBoundary
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1)
open ActualDonorCancellation CubicBalance
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def axisT (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2) : M8 (K:=K) :=
  oddCoefficient (EtaArchive.actualSource b) v
    (mixLeft (EtaArchive.actualSource b) l m) h

def axisLinear (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2) : M8 (K:=K) :=
  CommutatorIdentities.cross (refR b m) (refJ1 b l) (R b.physical (oddIndex h))+
  CommutatorIdentities.cross (refR b m) (refJ0 b l) (axisT b v l m h)

def axisCubic (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2) : M8 (K:=K) :=
  CommutatorIdentities.cross (refU b m) (refJ1 b l) (axisT b v l m h)

theorem axisLinear_coeff (b : GraphBase K) (v : Input K) (l m : K)
    (h : Fin 2) (i j : Fin 8) :
    (crossCoeff (EtaArchive.actualSource b) v l m h i j).c =
      axisLinear b v l m h i j := by
  simp [crossCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
    evenAffine,inverseAffine,oddAffine,axisLinear,axisT,
    CommutatorIdentities.cross,Matrix.add_apply,Matrix.sub_apply] <;> ring

theorem axisCubic_coeff (b : GraphBase K) (v : Input K) (l m : K)
    (h : Fin 2) (i j : Fin 8) :
    (crossCoeff (EtaArchive.actualSource b) v l m h i j).ccd =
      axisCubic b v l m h i j := by
  simp [crossCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
    evenAffine,inverseAffine,oddAffine,axisCubic,axisT,
    CommutatorIdentities.cross,Matrix.add_apply,Matrix.sub_apply] <;> ring

/-- Exact pure-axis residual before any root-variable degree argument. -/
theorem left_axis (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2) :
    leftMatrix b v l m h 0 =
      axisLinear b v l m h -
      ((chartCoeff b l m).c/(chartCoeff b l m).ccd) • axisCubic b v l m h := by
  ext i j
  change (CubicReduction.reduce (crossCoeff (EtaArchive.actualSource b) v l m h i j)
    (chartCoeff b l m)).c = _
  simp only [CubicReduction.reduce,CubicReduction.subtractMultiple,
    axisLinear_coeff,axisCubic_coeff,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The swapped chart still subtracts the original c²d pivot. The
coefficient corresponding to that pivot after swapping is c d². -/
theorem right_axis (b : GraphBase K) (v : Input K) (l m : K)
    (hne : l≠m) (h : Fin 2) :
    rightMatrix b v l m h 1 =
      axisLinear b v m l h -
      fun i j => ((crossCoeff (EtaArchive.actualSource b) v m l h i j).cdd /
        (chartCoeff b l m).ccd)*(chartCoeff b l m).d := by
  ext i j
  change (CubicReduction.reduce (RightChartNumeratorTransport.rightCross (EtaArchive.actualSource b) v l m h i j)
    (chartCoeff b l m)).d = _
  rw [RightChartNumeratorTransport.rightCross_swap _ _ _ _ hne]
  simp [CubicReduction.reduce,CubicReduction.subtractMultiple,RightChartNumeratorTransport.swapCoeff,
    axisLinear_coeff,Matrix.sub_apply]

theorem left_axis_clear (b : GraphBase K) (v : Input K) (l m : K)
    (h : Fin 2) (hq : (chartCoeff b l m).ccd≠0) :
    (chartCoeff b l m).ccd • leftMatrix b v l m h 0 =
      (chartCoeff b l m).ccd • axisLinear b v l m h -
      (chartCoeff b l m).c • axisCubic b v l m h := by
  rw [left_axis,smul_sub,smul_smul]
  have hs : (chartCoeff b l m).ccd *
      ((chartCoeff b l m).c/(chartCoeff b l m).ccd) =
      (chartCoeff b l m).c := by field_simp [hq]
  rw [hs]

/-- Reuse the actual donor pole cancellation, including all four
mixing slots. This is a binding of axisT, not a fitted coefficient. -/
theorem axisT_clear {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    (rulingN b (PhysicalReference.rulingRatio b) l-
      l*rulingD (PhysicalReference.rulingRatio b) l) •
      (ActualAffineInverse.Lfull b l*axisT b v l m h) =
      rulingF b (PhysicalReference.rulingRatio b) l h := by
  exact rulingF_binding b o.graph v _ l m h
    (CubicBalance.donorRefUnit b o.graph.physical o.donor)
    href o.r he (S_factor (EtaArchive.actualSource b) v l m o.sum o.prod)
    o.shiftL o.shiftR o.distinct
    (actual_boundary_ratio b o.graph o.donor o.ruling o.p0)
    (actual_ruling_roots b v l m o.p0 o.sum o.prod).1

end
end Brent.Paper2.Nonlinear.Receiving.CrossBoundary
