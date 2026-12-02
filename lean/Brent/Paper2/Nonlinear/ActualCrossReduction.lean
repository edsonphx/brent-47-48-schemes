import Brent.Paper2.Nonlinear.PhysicalEtaUnits
import Brent.Paper2.Nonlinear.PhysicalResolventUnits
import Brent.Paper2.Nonlinear.PhysicalReferenceUnits
import Brent.Paper2.Nonlinear.RulingMatrixUnits
import Brent.Paper2.Nonlinear.DonorIntertwinerUnits
import Brent.Paper2.Nonlinear.CrossQuadraticEvaluation
import Brent.Paper2.Nonlinear.ActualCubicClosure
import Brent.Paper2.Nonlinear.PhysicalCrossRatio
import Brent.Paper2.Nonlinear.RightChartNumeratorTransport
import Brent.Paper2.Nonlinear.CrossProjectorBinding

/-! Actual five-term cross remainders, in the same coordinate order
as the archived 160-column operator. In both charts the subtracted
multiple is of the SAME cubic, with pivot c²d. In particular the
right-chart residual is not silently reduced using a swapped pivot. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualDonorCancellation ActualMixedCubic ActualCubicClosure
open PhysicalReference (refR refU refJ0 refJ1 rulingRatio)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

structure OpenChart (b : GraphBase K) (v : Input K) (l m : K) : Prop where
  graph : GraphReflection.GraphOpen b
  intertwiner : (blockAt (CubicBalance.intertwiner b) 0 1).det≠0
  p0 : Receiving.ruling b (gauge b) 0≠0
  fixed : (fixedPencil b (rulingRatio b)).det≠0
  distinct : l≠m
  sum : l+m= -cg b.physical-v.u*Receiving.ruling b (gauge b) 1
  prod : l*m=v.u*Receiving.ruling b (gauge b) 0-b.A
  gramL : (ActualAffineInverse.Lfull b l).det≠0
  gramR : (ActualAffineInverse.Lfull b m).det≠0

/-- The existing intertwiner-block unit forces the original donor
reference determinant to be nonzero. -/
theorem OpenChart.donor {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : DonorAlgebra.delta b.physical≠0 :=
  DonorIntertwinerUnits.delta_nonzero b o.graph.physical o.intertwiner

/-- The defining ruling matrix is a unit on the original graph open. -/
theorem OpenChart.ruling {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (ActualRulingRatio.rulingMatrix b).det≠0 :=
  RulingMatrixUnits.determinant_nonzero b o.graph

/-- The actual boundary relation and its nonzero norm supply Ec. -/
theorem OpenChart.ec {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : Ec b≠0 :=
  (GraphMixingObstruction.actual_scalar_units b o.graph o.donor o.ruling o.p0).1

/-- The same exact norm supplies the original Mobius discriminant. -/
theorem OpenChart.mobius {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0 :=
  (GraphMixingObstruction.actual_scalar_units b o.graph o.donor o.ruling o.p0).2

/-- The existing ruling and its quadratic norm already force the actual
resolvent unit. No weighted-reference determinant is used in this deduction. -/
theorem OpenChart.Qunit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (Q b).det≠0 :=
  PhysicalResolventUnits.resolvent_nonzero b o.graph.physical o.donor
    o.intertwiner o.ruling o.p0 o.mobius

/-- The nonzero ruling pivot forces the unchanged archived eta denominator
to be a unit through the two actual donor determinant remainders. -/
theorem OpenChart.etaDen {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : EtaDivisionData.etaDen b.physical≠0 :=
  PhysicalEtaUnits.etaDen_nonzero b o.graph.physical o.donor
    (ActualRulingRatio.cgDen_ne b o.graph) o.p0

/-- The weighted reference already supplies its matrix unit. -/
theorem OpenChart.refL {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (refR b l).det≠0 :=
  PhysicalReference.reference_nonzero_of_gram b l o.gramL

theorem OpenChart.refR {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (PhysicalReference.refR b m).det≠0 :=
  PhysicalReference.reference_nonzero_of_gram b m o.gramR

/-- The reference factorization derives both shifted-pencil units. -/
theorem OpenChart.shiftL {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (shift (X b) l).det≠0 :=
  PhysicalReference.shift_nonzero_of_reference b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor) l o.gramL

theorem OpenChart.shiftR {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (shift (X b) m).det≠0 :=
  PhysicalReference.shift_nonzero_of_reference b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor) m o.gramR

theorem OpenChart.omega {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (Om b.physical).det≠0 :=
  PhysicalReference.omega_nonzero_of_gram b l o.gramL

/-- The regular weighted reference excludes the zero source coordinate. -/
theorem OpenChart.r {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : b.r≠0 :=
  PhysicalReference.r_nonzero_of_reference b l o.gramL

/-- The fixed receiver unit follows from the same reference factorization. -/
theorem OpenChart.receiver {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : (R b.physical 1).det≠0 :=
  PhysicalReference.receiver_one_nonzero_of_reference b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor) l o.gramL

theorem OpenChart.swapped {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : OpenChart b v m l := by
  exact ⟨o.graph,o.intertwiner,o.p0,
    o.fixed,o.distinct.symm,by simpa [add_comm] using o.sum,
    by simpa [mul_comm] using o.prod,o.gramR,o.gramL⟩

theorem cubic_coeffs {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    let s := EtaArchive.actualSource b
    let q := chartCoeff b l m
    q.ccc=0 ∧ q.ddd=0 ∧
      q.ccd*mixRight s l m 0=q.cdd*mixLeft s l m 0 :=
  actual_cubic_coefficients_of_reference b v o.graph o.donor
    o.ruling o.p0 o.ec o.r o.fixed o.mobius l m o.distinct o.sum o.prod
    o.shiftL o.shiftR o.refL o.refR o.gramL o.gramR

theorem mix_nonzero {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    mixLeft (EtaArchive.actualSource b) l m 0≠0 ∧
    mixRight (EtaArchive.actualSource b) l m 0≠0 := by
  obtain ⟨h1,h2⟩ := GraphMixingObstruction.actual_mix_units_iff b v l m o.graph
    o.donor o.ruling o.p0 o.sum o.prod o.distinct o.mobius
  exact ⟨h1.mpr o.ec,h2.mpr o.ec⟩

theorem cross_ratio {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let n := crossCoeff s v l m h i j
    n.ccd*mixRight s l m 0=n.cdd*mixLeft s l m 0 := by
  dsimp only
  let s := EtaArchive.actualSource b
  have hS := S_factor s v l m o.sum o.prod
  have hSu := S_unit s v l m hS o.shiftL o.shiftR
  obtain ⟨ha,hb⟩ := mix_nonzero o
  exact PhysicalCrossRatio.mixed_ratio s v o.graph.physical o.donor hSu l m h
    (donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL o.gramR
    o.shiftL o.shiftR ha hb i j

theorem right_ratio {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let n := RightChartNumeratorTransport.rightCross s v l m h i j
    n.ccd*mixRight s l m 0=n.cdd*mixLeft s l m 0 := by
  dsimp only
  let s := EtaArchive.actualSource b
  have ht := cross_ratio o.swapped h i j
  change (crossCoeff s v m l h i j).ccd*mixRight s m l 0=
    (crossCoeff s v m l h i j).cdd*mixLeft s m l 0 at ht
  have h1 := mix_swap s l m o.distinct
  have h2 := mix_swap s m l o.distinct.symm
  rw [← h2, h1] at ht
  rw [RightChartNumeratorTransport.rightCross_swap s v l m o.distinct h i j]
  exact ht.symm

def leftReduced (b : GraphBase K) (v : Input K) (l m : K)
    (h : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  CubicReduction.reduce (crossCoeff (EtaArchive.actualSource b) v l m h i j)
    (chartCoeff b l m)

def rightReduced (b : GraphBase K) (v : Input K) (l m : K)
    (h : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  CubicReduction.reduce (RightChartNumeratorTransport.rightCross (EtaArchive.actualSource b) v l m h i j)
    (chartCoeff b l m)

def Five (n : CubicReduction.Coeff K) : Prop :=
  n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0

theorem left_five {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (h : Fin 2) (i j : Fin 8) : Five (leftReduced b v l m h i j) := by
  obtain ⟨hc,hd,hm⟩ := cubic_coeffs o
  obtain ⟨hn0,hn1⟩ := OddBoundaryLeadingCross.cross_pure (EtaArchive.actualSource b) v l m h i j
  exact FiniteBoundaryCrossReduction.five_reduced _ _ _ _ (mix_nonzero o).1 hq hn0 hn1 hc hd
    (cross_ratio o h i j) hm

theorem right_five {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (h : Fin 2) (i j : Fin 8) : Five (rightReduced b v l m h i j) := by
  obtain ⟨hc,hd,hm⟩ := cubic_coeffs o
  obtain ⟨hn0,hn1⟩ := RightChartNumeratorTransport.rightCross_pure (EtaArchive.actualSource b) v l m h i j
  exact FiniteBoundaryCrossReduction.five_reduced _ _ _ _ (mix_nonzero o).1 hq hn0 hn1 hc hd
    (right_ratio o h i j) hm

def fiveVector (n : CubicReduction.Coeff K) : Fin 5 → K :=
  ![n.c,n.d,n.cc,n.cd,n.dd]

theorem five_eval (n : CubicReduction.Coeff K) (hn : Five n) (c d : K) :
    CubicReduction.eval n c d=
      ∑ k : Fin 5, CrossCoefficient.mon c d k*fiveVector n k := by
  obtain ⟨h0,h1,h2,h3⟩ := hn
  simp [CubicReduction.eval,fiveVector,CrossCoefficient.mon,
    Fin.sum_univ_succ,h0,h1,h2,h3] <;> ring

def leftMatrix (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2)
    (k : Fin 5) : M8 (K:=K) :=
  fun i j => fiveVector (leftReduced b v l m h i j) k

def rightMatrix (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2)
    (k : Fin 5) : M8 (K:=K) :=
  fun i j => fiveVector (rightReduced b v l m h i j) k

theorem affine_even_left (b : GraphBase K) (l c d : K) :
    affine (evenAffine b l false) c d=refR b l+c • refU b l := by
  simp [affine,evenAffine]

theorem affine_even_right (b : GraphBase K) (m c d : K) :
    affine (evenAffine b m true) c d=refR b m+d • refU b m := by
  simp [affine,evenAffine]

theorem affine_inv_left (b : GraphBase K) (l c d : K) :
    affine (inverseAffine b l false) c d=refJ0 b l+c • refJ1 b l := by
  simp [affine,inverseAffine]

theorem affine_inv_right (b : GraphBase K) (m c d : K) :
    affine (inverseAffine b m true) c d=refJ0 b m+d • refJ1 b m := by
  simp [affine,inverseAffine]

theorem left_eval {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) (c d : K) (hz : CubicReduction.eval (chartCoeff b l m) c d=0) :
    CommutatorIdentities.cross (refR b m+d • refU b m)
      (refJ0 b l+c • refJ1 b l)
      (affine (oddAffine (EtaArchive.actualSource b) v l m h) c d)=
      evalFive (leftMatrix b v l m h) c d := by
  rw [← affine_even_right b m c d,← affine_inv_left b l c d]
  ext i j
  rw [actual_cross_expansion _ v l m c d o.graph.physical o.donor hR hO o.refL h i j,
    CubicReduction.eval_reduce _ _ c d hz]
  change CubicReduction.eval (leftReduced b v l m h i j) c d=_
  rw [five_eval _ (left_five o hq h i j)]
  simp [evalFive,leftMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem right_eval {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) (c d : K) (hz : CubicReduction.eval (chartCoeff b l m) c d=0) :
    CommutatorIdentities.cross (refR b l+c • refU b l)
      (refJ0 b m+d • refJ1 b m)
      (affine (oddAffine (EtaArchive.actualSource b) v l m h) c d)=
      evalFive (rightMatrix b v l m h) c d := by
  rw [← affine_even_left b l c d,← affine_inv_right b m c d]
  ext i j
  have h0 := SourceReceiverBaseline.constant_cross b o.graph.physical
    o.donor hR hO m l o.refR (oddIndex h)
  rw [comm_expand _ _ _ c d h0 i j]
  change CubicReduction.eval (RightChartNumeratorTransport.rightCross _ v l m h i j) c d=_
  rw [CubicReduction.eval_reduce _ _ c d hz]
  change CubicReduction.eval (rightReduced b v l m h i j) c d=_
  rw [five_eval _ (right_five o hq h i j)]
  simp [evalFive,rightMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

end Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
