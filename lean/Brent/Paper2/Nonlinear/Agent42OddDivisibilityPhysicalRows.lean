import Brent.Paper2.Nonlinear.Agent42OddDivisibilityRows
import Brent.Paper2.Nonlinear.Agent29FinalRemainder
import Brent.Paper2.Nonlinear.ActualOddRulingDegree

/-! Physical C195-I row transport. The cubic rows do not require
pure quadratic support of the chart determinant. The quadratic rows
keep that support as a separate, explicit obligation. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent42OddDivisibility
open PhysicalSource ActualNumerators ActualDonorCancellation
open ActualOddRulingDegree ActualCrossReduction ActualAffineInverse
open CubicBalance SourceAffineBinding
open PhysicalReference (refR rulingRatio)
open Agent29FinalRemainder
open Brent.Paper2.Nonlinear.Agent42OddDivisibility
open Agent30OddRankPolynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem source_f_binding {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    ∀ h : Fin 2, rulingF b (rulingRatio b) l h =
      e b (rulingRatio b) l • (Lfull b l*T b v l m h) := by
  intro h
  have roots := actual_ruling_roots b v l m o.p0 o.sum o.prod
  exact (rulingF_binding b o.graph v (rulingRatio b) l m h
    (donorRefUnit b o.graph.physical o.donor) href o.r he
    (S_factor (EtaArchive.actualSource b) v l m o.sum o.prod)
    o.shiftL o.shiftR o.distinct
    (actual_boundary_ratio b o.graph o.donor o.ruling o.p0) roots.1).symm

theorem source_cubic_ruling {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hf : ∃ C : M8 (K:=K), ∀ x, K3 b (rulingRatio b) x=qscalar b x • C) :
    (rulingD (rulingRatio b) l*pg b l) • (Lfull b l*cubicAxis b v l m)=
      (rulingD (rulingRatio b) m*pg b m) • (Lfull b m*cubicAxis b v m l) := by
  obtain ⟨hml,hmm,hql,hqm⟩ := actual_ruling_roots b v l m o.p0 o.sum o.prod
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  exact cubic_ruling b v (rulingRatio b) l m (v.u*Receiving.ruling b (gauge b) 0)
    o.distinct (rulingD_ne b _ l m hml o.mobius)
    (rulingD_ne b _ m l hmm o.mobius) hml hmm hql hqm hf
    (K3_binding b o.graph.physical v _ l m hd hc o.r o.refL o.gramL
      (source_f_binding o href he))
    (K3_binding b o.graph.physical v _ m l hd hc o.r o.refR o.gramR
      (source_f_binding o.swapped href he))

theorem source_quadratic_ruling {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hf : ∃ C : M8 (K:=K), ∀ x, K2 b (rulingRatio b) x=qscalar b x^2 • C) :
    pg b l • (Lfull b l*quadraticAxis b v l m)=
      pg b m • (Lfull b m*quadraticAxis b v m l) := by
  obtain ⟨hml,hmm,hql,hqm⟩ := actual_ruling_roots b v l m o.p0 o.sum o.prod
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  exact quadratic_ruling b v (rulingRatio b) l m (v.u*Receiving.ruling b (gauge b) 0)
    o.distinct (rulingD_ne b _ l m hml o.mobius)
    (rulingD_ne b _ m l hmm o.mobius) hml hmm hql hqm hf
    (K2_binding b o.graph.physical v _ l m hd hc o.r o.refL o.gramL
      (source_f_binding o href he))
    (K2_binding b o.graph.physical v _ m l hd hc o.r o.refR o.gramR
      (source_f_binding o.swapped href he))

theorem coefficient_cubic_left {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    coefficient b v l m 0 5=cubicAxis b v l m := by
  ext i j
  have hq := (cubic_coeffs o).1
  rw [cubicAxis_coeff]
  simp [coefficient,reduced,unreduced,inverseSlots,oddOddCoeff,
    CubicReduction.vector,CubicReduction.reduce,CubicReduction.subtractMultiple,hq]

theorem coefficient_cubic_right {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    coefficient b v l m 1 5=cubicAxis b v m l := by
  ext i j
  have hq := (cubic_coeffs o).2.1
  rw [← right_cubic_axis b v l m o.distinct i j]
  simp [coefficient,reduced,unreduced,inverseSlots,oddRightCoeff,
    CubicReduction.vector,CubicReduction.reduce,CubicReduction.subtractMultiple,hq]

theorem coefficient_quadratic_left (b : GraphBase K) (v : Input K) (l m : K)
    (hq : (ActualCubic.chartCoeff b l m).cc=0) :
    coefficient b v l m 0 2=quadraticAxis b v l m := by
  ext i j
  rw [quadraticAxis_coeff]
  simp [coefficient,reduced,unreduced,inverseSlots,oddOddCoeff,
    CubicReduction.vector,CubicReduction.reduce,CubicReduction.subtractMultiple,hq]

theorem coefficient_quadratic_right (b : GraphBase K) (v : Input K) (l m : K)
    (hne : l≠m) (hq : (ActualCubic.chartCoeff b l m).dd=0) :
    coefficient b v l m 1 4=quadraticAxis b v m l := by
  ext i j
  rw [← right_quadratic_axis b v l m hne i j]
  simp [coefficient,reduced,unreduced,inverseSlots,oddRightCoeff,
    CubicReduction.vector,CubicReduction.reduce,CubicReduction.subtractMultiple,hq]

theorem packed_block (b : GraphBase K) (v : Input K) (l m : K)
    (g ch : Fin 2) (k : Fin 7) :
    Agent32OddInterior.unpackBlock (packed b v l m) g ch k =
      block (coefficient b v l m ch k) g := by
  ext i j
  unfold Agent32OddInterior.unpackBlock
  have hc : Agent32OddInterior.column g ch k (Fin.ofNat 16 (4*i.val+j.val)) =
      Agent28OddJetCoefficients.column g ch k i j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp [Agent32OddInterior.column,Agent28OddJetCoefficients.column,Fin.val_ofNat] <;> omega
  rw [hc,packed_column]
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent42OddDivisibility
