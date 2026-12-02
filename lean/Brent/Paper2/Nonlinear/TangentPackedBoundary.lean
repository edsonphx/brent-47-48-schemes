import Brent.Paper2.Nonlinear.TangentPolynomialCertificate
import Brent.Paper2.Nonlinear.TangentSourceResiduals

/-! The two channels of the original packed odd remainder determine
both tangent root orders. This uses only its two linear coefficients,
the original determinant tangent, and exact numerator root transport. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentPackedBoundary

open PhysicalSource CubicBalance ActualNumerators ActualCrossReduction
open ActualCubic ActualDonorDivision ActualAffineInverse ActualOddRulingDegree
open TangentClosure
open PhysicalReference (refR rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem linear_zero_of_reduced (n q : CubicReduction.Coeff K) (a d : K)
    (hc : (CubicReduction.reduce n q).c=0)
    (hd : (CubicReduction.reduce n q).d=0)
    (hq : q.c*a+q.d*d=0) :
    a*n.c+d*n.d=0 := by
  change n.c-(n.ccd/q.ccd)*q.c=0 at hc
  change n.d-(n.ccd/q.ccd)*q.d=0 at hd
  linear_combination a*hc+d*hd+(n.ccd/q.ccd)*hq

theorem packed_linear_zero (b : GraphBase K) (v : Input K) (l m a d : K)
    (h : FinalRemainder.packed b v l m=0)
    (hq : (chartCoeff b l m).c*a+(chartCoeff b l m).d*d=0)
    (ch : Fin 2) :
    a*(FinalRemainder.unreduced b v l m ch 0 0).c+
      d*(FinalRemainder.unreduced b v l m ch 0 0).d=0 := by
  have h0 := congrFun h (OddJetCoefficients.column 0 ch 0 0 0)
  have h1 := congrFun h (OddJetCoefficients.column 0 ch 1 0 0)
  rw [FinalRemainder.packed_column] at h0 h1
  change (CubicReduction.reduce (FinalRemainder.unreduced b v l m ch 0 0)
    (chartCoeff b l m)).c=0 at h0
  change (CubicReduction.reduce (FinalRemainder.unreduced b v l m ch 0 0)
    (chartCoeff b l m)).d=0 at h1
  exact linear_zero_of_reduced _ _ a d h0 h1 hq

theorem unreduced_swap_linear (b : GraphBase K) (v : Input K) (l m : K)
    (hne : l≠m) :
    (FinalRemainder.unreduced b v m l 0 0 0).c=
        (FinalRemainder.unreduced b v l m 1 0 0).d ∧
      (FinalRemainder.unreduced b v m l 0 0 0).d=
        (FinalRemainder.unreduced b v l m 1 0 0).c := by
  have h := RightChartNumeratorTransport.rightOdd_swap
    (EtaArchive.actualSource b) v l m hne 0 0
  change FinalRemainder.unreduced b v l m 1 0 0=
    RightChartNumeratorTransport.swapCoeff
      (FinalRemainder.unreduced b v m l 0 0 0) at h
  exact ⟨(congrArg CubicReduction.Coeff.d h).symm,
    (congrArg CubicReduction.Coeff.c h).symm⟩

/-- Both tangent numerators follow from the same original packed
vector; the right channel supplies the opposite root order. -/
theorem certificates_zero_of_packed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (Lrow b 1).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (chartCoeff b l m).ccd≠0)
    (h : FinalRemainder.packed b v l m=0) :
    TangentIdentity.certificate b l m 0 0=0 ∧
      TangentIdentity.certificate b m l 0 0=0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have ht := physical_cubic_tangent o hR hO hd
    (ActualRulingRatio.cgDen_ne b o.graph) hq
  have h0 := packed_linear_zero b v l m
    (pg b l*ActualDonorCancellation.rulingD (rulingRatio b) m)
    (pg b m*ActualDonorCancellation.rulingD (rulingRatio b) l) h ht 0
  have h1 := packed_linear_zero b v l m
    (pg b l*ActualDonorCancellation.rulingD (rulingRatio b) m)
    (pg b m*ActualDonorCancellation.rulingD (rulingRatio b) l) h ht 1
  have hs := unreduced_swap_linear b v l m o.distinct
  constructor
  · rw [TangentIdentity.certificate_binding o hR hO href he]
    simpa only [h0,mul_zero]
  · rw [TangentIdentity.certificate_binding o.swapped hR hO href he,
      hs.1,hs.2]
    linear_combination (l-m)*h1

theorem cleared_zero_of_packed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (Lrow b 1).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (chartCoeff b l m).ccd≠0)
    (h : FinalRemainder.packed b v l m=0) :
    TangentPolynomialCertificate.clearedCertificate b l m 0 0=0 ∧
      TangentPolynomialCertificate.clearedCertificate b m l 0 0=0 := by
  have hc := certificates_zero_of_packed o hR hO href he hq h
  have hd := donorRefUnit b o.graph.physical o.donor
  have hcg := ActualRulingRatio.cgDen_ne b o.graph
  constructor
  · rw [TangentPolynomialCertificate.clearedCertificate_binding b o.graph.physical
      l m hd hcg o.r o.refL o.refR o.gramL o.shiftL o.shiftR,hc.1,mul_zero]
  · rw [TangentPolynomialCertificate.clearedCertificate_binding b o.graph.physical
      m l hd hcg o.r o.refR o.refL o.gramR o.shiftR o.shiftL,hc.2,mul_zero]

/-- A constant odd vector at one separated pair suffices to eliminate
both remaining source tangent scalars. No odd derivative is assumed. -/
theorem residuals_zero_of_packed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (Lrow b 1).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (chartCoeff b l m).ccd≠0)
    (w : Fin 4 → K)
    (hw : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) w))
    (h : FinalRemainder.packed b v l m=0) :
    TangentSourceResiduals.constantResidual b=0 ∧
      TangentSourceResiduals.linearResidual b=0 := by
  have hc := cleared_zero_of_packed o hR hO href he hq h
  have hp : rulingRatio b*ruling b (gauge b) 0=ruling b (gauge b) 1 :=
    div_mul_cancel₀ _ o.p0
  have hroot : l+m+rulingRatio b*l*m= -cg b.physical-b.A*rulingRatio b := by
    linear_combination o.sum+(rulingRatio b)*o.prod+v.u*hp
  exact TangentSourceResiduals.residuals_zero_of_two_orders b o.graph l m
    (donorRefUnit b o.graph.physical o.donor) href o.r he
    o.shiftL o.shiftR w hw hroot o.distinct hc.1 hc.2

end
end Brent.Paper2.Nonlinear.Receiving.TangentPackedBoundary
