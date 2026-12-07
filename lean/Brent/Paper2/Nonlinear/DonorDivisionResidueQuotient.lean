import Brent.Paper2.Nonlinear.DonorDivisionResidueData
import Brent.Paper2.Nonlinear.DonorResolventSourcePolynomial

/-! A polynomial quotient of the original donor-division residue.
The factor r is multiplied back, including at r=0; no source or graph
coordinate is assumed to be a unit. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionResidueQuotient
open PhysicalSource DonorDivisionWords DonorDivisionPolynomial
open DonorDivisionBoundary DonorResolventSourcePolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def reducedScale (p : Base K) : K :=
  4*p.A^2*p.T*p.z*(p.z+2)*p.w*(p.w+p.z)*G p

def residueQuotient (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  (p.A*p.w) • (quotient p 0*mix p (oddAN p) h)+
  (p.w+p.z) • (quotient p 1*mix p (cNumer p) h)+
  reducedScale p • mix p (etaNumer p) h

theorem scale_factor (p : Base K) : scale p=p.r*reducedScale p := by
  unfold scale reducedScale
  ring

theorem residue_factor (p : Base K) (h : Fin 2) :
    residue p h=p.r • residueQuotient p h := by
  have h0 := product_factor p 0
  have h1 := product_factor p 1
  change JRed p*L0Red p=p.r • quotient p 0 at h0
  change JRed p*L1Red p=p.r • quotient p 1 at h1
  rw [residue,h0,h1,scale_factor]
  simp only [residueQuotient,Matrix.smul_mul,smul_add,smul_smul]
  module

theorem residue_zero_of_quotient (p : Base K) (h : Fin 2)
    (hq : residueQuotient p h=0) : residue p h=0 := by
  rw [residue_factor,hq,smul_zero]

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionResidueQuotient
