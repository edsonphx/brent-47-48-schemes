import Brent.Paper2.Nonlinear.TangentPolynomialData

/-! The original quadratic Gram coefficients and their Pfaffian
adjugate expansion, before the marked-field specialization. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentBezoutCertificate

open PhysicalSource SourceAffineBinding ActualDonorDivision
open ActualDonorCancellation ActualAffineInverse ActualOddRulingDegree
open PhysicalReference (refR)
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def gramZero (b : GraphBase F) : M8 (K:=F) :=
  Lrow b 0*R b.physical 0

def gramLinear (b : GraphBase F) : M8 (K:=F) :=
  Lrow b 0*R b.physical 1+Lrow b 1*R b.physical 0

def gramQuadratic (b : GraphBase F) : M8 (K:=F) :=
  Lrow b 1*R b.physical 1

theorem gram_expansion (b : GraphBase F) (x : F) :
    Gfull b x=gramZero b+x • gramLinear b+x^2 • gramQuadratic b := by
  change Lfull b x*refR b x=_
  rw [Lfull_affine,refR,cache_eq]
  simp only [gramZero,gramLinear,gramQuadratic,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

theorem adjugate_expansion (b : GraphBase F) (x : F) :
    padj (Gfull b x)=padj (gramZero b)+
      x • padj (gramLinear b)+x^2 • padj (gramQuadratic b) := by
  rw [gram_expansion,padj_linear,padj_linear]

end
end Brent.Paper2.Nonlinear.Receiving.TangentBezoutCertificate
