import Brent.Paper2.Nonlinear.DonorDivisionResidueQuotient
import Brent.Paper2.Nonlinear.DonorResolventSourceDegree
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization
import Brent.Paper2.Nonlinear.SourceGraphScalars

/-! The reduced even donor identity in the original physical coordinates.
Its residual is polynomial, including on every zero source divisor. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData EtaPolynomialFactorization
open DonorResolventSourcePolynomial DonorResolventSourceDegree
open DonorDivisionResidueQuotient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def residue (p : Base K) : M4 (K:=K) :=
  (p.A*p.w*cgDen p) • (quotient p 0*DonorPolynomial.P p 0)-
  (p.A*p.w*cgNum p) • (quotient p 0*DonorPolynomial.P p 1)-
  (p.A*(p.w+p.z)*cgDen p) • (quotient p 1*DonorPolynomial.P p 1)-
  reducedScale p • (etaDen p • DonorPolynomial.P p 1)

theorem etaDen_source (p : Base K) (s r : K) :
    etaDen (sourceAt p s r)=
      r*(p.T+1)*j5 p*denominatorPiece10 p+
      s*(p.A-p.T)*j12 p*denominatorPiece16 p+
      s*r^2*(p.A-p.T)*j13 p*denominatorPiece17 p+
      s^2*r*(p.T+1)*j6 p*denominatorPiece18 p :=
  etaDen_factorization (sourceAt p s r)

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
