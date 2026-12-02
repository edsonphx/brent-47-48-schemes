import Brent.Paper2.Nonlinear.SourceAlternatingWeighted
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization

/-! The original weighted alternating scale is the archived eta denominator
times its explicit source and graph factors, including at singular values. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
open Receiving.EtaDivisionData Receiving.EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem eta_coefficient (b : Base K) :
    cgDen b*sumCoefficient b-cgNum b*squareCoefficient b+
      sourceFactor b*graphScalar b = etaDen b := by
  rw [etaDen_factorization]
  simp only [sumCoefficient, squareCoefficient, sourceFactor,
    graphScalar, cgNum, cgDen, PhysicalSource.L,
    denominatorPiece10, denominatorPiece16, denominatorPiece17,
    denominatorPiece18, commonQuadratic, j5, j6, j12, j13, k]
  ring

theorem polynomialScale_eta (b : Base K) :
    polynomialScale b =
      b.A*sourceFactor b*pairingScalar b*etaDen b := by
  unfold polynomialScale
  rw [eta_coefficient]

theorem zNumer_eta (b : Base K) :
    zNumer b=(b.A*sourceFactor b*pairingScalar b*etaDen b) • tiny b := by
  rw [zNumer_polynomial_factor,polynomialScale_eta]

end Brent.Paper2.Nonlinear.SourceAlternating
