import Brent.Paper2.Nonlinear.EtaNumeratorPolynomials
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization
import Mathlib.Tactic.FinCases

/-! Source-flip covariance of the original eta denominator and numerator.
The four graph coefficients stay opaque throughout the parity calculation. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceEtaParity

open PhysicalSource EtaDivisionData DonorDivisionPolynomial
open EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem etaDen_flip (p : Base K) : etaDen (flip p) = -etaDen p := by
  rw [etaDen_factorization, etaDen_factorization]
  change
    (-p.r)*(p.T+1)*j5 p*denominatorPiece10 p +
      (-p.s)*(p.A-p.T)*j12 p*denominatorPiece16 p +
      (-p.s)*(-p.r)^2*(p.A-p.T)*j13 p*denominatorPiece17 p +
      (-p.s)^2*(-p.r)*(p.T+1)*j6 p*denominatorPiece18 p =
    -(p.r*(p.T+1)*j5 p*denominatorPiece10 p +
      p.s*(p.A-p.T)*j12 p*denominatorPiece16 p +
      p.s*p.r^2*(p.A-p.T)*j13 p*denominatorPiece17 p +
      p.s^2*p.r*(p.T+1)*j6 p*denominatorPiece18 p)
  ring

theorem etaNumer_flip (p : Base K) : etaNumer (flip p) = -etaNumer p := by
  have h10 : f10P (flip p) = f10P p := rfl
  have h16 : f16P (flip p) = f16P p := rfl
  have h17 : f17P (flip p) = f17P p := rfl
  have h18 : f18P (flip p) = f18P p := rfl
  dsimp only [etaNumer]
  simp only [h10, h16, h17, h18]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PhysicalSource.flip, Matrix.neg_apply] <;> ring

end Brent.Paper2.Nonlinear.Receiving.SourceEtaParity
