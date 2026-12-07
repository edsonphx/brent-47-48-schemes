import Brent.Paper2.Nonlinear.EtaPolynomialData
import Mathlib.Tactic.Ring

/-! Compact exact formulas for the original eta coefficient lists.
The denominator is cubic in the frame parameters and its four
coefficients are quadratic in the physical parameter `w`.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Brent.Paper2.Nonlinear.Receiving.EtaPolynomialFactorization
open PhysicalSource EtaDivisionData
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def j5 (p : Base K) : K := (p.A-p.T)*p.z-2*p.T
def j6 (p : Base K) : K := (p.A-p.T)*p.z+2*p.A
def j12 (p : Base K) : K := (p.T+1)*p.z+2
def j13 (p : Base K) : K := (p.T+1)*p.z+2*p.T

def commonQuadratic (p : Base K) : K :=
  (p.A+1)*(p.A+p.T^2)*p.w^2*(p.z+2)

def denominatorPiece10 (p : Base K) : K :=
  commonQuadratic p + 2*(p.z+1)*(p.A-p.T)*j6 p*p.w + p.z*(j6 p)^2

def denominatorPiece16 (p : Base K) : K :=
  commonQuadratic p + 2*(j5 p*j6 p-p.A*(p.T-1)*j13 p)*p.w + p.z*j5 p*j6 p

def denominatorPiece17 (p : Base K) : K :=
  commonQuadratic p + 2*(j5 p*j6 p+p.A*(p.T-1)*j12 p)*p.w + p.z*j5 p*j6 p

def denominatorPiece18 (p : Base K) : K :=
  commonQuadratic p + 2*(p.z+1)*(p.A-p.T)*j5 p*p.w + p.z*(j5 p)^2

theorem f10_factorization (p : Base K) :
    f10P p = (p.z+1)^2*denominatorPiece10 p -
      p.A*p.w^2*(p.z+2)*j12 p*j13 p := by
  simp [f10P, f10Terms, value, Fin.prod_univ_succ,
    denominatorPiece10, commonQuadratic, j6, j12, j13]
  ring

theorem f16_factorization (p : Base K) :
    f16P p = (p.z+1)^2*denominatorPiece16 p -
      p.A*p.w^2*(p.z+2)*(j13 p)^2 := by
  simp [f16P, f16Terms, value, Fin.prod_univ_succ,
    denominatorPiece16, commonQuadratic, j5, j6, j13]
  ring

theorem f17_factorization (p : Base K) :
    f17P p = (p.z+1)^2*denominatorPiece17 p -
      p.A*p.w^2*(p.z+2)*(j12 p)^2 := by
  simp [f17P, f17Terms, value, Fin.prod_univ_succ,
    denominatorPiece17, commonQuadratic, j5, j6, j12]
  ring

theorem f18_factorization (p : Base K) :
    f18P p = (p.z+1)^2*denominatorPiece18 p -
      p.A*p.w^2*(p.z+2)*j12 p*j13 p := by
  simp [f18P, f18Terms, value, Fin.prod_univ_succ,
    denominatorPiece18, commonQuadratic, j5, j12, j13]
  ring

/-- The original archived denominator in four compact frame terms. -/
theorem etaDen_factorization (p : Base K) :
    etaDen p = p.r*(p.T+1)*j5 p*denominatorPiece10 p +
      p.s*(p.A-p.T)*j12 p*denominatorPiece16 p +
      p.s*p.r^2*(p.A-p.T)*j13 p*denominatorPiece17 p +
      p.s^2*p.r*(p.T+1)*j6 p*denominatorPiece18 p := by
  simp [etaDen, denomDataP, denomDataTerms, value, Fin.prod_univ_succ,
    denominatorPiece10, denominatorPiece16, denominatorPiece17, denominatorPiece18,
    commonQuadratic, j5, j6, j12, j13]
  ring

end Brent.Paper2.Nonlinear.Receiving.EtaPolynomialFactorization
