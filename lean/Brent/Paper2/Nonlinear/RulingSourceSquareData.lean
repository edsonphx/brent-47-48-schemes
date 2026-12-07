import Brent.Paper2.Nonlinear.PhysicalSource

/-! The original graph coefficients of the donor determinant's source square.
These definitions retain their qualified names and exact polynomial bodies. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def j5 (p : Base K) := (p.A-p.T)*p.z-2*p.T
def j6 (p : Base K) := (p.A-p.T)*p.z+2*p.A
def j12 (p : Base K) := (p.T+1)*p.z+2
def j13 (p : Base K) := (p.T+1)*p.z+2*p.T
def wSquare (p : Base K) := (p.A+1)*k p*(p.z+2)*p.w^2
def pp (p : Base K) :=
  p.z*(j5 p)^2+2*(p.z+1)*(p.A-p.T)*j5 p*p.w+wSquare p
def qq (p : Base K) :=
  p.z*(j6 p)^2+2*(p.z+1)*(p.A-p.T)*j6 p*p.w+wSquare p
def pqPlus (p : Base K) :=
  p.z*j5 p*j6 p+2*p.w*((p.A-p.T)^2*p.z*(p.z+2)+
    p.A*p.T^2*p.z-2*p.A*p.T-p.A*p.z-2*p.A)+wSquare p
def pqMinus (p : Base K) :=
  p.z*j5 p*j6 p+2*p.w*((p.A-p.T)^2*p.z*(p.z+2)-
    p.A*p.T^2*p.z-2*p.A*p.T^2-2*p.A*p.T+p.A*p.z)+wSquare p

def sourceSquareRoot (p : Base K) :=
  (p.T+1)*j6 p*pp p*p.s^2*p.r+
    (p.A-p.T)*j13 p*pqPlus p*p.s*p.r^2+
    (p.A-p.T)*j12 p*pqMinus p*p.s+
    (p.T+1)*j5 p*qq p*p.r

def common (p : Base K) : K :=
  p.z*((p.s+p.r)*(p.s*p.r+1))^2*(p.w+p.z)^2*
    (p.z+1)^4*(p.z+2)*(sourceSquareRoot p)^2

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
