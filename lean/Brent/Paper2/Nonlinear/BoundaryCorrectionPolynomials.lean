import Brent.Paper2.Nonlinear.GraphReflectionPolynomials

/-! The original polynomial numerators and denominator-cleared boundary correction. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
open PhysicalSource GraphReflection
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def aN (p : Base K) : K := F p-2*dn p*(p.z+1)*(p.z+2)
def bN (p : Base K) : K := hn p*p.z*(p.z+2)
def xN (p : Base K) : K := BN p 1 0
def alphaN (p : Base K) : K := -(aN p*BN p 0 0+bN p*dn p)
def betaN (p : Base K) : K := aN p+bN p*BN p 1 1
def ellN (p : Base K) : K := 2*alphaN p*(p.z+1)+p.z*hn p*betaN p
def oddN (p : Base K) : M2 (K := K) :=
  ((alphaN p+hn p*betaN p)*(p.z+1)) • (1 : M2)-betaN p • ON p

def pN0 (p : Base K) : K :=
  -(p.z+2)*(p.w+p.z)^2*W p
def pN1 (p : Base K) : K := pN0 p+ON p 0 0-ON p 1 1
def oddAN (p : Base K) : M2 (K := K) :=
  !![-p.A*ON p 1 0,p.A*pN1 p;-pN0 p,p.A*ON p 1 0]

def frameFactor (p : Base K) : K :=
  -4*p.A*p.T*p.w*(p.w+p.z)*p.z^2*G p

def boundaryAValue (p : Base K) : M2 (K := K) :=
  (F p/(p.A*xN p*lvN p*(p.z+1))) • oddAN p

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
