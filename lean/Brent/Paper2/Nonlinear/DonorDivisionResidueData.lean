import Brent.Paper2.Nonlinear.EtaNumeratorPolynomials
import Brent.Paper2.Nonlinear.DonorResolventWordData
import Brent.Paper2.Nonlinear.DonorPencilPolynomialData

/-! The unchanged polynomial residue of the original donor division,
shared independently of the source binding and scalar certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionPolynomial
open PhysicalSource DonorDivisionWords
open DonorDivisionBoundary GraphReflection EtaDivisionData
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def mix (p : Base K) (M : M2 (K:=K)) (h : Fin 2) : M4 (K:=K) :=
  M h 0 • DonorPolynomial.P p 2+M h 1 • DonorPolynomial.P p 3

def scale (p : Base K) : K :=
  4*p.A^2*p.T*p.r*p.z*(p.z+2)*p.w*(p.w+p.z)*G p

def residue (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  (p.A*p.w) • ((JRed p*L0Red p)*mix p (oddAN p) h)+
  (p.w+p.z) • ((JRed p*L1Red p)*mix p (cNumer p) h)+
  scale p • mix p (etaNumer p) h

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionPolynomial
