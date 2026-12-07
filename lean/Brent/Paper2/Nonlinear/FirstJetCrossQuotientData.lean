import Brent.Paper2.Nonlinear.FirstJetCrossData
import Brent.Paper2.Nonlinear.DonorResolventSourcePolynomial

/-! Original polynomial quotient data for the first-jet cross identities.
These definitions are separated from physical transport proofs without
changing their qualified names or expressions. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossQuotient
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionPolynomial FirstJetSlots FirstJetCoefficient
open FirstJetCrossPolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def reducedW (p : Base K) (h : Fin 4) : M4 (K:=K) :=
  ((ratioD p*(p.w+p.z)) • DonorResolventSourcePolynomial.quotient p 1-
    (ratioN p*p.A*p.w) • DonorResolventSourcePolynomial.quotient p 0)*
      DonorPolynomial.P p h

def reducedWEntry (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) : K :=
  reducedW (baseOf p g) h i j

def scalarW (p : Base K) : K := scale0 p*ratioD p

def scalarT (p : Base K) : K := 4*(p.z+1)*traceM p

def evenQuotient (p : Base K) (h g : Fin 2) (i j : Fin 4) : K :=
  ∑ k : Fin 2, VN p h k*
    (12*p.A^2*(p.z+1)^2*lvN p*scalarT p*cgDen p*
        reducedWEntry p (evenIndex k) g i j+
      ((if k=1 then 12*p.A*(p.z+1)^2*lvN p*scalarW p*scalarT p*
          EtaDivisionData.etaDen p else 0)-
        p.A*(p.z+1)^2*lvN p*Ltotal p)*mRed p (evenIndex k) g i j)

def oddQuotient (p : Base K) (h g : Fin 2) (i j : Fin 4) : K :=
  ∑ k : Fin 2,
    adj (NN p) h k*
      (12*p.A^2*(p.z+1)^2*F p*scalarT p*cgDen p*
          reducedWEntry p (oddIndex k) g i j+
        p.A*(p.z+1)*lvN p*Ltotal p*mRed p (oddIndex k) g i j)-
    12*F p*scalarW p*scalarT p*etaPart p h k*mRed p (oddIndex k) g i j

def crossQuotient (p : Base K) (h g : Fin 2) (i j : Fin 4) : K :=
  (graphEntry p 0 i*graphEntry p 1 j-
      graphEntry p 0 j*graphEntry p 1 i)*oddQuotient p h g i j+
    graphEntry p (oddIndex h) j*
      (graphEntry p 1 i*evenQuotient p 0 g i j-
        graphEntry p 0 i*evenQuotient p 1 g i j)-
    graphEntry p (oddIndex h) i*
      (graphEntry p 1 j*evenQuotient p 0 (1-g) i j-
        graphEntry p 0 j*evenQuotient p 1 (1-g) i j)

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossQuotient
