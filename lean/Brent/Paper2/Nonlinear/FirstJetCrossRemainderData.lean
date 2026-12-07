import Brent.Paper2.Nonlinear.DonorGraphEntries
import Brent.Paper2.Nonlinear.EtaLinearForm
import Brent.Paper2.Nonlinear.FirstJetGraphDirections
import Brent.Paper2.Nonlinear.DonorDivisionResidueQuotient

/-! A smaller polynomial remainder for the original first-jet cross condition.
The original donor matrices and graph entries are retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open PhysicalSource GraphReflection FirstJetGraphDirections
open FirstJetSlots FirstJetTraceEta DonorDivisionPolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenMix (p : Base K) (M : M2 (K:=K)) (h : Fin 2) : M4 (K:=K) :=
  M h 0 • DonorPolynomial.P p 0+M h 1 • DonorPolynomial.P p 1

def sourceAction (p : Base K) : M4 (K:=K) :=
  (p.A*p.w) • DonorResolventSourcePolynomial.quotient p 0

def evenCore (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  (2*p.z*(p.z+1)) • (sourceAction p*evenMix p (evenDirection p) h)+
    ((p.z+2)*etaLinearForm p) • evenMix p (VN p) h

def oddCore (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  (2*p.z*(p.z+1)^2) • (sourceAction p*mix p (oddDirection p) h)-
    ((p.z+2)*etaLinearForm p) • mix p (adj (NN p)) h

def remainder (p : Base K) (h : Fin 2) (i j : Fin 4) : K :=
  (graphEntry p 0 i*graphEntry p 1 j-graphEntry p 0 j*graphEntry p 1 i)*
      oddCore p h i j+
    (p.z+1)*
      (graphEntry p (Fin.ofNat 4 (h.val+2)) j*
        (graphEntry p 1 i*evenCore p 0 i j-
          graphEntry p 0 i*evenCore p 1 i j)-
       graphEntry p (Fin.ofNat 4 (h.val+2)) i*
        (graphEntry p 1 j*evenCore (flip p) 0 i j-
          graphEntry p 0 j*evenCore (flip p) 1 i j))

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
