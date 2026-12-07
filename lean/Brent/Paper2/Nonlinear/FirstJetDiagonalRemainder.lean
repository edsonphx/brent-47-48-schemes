import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSplit

/-! A compact remainder for the original four odd diagonal jet identities.
The lower source block is the original simultaneous source involution. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetDiagonalRemainder
open PhysicalSource GraphReflection FirstJetGraphDirections
open FirstJetSlots FirstJetTraceEta DonorDivisionPolynomial FirstJetCrossRemainder
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def remainder (p : Base K) (i : Fin 4) : K :=
  graphEntry p 3 i*(oddCore p 0 i i-oddCore (flip p) 0 i i)-
    graphEntry p 2 i*(oddCore p 1 i i-oddCore (flip p) 1 i i)

def wordDiagonal (p : Base K) (i : Fin 4) : K :=
  graphEntry p 3 i*
    ((sourceAction p*mix p (oddDirection p) 0) i i-
      (sourceAction (flip p)*mix (flip p) (oddDirection (flip p)) 0) i i)-
  graphEntry p 2 i*
    ((sourceAction p*mix p (oddDirection p) 1) i i-
      (sourceAction (flip p)*mix (flip p) (oddDirection (flip p)) 1) i i)

def betaDiagonal (p : Base K) (i : Fin 4) : K :=
  graphEntry p 3 i*
    (mix p (adj (NN p)) 0 i i+mix (flip p) (adj (NN (flip p))) 0 i i)-
  graphEntry p 2 i*
    (mix p (adj (NN p)) 1 i i+mix (flip p) (adj (NN (flip p))) 1 i i)

theorem remainder_split (p : Base K) (i : Fin 4) :
    remainder p i=2*p.z*(p.z+1)^2*wordDiagonal p i-
      (p.z+2)*etaLinearForm p*betaDiagonal p i := by
  simp only [remainder,wordDiagonal,betaDiagonal,oddCore,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,etaLinear_flip]
  ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetDiagonalRemainder
