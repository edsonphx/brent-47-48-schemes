import Brent.Paper2.Nonlinear.FirstJetCrossRemainderData
import Brent.Paper2.Nonlinear.SourceEtaParity
import Mathlib.Tactic.Ring

/-! Separate the eta and donor-word contributions before graph expansion. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open PhysicalSource GraphReflection FirstJetGraphDirections
open FirstJetSlots FirstJetTraceEta DonorDivisionPolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem etaLinear_flip (p : Base K) :
    etaLinearForm (flip p)= -etaLinearForm p := by
  change p.A*(p.z+1)^2*EtaDivisionData.etaDen (flip p)+
    etaNumer (flip p) 0 1-p.A*etaNumer (flip p) 1 0= -etaLinearForm p
  simp only [SourceEtaParity.etaDen_flip,SourceEtaParity.etaNumer_flip,
    etaLinearForm,Matrix.neg_apply]
  ring

def betaRemainder (p : Base K) (h : Fin 2) (i j : Fin 4) : K :=
  -(graphEntry p 0 i*graphEntry p 1 j-graphEntry p 0 j*graphEntry p 1 i)*
      mix p (adj (NN p)) h i j+
    (p.z+1)*
      (graphEntry p (Fin.ofNat 4 (h.val+2)) j*
        (graphEntry p 1 i*evenMix p (VN p) 0 i j-
          graphEntry p 0 i*evenMix p (VN p) 1 i j)+
       graphEntry p (Fin.ofNat 4 (h.val+2)) i*
        (graphEntry p 1 j*evenMix (flip p) (VN (flip p)) 0 i j-
          graphEntry p 0 j*evenMix (flip p) (VN (flip p)) 1 i j))

def wordRemainder (p : Base K) (h : Fin 2) (i j : Fin 4) : K :=
  (graphEntry p 0 i*graphEntry p 1 j-graphEntry p 0 j*graphEntry p 1 i)*
      (sourceAction p*mix p (oddDirection p) h) i j+
    graphEntry p (Fin.ofNat 4 (h.val+2)) j*
      (graphEntry p 1 i*(sourceAction p*evenMix p (evenDirection p) 0) i j-
        graphEntry p 0 i*(sourceAction p*evenMix p (evenDirection p) 1) i j)-
    graphEntry p (Fin.ofNat 4 (h.val+2)) i*
      (graphEntry p 1 j*
          (sourceAction (flip p)*evenMix (flip p) (evenDirection (flip p)) 0) i j-
        graphEntry p 0 j*
          (sourceAction (flip p)*evenMix (flip p) (evenDirection (flip p)) 1) i j)

theorem remainder_split (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder p h i j=
      2*p.z*(p.z+1)^2*wordRemainder p h i j+
        (p.z+2)*etaLinearForm p*betaRemainder p h i j := by
  have hz : (flip p).z = p.z := rfl
  simp only [remainder,evenCore,oddCore,betaRemainder,wordRemainder,hz,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,etaLinear_flip]
  ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
