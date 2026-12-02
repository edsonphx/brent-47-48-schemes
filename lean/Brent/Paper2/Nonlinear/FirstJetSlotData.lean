import Brent.Paper2.Nonlinear.DonorPencilPolynomialData
import Brent.Paper2.Nonlinear.DonorResolventWordData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin

/-! Original source-slot and word-sampling definitions.
The coefficient order and integer projection are unchanged. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetSlots
open PhysicalSource DonorDivisionWords
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def atDonor (p : Base K) (s r : K) : Base K := {p with s := s, r := r}

def slot (p : Base K) (j : Fin 4) : K :=
  ![p.r,p.s,p.s*p.r^2,p.s^2*p.r] j

def Lword (p : Base K) (d : Fin 2) : M4 (K:=K) :=
  if d=0 then L0Red p else L1Red p

def zword (p : Base K) (d : Fin 2) (h : Fin 4) : M4 (K:=K) :=
  JRed p*Lword p d*DonorPolynomial.P p h

def Zsum (p : Base K) (d : Fin 2) (h i : Fin 4) : K :=
  zword p d h i i+zword (flip p) d h i i

/-- Integer projection of the four coefficient slots. No field division
or unknown inverse is needed. The four evaluations defining the
coefficient polynomials have fixed donor coordinates, but all four
graph coordinates remain independent. -/
def Zsamples (p : Base K) (d : Fin 2) (h i : Fin 4) : Fin 4 → K :=
  ![Zsum (atDonor p 1 1) d h i,
    Zsum (atDonor p 1 (-1)) d h i,
    Zsum (atDonor p 2 1) d h i,
    Zsum (atDonor p 1 2) d h i]

def projection : Matrix (Fin 4) (Fin 4) Int :=
  !![12,-4,-2,0;12,4,0,-1;-6,2,0,1;-6,-2,2,0]

def zslot (p : Base K) (d : Fin 2) (h i j : Fin 4) : K :=
  ∑ l : Fin 4, (projection j l : K)*Zsamples p d h i l

end Brent.Paper2.Nonlinear.Receiving.FirstJetSlots
