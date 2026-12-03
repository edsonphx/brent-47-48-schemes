import Brent.Paper2.Nonlinear.FirstJetSlotData
import Brent.Paper2.Nonlinear.DonorResolventSourceDegree

/-! Remove the literal source factor before checking the original slot support.
The original source word is recovered by multiplication, even at r=0. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetSlotRemainder
open PhysicalSource DonorDivisionWords FirstJetSlots
open DonorResolventSourcePolynomial DonorResolventSourceDegree
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def word (p : Base K) (d : Fin 2) (h : Fin 4) : M4 (K:=K) :=
  quotient p d*DonorPolynomial.P p h

def difference (p : Base K) (d : Fin 2) (h i : Fin 4) : K :=
  word p d h i i-word (flip p) d h i i

def residue (p : Base K) (d : Fin 2) (h i : Fin 4) : K :=
  12*difference p d h i-
    p.s*p.r*(∑ j : Fin 4,slot p j*zslot p d h i j)

theorem zword_factor (p : Base K) (d : Fin 2) (h : Fin 4) :
    zword p d h=p.r • word p d h := by
  have hd : JRed p*Lword p d=p.r • quotient p d := by
    fin_cases d
    · exact product_factor p 0
    · exact product_factor p 1
  rw [zword,hd,Matrix.smul_mul] <;> rfl

theorem Zsum_factor (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Zsum p d h i=p.r*difference p d h i := by
  rw [Zsum,zword_factor,zword_factor]
  simp only [Matrix.smul_apply,smul_eq_mul,difference]
  change p.r*word p d h i i+(-p.r)*word (flip p) d h i i=
    p.r*(word p d h i i-word (flip p) d h i i)
  ring

/-- All original extraction coefficients are independent of both source coordinates. -/
theorem zslot_sourceAt (p : Base K) (s r : K) (d : Fin 2) (h i j : Fin 4) :
    zslot (sourceAt p s r) d h i j=zslot p d h i j := rfl

end Brent.Paper2.Nonlinear.Receiving.FirstJetSlotRemainder
