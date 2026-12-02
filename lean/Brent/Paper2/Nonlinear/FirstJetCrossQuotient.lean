import Brent.Paper2.Nonlinear.FirstJetCrossTrace
import Brent.Paper2.Nonlinear.FirstJetCrossParity
import Brent.Paper2.Nonlinear.DonorResolventSourceDegree
import Mathlib.Tactic.LinearCombination

/-! Remove the common source monomial from the original cross identities.
Only the fixed integer twelve is cleared. No source coordinate, graph
denominator or selected-root expression is cancelled. -/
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

theorem Wclear_factor (p : Base K) (h : Fin 4) :
    Wclear p h=p.r • reducedW p h :=
  DonorResolventSourcePolynomial.weighted_word_factor p _ _ _

theorem wRed_factor (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) :
    wRed p h g i j=p.r*reducedWEntry p h g i j := by
  fin_cases g <;>
    simp [wRed,reducedWEntry,baseOf,signOf,Wclear_factor,
      Matrix.smul_apply,smul_eq_mul,flip] <;> ring

theorem wd_factor (p : Base K) : wd p=p.r*scalarW p := by
  simp only [wd,scale_factor,scalarW]
  ring

theorem tm_factor (p : Base K) : tm p=p.s*p.r*scalarT p := by
  unfold tm scalarT
  ring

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

theorem evenClear_factor (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    12*evenClear p h g i j=p.s*p.r^2*evenQuotient p h g i j := by
  simp only [evenClear,evenQuotient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [wRed_factor,wd_factor,tm_factor]
  split_ifs <;>
    linear_combination
      -(VN p h k*p.A*(p.z+1)^2*lvN p*mRed p (evenIndex k) g i j)*
        traceN_binding p

theorem oddClear_factor (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    12*oddClear p h g i j=p.s*p.r^2*oddQuotient p h g i j := by
  simp only [oddClear,oddQuotient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [wRed_factor,wd_factor,tm_factor]
  linear_combination
    (adj (NN p) h k*p.A*(p.z+1)*lvN p*mRed p (oddIndex k) g i j)*
      traceN_binding p

theorem cross_factor (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    12*crossPolynomial p h g i j=p.s*p.r^2*crossQuotient p h g i j := by
  unfold crossPolynomial crossQuotient
  linear_combination
    (graphEntry p 0 i*graphEntry p 1 j-graphEntry p 0 j*graphEntry p 1 i)*
      oddClear_factor p h g i j +
    (graphEntry p (oddIndex h) j*graphEntry p 1 i)*evenClear_factor p 0 g i j -
    (graphEntry p (oddIndex h) j*graphEntry p 0 i)*evenClear_factor p 1 g i j -
    (graphEntry p (oddIndex h) i*graphEntry p 1 j)*evenClear_factor p 0 (1-g) i j +
    (graphEntry p (oddIndex h) i*graphEntry p 0 j)*evenClear_factor p 1 (1-g) i j

theorem cross_zero_of_quotient (p : Base K) (h g : Fin 2) (i j : Fin 4)
    (hq : crossQuotient p h g i j=0) : crossPolynomial p h g i j=0 := by
  have hc := cross_factor p h g i j
  rw [hq,mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by norm_num)

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossQuotient
