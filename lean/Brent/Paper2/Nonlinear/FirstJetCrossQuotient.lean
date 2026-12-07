import Brent.Paper2.Nonlinear.FirstJetCrossQuotientData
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




theorem Wclear_factor (p : Base K) (h : Fin 4) :
    Wclear p h=p.r • reducedW p h :=
  DonorResolventSourcePolynomial.weighted_word_factor p _ _ _

theorem wRed_factor (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) :
    wRed p h g i j=p.r*reducedWEntry p h g i j := by
  fin_cases g <;>
    simp [wRed,reducedWEntry,baseOf,signOf,Wclear_factor,
      Matrix.smul_apply,smul_eq_mul,PhysicalSource.flip] <;> ring

theorem wd_factor (p : Base K) : wd p=p.r*scalarW p := by
  simp only [wd,scale_factor,scalarW]
  ring

theorem tm_factor (p : Base K) : tm p=p.s*p.r*scalarT p := by
  unfold tm scalarT
  ring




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
