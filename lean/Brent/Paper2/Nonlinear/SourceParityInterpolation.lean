import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact interpolation on the nine source monomials of an odd cubic
cofactor trace. The integer inverse certificate retains its denominator
over arbitrary rings; characteristic zero is used only when cancelling
that fixed nonzero integer in the field application. -/
namespace Brent.Paper2.Nonlinear.SourceParityInterpolation
open scoped BigOperators
variable {K : Type*}
set_option Elab.async false

def sDegree : Fin 9 → Nat := ![1,2,2,3,3,3,4,4,5]
def rDegree : Fin 9 → Nat := ![6,5,7,4,6,8,5,7,6]
def sampleS : Fin 9 → Int := ![1,-1,1,-1,2,-2,2,3,1]
def sampleR : Fin 9 → Int := ![1,1,2,2,1,1,2,1,3]

def inverseNumerators : Matrix (Fin 9) (Fin 9) Int :=
  !![51840,-25920,0,0,-12960,2592,0,1728,0;
     57600,34560,-540,-180,-4320,-1440,45,0,0;
     -23040,0,540,180,2160,-720,-45,0,0;
     51840,-25920,-1620,324,0,0,0,0,64;
     -86400,21600,1890,-270,15120,-2160,0,-2160,-80;
     4320,2160,-270,-54,0,0,0,0,16;
     -23040,0,270,-90,4320,1440,-45,0,0;
     14400,-8640,-270,90,-2160,720,45,0,0;
     4320,2160,0,0,-2160,-432,0,432,0]

section Ring
variable [CommRing K]

def monomial (s r : K) (i : Fin 9) : K := s^sDegree i*r^rDegree i

def value (c : Fin 9 → K) (s r : K) : K :=
  ∑ i : Fin 9,monomial s r i*c i

def sampleValue (c : Fin 9 → K) (j : Fin 9) : K :=
  value c (sampleS j : K) (sampleR j : K)

theorem value_add (a b : Fin 9 → K) (s r : K) :
    value (a+b) s r=value a s r+value b s r := by
  simp only [value,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem value_sub (a b : Fin 9 → K) (s r : K) :
    value (a-b) s r=value a s r-value b s r := by
  simp only [value,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem value_smul (a : K) (c : Fin 9 → K) (s r : K) :
    value (a • c) s r=a*value c s r := by
  simp only [value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The exact integer inverse of the nine source evaluations. -/
theorem reconstruct (c : Fin 9 → K) (i : Fin 9) :
    (51840 : K)*c i=
      ∑ j : Fin 9,(inverseNumerators i j : K)*sampleValue c j := by
  fin_cases i <;>
    norm_num [value,monomial,sDegree,rDegree,sampleS,sampleR,inverseNumerators,
      sampleValue,Fin.sum_univ_succ] <;> ring_nf <;> rfl

end Ring

section Field
variable [Field K] [CharZero K]

theorem coefficients_eq_of_samples (a b : Fin 9 → K)
    (h : ∀ j : Fin 9,sampleValue a j=sampleValue b j) : a=b := by
  funext i
  apply mul_left_cancel₀ (show (51840 : K)≠0 by norm_num)
  rw [reconstruct,reconstruct]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j]

/-- Nine exact source evaluations determine the entire original
nine-monomial family, with arbitrary source coordinates retained. -/
theorem eq_of_samples (a b : Fin 9 → K)
    (h : ∀ j : Fin 9,sampleValue a j=sampleValue b j) (s r : K) :
    value a s r=value b s r := by
  rw [coefficients_eq_of_samples a b h]

end Field
end Brent.Paper2.Nonlinear.SourceParityInterpolation
