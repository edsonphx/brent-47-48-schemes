import Brent.Paper2.Nonlinear.AdjugateCoefficientTrace
import Brent.Paper2.Nonlinear.SourceParityInterpolation
import Mathlib.Tactic.LinearCombination

/-! A common source pattern for the three original compact cofactor words.
Its principal cubic products have a fixed degree diamond. The simultaneous
source sign flip retains exactly nine monomials, with explicit cubic
coefficients. No relation among the fifty-two scalar entries is required. -/
namespace Brent.Paper2.Nonlinear.SourceCofactorPattern
open Receiving.SpectralCofactorSource SourceParityInterpolation
open scoped BigOperators
variable {K : Type*} [CommRing K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def matrix (c : Fin 52 → K) (s r : K) : Matrix (Fin 4) (Fin 4) K :=
  !![r^2*c 0+s*r*c 1+s*r^2*c 2+s*r^3*c 3+s^2*r^2*c 4,
       s*r*c 5+s*r^2*c 6+s^2*r*c 7+s^2*r^2*c 8,
       s*r^2*c 9+s^2*r^2*c 10,
       s^2*r*c 11+s^2*r^2*c 12;
     r^2*c 13+r^3*c 14+s*r^2*c 15+s*r^3*c 16,
       r^2*c 17+s*r*c 18+s*r^2*c 19+s*r^3*c 20+s^2*r^2*c 21,
       s*r^2*c 22+s*r^3*c 23,
       s*r^2*c 24+s^2*r^2*c 25;
     r^2*c 26+s*r^2*c 27,
       s*r*c 28+s*r^2*c 29,
       r^2*c 30+s*r*c 31+s*r^2*c 32+s*r^3*c 33+s^2*r^2*c 34,
       s*r*c 35+s*r^2*c 36+s^2*r*c 37+s^2*r^2*c 38;
     r^2*c 39+r^3*c 40,
       r^2*c 41+s*r^2*c 42,
       r^2*c 43+r^3*c 44+s*r^2*c 45+s*r^3*c 46,
       r^2*c 47+s*r*c 48+s*r^2*c 49+s*r^3*c 50+s^2*r^2*c 51]

private def minorCoefficient0 (c : Fin 52 → K) : Fin 9 → K :=
  ![2*(c 17*c 30*c 49+c 17*c 32*c 47-c 17*c 35*c 44-c 17*c 36*c 43+c 19*c 30*c 47-c 24*c 30*c 41),
    2*(c 17*c 31*c 49+c 17*c 32*c 48-c 17*c 35*c 45-c 17*c 37*c 43+c 18*c 30*c 49+c 18*c 32*c 47-c 18*c 35*c 44-c 18*c 36*c 43+c 19*c 30*c 48+c 19*c 31*c 47-c 19*c 35*c 43-c 22*c 28*c 47+c 22*c 35*c 41+c 24*c 28*c 43-c 24*c 31*c 41),
    2*(c 17*c 32*c 50+c 17*c 33*c 49-c 17*c 36*c 46-c 17*c 38*c 44+c 19*c 30*c 50+c 19*c 33*c 47-c 19*c 36*c 44+c 20*c 30*c 49+c 20*c 32*c 47-c 20*c 35*c 44-c 20*c 36*c 43-c 23*c 29*c 47+c 23*c 36*c 41+c 24*c 29*c 44-c 24*c 33*c 41),
    2*(c 18*c 31*c 49+c 18*c 32*c 48-c 18*c 35*c 45-c 18*c 37*c 43+c 19*c 31*c 48-c 22*c 28*c 48),
    2*(c 17*c 32*c 51+c 17*c 34*c 49-c 17*c 37*c 46-c 17*c 38*c 45+c 18*c 32*c 50+c 18*c 33*c 49-c 18*c 36*c 46-c 18*c 38*c 44+c 19*c 30*c 51+c 19*c 31*c 50+c 19*c 32*c 49+c 19*c 33*c 48+c 19*c 34*c 47-c 19*c 35*c 46-c 19*c 36*c 45-c 19*c 37*c 44-c 19*c 38*c 43+c 20*c 31*c 49+c 20*c 32*c 48-c 20*c 35*c 45-c 20*c 37*c 43+c 21*c 30*c 49+c 21*c 32*c 47-c 21*c 35*c 44-c 21*c 36*c 43-c 22*c 28*c 50-c 22*c 29*c 49+c 22*c 36*c 42+c 22*c 38*c 41-c 23*c 28*c 49-c 23*c 29*c 48+c 23*c 35*c 42+c 23*c 37*c 41+c 24*c 28*c 46+c 24*c 29*c 45-c 24*c 32*c 42-c 24*c 34*c 41+c 25*c 28*c 44+c 25*c 29*c 43-c 25*c 30*c 42-c 25*c 32*c 41),
    2*(c 19*c 33*c 50+c 20*c 32*c 50+c 20*c 33*c 49-c 20*c 36*c 46-c 20*c 38*c 44-c 23*c 29*c 50),
    2*(c 18*c 32*c 51+c 18*c 34*c 49-c 18*c 37*c 46-c 18*c 38*c 45+c 19*c 31*c 51+c 19*c 34*c 48-c 19*c 37*c 45+c 21*c 31*c 49+c 21*c 32*c 48-c 21*c 35*c 45-c 21*c 37*c 43-c 22*c 28*c 51+c 22*c 37*c 42+c 25*c 28*c 45-c 25*c 31*c 42),
    2*(c 19*c 33*c 51+c 19*c 34*c 50-c 19*c 38*c 46+c 20*c 32*c 51+c 20*c 34*c 49-c 20*c 37*c 46-c 20*c 38*c 45+c 21*c 32*c 50+c 21*c 33*c 49-c 21*c 36*c 46-c 21*c 38*c 44-c 23*c 29*c 51+c 23*c 38*c 42+c 25*c 29*c 46-c 25*c 33*c 42),
    2*(c 19*c 34*c 51+c 21*c 32*c 51+c 21*c 34*c 49-c 21*c 37*c 46-c 21*c 38*c 45-c 25*c 34*c 42)]

private def minorCoefficient1 (c : Fin 52 → K) : Fin 9 → K :=
  ![2*(c 0*c 30*c 49+c 0*c 32*c 47-c 0*c 35*c 44-c 0*c 36*c 43+c 2*c 30*c 47-c 9*c 26*c 47),
    2*(c 0*c 31*c 49+c 0*c 32*c 48-c 0*c 35*c 45-c 0*c 37*c 43+c 1*c 30*c 49+c 1*c 32*c 47-c 1*c 35*c 44-c 1*c 36*c 43+c 11*c 26*c 43-c 11*c 30*c 39+c 2*c 30*c 48+c 2*c 31*c 47-c 2*c 35*c 43-c 9*c 26*c 48+c 9*c 35*c 39),
    2*(c 0*c 32*c 50+c 0*c 33*c 49-c 0*c 36*c 46-c 0*c 38*c 44+c 12*c 26*c 44-c 12*c 30*c 40+c 2*c 30*c 50+c 2*c 33*c 47-c 2*c 36*c 44+c 3*c 30*c 49+c 3*c 32*c 47-c 3*c 35*c 44-c 3*c 36*c 43-c 9*c 26*c 50+c 9*c 36*c 40),
    2*(c 1*c 31*c 49+c 1*c 32*c 48-c 1*c 35*c 45-c 1*c 37*c 43-c 11*c 31*c 39+c 2*c 31*c 48),
    2*(c 0*c 32*c 51+c 0*c 34*c 49-c 0*c 37*c 46-c 0*c 38*c 45+c 1*c 32*c 50+c 1*c 33*c 49-c 1*c 36*c 46-c 1*c 38*c 44-c 10*c 26*c 49-c 10*c 27*c 47+c 10*c 35*c 40+c 10*c 36*c 39+c 11*c 26*c 46+c 11*c 27*c 44-c 11*c 32*c 40-c 11*c 33*c 39+c 12*c 26*c 45+c 12*c 27*c 43-c 12*c 31*c 40-c 12*c 32*c 39+c 2*c 30*c 51+c 2*c 31*c 50+c 2*c 32*c 49+c 2*c 33*c 48+c 2*c 34*c 47-c 2*c 35*c 46-c 2*c 36*c 45-c 2*c 37*c 44-c 2*c 38*c 43+c 3*c 31*c 49+c 3*c 32*c 48-c 3*c 35*c 45-c 3*c 37*c 43+c 4*c 30*c 49+c 4*c 32*c 47-c 4*c 35*c 44-c 4*c 36*c 43-c 9*c 26*c 51-c 9*c 27*c 49+c 9*c 37*c 40+c 9*c 38*c 39),
    2*(-c 12*c 33*c 40+c 2*c 33*c 50+c 3*c 32*c 50+c 3*c 33*c 49-c 3*c 36*c 46-c 3*c 38*c 44),
    2*(c 1*c 32*c 51+c 1*c 34*c 49-c 1*c 37*c 46-c 1*c 38*c 45-c 10*c 27*c 48+c 10*c 37*c 39+c 11*c 27*c 45-c 11*c 34*c 39+c 2*c 31*c 51+c 2*c 34*c 48-c 2*c 37*c 45+c 4*c 31*c 49+c 4*c 32*c 48-c 4*c 35*c 45-c 4*c 37*c 43),
    2*(-c 10*c 27*c 50+c 10*c 38*c 40+c 12*c 27*c 46-c 12*c 34*c 40+c 2*c 33*c 51+c 2*c 34*c 50-c 2*c 38*c 46+c 3*c 32*c 51+c 3*c 34*c 49-c 3*c 37*c 46-c 3*c 38*c 45+c 4*c 32*c 50+c 4*c 33*c 49-c 4*c 36*c 46-c 4*c 38*c 44),
    2*(-c 10*c 27*c 51+c 2*c 34*c 51+c 4*c 32*c 51+c 4*c 34*c 49-c 4*c 37*c 46-c 4*c 38*c 45)]

private def minorCoefficient2 (c : Fin 52 → K) : Fin 9 → K :=
  ![2*(c 0*c 17*c 49+c 0*c 19*c 47-c 0*c 24*c 41+c 2*c 17*c 47-c 5*c 14*c 47-c 6*c 13*c 47),
    2*(c 0*c 18*c 49+c 0*c 19*c 48+c 1*c 17*c 49+c 1*c 19*c 47-c 1*c 24*c 41+c 11*c 13*c 41-c 11*c 17*c 39+c 2*c 17*c 48+c 2*c 18*c 47-c 5*c 13*c 49-c 5*c 14*c 48-c 5*c 15*c 47+c 5*c 24*c 39-c 6*c 13*c 48-c 7*c 13*c 47),
    2*(c 0*c 19*c 50+c 0*c 20*c 49+c 12*c 14*c 41-c 12*c 17*c 40+c 2*c 17*c 50+c 2*c 20*c 47+c 3*c 17*c 49+c 3*c 19*c 47-c 3*c 24*c 41-c 5*c 14*c 50-c 6*c 13*c 50-c 6*c 14*c 49-c 6*c 16*c 47+c 6*c 24*c 40-c 8*c 14*c 47),
    2*(c 1*c 18*c 49+c 1*c 19*c 48-c 11*c 18*c 39+c 2*c 18*c 48-c 5*c 15*c 48-c 7*c 13*c 48),
    2*(c 0*c 19*c 51+c 0*c 21*c 49-c 0*c 25*c 42+c 1*c 19*c 50+c 1*c 20*c 49+c 11*c 14*c 42+c 11*c 16*c 41-c 11*c 19*c 40-c 11*c 20*c 39+c 12*c 13*c 42+c 12*c 15*c 41-c 12*c 18*c 40-c 12*c 19*c 39+c 2*c 17*c 51+c 2*c 18*c 50+c 2*c 19*c 49+c 2*c 20*c 48+c 2*c 21*c 47-c 2*c 24*c 42-c 2*c 25*c 41+c 3*c 18*c 49+c 3*c 19*c 48+c 4*c 17*c 49+c 4*c 19*c 47-c 4*c 24*c 41-c 5*c 14*c 51-c 5*c 15*c 50-c 5*c 16*c 49+c 5*c 25*c 40-c 6*c 13*c 51-c 6*c 15*c 49-c 6*c 16*c 48+c 6*c 25*c 39-c 7*c 13*c 50-c 7*c 14*c 49-c 7*c 16*c 47+c 7*c 24*c 40-c 8*c 13*c 49-c 8*c 14*c 48-c 8*c 15*c 47+c 8*c 24*c 39),
    2*(-c 12*c 20*c 40+c 2*c 20*c 50+c 3*c 19*c 50+c 3*c 20*c 49-c 6*c 16*c 50-c 8*c 14*c 50),
    2*(c 1*c 19*c 51+c 1*c 21*c 49-c 1*c 25*c 42+c 11*c 15*c 42-c 11*c 21*c 39+c 2*c 18*c 51+c 2*c 21*c 48+c 4*c 18*c 49+c 4*c 19*c 48-c 5*c 15*c 51-c 7*c 13*c 51-c 7*c 15*c 49-c 7*c 16*c 48+c 7*c 25*c 39-c 8*c 15*c 48),
    2*(c 12*c 16*c 42-c 12*c 21*c 40+c 2*c 20*c 51+c 2*c 21*c 50+c 3*c 19*c 51+c 3*c 21*c 49-c 3*c 25*c 42+c 4*c 19*c 50+c 4*c 20*c 49-c 6*c 16*c 51-c 7*c 16*c 50-c 8*c 14*c 51-c 8*c 15*c 50-c 8*c 16*c 49+c 8*c 25*c 40),
    2*(c 2*c 21*c 51+c 4*c 19*c 51+c 4*c 21*c 49-c 4*c 25*c 42-c 7*c 16*c 51-c 8*c 15*c 51)]

private def minorCoefficient3 (c : Fin 52 → K) : Fin 9 → K :=
  ![2*(c 0*c 17*c 32+c 0*c 19*c 30+c 2*c 17*c 30-c 5*c 14*c 30-c 6*c 13*c 30-c 9*c 17*c 26),
    2*(c 0*c 18*c 32+c 0*c 19*c 31-c 0*c 22*c 28+c 1*c 17*c 32+c 1*c 19*c 30+c 2*c 17*c 31+c 2*c 18*c 30-c 5*c 13*c 32-c 5*c 14*c 31-c 5*c 15*c 30+c 5*c 22*c 26-c 6*c 13*c 31-c 7*c 13*c 30+c 9*c 13*c 28-c 9*c 18*c 26),
    2*(c 0*c 19*c 33+c 0*c 20*c 32-c 0*c 23*c 29+c 2*c 17*c 33+c 2*c 20*c 30+c 3*c 17*c 32+c 3*c 19*c 30-c 5*c 14*c 33-c 6*c 13*c 33-c 6*c 14*c 32-c 6*c 16*c 30+c 6*c 23*c 26-c 8*c 14*c 30+c 9*c 14*c 29-c 9*c 20*c 26),
    2*(c 1*c 18*c 32+c 1*c 19*c 31-c 1*c 22*c 28+c 2*c 18*c 31-c 5*c 15*c 31-c 7*c 13*c 31),
    2*(c 0*c 19*c 34+c 0*c 21*c 32+c 1*c 19*c 33+c 1*c 20*c 32-c 1*c 23*c 29+c 10*c 13*c 29+c 10*c 14*c 28-c 10*c 17*c 27-c 10*c 19*c 26+c 2*c 17*c 34+c 2*c 18*c 33+c 2*c 19*c 32+c 2*c 20*c 31+c 2*c 21*c 30-c 2*c 22*c 29-c 2*c 23*c 28+c 3*c 18*c 32+c 3*c 19*c 31-c 3*c 22*c 28+c 4*c 17*c 32+c 4*c 19*c 30-c 5*c 14*c 34-c 5*c 15*c 33-c 5*c 16*c 32+c 5*c 23*c 27-c 6*c 13*c 34-c 6*c 15*c 32-c 6*c 16*c 31+c 6*c 22*c 27-c 7*c 13*c 33-c 7*c 14*c 32-c 7*c 16*c 30+c 7*c 23*c 26-c 8*c 13*c 32-c 8*c 14*c 31-c 8*c 15*c 30+c 8*c 22*c 26+c 9*c 15*c 29+c 9*c 16*c 28-c 9*c 19*c 27-c 9*c 21*c 26),
    2*(c 2*c 20*c 33+c 3*c 19*c 33+c 3*c 20*c 32-c 3*c 23*c 29-c 6*c 16*c 33-c 8*c 14*c 33),
    2*(c 1*c 19*c 34+c 1*c 21*c 32+c 10*c 15*c 28-c 10*c 18*c 27+c 2*c 18*c 34+c 2*c 21*c 31+c 4*c 18*c 32+c 4*c 19*c 31-c 4*c 22*c 28-c 5*c 15*c 34-c 7*c 13*c 34-c 7*c 15*c 32-c 7*c 16*c 31+c 7*c 22*c 27-c 8*c 15*c 31),
    2*(c 10*c 16*c 29-c 10*c 20*c 27+c 2*c 20*c 34+c 2*c 21*c 33+c 3*c 19*c 34+c 3*c 21*c 32+c 4*c 19*c 33+c 4*c 20*c 32-c 4*c 23*c 29-c 6*c 16*c 34-c 7*c 16*c 33-c 8*c 14*c 34-c 8*c 15*c 33-c 8*c 16*c 32+c 8*c 23*c 27),
    2*(-c 10*c 21*c 27+c 2*c 21*c 34+c 4*c 19*c 34+c 4*c 21*c 32-c 7*c 16*c 34-c 8*c 15*c 34)]

def coefficient (c : Fin 52 → K) (j : Fin 9) : K :=
  minorCoefficient0 c j+minorCoefficient1 c j+
    minorCoefficient2 c j+minorCoefficient3 c j

def parityTrace (c : Fin 52 → K) (s r : K) : K :=
  Matrix.trace (adj4 (matrix c s r))-Matrix.trace (adj4 (matrix c (-s) (-r)))

private theorem minor_expansion_0 (c : Fin 52 → K) (s r : K) :
    adj4 (matrix c s r) 0 0-adj4 (matrix c (-s) (-r)) 0 0=
      ∑ j : Fin 9,monomial s r j*minorCoefficient0 c j := by
  simp [matrix,adj4,SmallDet.det3,minorCoefficient0,monomial,sDegree,rDegree,
    Matrix.submatrix_apply,Matrix.of_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

private theorem minor_expansion_1 (c : Fin 52 → K) (s r : K) :
    adj4 (matrix c s r) 1 1-adj4 (matrix c (-s) (-r)) 1 1=
      ∑ j : Fin 9,monomial s r j*minorCoefficient1 c j := by
  simp [matrix,adj4,SmallDet.det3,minorCoefficient1,monomial,sDegree,rDegree,
    Matrix.submatrix_apply,Matrix.of_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

private theorem minor_expansion_2 (c : Fin 52 → K) (s r : K) :
    adj4 (matrix c s r) 2 2-adj4 (matrix c (-s) (-r)) 2 2=
      ∑ j : Fin 9,monomial s r j*minorCoefficient2 c j := by
  simp [matrix,adj4,SmallDet.det3,minorCoefficient2,monomial,sDegree,rDegree,
    Matrix.submatrix_apply,Matrix.of_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

private theorem minor_expansion_3 (c : Fin 52 → K) (s r : K) :
    adj4 (matrix c s r) 3 3-adj4 (matrix c (-s) (-r)) 3 3=
      ∑ j : Fin 9,monomial s r j*minorCoefficient3 c j := by
  simp [matrix,adj4,SmallDet.det3,minorCoefficient3,monomial,sDegree,rDegree,
    Matrix.submatrix_apply,Matrix.of_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

/-- The complete odd cofactor trace is determined by its nine explicit
source coefficients over every commutative ring. -/
theorem parity_expansion (c : Fin 52 → K) (s r : K) :
    parityTrace c s r=SourceParityInterpolation.value (coefficient c) s r := by
  have h0 := minor_expansion_0 c s r
  have h1 := minor_expansion_1 c s r
  have h2 := minor_expansion_2 c s r
  have h3 := minor_expansion_3 c s r
  simp only [parityTrace,Matrix.trace,Matrix.diag,Fin.sum_univ_four]
  simp only [SourceParityInterpolation.value,coefficient,mul_add,
    Finset.sum_add_distrib]
  linear_combination h0+h1+h2+h3

theorem matrix_add (a b : Fin 52 → K) (s r : K) :
    matrix (a+b) s r=matrix a s r+matrix b s r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,Pi.add_apply,Matrix.add_apply] <;> ring

theorem matrix_sub (a b : Fin 52 → K) (s r : K) :
    matrix (a-b) s r=matrix a s r-matrix b s r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,Pi.sub_apply,Matrix.sub_apply] <;> ring

end Brent.Paper2.Nonlinear.SourceCofactorPattern
