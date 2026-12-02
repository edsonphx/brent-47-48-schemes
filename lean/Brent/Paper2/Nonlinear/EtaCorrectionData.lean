import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.EtaEncodedData
import Mathlib.Algebra.BigOperators.Fin

/-! The original exact correction evaluator, encoded factors, slots, and
common denominator. This module contains the unchanged physical data
without importing the marked receiving construction. -/
namespace Brent.Paper2.Nonlinear.Receiving.EtaArchive
open scoped BigOperators

def term {K : Type*} [CommRing K] {n : Nat} (x : Fin n → K) (s : String) : K :=
  (signed (unsigned (s.toList.drop n)) : K) *
    ∏ i : Fin n, x i ^ digit (s.toList.getD i.val '0')
def eval {K : Type*} [CommRing K] {n : Nat} (x : Fin n → K) (s : String) : K :=
  ((s.splitOn ".").map (term x)).sum

variable {K : Type*} [Field K]

def factors (A T z w : K) : Fin 19 → K :=
  let x : Fin 4 → K := ![A,T,z,w]
  ![T-1,T+1,z+w,z+2,w,(A-T)*z-2*T,(A-T)*z+2*A,
    eval x f7,z+1,eval x f9,eval x f10,A,(T+1)*z+2,(T+1)*z+2*T,
    A-T,A+T,eval x f16,eval x f17,eval x f18]

def slot (A T z w : K) (j : Fin 4) : Fin 4 → K :=
  let f := factors A T z w
  let d := f 8*f 9
  let n0 := f 0*f 1*f 2*f 3*f 4*f 5*f 6*f 7/d
  let n1 := -f 12*f 2*f 3*f 13*f 4*f 14*f 15*f 7/d
  let a := (![n0,n1,-n1,-n0] : Fin 4 → K) j
  let b := (![ -f 1*f 5*f 10*f 7/d,-f 12*f 14*f 16*f 7/d,
    -f 13*f 14*f 17*f 7/d,-f 1*f 6*f 18*f 7/d] : Fin 4 → K) j
  let c := (![f 1*f 3*f 2^2*f 5*f 6^2*f 7/(d*f 11),
    f 12*f 3*f 2^2*f 14*f 5*f 6*f 7/(d*f 11),
    f 3*f 13*f 2^2*f 14*f 5*f 6*f 7/(d*f 11),
    f 1*f 3*f 2^2*f 6*f 5^2*f 7/(d*f 11)] : Fin 4 → K) j
  ![a,b,c,-a]

def denominator (A T s r z w : K) : K :=
  eval (![s,r,A,T,z,w] : Fin 6 → K) denomData

end Brent.Paper2.Nonlinear.Receiving.EtaArchive
