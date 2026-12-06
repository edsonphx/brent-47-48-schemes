import Brent.Paper2.Archive.SparseExpressionTactic
import Mathlib.Data.Fin.VecNotation

open Brent.Paper2.Archive.SparseExpression
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem sparse_binomial_identity {K : Type*} [Field K] [CharZero K] (a t s r : K) :
    (a+t)^4*(s+r)^2-
      (s^2+2*s*r+r^2)*(a^4+4*a^3*t+6*a^2*t^2+4*a*t^3+t^4)=0 := by
  sparse_ring [a,t,s,r]

private def arithmeticVector {K : Type*} [Field K] (a t s r : K) : Fin 8 → K :=
  ![a+t,a*t,a-t,-s,r^2,0,1,2]

theorem sparse_vector_application {K : Type*} [Field K] [CharZero K] (a t s r : K) :
    arithmeticVector a t s r 0+arithmeticVector a t s r 1+
      arithmeticVector a t s r 2+arithmeticVector a t s r 3+
      arithmeticVector a t s r 4+arithmeticVector a t s r 5+
      arithmeticVector a t s r 6+arithmeticVector a t s r 7=
      (a+t)+a*t+(a-t)-s+r^2+0+1+2 := by
  sparse_ring [a,t,s,r]

#print axioms Brent.Paper2.Archive.SparseExpression.denote_encode
#print axioms Brent.Paper2.Archive.SparseExpression.evaluate_encode
#print axioms Brent.Paper2.Archive.SparseExpression.equal_of_check
#print axioms sparse_binomial_identity
#print axioms sparse_vector_application

/-- Equal keys do not imply equal exponent vectors: (0,1) and
(64,0) both have key 64. The cached sort must preserve their stable
order, and normalization must not cancel them as equal monomials. -/
private def sparseCollisionInput : Brent.Paper2.Archive.SparseRat.Sparse 2 :=
  [(![0,1],1),(![0,0],3),(![64,0],2),(![0,1],-1)]

theorem sparse_cached_key_stable :
    (sortWithCachedKey sparseCollisionInput).map Prod.snd = [3,1,2,-1] := by
  decide +kernel

theorem sparse_cached_key_distinct_exponents :
    (normalize sparseCollisionInput).map Prod.snd = [3,1,2,-1] := by
  decide +kernel

#print axioms Brent.Paper2.Archive.SparseExpression.sortWithCachedKey_eq
#print axioms Brent.Paper2.Archive.SparseExpression.normalize_eq
#print axioms sparse_cached_key_stable
#print axioms sparse_cached_key_distinct_exponents
