import Brent.Paper2.Archive.SparseExpressionTactic

open Brent.Paper2.Archive.SparseExpression
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem sparse_binomial_identity {K : Type*} [Field K] [CharZero K] (a t s r : K) :
    (a+t)^4*(s+r)^2-
      (s^2+2*s*r+r^2)*(a^4+4*a^3*t+6*a^2*t^2+4*a*t^3+t^4)=0 := by
  sparse_ring [a,t,s,r]

#print axioms Brent.Paper2.Archive.SparseExpression.denote_encode
#print axioms Brent.Paper2.Archive.SparseExpression.evaluate_encode
#print axioms Brent.Paper2.Archive.SparseExpression.equal_of_check
#print axioms sparse_binomial_identity
