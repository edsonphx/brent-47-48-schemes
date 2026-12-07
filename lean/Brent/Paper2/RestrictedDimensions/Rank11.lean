import Brent.Paper2.RestrictedDimensions.Rank11.IndexChecks

namespace Brent.Paper2.RestrictedDimensions.Rank11
open Brent.PackedRank

theorem rank_mod3 :
    (((intJac 1 1).submatrix witness.var witness.eqn).map (Int.castRingHom (ZMod 3))).rank = 551 :=
  inverse_witness_rank 1 1 witness inverseWitness inverse_checked

theorem rank_ge {K : Type*} [Field K] [CharZero K] :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) 1 1)).rank :=
  actual_rank_ge_of_witness 1 1 witness rank_mod3

end Brent.Paper2.RestrictedDimensions.Rank11

#print axioms Brent.Paper2.RestrictedDimensions.Rank11.rank_ge
