import Brent.Paper2.RestrictedDimensions.Rank12.IndexChecks

namespace Brent.Paper2.RestrictedDimensions.Rank12
open Brent.PackedRank

theorem rank_mod3 :
    (((intJac 1 2).submatrix witness.var witness.eqn).map (Int.castRingHom (ZMod 3))).rank = 551 :=
  inverse_witness_rank 1 2 witness inverseWitness inverse_checked

theorem rank_ge {K : Type*} [Field K] [CharZero K] :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) 1 2)).rank :=
  actual_rank_ge_of_witness 1 2 witness rank_mod3

end Brent.Paper2.RestrictedDimensions.Rank12

#print axioms Brent.Paper2.RestrictedDimensions.Rank12.rank_ge
