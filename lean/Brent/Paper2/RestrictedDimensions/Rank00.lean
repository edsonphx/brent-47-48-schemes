import Brent.Paper2.RestrictedDimensions.Rank00.IndexChecks

namespace Brent.Paper2.RestrictedDimensions.Rank00
open Brent.PackedRank

theorem rank_mod3 :
    (((intJac 0 0).submatrix witness.var witness.eqn).map (Int.castRingHom (ZMod 3))).rank = 551 :=
  inverse_witness_rank 0 0 witness inverseWitness inverse_checked

theorem rank_ge {K : Type*} [Field K] [CharZero K] :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) 0 0)).rank :=
  actual_rank_ge_of_witness 0 0 witness rank_mod3

end Brent.Paper2.RestrictedDimensions.Rank00

#print axioms Brent.Paper2.RestrictedDimensions.Rank00.rank_ge
