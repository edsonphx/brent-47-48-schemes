import Brent.Paper2.RestrictedDimensions.Rank03.IndexChecks

namespace Brent.Paper2.RestrictedDimensions.Rank03
open Brent.PackedRank

theorem rank_mod3 :
    (((intJac 0 3).submatrix witness.var witness.eqn).map (Int.castRingHom (ZMod 3))).rank = 551 :=
  inverse_witness_rank 0 3 witness inverseWitness inverse_checked

theorem rank_ge {K : Type*} [Field K] [CharZero K] :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) 0 3)).rank :=
  actual_rank_ge_of_witness 0 3 witness rank_mod3

end Brent.Paper2.RestrictedDimensions.Rank03

#print axioms Brent.Paper2.RestrictedDimensions.Rank03.rank_ge
