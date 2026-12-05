import Brent.Paper2.RestrictedDimensions.Rank02.IndexChecks

namespace Brent.Paper2.RestrictedDimensions.Rank02
open Brent.PackedRank

theorem rank_mod3 :
    (((intJac 0 2).submatrix witness.var witness.eqn).map (Int.castRingHom (ZMod 3))).rank = 551 :=
  inverse_witness_rank 0 2 witness inverseWitness inverse_checked

theorem rank_ge {K : Type*} [Field K] [CharZero K] :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) 0 2)).rank :=
  actual_rank_ge_of_witness 0 2 witness rank_mod3

end Brent.Paper2.RestrictedDimensions.Rank02

#print axioms Brent.Paper2.RestrictedDimensions.Rank02.rank_ge
