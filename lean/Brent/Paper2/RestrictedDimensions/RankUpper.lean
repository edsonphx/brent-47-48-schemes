import Brent.Paper2.RestrictedDimensions.Rank00
import Brent.Paper2.RestrictedDimensions.Rank01
import Brent.Paper2.RestrictedDimensions.Rank02
import Brent.Paper2.RestrictedDimensions.Rank03
import Brent.Paper2.RestrictedDimensions.Rank10
import Brent.Paper2.RestrictedDimensions.Rank11
import Brent.Paper2.RestrictedDimensions.Rank12
import Brent.Paper2.RestrictedDimensions.Rank13

/-! The eight certified lower rank bounds, transported to every
characteristic-zero coefficient field, on the actual restricted Jacobian. -/
namespace Brent.Paper2.RestrictedDimensions

theorem special_rank_ge {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) i c)).rank := by
  fin_cases i <;> fin_cases c
  · exact Rank00.rank_ge
  · exact Rank01.rank_ge
  · exact Rank02.rank_ge
  · exact Rank03.rank_ge
  · exact Rank10.rank_ge
  · exact Rank11.rank_ge
  · exact Rank12.rank_ge
  · exact Rank13.rank_ge

theorem special_restricted_dimension_upper {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) :
    ringKrullDim (RestrictedLocalRing (restrictedPoint (K:=K) i c)) ≤ 25 :=
  restricted_dimension_upper_of_rank _ (special_rank_ge i c)

end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.special_rank_ge
#print axioms Brent.Paper2.RestrictedDimensions.special_restricted_dimension_upper
