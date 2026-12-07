import Brent.Paper2.RestrictedTangents.External.Block0
import Brent.Paper2.RestrictedTangents.External.Block1
import Brent.Paper2.RestrictedTangents.External.Block2
import Brent.Paper2.RestrictedTangents.External.Block3

namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies

theorem differentialChecks : ∀ a b c : Entry, differentialCheck a b c = true := by
  intro a
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact row_0_0
  · exact row_0_1
  · exact row_0_2
  · exact row_0_3
  · exact row_1_0
  · exact row_1_1
  · exact row_1_2
  · exact row_1_3
  · exact row_2_0
  · exact row_2_1
  · exact row_2_2
  · exact row_2_3
  · exact row_3_0
  · exact row_3_1
  · exact row_3_2
  · exact row_3_3

/-- The archived affine vector is a genuine tangent to the original
D(t) at every regular parameter; no finite-jet or completion theorem is used. -/
theorem tangent_all {K : Type*} [Field K] (t : K)
    (hd : eval t Lwh.family.den ≠ 0) (a b c : Entry) :
    (point Lwh.family t).jacobianEntry (variation t) a b c = 0 :=
  normalized_tangent_of_checks t hd differentialChecks a b c

theorem tangent_two (a b c : Entry) :
    (point Lwh.family (2 : Rat)).jacobianEntry (variation (2 : Rat)) a b c = 0 :=
  tangent_all 2 (by decide +kernel) a b c

theorem tangent_quarter (a b c : Entry) :
    (point Lwh.family (1/4 : Rat)).jacobianEntry (variation (1/4 : Rat)) a b c = 0 :=
  tangent_all (1/4) (by decide +kernel) a b c

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.tangent_all
#print axioms Brent.Paper2.RestrictedTangents.External.tangent_two
#print axioms Brent.Paper2.RestrictedTangents.External.tangent_quarter
#print axioms Brent.Paper2.RestrictedTangents.External.support_two_card
#print axioms Brent.Paper2.RestrictedTangents.External.support_quarter_card
