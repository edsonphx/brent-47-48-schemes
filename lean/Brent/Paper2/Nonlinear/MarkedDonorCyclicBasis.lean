import Brent.Paper2.Nonlinear.DonorCyclicNaturality
import Brent.Paper2.Residual.ActualDonorWordSpan
import Brent.Paper2.Nonlinear.MarkedDescentField

/-! Cyclicity of the original normalized donor on the original ordered
generic cover. The seed is a physical reference column, so the existing
selected-root field embedding transports the already marked cyclic basis. -/
namespace Brent.Paper2.Nonlinear.MarkedDonorCyclicBasis

open PhysicalSource Receiving DonorCyclicBasis
open Residual
open RelativeGraphSource (Marked movingBase moving_marked)
open MarkedDescentRoots (FormalField GenericField Extension inclusion)
open MarkedDescentNaturality (mapGraph)
open MarkedDescentField (genericMap generic_base_binding extBase)
noncomputable section
local instance : DecidableEq FormalField := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _
local instance : DecidableEq Extension := Classical.decEq _

theorem formal_cyclic_unit (b : GraphBase FormalField) (h : Marked b) :
    IsUnit (referenceCyclic b) :=
  reference_cyclic_unit b (ActualDonorWordSpan.unitOpen b h)
    (ActualDonorWordSpan.delta_nonzero b h) (ActualDonorWordSpan.cyclic4_unit b h)

theorem generic_cyclic_unit : IsUnit (referenceCyclic RankSource.base) := by
  have hi := CyclicAlternatingForms.matrix_unit_map inclusion
    (referenceCyclic movingBase) (formal_cyclic_unit movingBase moving_marked)
  rw [referenceCyclic_map] at hi
  apply CyclicAlternatingForms.matrix_unit_of_map genericMap
  rw [referenceCyclic_map,generic_base_binding]
  exact hi

theorem generic_right_skew_zero (S : M4 (K:=GenericField))
    (hs : S.transpose= -S)
    (h : S*block (X RankSource.base) 0=(block (X RankSource.base) 0).transpose*S) :
    S=0 :=
  CyclicAlternatingForms.right_zero_of_cyclic _ S
    (referenceSeed RankSource.base.physical) generic_cyclic_unit hs h

theorem generic_left_skew_zero (S : M4 (K:=GenericField))
    (hs : S.transpose= -S)
    (h : block (X RankSource.base) 0*S=S*(block (X RankSource.base) 0).transpose) :
    S=0 :=
  CyclicAlternatingForms.left_zero_of_cyclic _ S
    (referenceSeed RankSource.base.physical) generic_cyclic_unit hs h

end
end Brent.Paper2.Nonlinear.MarkedDonorCyclicBasis
