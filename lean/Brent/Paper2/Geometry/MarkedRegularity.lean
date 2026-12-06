import Brent.Paper2.DPS48Closure
import Brent.EmbeddingDimension

/-! The computed dimension and Jacobian rank give regularity of the
local ring at the original ordered rational DPS48 point. -/
namespace Brent.Paper2

theorem dps48_regular : IsRegularLocalRing DPS48LocalRing := by
  apply pointLocalRing_regular (dps48 Rat) dps48_rat_solves
  rw [variable_count_48, dps48_rank_of_dimension dps48_local_dimension.ge]
  exact dps48_local_dimension.ge

end Brent.Paper2
