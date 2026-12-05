import Brent.Paper2.TensorSlices.DPS0
import Brent.Paper2.TensorSlices.DPS1
import Brent.Paper2.TensorSlices.DPS2
import Brent.Paper2.TensorSlices.DPS3

/-! The original integral DPS48 tensor solves the scale-16 Brent identities. -/
namespace Brent.Paper2

set_option maxRecDepth 10000 in
theorem dps48Int_scaled_solves (a b c : MatEntry) :
    dps48Int.entry a b c = 16 * matrixMultiplicationEntry Int a b c := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact dps_slice_0_0 b c
  · exact dps_slice_0_1 b c
  · exact dps_slice_0_2 b c
  · exact dps_slice_0_3 b c
  · exact dps_slice_1_0 b c
  · exact dps_slice_1_1 b c
  · exact dps_slice_1_2 b c
  · exact dps_slice_1_3 b c
  · exact dps_slice_2_0 b c
  · exact dps_slice_2_1 b c
  · exact dps_slice_2_2 b c
  · exact dps_slice_2_3 b c
  · exact dps_slice_3_0 b c
  · exact dps_slice_3_1 b c
  · exact dps_slice_3_2 b c
  · exact dps_slice_3_3 b c
end Brent.Paper2
