import Brent.CoordinateRing
import Brent.Paper2.TensorSlices.Binary0
import Brent.Paper2.TensorSlices.Binary1
import Brent.Paper2.TensorSlices.Binary2
import Brent.Paper2.TensorSlices.Binary3
namespace Brent.Paper2
open scoped BigOperators

theorem binary_solves (p : BinaryPoint) : (binary p).Solves := by
  intro a b c
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> first
  | exact binary_slice_0_0 p b c
  | exact binary_slice_0_1 p b c
  | exact binary_slice_0_2 p b c
  | exact binary_slice_0_3 p b c
  | exact binary_slice_1_0 p b c
  | exact binary_slice_1_1 p b c
  | exact binary_slice_1_2 p b c
  | exact binary_slice_1_3 p b c
  | exact binary_slice_2_0 p b c
  | exact binary_slice_2_1 p b c
  | exact binary_slice_2_2 p b c
  | exact binary_slice_2_3 p b c
  | exact binary_slice_3_0 p b c
  | exact binary_slice_3_1 p b c
  | exact binary_slice_3_2 p b c
  | exact binary_slice_3_3 p b c

noncomputable abbrev BinaryLocalRing (p : BinaryPoint) := PointLocalRing (binary p) (binary_solves p)


end Brent.Paper2
