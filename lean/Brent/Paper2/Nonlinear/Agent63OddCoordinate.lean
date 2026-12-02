import Brent.Paper2.Nonlinear.Agent44OddClosureFinal
import Brent.Paper2.Nonlinear.Agent55OddRankAlternative

/-! Agent 63: isolate the actual scalar obstruction in the alternative
odd-rank closure. The coefficient uses the same cubic reduction as
the physical odd remainder. -/
namespace Brent.Paper2.Nonlinear.Agent63OddCoordinate

open Receiving PhysicalSource
open Receiving.ActualCrossReduction Receiving.ActualCrossQuotient
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent44OddClosure

noncomputable section
local instance : DecidableEq K := Classical.decEq K

def raw00 :=
  Receiving.Agent29FinalRemainder.unreduced base
    (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot 0 0 0

def cubic :=
  Receiving.ActualCubic.chartCoeff base firstRoot secondRoot

theorem coordinate_expansion :
    vector 0 = raw00.c - raw00.ccd / cubic.ccd * cubic.c := by
  rfl

theorem coordinate_zero_of_cleared
    (hq : cubic.ccd ≠ 0)
    (h : cubic.ccd * raw00.c = cubic.c * raw00.ccd) :
    vector 0 = 0 := by
  rw [coordinate_expansion]
  apply sub_eq_zero.mpr
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hq).mpr
  calc
    raw00.c * cubic.ccd = cubic.ccd * raw00.c := mul_comm _ _
    _ = cubic.c * raw00.ccd := h
    _ = raw00.ccd * cubic.c := mul_comm _ _

theorem oddZeros_of_coordinate
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hB : BoundaryClosure)
    (h3 : CubicRulingClosure)
    (hcoord : vector 0 = 0) :
    Agent33MarkedDescentChart.OddZeros := by
  apply vector_is_marked.mpr
  apply Agent55OddRankAlternative.physical_kernel_of_rows vector (interior_rows hx)
  · intro i
    rw [← evalIndex_decode i,boundary_physical_binding]
    rw [hB _] <;> rfl
  · intro i hi hj
    by_cases hin : i.val < 232
    · exact infinity_rows i hi hin
    · have h104 : ¬i.val < 104 := by omega
      have h168 : ¬i.val < 168 := by omega
      simp only [Agent30OddRankPolynomial.row,if_neg h104,if_neg h168,if_neg hin,if_pos hj]
      rw [cubic_row_exact,h3 _] <;> rfl
  · exact hcoord

end
end Brent.Paper2.Nonlinear.Agent63OddCoordinate
