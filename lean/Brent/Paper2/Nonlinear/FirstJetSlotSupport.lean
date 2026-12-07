import Brent.Paper2.Nonlinear.FirstJetSlotDegree
import Brent.Paper2.Nonlinear.FirstJetSlotSamplesZero
import Brent.Paper2.Nonlinear.FirstJetSlotSamplesOne
import Brent.Paper2.Nonlinear.FirstJetSlotSamplesNegOne
import Brent.Paper2.Nonlinear.FirstJetSlotSamplesTwo
import Brent.Paper2.Nonlinear.FirstJetSlotSamplesNegTwo
import Mathlib.Tactic.LinearCombination

/-! Exact support of the original source slots from a proved separate
quartic degree bound. The literal source factor is restored by multiplication. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

namespace FirstJetSlotRemainder

theorem residue_zero (p : Base K) (d : Fin 2) (h i : Fin 4) :
    residue p d h i=0 := by
  apply residue_zero_of_grid
  intro a b
  fin_cases a
  · fin_cases b
    · exact sample_zero_zero p d h i
    · exact sample_zero_one p d h i
    · exact sample_zero_neg_one p d h i
    · exact sample_zero_two p d h i
    · exact sample_zero_neg_two p d h i
  · fin_cases b
    · exact sample_one_zero p d h i
    · exact sample_one_one p d h i
    · exact sample_one_neg_one p d h i
    · exact sample_one_two p d h i
    · exact sample_one_neg_two p d h i
  · fin_cases b
    · exact sample_neg_one_zero p d h i
    · exact sample_neg_one_one p d h i
    · exact sample_neg_one_neg_one p d h i
    · exact sample_neg_one_two p d h i
    · exact sample_neg_one_neg_two p d h i
  · fin_cases b
    · exact sample_two_zero p d h i
    · exact sample_two_one p d h i
    · exact sample_two_neg_one p d h i
    · exact sample_two_two p d h i
    · exact sample_two_neg_two p d h i
  · fin_cases b
    · exact sample_neg_two_zero p d h i
    · exact sample_neg_two_one p d h i
    · exact sample_neg_two_neg_one p d h i
    · exact sample_neg_two_two p d h i
    · exact sample_neg_two_neg_two p d h i

end FirstJetSlotRemainder

namespace FirstJetSlots
open scoped BigOperators

theorem Zsum_slots (p : Base K) (d : Fin 2) (h i : Fin 4) :
    12*Zsum p d h i=p.s*p.r^2*∑ j : Fin 4,slot p j*zslot p d h i j := by
  have hz := FirstJetSlotRemainder.residue_zero p d h i
  unfold FirstJetSlotRemainder.residue at hz
  rw [FirstJetSlotRemainder.Zsum_factor]
  linear_combination p.r*hz

end FirstJetSlots
end Brent.Paper2.Nonlinear.Receiving
