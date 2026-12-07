import Brent.Paper2.RestrictedTangents.External.Soundness

namespace Brent.Paper2.RestrictedTangents.External
open Brent.Paper2.Early.RationalFamilies
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row_1_0 : ∀ b c : Entry,
    differentialCheck (1,0) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

theorem row_1_1 : ∀ b c : Entry,
    differentialCheck (1,1) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

theorem row_1_2 : ∀ b c : Entry,
    differentialCheck (1,2) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

theorem row_1_3 : ∀ b c : Entry,
    differentialCheck (1,3) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External
