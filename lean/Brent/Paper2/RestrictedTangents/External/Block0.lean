import Brent.Paper2.RestrictedTangents.External.Soundness

namespace Brent.Paper2.RestrictedTangents.External
open Brent.Paper2.Early.RationalFamilies
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row_0_0 : ∀ b c : Entry,
    differentialCheck (0,0) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

theorem row_0_1 : ∀ b c : Entry,
    differentialCheck (0,1) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

theorem row_0_2 : ∀ b c : Entry,
    differentialCheck (0,2) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

theorem row_0_3 : ∀ b c : Entry,
    differentialCheck (0,3) b c = true := by
  intro b
  rcases b with ⟨k,l⟩
  fin_cases k <;> fin_cases l <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External
