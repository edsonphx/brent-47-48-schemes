import Brent.Paper2.Early.RationalFamilies.Chart1Data

namespace Brent.Paper2.Early.RationalFamilies.Chart1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkRow0 : ∀ b c : Entry, check family (0, 0) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow1 : ∀ b c : Entry, check family (0, 1) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow2 : ∀ b c : Entry, check family (0, 2) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow3 : ∀ b c : Entry, check family (0, 3) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow4 : ∀ b c : Entry, check family (1, 0) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow5 : ∀ b c : Entry, check family (1, 1) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow6 : ∀ b c : Entry, check family (1, 2) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow7 : ∀ b c : Entry, check family (1, 3) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow8 : ∀ b c : Entry, check family (2, 0) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow9 : ∀ b c : Entry, check family (2, 1) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow10 : ∀ b c : Entry, check family (2, 2) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow11 : ∀ b c : Entry, check family (2, 3) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow12 : ∀ b c : Entry, check family (3, 0) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow13 : ∀ b c : Entry, check family (3, 1) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow14 : ∀ b c : Entry, check family (3, 2) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checkRow15 : ∀ b c : Entry, check family (3, 3) b c = true := by
  intro b
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checks : ∀ a b c : Entry, check family a b c = true := by
  intro a
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact checkRow0
  · exact checkRow1
  · exact checkRow2
  · exact checkRow3
  · exact checkRow4
  · exact checkRow5
  · exact checkRow6
  · exact checkRow7
  · exact checkRow8
  · exact checkRow9
  · exact checkRow10
  · exact checkRow11
  · exact checkRow12
  · exact checkRow13
  · exact checkRow14
  · exact checkRow15

theorem solves {K : Type*} [Field K] (t : K) (h : eval t family.den ≠ 0) :
    (point family t).Solves := solves_of_checks family t checks h

end Brent.Paper2.Early.RationalFamilies.Chart1
