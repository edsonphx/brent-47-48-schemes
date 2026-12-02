import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Monomial counts in Proposition `prop:jets` (paper.tex, lines 242-262)

"Counting degree-`d` monomials gives `binom(150+d, d)`" and the displayed
Hilbert function `(1, 151, 11476, 585276, 22533126, 698526906, 18161699556)`
of `Q[z_1,…,z_151]/(z)^7` in degrees zero through six. Degree-`d`
monomials in 151 variables are the multisets `Sym (Fin 151) d`.

Also the jet-solver counts `binom(9+d, d)`: 715, 2002, 5005 and 11440 at
degrees four to seven, and the coefficient-vector counts
`10, 55, 220, 715, 2002, 5005` (monomials of degree `d` in ten variables).

The isomorphism `A/m^7 ≅ Q[z]/(z)^7` itself needs the archived jet
certificate (dps48-jets-Q.npz) and is not proved here.
-/
namespace Brent.Paper2.Early.JetCounts

theorem monomial_count (d : ℕ) : Fintype.card (Sym (Fin 151) d) = (150 + d).choose d := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

theorem hilbert_0 : (150 + 0).choose 0 = 1 := by decide
theorem hilbert_1 : (150 + 1).choose 1 = 151 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide
theorem hilbert_2 : (150 + 2).choose 2 = 11476 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide
theorem hilbert_3 : (150 + 3).choose 3 = 585276 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide
theorem hilbert_4 : (150 + 4).choose 4 = 22533126 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide
theorem hilbert_5 : (150 + 5).choose 5 = 698526906 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide
theorem hilbert_6 : (150 + 6).choose 6 = 18161699556 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide

/-- Coefficient vectors per degree in ten transverse variables. -/
theorem ten_variable_counts :
    Fintype.card (Sym (Fin 10) 1) = 10 ∧ Fintype.card (Sym (Fin 10) 2) = 55 ∧
    Fintype.card (Sym (Fin 10) 3) = 220 ∧ Fintype.card (Sym (Fin 10) 4) = 715 ∧
    Fintype.card (Sym (Fin 10) 5) = 2002 ∧ Fintype.card (Sym (Fin 10) 6) = 5005 ∧
    Fintype.card (Sym (Fin 10) 7) = 11440 := by
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

end Brent.Paper2.Early.JetCounts
