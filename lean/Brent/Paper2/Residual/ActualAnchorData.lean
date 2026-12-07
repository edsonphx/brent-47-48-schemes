import Brent.Paper2.Residual.ActualAnchorInputData
import Brent.Paper2.Spectral.TransferJacobian
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! The actual u=1 anchor, reduced from the rational source archive
SHA256 671eda94983d5fb0743337c570ed269f556c6c65cd2f5888e1a7457b548f8764.
This is the modular input, not a claim of generic characteristic-zero
compatibility. The rational source binding is a separate obligation. -/
namespace Brent.Paper2.Residual.ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem selected_value (i : Fin 172) :
    (selected i).val =
      if i.val < 28 then i.val 
      else if i.val < 56 then i.val+4 
      else if i.val < 64 then i.val+8 
      else if i.val < 72 then i.val+32 
      else if i.val < 132 then i.val+56 
      else i.val+60 := by
  fin_cases i <;> rfl

private theorem omitted_value (i : Fin 84) :
    (omitted i).val =
      if i.val < 4 then i.val+28 
      else if i.val < 8 then i.val+56 
      else if i.val < 32 then i.val+64 
      else if i.val < 56 then i.val+72 
      else if i.val < 60 then i.val+132 
      else i.val+172 := by
  fin_cases i <;> rfl

private theorem selected_ne_omitted (i : Fin 172) (j : Fin 84) :
    selected i ≠ omitted j := by
  intro h
  have he := congrArg Fin.val h
  rw [selected_value, omitted_value] at he
  have hi := i.isLt
  have hj := j.isLt
  split_ifs at he <;> omega

private theorem selected_or_omitted (e : Fin 256) :
    (∃ i, selected i = e) ∨ (∃ j, omitted j = e) := by
  have he := e.isLt
  by_cases h0 : e.val < 28
  · refine Or.inl ⟨⟨e.val, by omega⟩, ?_⟩
    apply Fin.ext
    rw [selected_value]
    dsimp only
    split_ifs <;> omega
  by_cases h1 : e.val < 32
  · refine Or.inr ⟨⟨e.val-28, by omega⟩, ?_⟩
    apply Fin.ext
    rw [omitted_value]
    dsimp only
    split_ifs <;> omega
  by_cases h2 : e.val < 60
  · refine Or.inl ⟨⟨e.val-4, by omega⟩, ?_⟩
    apply Fin.ext
    rw [selected_value]
    dsimp only
    split_ifs <;> omega
  by_cases h3 : e.val < 64
  · refine Or.inr ⟨⟨e.val-56, by omega⟩, ?_⟩
    apply Fin.ext
    rw [omitted_value]
    dsimp only
    split_ifs <;> omega
  by_cases h4 : e.val < 72
  · refine Or.inl ⟨⟨e.val-8, by omega⟩, ?_⟩
    apply Fin.ext
    rw [selected_value]
    dsimp only
    split_ifs <;> omega
  by_cases h5 : e.val < 96
  · refine Or.inr ⟨⟨e.val-64, by omega⟩, ?_⟩
    apply Fin.ext
    rw [omitted_value]
    dsimp only
    split_ifs <;> omega
  by_cases h6 : e.val < 104
  · refine Or.inl ⟨⟨e.val-32, by omega⟩, ?_⟩
    apply Fin.ext
    rw [selected_value]
    dsimp only
    split_ifs <;> omega
  by_cases h7 : e.val < 128
  · refine Or.inr ⟨⟨e.val-72, by omega⟩, ?_⟩
    apply Fin.ext
    rw [omitted_value]
    dsimp only
    split_ifs <;> omega
  by_cases h8 : e.val < 188
  · refine Or.inl ⟨⟨e.val-56, by omega⟩, ?_⟩
    apply Fin.ext
    rw [selected_value]
    dsimp only
    split_ifs <;> omega
  by_cases h9 : e.val < 192
  · refine Or.inr ⟨⟨e.val-132, by omega⟩, ?_⟩
    apply Fin.ext
    rw [omitted_value]
    dsimp only
    split_ifs <;> omega
  by_cases h10 : e.val < 232
  · refine Or.inl ⟨⟨e.val-60, by omega⟩, ?_⟩
    apply Fin.ext
    rw [selected_value]
    dsimp only
    split_ifs <;> omega
  refine Or.inr ⟨⟨e.val-172, by omega⟩, ?_⟩
  apply Fin.ext
  rw [omitted_value]
  dsimp only
  split_ifs <;> omega

theorem partition : ∀ e : Fin 256,
    (∃ i, selected i=e) ↔ ¬ ∃ j, omitted j=e := by
  intro e
  constructor
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    exact selected_ne_omitted i j hj.symm
  · intro he
    rcases selected_or_omitted e with hs | ho
    · exact hs
    · exact False.elim (he ho)
end Brent.Paper2.Residual.ActualAnchor
