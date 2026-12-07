import Brent.Paper2.Nonlinear.CrossSecondLowerRootSampleBindings

/-! Computational normalization of the unchanged second-root lower cross minor,
including its ruling rows and diagonal first-jet rows. -/

namespace Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
open CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def selectedRulingRow (i : Fin 16) (j : Fin 160) : F :=
  if j.val = i.val then 19
  else if j.val = 96 + i.val then -182 else 0

def selectedDiagonalRow (i : Fin 32) (j : Fin 160) : F :=
  if i.val / 16 = j.val / 80 ∧ i.val % 16 = j.val % 16 then
    mon 283 279 (Fin.ofNat 5 (j.val / 16))
  else 0

theorem left_ruling_determinant : SmallDet.det4 (block (leftRef 1).r 1) = 19 := by
  rw [leftRef_table]
  decide +kernel

theorem right_ruling_determinant : SmallDet.det4 (block (rightRef 1).r 1) = 182 := by
  rw [rightRef_table]
  decide +kernel

theorem first_diagonal_parameter : ell 1 / A = 283 := by decide +kernel

theorem second_diagonal_parameter : mu 1 / A = 279 := by
  rw [mu_one_value]
  decide +kernel

theorem rulingRow_binding (i : Fin 16) (j : Fin 160) :
    rulingRow 1 1 i j = selectedRulingRow i j := by
  simp only [rulingRow, selectedRulingRow,
    left_ruling_determinant, right_ruling_determinant]

theorem diagonalRow_binding (i : Fin 32) (j : Fin 160) :
    diagonalRow 1 i j = selectedDiagonalRow i j := by
  simp only [diagonalRow, selectedDiagonalRow,
    first_diagonal_parameter, second_diagonal_parameter]

theorem selected_sample_bounds : ∀ i : Fin 160,
    (selected i).val < 960 →
      (selected i).val / 48 < 7 ∧ (selected i).val % 48 < 32 := by
  decide +kernel

def normalizedMinor : M 160 := fun i j =>
  let r := (selected i).val
  if r < 960 then
    pointRow (selectedSample (Fin.ofNat 7 (r / 48))) (Fin.ofNat 48 r) j
  else if r < 976 then selectedRulingRow (Fin.ofNat 16 (r - 960)) j
  else selectedDiagonalRow (Fin.ofNat 32 (r - 976)) j

theorem minor_normalization : minor 1 1 = normalizedMinor := by
  apply Matrix.ext
  intro i j
  change operator 1 1 (selected i) j = normalizedMinor i j
  by_cases h : (selected i).val < 960
  · have hb := selected_sample_bounds i h
    have hk : Fin.ofNat 20 ((selected i).val / 48) =
        Fin.ofNat 20 (Fin.ofNat 7 ((selected i).val / 48)).val := by
      simp only [Fin.ofNat, Nat.mod_eq_of_lt hb.1]
    have hi : (Fin.ofNat 48 (selected i).val).val < 32 := hb.2
    simp only [operator, normalizedMinor, h, ite_true]
    rw [hk]
    exact pointRow_binding _ _ _ hi
  · simp only [operator, normalizedMinor, h, ite_false]
    split_ifs
    · exact rulingRow_binding _ _
    · exact diagonalRow_binding _ _

end Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
