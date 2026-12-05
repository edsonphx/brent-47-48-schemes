import Brent.Paper2.Residual.ActualAnchorNaturalMinorFirstRow
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows001To008
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows009To016
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows017To024
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows025To032
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows033To040
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows041To048
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows049To056
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows057To064
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows065To072
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows073To080
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows081To088
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows089To096
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows097To104
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows105To112
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows113To120
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows121To128
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows129To136
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows137To144
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows145To152
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows153To160
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows161To168
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntryRows.Rows169To171
import Lean.Elab.Tactic.Omega

/-! Assemble the existing natural scalar-entry row certificates.
No physical matrix or new numerical replay occurs in this module. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinorAssembly
open NaturalMinor

private theorem from_block (start count : Nat) (i j : Fin 172)
    (hstart : start≤i.val) (hend : i.val<start+count)
    (h : ∀ k : Fin count, ∀ j : Fin 172,
      value (Fin.ofNat 172 (k.val+start)) j % 3943 =
        NaturalProduct.naturalEntry NaturalProduct.minorRows
          (Fin.ofNat 172 (k.val+start)).val j.val % 3943) :
    value i j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val j.val % 3943 := by
  let k : Fin count := ⟨i.val-start,by omega⟩
  have hi : Fin.ofNat 172 (k.val+start)=i := by
    apply Fin.ext
    change (i.val-start+start)%172=i.val
    rw [Nat.sub_add_cancel hstart,Nat.mod_eq_of_lt i.isLt]
  simpa only [hi] using h k j

/-- Every existing scalar entry has the original packed minor residue. -/
theorem residue (i j : Fin 172) :
    value i j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val j.val % 3943 := by
  by_cases hzero : i.val=0
  · have hi : i=0 := Fin.ext hzero
    subst i
    exact row_zero j
  by_cases h8 : i.val<9
  · exact from_block 1 8 i j (by omega) h8 rows_1_8
  by_cases h16 : i.val<17
  · exact from_block 9 8 i j (by omega) h16 rows_9_16
  by_cases h24 : i.val<25
  · exact from_block 17 8 i j (by omega) h24 rows_17_24
  by_cases h32 : i.val<33
  · exact from_block 25 8 i j (by omega) h32 rows_25_32
  by_cases h40 : i.val<41
  · exact from_block 33 8 i j (by omega) h40 rows_33_40
  by_cases h48 : i.val<49
  · exact from_block 41 8 i j (by omega) h48 rows_41_48
  by_cases h56 : i.val<57
  · exact from_block 49 8 i j (by omega) h56 rows_49_56
  by_cases h64 : i.val<65
  · exact from_block 57 8 i j (by omega) h64 rows_57_64
  by_cases h72 : i.val<73
  · exact from_block 65 8 i j (by omega) h72 rows_65_72
  by_cases h80 : i.val<81
  · exact from_block 73 8 i j (by omega) h80 rows_73_80
  by_cases h88 : i.val<89
  · exact from_block 81 8 i j (by omega) h88 rows_81_88
  by_cases h96 : i.val<97
  · exact from_block 89 8 i j (by omega) h96 rows_89_96
  by_cases h104 : i.val<105
  · exact from_block 97 8 i j (by omega) h104 rows_97_104
  by_cases h112 : i.val<113
  · exact from_block 105 8 i j (by omega) h112 rows_105_112
  by_cases h120 : i.val<121
  · exact from_block 113 8 i j (by omega) h120 rows_113_120
  by_cases h128 : i.val<129
  · exact from_block 121 8 i j (by omega) h128 rows_121_128
  by_cases h136 : i.val<137
  · exact from_block 129 8 i j (by omega) h136 rows_129_136
  by_cases h144 : i.val<145
  · exact from_block 137 8 i j (by omega) h144 rows_137_144
  by_cases h152 : i.val<153
  · exact from_block 145 8 i j (by omega) h152 rows_145_152
  by_cases h160 : i.val<161
  · exact from_block 153 8 i j (by omega) h160 rows_153_160
  by_cases h168 : i.val<169
  · exact from_block 161 8 i j (by omega) h168 rows_161_168
  exact from_block 169 3 i j (by omega) i.isLt rows_169_171

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinorAssembly
