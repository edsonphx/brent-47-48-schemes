import Brent.Paper2.Nonlinear.GenericCrossRank128

/-! Historical independent audit of the C195-F restricted cross minor.
The retained columns are 16..95 and 112..159, and the independently
replayed determinants are 996 and 674 modulo 1013. The checked
restricted certificate now lives in GenericCrossRank128; preserve
the original Agent 45 interface without repeating the computation. -/
namespace Brent.Paper2.Nonlinear.Agent45ExactAuditRestrictedCross
open scoped BigOperators
open MvPolynomial CrossPolynomialOperator
open Agent30OddRankSource
open GenericCrossRank128 (axisColumn selected witness coords rowIndex point row80 polyRow80)
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

abbrev retained := GenericCrossRank128.retained
abbrev splitColumn := GenericCrossRank128.splitColumn

theorem partition_left : Function.LeftInverse splitColumn
    (Sum.elim retained axisColumn) := GenericCrossRank128.partition_left

theorem partition_right : Function.RightInverse splitColumn
    (Sum.elim retained axisColumn) := GenericCrossRank128.partition_right

abbrev partition := GenericCrossRank128.partition

theorem selected_injective : Function.Injective selected :=
  GenericCrossRank128.selected_injective

abbrev restrictedMinor := GenericCrossRank128.restrictedMinor
abbrev restrictedInverse := GenericCrossRank128.restrictedInverse

theorem restricted_inverse_entries : ∀ g : Fin 2, ∀ i j : Fin 128,
    (restrictedInverse g * restrictedMinor g) i j =
      (1 : OddRuling.M 128) i j :=
  GenericCrossRank128.restricted_inverse_entries

theorem restricted_det_ne (g : Fin 2) : (restrictedMinor g).det ≠ 0 :=
  GenericCrossRank128.restricted_det_ne g

theorem restricted_entry (g : Fin 2) (i k : Fin 128) :
    restrictedMinor g i k =
      row80 witness g (coords ⟨i.val, by omega⟩).1
        (coords ⟨i.val, by omega⟩).2
        (rowIndex ⟨i.val, by omega⟩) (retained k) :=
  GenericCrossRank128.restricted_entry g i k

theorem residue_kernel (g : Fin 2) (w : Fin 160 → E)
    (hw : ∀ i : Fin 160,
      (∑ k : Fin 160, row80 witness g (coords i).1 (coords i).2
        (rowIndex i) k * w k) = 0) : w = 0 :=
  GenericCrossRank128.residue_kernel g w hw

theorem restricted_kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* E) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (g : Fin 2) (ha : a.map s = witness)
    (v : Fin 160 → L)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160, v k • MvPolynomial.map j (polyRow80 a g i k)) :
    v = 0 :=
  GenericCrossRank128.kernel s j hj a g ha v hv

end Brent.Paper2.Nonlinear.Agent45ExactAuditRestrictedCross
