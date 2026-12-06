import Brent.Paper2.Rank.Original

/-! Kernel-bound, term-local bit masks for the C3 source.
Only terms 38–44 are specialized. Other terms retain their original
definitions. The masks are untrusted data until all field equalities
below have been checked by Lean; the original Jacobian is unchanged. -/
namespace Brent.Paper2.Rank.InverseCertificates.C3
open Brent Brent.Paper2
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def termMask (s : Term47) (m : Mode) : Option Nat :=
  match s.val, m with
  | 38, .u => some 0x0550
  | 38, .v => some 0x0220
  | 38, .w => some 0x5d6b
  | 39, .u => some 0x955b
  | 39, .v => some 0x000d
  | 39, .w => some 0x3303
  | 40, .u => some 0x0ee0
  | 40, .v => some 0xfdd0
  | 40, .w => some 0x9349
  | 41, .u => some 0x8578
  | 41, .v => some 0x0228
  | 41, .w => some 0x7f69
  | 42, .u => some 0x2022
  | 42, .v => some 0x8aa0
  | 42, .w => some 0x7d49
  | 43, .u => some 0xa66a
  | 43, .v => some 0x8d50
  | 43, .w => some 0xdd49
  | 44, .u => some 0xe00e
  | 44, .v => some 0x8a80
  | 44, .w => some 0xe449
  | _, _ => none

private def maskedEntry (fallback : Term47 → MatEntry → Int) (m : Mode)
    (s : Term47) (a : MatEntry) : Int :=
  match termMask s m with
  | some mask => if mask.testBit (entryIndex a) then 1 else 0
  | none => fallback s a

private def maskedPoint : Decomposition Int Vertex Term47 where
  u := maskedEntry (binaryInt .c3).u .u
  v := maskedEntry (binaryInt .c3).v .v
  w := maskedEntry (binaryInt .c3).w .w

private theorem maskedU_eq : maskedPoint.u = (binaryInt .c3).u := by
  funext s a
  fin_cases s
  all_goals
    first
    | rfl
    | rcases a with ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> decide +kernel

private theorem maskedV_eq : maskedPoint.v = (binaryInt .c3).v := by
  funext s a
  fin_cases s
  all_goals
    first
    | rfl
    | rcases a with ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> decide +kernel

private theorem maskedW_eq : maskedPoint.w = (binaryInt .c3).w := by
  funext s a
  fin_cases s
  all_goals
    first
    | rfl
    | rcases a with ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> decide +kernel

private theorem point_eq_of_fields (p q : Decomposition Int Vertex Term47)
    (hu : p.u = q.u) (hv : p.v = q.v) (hw : p.w = q.w) : p = q := by
  cases p with
  | mk u v w =>
    cases q with
    | mk u' v' w' =>
      change u = u' at hu
      change v = v' at hv
      change w = w' at hw
      cases hu
      cases hv
      cases hw
      rfl

private theorem maskedPoint_eq : maskedPoint = binaryInt .c3 :=
  point_eq_of_fields _ _ maskedU_eq maskedV_eq maskedW_eq

def maskedOriginal (i : Fin 2256) : SparseRow.Row :=
  sparseJacobianColumn maskedPoint ((variableNumber 47).symm i)

/-- All optimized checks use exactly the original signed sparse columns. -/
theorem maskedOriginal_eq : maskedOriginal = binaryOriginal .c3 := by
  funext i
  unfold maskedOriginal binaryOriginal
  rw [maskedPoint_eq]

end Brent.Paper2.Rank.InverseCertificates.C3
