import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraph

/-! The physical determinant coefficient, rather than an interpolated
or separately chosen witness polynomial, is regular at both root orders. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
open RankSource ModularRegularAt
open Receiving.ActualCubic
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem rowDet_regular (o : Fin 2)
    {A B C : Matrix (Fin 4) (Fin 4) K}
    {A₀ B₀ C₀ : Matrix (Fin 4) (Fin 4) E}
    (ha : MatAt (ctx o) A A₀) (hb : MatAt (ctx o) B B₀)
    (hc : MatAt (ctx o) C C₀) (r : Fin 4 → Fin 3) :
    At (ctx o) (rowDet A B C r) (rowDet A₀ B₀ C₀ r) := by
  unfold rowDet
  rw [SmallDet.det4_eq, SmallDet.det4_eq]
  apply matrix_det
  intro i j
  by_cases h0 : r i = 0
  · simpa only [if_pos h0] using ha i j
  · by_cases h1 : r i = 1
    · simpa only [if_neg h0,if_pos h1] using hb i j
    · simpa only [if_neg h0,if_neg h1] using hc i j

theorem coefficient_ccd_regular (o : Fin 2)
    {A B C : Matrix (Fin 4) (Fin 4) K}
    {A₀ B₀ C₀ : Matrix (Fin 4) (Fin 4) E}
    (ha : MatAt (ctx o) A A₀) (hb : MatAt (ctx o) B B₀)
    (hc : MatAt (ctx o) C C₀) :
    At (ctx o) (coeff A B C).ccd (coeff A₀ B₀ C₀).ccd := by
  simp only [coeff]
  repeat' first
    | apply ModularRegularAt.add
    | apply rowDet_regular
    | assumption

theorem chart_ccd_regular (o : Fin 2) :
    At (ctx o) (chartCoeff base firstRoot secondRoot).ccd
      (chartCoeff anchor (CrossRuling.ell o) (CrossRuling.mu o)).ccd := by
  let l := RankReference.left_regular o
  let m := RankReference.right_regular o
  have ha := matrix_sub (ctx o) m.r l.r
  have hb : MatAt (ctx o) (-PhysicalReference.refU base firstRoot)
      (-PhysicalReference.refU anchor (CrossRuling.ell o)) :=
    fun i j => ModularRegularAt.neg (ctx o) (l.u i j)
  have hc := m.u
  unfold chartCoeff chartConstant difference
  exact ModularRegularAt.sub (ctx o)
    (coefficient_ccd_regular o (block (ctx o) ha 0)
      (block (ctx o) hb 0) (block (ctx o) hc 0))
    (coefficient_ccd_regular o (block (ctx o) ha 1)
      (block (ctx o) hb 1) (block (ctx o) hc 1))

/-- Exact residues of the physical 4x4 row determinant expansion.
Both marks use the actual source, not substituted reference matrices. -/
theorem ccd_mark_zero_order :
    (chartCoeff anchor (CrossRuling.ell 0) (CrossRuling.mu 0)).ccd =
      (124 : E) := by decide +kernel

theorem ccd_mark_one_order :
    (chartCoeff anchor (CrossRuling.ell 1) (CrossRuling.mu 1)).ccd =
      (881 : E) := by decide +kernel

theorem ccd_mark_nonzero (o : Fin 2) :
    (chartCoeff anchor (CrossRuling.ell o) (CrossRuling.mu o)).ccd ≠ 0 := by
  fin_cases o
  · rw [ccd_mark_zero_order]; decide
  · rw [ccd_mark_one_order]; decide

theorem actual_ccd_nonzero : (chartCoeff base firstRoot secondRoot).ccd ≠ 0 :=
  generic_ne (chart_ccd_regular 0) (ccd_mark_nonzero 0)

theorem actual_ccd_local_unit (o : Fin 2) :
    ∃ r : Local o, emb o r = (chartCoeff base firstRoot secondRoot).ccd ∧
      mark o r = (chartCoeff anchor (CrossRuling.ell o) (CrossRuling.mu o)).ccd ∧
      IsUnit r :=
  lifted_unit (chart_ccd_regular o) (ccd_mark_nonzero o)

/-- Five-coefficient cross reductions on the actual ordered generic
cover, no chart or pivot hypotheses left at the call site. -/
theorem actual_left_five (a b : K) (h : Fin 2) (i j : Fin 8) :
    Receiving.ActualCrossReduction.Five
      (Receiving.ActualCrossReduction.leftReduced base (orderedInput a b)
        firstRoot secondRoot h i j) :=
  Receiving.ActualCrossReduction.left_five
    (actual_openChart a b) actual_ccd_nonzero h i j

theorem actual_right_five (a b : K) (h : Fin 2) (i j : Fin 8) :
    Receiving.ActualCrossReduction.Five
      (Receiving.ActualCrossReduction.rightReduced base (orderedInput a b)
        firstRoot secondRoot h i j) :=
  Receiving.ActualCrossReduction.right_five
    (actual_openChart a b) actual_ccd_nonzero h i j

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
