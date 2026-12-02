import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsCubic
import Brent.Paper2.Nonlinear.Agent31GraphRankCross

/-! The graph-specialized cubic pivot is computed on the reconstructed
physical reference pencils at the actual graph roots. This is a different
localization from the generic ordered cover. -/
namespace Brent.Paper2.Nonlinear.Agent34PhysicalUnitsGraphPivot
open ModularRegularAt
open Receiving.ActualCubic
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem rowDet_at {R F L : Type*} [CommRing R] [Field F] [Field L]
    [DecidableEq F] [DecidableEq L] (C₀ : Context R F L)
    {A B C : Matrix (Fin 4) (Fin 4) F}
    {A₀ B₀ C₀ : Matrix (Fin 4) (Fin 4) L}
    (ha : MatAt C₀ A A₀) (hb : MatAt C₀ B B₀)
    (hc : MatAt C₀ C C₀) (r : Fin 4 → Fin 3) :
    At C₀ (rowDet A B C r) (rowDet A₀ B₀ C₀ r) := by
  unfold rowDet
  rw [SmallDet.det4_eq, SmallDet.det4_eq]
  apply matrix_det
  intro i j
  by_cases h0 : r i = 0
  · simpa only [if_pos h0] using ha i j
  · by_cases h1 : r i = 1
    · simpa only [if_neg h0,if_pos h1] using hb i j
    · simpa only [if_neg h0,if_neg h1] using hc i j

theorem coefficient_ccd_at {R F L : Type*} [CommRing R] [Field F] [Field L]
    [DecidableEq F] [DecidableEq L] (C₀ : Context R F L)
    {A B C : Matrix (Fin 4) (Fin 4) F}
    {A₀ B₀ C₀ : Matrix (Fin 4) (Fin 4) L}
    (ha : MatAt C₀ A A₀) (hb : MatAt C₀ B B₀)
    (hc : MatAt C₀ C C₀) :
    At C₀ (coeff A B C).ccd (coeff A₀ B₀ C₀).ccd := by
  simp only [coeff]
  repeat' first
    | apply ModularRegularAt.add
    | apply rowDet_at
    | assumption


variable (o : Fin 2)
local instance : DecidableEq (Agent31GraphRankLocal.L o) := Classical.decEq _

def graphCCD : Agent31GraphRankLocal.L o :=
  let l := graphRoot o
  let m := graphOther o
  let A := Agent31GraphRankCross.refR o m-Agent31GraphRankCross.refR o l
  let B := -Agent31GraphRankCross.refU o l
  let C := Agent31GraphRankCross.refU o m
  (coeff (Receiving.block A 0) (Receiving.block B 0) (Receiving.block C 0)).ccd-
  (coeff (Receiving.block A 1) (Receiving.block B 1) (Receiving.block C 1)).ccd

theorem graphCCD_regular :
    At (context o) (graphCCD o)
      (chartCoeff anchor (CrossRuling.ell o) (CrossRuling.mu o)).ccd := by
  let l := Agent31GraphRankCross.left_regular o
  let m := Agent31GraphRankCross.right_regular o
  have ha := matrix_sub (context o) m.r l.r
  have hb : MatAt (context o) (-Agent31GraphRankCross.refU o (graphRoot o))
      (-PhysicalReference.refU anchor (CrossRuling.ell o)) :=
    fun i j => ModularRegularAt.neg (context o) (l.u i j)
  have hc := m.u
  unfold graphCCD chartCoeff chartConstant difference
  exact ModularRegularAt.sub (context o)
    (coefficient_ccd_at (context o) (block (context o) ha 0)
      (block (context o) hb 0) (block (context o) hc 0))
    (coefficient_ccd_at (context o) (block (context o) ha 1)
      (block (context o) hb 1) (block (context o) hc 1))

theorem graphCCD_ne : graphCCD o ≠ 0 :=
  regular_ne o (graphCCD_regular o) (Agent34PhysicalUnits.ccd_mark_nonzero o)

theorem graphCCD_unit :
    ∃ r : Agent31GraphRankLocal.R o, embed o r=graphCCD o ∧ IsUnit r := by
  obtain ⟨r,he,hm⟩ := graphCCD_regular o
  exact ⟨r,he,(context o).unit r (by rw [hm]; exact Agent34PhysicalUnits.ccd_mark_nonzero o)⟩

theorem graph_left_ref_ne :
    (Agent31GraphRankCross.refR o (graphRoot o)).det ≠ 0 :=
  regular_ne o (matrix_det (context o) (Agent31GraphRankCross.left_regular o).r)
    (by fin_cases o <;> decide)

theorem graph_right_ref_ne :
    (Agent31GraphRankCross.refR o (graphOther o)).det ≠ 0 :=
  regular_ne o (matrix_det (context o) (Agent31GraphRankCross.right_regular o).r)
    (by fin_cases o <;> decide)

theorem graph_omega_ne : (Agent31GraphRankCross.sourceOm o).det ≠ 0 :=
  regular_ne o (matrix_det (context o) (Agent31GraphRankCross.sourceOm_regular o))
    (by decide)

theorem graph_left_gram_ne :
    ((Agent31GraphRankCross.refR o (graphRoot o)).transpose *
      Agent31GraphRankCross.sourceOm o).det ≠ 0 := by
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (graph_left_ref_ne o) (graph_omega_ne o)

theorem graph_right_gram_ne :
    ((Agent31GraphRankCross.refR o (graphOther o)).transpose *
      Agent31GraphRankCross.sourceOm o).det ≠ 0 := by
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (graph_right_ref_ne o) (graph_omega_ne o)

end
end Brent.Paper2.Nonlinear.Agent34PhysicalUnitsGraphPivot
