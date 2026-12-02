import Brent.Paper2.Nonlinear.Agent52PhysicalUnits

/-! The graph cubic pivot is regular at the two ordered graph
components. This is a separate construction from the generic pivot:
the graph roots are not the independent seventh coordinate. -/
namespace Brent.Paper2.Nonlinear.Agent52GraphPivot

open Receiving Receiving.ActualCubic ModularRegularAt
open Agent27RankSource (anchor E)
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L context regular_ne)
open Agent31GraphRankPhysical (physicalBase)
open scoped BigOperators

noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem rowDet_at {R F k : Type*} [CommRing R] [Field F] [Field k]
    (C : Context R F k)
    {A B D : Matrix (Fin 4) (Fin 4) F}
    {A₀ B₀ D₀ : Matrix (Fin 4) (Fin 4) k}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀)
    (hd : MatAt C D D₀) (r : Fin 4 → Fin 3) :
    At C (rowDet A B D r) (rowDet A₀ B₀ D₀ r) := by
  unfold rowDet
  rw [SmallDet.det4_eq, SmallDet.det4_eq]
  apply matrix_det
  intro i j
  by_cases h0 : r i = 0
  · simpa only [if_pos h0] using ha i j
  · by_cases h1 : r i = 1
    · simpa only [if_neg h0, if_pos h1] using hb i j
    · simpa only [if_neg h0, if_neg h1] using hd i j

theorem coeff_ccd_at {R F k : Type*} [CommRing R] [Field F] [Field k]
    (C : Context R F k)
    {A B D : Matrix (Fin 4) (Fin 4) F}
    {A₀ B₀ D₀ : Matrix (Fin 4) (Fin 4) k}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀)
    (hd : MatAt C D D₀) :
    At C (coeff A B D).ccd (coeff A₀ B₀ D₀).ccd := by
  simp only [coeff]
  repeat' first
    | apply ModularRegularAt.add
    | apply rowDet_at
    | assumption

theorem physical_refR (o : Fin 2) (x : L o) :
    Agent31GraphRankCross.refR o x =
      PhysicalReference.refR (physicalBase o) x := by
  exact congrArg CrossPolynomialOperator.Ref.r
    (Agent31GraphRankPhysical.actual_reference o x)

theorem physical_refU (o : Fin 2) (x : L o) :
    Agent31GraphRankCross.refU o x =
      PhysicalReference.refU (physicalBase o) x := by
  exact congrArg CrossPolynomialOperator.Ref.u
    (Agent31GraphRankPhysical.actual_reference o x)

theorem graph_chart_ccd_at (o : Fin 2) :
    At (context o)
      (chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd
      (chartCoeff anchor (CrossRuling.ell o) (CrossRuling.mu o)).ccd := by
  let l := Agent31GraphRankCross.left_regular o
  let m := Agent31GraphRankCross.right_regular o
  have hrL := l.r
  have hrM := m.r
  have huL := l.u
  have huM := m.u
  rw [physical_refR] at hrL hrM
  rw [physical_refU] at huL huM
  have ha := matrix_sub (context o) hrM hrL
  have hb : MatAt (context o)
      (-PhysicalReference.refU (physicalBase o) (graphRoot o))
      (-PhysicalReference.refU anchor (CrossRuling.ell o)) :=
    fun i j => ModularRegularAt.neg (context o) (huL i j)
  unfold chartCoeff chartConstant difference
  exact ModularRegularAt.sub (context o)
    (coeff_ccd_at (context o) (block (context o) ha 0)
      (block (context o) hb 0) (block (context o) huM 0))
    (coeff_ccd_at (context o) (block (context o) ha 1)
      (block (context o) hb 1) (block (context o) huM 1))

/-- Nonvanishing of the actual graph pivot, not a graph
specialization of an arbitrary fraction-field identity. -/
theorem graph_ccd_nonzero (o : Fin 2) :
    (chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd ≠ 0 :=
  regular_ne o (graph_chart_ccd_at o)
    (Agent34PhysicalUnits.ccd_mark_nonzero o)

theorem graph_ref_left_nonzero (o : Fin 2) :
    (PhysicalReference.refR (physicalBase o) (graphRoot o)).det ≠ 0 := by
  have h := (Agent31GraphRankCross.left_regular o).r
  rw [physical_refR] at h
  exact regular_ne o (matrix_det (context o) h) (by fin_cases o <;> decide)

theorem graph_ref_right_nonzero (o : Fin 2) :
    (PhysicalReference.refR (physicalBase o) (graphOther o)).det ≠ 0 := by
  have h := (Agent31GraphRankCross.right_regular o).r
  rw [physical_refR] at h
  exact regular_ne o (matrix_det (context o) h) (by fin_cases o <;> decide)

end
end Brent.Paper2.Nonlinear.Agent52GraphPivot
