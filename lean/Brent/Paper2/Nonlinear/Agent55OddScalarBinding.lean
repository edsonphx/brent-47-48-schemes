import Brent.Paper2.Nonlinear.Agent55OddRankAlternative
import Brent.Paper2.Nonlinear.Agent44OddClosureEvaluation

/-! The additional scalar condition for the alternative odd rank
certificate, expressed directly in the marked physical numerator.
The identity below is an equivalence, not an assertion of vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent55OddRankAlternative
open scoped BigOperators
open Receiving PhysicalSource
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent44OddClosure (vector vector_entry)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

def rawZero : CubicReduction.Coeff K :=
  Receiving.Agent29FinalRemainder.unreduced base
    (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot 0 0 0

def cubic : CubicReduction.Coeff K :=
  Receiving.ActualCubic.chartCoeff base firstRoot secondRoot

theorem coordinate_formula :
    vector 0 = rawZero.c - (rawZero.ccd / cubic.ccd) * cubic.c := by
  have h := vector_entry 0 0 0 0
  change vector 0 =
    (CubicReduction.reduce rawZero cubic).c at h
  exact h

theorem coordinate_iff :
    vector 0=0 ↔ cubic.ccd * rawZero.c = rawZero.ccd * cubic.c := by
  rw [coordinate_formula]
  have hp : cubic.ccd ≠ 0 := Agent34PhysicalUnits.actual_ccd_nonzero
  constructor
  · intro h
    have e : rawZero.c = (rawZero.ccd / cubic.ccd) * cubic.c :=
      sub_eq_zero.mp h
    calc
      cubic.ccd * rawZero.c =
          (rawZero.ccd / cubic.ccd * cubic.ccd) * cubic.c := by rw [e]; ring
      _ = rawZero.ccd * cubic.c := by rw [div_mul_cancel₀ _ hp]
  · intro h
    apply (mul_left_cancel₀ hp)
    rw [mul_zero, mul_sub]
    have e : cubic.ccd * (rawZero.ccd / cubic.ccd * cubic.c) =
        rawZero.ccd * cubic.c := by
      calc
        _ = (rawZero.ccd / cubic.ccd * cubic.ccd) * cubic.c := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hp]
    rw [e,h,sub_self]

/-- Conditional marked closure using the scalar identity in place
of every quadratic ruling equation. -/
theorem marked_odd_of_scalar
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hb : ∀ i : Fin 64,
      AdjoinRoot.mk Agent30OddRankBoundary.genericQuadratic
        (Agent30OddRankElimination.boundaryNumerator vector i)=0)
    (hr : ∀ i : Fin 296, 232≤i.val → i.val<264 →
      ∑ k : Fin 448,vector k*Agent30OddRankPolynomial.row
        Agent30OddRankActual.physical 0 0 i k=0)
    (hs : cubic.ccd * rawZero.c = rawZero.ccd * cubic.c) :
    Agent33MarkedDescentChart.OddZeros := by
  apply Agent44OddClosure.vector_is_marked.mpr
  apply physical_kernel_of_rows vector (Agent44OddClosure.interior_rows hx) hb _
    (coordinate_iff.mpr hs)
  intro i hi hj
  by_cases h : i.val<232
  · exact Agent44OddClosure.infinity_rows i hi h
  · exact hr i (by omega) hj

end
end Brent.Paper2.Nonlinear.Agent55OddRankAlternative
