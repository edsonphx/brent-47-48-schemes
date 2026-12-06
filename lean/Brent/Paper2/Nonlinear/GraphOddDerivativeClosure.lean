import Brent.Paper2.Nonlinear.GraphOddInteriorClosure
import Brent.Paper2.Nonlinear.GraphOddInfinityRows
import Brent.Paper2.Nonlinear.GraphOddCubicRows

/-! Complete elimination of the actual odd graph coefficient jet.
All 328 rows of the archived operator are supplied by the original
physical matrices.  The constant vector is first eliminated independently,
so taking first derivatives discards no operator variation. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddDerivativeClosure
open PhysicalSource FirstJetPath OddJetCoefficients OddInterior
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open CrossComplement (graph_ratio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

/-- All actual 448 odd coefficient derivatives vanish. -/
theorem actual_odd_derivative : GraphRankElimination.oddDerivative o=0 := by
  apply GraphRankElimination.odd_kernel_of_rows o
  · exact GraphOddInteriorClosure.actual_derivative_interior o
      (GraphOddConstantClosure.actual_packed_constant_zero o)
  · exact GraphOddConstantClosure.actual_finite_boundary_derivative_rows o
  · intro i hi
    by_cases h0 : i.val<232
    · exact GraphOddInfinityRows.actual_infinity_derivative_rows o i hi h0
    by_cases h1 : i.val<264
    · exact GraphOddCubicRows.actual_cubic_derivative_rows o i (by omega) h1
    · exact GraphOddConstantClosure.actual_diagonal_derivative_rows o i (by omega)

/-- The fourteen full matrix coefficients vanish as dual numbers.
Physical parity supplies the off-block entries; no coefficient is omitted. -/
theorem actual_graph_coefficients : graphCoefficients b p l m=0 := by
  apply graph_coeff_zero_of_jets
  · simpa only [graph_ratio o] using
      GraphOddInteriorClosure.actual_odd_affine_odd o
  · simpa only [graph_ratio o] using
      GraphOddInteriorClosure.actual_inverse_affine_even o
  · funext j
    exact GraphOddConstantClosure.actual_packed_constant_zero o j
  · exact actual_odd_derivative o

theorem actual_graph_packed : graphPacked b p l m=0 := by
  rw [graphPacked,actual_graph_coefficients]
  rfl

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddDerivativeClosure
