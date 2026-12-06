import Brent.Paper2.Nonlinear.GraphPhysicalFirstJet
import Brent.Paper2.Nonlinear.SourceEvenSpectrum

/-! The original four odd scalar certificates imply the full odd
commutator derivative on the selected graph field. Simple spectrum
follows from the exact physical spectral-gap factorizations;
the zero identities themselves are the characteristic-zero physical
polynomial certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddFirstJet
open PhysicalSource FirstJetNormalizedDiagonal FirstJetCrossPhysical
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o

theorem source_even_weight_regular (i : Fin 4) :
    ModularRegularAt.At (RankSource.ctx o)
      (evenWeight RankSource.base.physical i)
      (evenWeight RankSource.anchor.physical i) := by
  exact ModularRegularAt.div (RankSource.ctx o)
    (RankPhysical.physical_regular o 0 0 i i).2
    (RankPhysical.physical_regular o 0 1 i i).2
    (by fin_cases i <;> decide)

theorem source_even_weight_injective :
    Function.Injective (evenWeight RankSource.base.physical) := by
  intro i j he
  by_contra hij
  have hn : evenWeight RankSource.base.physical i -
      evenWeight RankSource.base.physical j ≠ 0 :=
    OrderedCoverPhysicalUnits.generic_ne
      (ModularRegularAt.sub (RankSource.ctx o)
        (source_even_weight_regular o i) (source_even_weight_regular o j))
      (by fin_cases i <;> fin_cases j <;> first | contradiction | decide)
  exact hn (sub_eq_zero.mpr he)

theorem even_weight_map (i : Fin 4) :
    evenWeight b.physical i =
      RankGraph.baseFieldMap o (evenWeight RankSource.base.physical i) := by
  rw [physicalBase, GraphRankPhysical.physical_map]
  simp only [evenWeight, map_div₀, MarkedDescentNaturality.E_map]

/-- The exact physical spectral-gap formulas give simple spectrum
using only the already available source and reference units. -/
theorem actual_even_weight_injective : Function.Injective (evenWeight b.physical) :=
  evenDiagonalRatio_injective b.physical
    (GraphAxis.physical_graph_open o).physical
    (GraphPhysicalFirstJet.E1_nonzero o)

/-- Both parity blocks of the actual odd commutator derivative
vanish, with the moving even normalizer retained. -/
theorem actual_odd_derivative (g : Fin 2) :
    commutatorDotAt b (rulingRatio b) (referenceDot b (rulingRatio b)) g = 0 := by
  apply full_odd_derivative b (rulingRatio b)
    (referenceDot b (rulingRatio b)) (evenNormDot b (rulingRatio b))
    (GraphPhysicalFirstJet.actual_cross_jet o) (actual_even_weight_injective o)
  intro i
  rw [commutator_diagonal_binding, GraphPhysicalFirstJet.actual_first_jet o, zero_mul]

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddFirstJet
