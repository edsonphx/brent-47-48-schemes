import Brent.Paper2.Nonlinear.ActualOddGraphConstant
import Brent.Paper2.Nonlinear.ActualOddGraphInterior
import Brent.Paper2.Nonlinear.ActualOddInfinityJet
import Brent.Paper2.Nonlinear.ActualOddDiagonalJet

/-! Unconditional elimination of the actual odd graph first jet.
The constant vector is eliminated first. The five derivative row
families are then obtained from full physical jet identities, so the
coefficient of the moving operator is retained until it disappears
by the independently established constant-vector theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualGraphOddClosure
open scoped BigOperators
open OddInterior OddJetCoefficients
open RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open GraphRankOdd (graphOddData)
open GraphRankOddOperator (row)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem actual_cubic_derivative (i : Fin 32) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      OddRankPolynomial.rulingRow (graphOddData o).source false i j)=0 := by
  have ht := OddGraphJetRows.tangent_sum (graphPacked b p l m)
    (fun j => OddRankPolynomial.rulingRow (MovingCubicRulingRows.movingData o)
      false i j) (actual_constant_zero o) (MovingCubicRulingRows.actual_full_cubic o i)
  have hw (j : Fin 448) :
      (OddRankPolynomial.rulingRow (MovingCubicRulingRows.movingData o)
        false i j).fst=
      OddRankPolynomial.rulingRow (graphOddData o).source false i j :=
    MovingCubicRulingRows.moving_row_fst o i j
  have hv (j : Fin 448) : (graphPacked b p l m j).snd=
      GraphRankElimination.oddDerivative o j := congrFun (graphPacked_snd b p l m) j
  simpa only [hw,hv] using ht

theorem actual_cubic_derivative_rows
    (i : Fin 328) (hi : 232≤i.val) (hj : i.val<264) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      row (graphOddData o) 0 0 i j)=0 := by
  have h104 : ¬i.val<104 := by omega
  have h168 : ¬i.val<168 := by omega
  have h232 : ¬i.val<232 := by omega
  simp only [row,if_neg h104,if_neg h168,if_neg h232,if_pos hj]
  exact actual_cubic_derivative o (Fin.ofNat 32 (i.val-232))

/-- Every constant template in the differentiated graph operator is
an actual infinity, cubic-ruling or diagonal identity. -/
theorem actual_derivative_constant_rows (i : Fin 328) (hi : 168≤i.val) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      row (graphOddData o) 0 0 i j)=0 := by
  by_cases h1 : i.val<232
  · exact ActualOddInfinityJet.derivative_rows o (actual_constant_zero o) i hi h1
  by_cases h2 : i.val<264
  · exact actual_cubic_derivative_rows o i (by omega) h2
  · exact ActualOddDiagonalJet.derivative_rows o (actual_constant_zero o) i (by omega)

/-- The original 448-entry odd derivative vector is zero, with no
remaining physical, boundary, cubic, diagonal or rank hypothesis. -/
theorem actual_derivative_zero : GraphRankElimination.oddDerivative o=0 :=
  GraphRankElimination.odd_kernel_of_rows o _
    (ActualOddGraphInterior.derivative_rows o (actual_constant_zero o))
    (ActualMovingOddBoundary.derivative_rows o (actual_constant_zero o))
    (actual_derivative_constant_rows o)

/-- All fourteen original coefficient matrices vanish in the full
dual-number algebra. Complementary entries vanish by physical parity. -/
theorem actual_full_coefficients_zero : graphCoefficients b p l m=0 := by
  apply graph_coeff_zero_of_jets b p l m
    (ActualOddGraphInterior.actual_odd_support o)
    (ActualOddGraphInterior.actual_inverse_support o)
  · funext j
    exact actual_constant_zero o j
  · exact actual_derivative_zero o

end
end Brent.Paper2.Nonlinear.Receiving.ActualGraphOddClosure
