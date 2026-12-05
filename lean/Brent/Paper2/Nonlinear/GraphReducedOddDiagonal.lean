import Brent.Paper2.Nonlinear.GraphDiagonalOdd
import Brent.Paper2.Nonlinear.ArchiveInverseJetTransport
import Brent.Paper2.Nonlinear.OddJetSlotBinding

/-! The full physical odd diagonal identity is the actual reduced
archive remainder identity. Both the moving constant affine term
and the moving cubic are subtracted exactly; no derivative term is
discarded in passing to the seven-coefficient odd representation. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphDiagonalOdd
open PhysicalSource FirstJetPath CrossBoundary
open CrossPolynomialOperator
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open GraphDiagonalCross (oddNumerator)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "t" => rulingRatio (physicalBase o)
local notation "c" => diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o)
local notation "d" => diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o)

theorem inverse_affine_diagonal (ch : Fin 2) :
    ringAffine (OddJetCoefficients.inverseAffineJet b t l m ch) c d =
      if ch=0 then J (JetSpectral.movingData b t l m).left c
      else J (JetSpectral.movingData b t l m).right d := by
  rw [ArchiveInverseJetTransport.actual_inverse_affine o ch]
  fin_cases ch <;>
    simp [ringAffine, movingInverseAffine, J, JetSpectral.movingData,
      JetSpectral.movingRef]

theorem actual_archive_baseline_odd (ch : Fin 2) :
    CommutatorIdentities.odd
      (OddJetCoefficients.physicalOddAffine b t l m 0 0)
      (OddJetCoefficients.physicalOddAffine b t l m 1 0)
      (OddJetCoefficients.inverseAffineJet b t l m ch 0) = 0 := by
  rw [ArchiveInverseJetTransport.actual_inverse_affine o ch]
  fin_cases ch
  · exact actual_baseline_odd_zero o 0
  · exact actual_baseline_odd_zero o 1

theorem actual_archive_odd_diagonal (ch : Fin 2) :
    CommutatorIdentities.odd
      (ringAffine (OddJetCoefficients.physicalOddAffine b t l m 0) c d)
      (ringAffine (OddJetCoefficients.physicalOddAffine b t l m 1) c d)
      (ringAffine (OddJetCoefficients.inverseAffineJet b t l m ch) c d) = 0 := by
  have hd := (GraphAxis.physical_graph_chart o 0 b.A⁻¹).distinct
  rw [← OddJetSlotBinding.moving_affine_binding b t l m hd 0,
    ← OddJetSlotBinding.moving_affine_binding b t l m hd 1,
    inverse_affine_diagonal]
  exact actual_odd_diagonal_zero o ch

theorem actual_raw_odd_diagonal_zero (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (OddJetCoefficients.oddCoeffJet b t l m ch i j) c d = 0 := by
  let A := OddJetCoefficients.physicalOddAffine b t l m 0
  let B := OddJetCoefficients.inverseAffineJet b t l m ch
  let C := OddJetCoefficients.physicalOddAffine b t l m 1
  have he := OddJetCoefficients.comm_expand A B C c d i j
  change (CommutatorIdentities.odd (ringAffine A c d) (ringAffine C c d)
      (ringAffine B c d)) i j =
    (CommutatorIdentities.odd (A 0) (C 0) (B 0)) i j +
      CubicReduction.eval (OddJetCoefficients.oddCoeffJet b t l m ch i j) c d at he
  have hz : CommutatorIdentities.odd (ringAffine A c d) (ringAffine C c d)
      (ringAffine B c d) = 0 := actual_archive_odd_diagonal o ch
  have hb : CommutatorIdentities.odd (A 0) (C 0) (B 0) = 0 :=
    actual_archive_baseline_odd o ch
  rw [hz, hb] at he
  simpa only [Matrix.zero_apply, zero_add] using he.symm

/-- Exact last-diagonal-row input for the original 448-column odd
derivative operator, with the complete archive remainder jet. -/
theorem actual_reduced_odd_diagonal_zero (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (OddJetCoefficients.actualReduced b t l m ch i j) c d = 0 := by
  unfold OddJetCoefficients.actualReduced OddJetCoefficients.reduceJet
  exact (CubicReduction.on_cubic _ _ _ c d (actual_odd_cubic_zero o)).symm.trans
    (actual_raw_odd_diagonal_zero o ch i j)

end
end Brent.Paper2.Nonlinear.Receiving.GraphDiagonalOdd
