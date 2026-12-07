import Brent.Paper2.Residual.RationalAnchorPowerReduction
import Brent.Paper2.Residual.ActualCyclicPair

/-! Denominator-safe reduction of the unchanged original paired cyclic
pivot. Its modular nonsingularity proves rational nonsingularity without
replaying the rational inverse product. -/
namespace Brent.Paper2.Residual.RationalAnchorReduction
open Brent.Paper2.Spectral.TransferJacobian (row col)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem pair_pivot_binding (e : Fin 2) :
    ∀ i j, RationalReduction.good (p:=3943) (RationalAnchor.pairPivot e.val i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.pairPivot e.val i j)=
        ActualCyclicPair.pivot e i j := by
  intro i j
  exact power_basis_binding (Fin.ofNat 2 (j.val/4))
    (Fin.ofNat 8 (2*(Fin.ofNat 4 j.val).val+e.val))
    (row (ActualCyclicPair.rowIndex i)) (col e.val (ActualCyclicPair.rowIndex i))

theorem pair_pivot_det_ne_zero (e : Fin 2) :
    (RationalAnchor.pairPivot e.val).det≠0 :=
  RationalReduction.det_nonzero_of_binding _ _ (pair_pivot_binding e)
    (ActualCyclicPair.det_ne_zero e)

end Brent.Paper2.Residual.RationalAnchorReduction
