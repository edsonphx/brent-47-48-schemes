import Brent.Paper2.Nonlinear.ActualGenericCrossRows
import Brent.Paper2.Nonlinear.Agent33MarkedDescentFinal
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsCubic

/-! C195-F final generic elimination. The rank condition, coefficient
specialization, spectral conditions, root-swap equations, parity,
and actual marked descent are no longer extra assumptions.
The two pure-axis matrices are precisely the remaining C195-G input. -/
namespace Brent.Paper2.Nonlinear.ActualGenericCrossClosure
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.ActualCrossReduction Receiving.ActualCrossQuotient
open Receiving.ActualGenericCrossRows
open Receiving.Agent26CrossBoundary (column)
open CrossProjectorBinding (vec offBlock)
open Agent27RankSource (K base firstRoot secondRoot)
open Agent34PhysicalUnits
noncomputable section
local instance : DecidableEq K := Classical.decEq K

/-- The two modular localizations have the SAME generic field and
physical graph source. Their different marks are not identified. -/
theorem source_same : Agent30OddRankSource.base=base := rfl
theorem left_root_same : Agent30OddRankSource.firstRoot=firstRoot := rfl
theorem right_root_same : Agent30OddRankSource.secondRoot=secondRoot := rfl

def v : Input K := orderedInput 0 0
def axes : Prop :=
  (∀ h : Fin 2,leftMatrix base v firstRoot secondRoot h 0=0) ∧
  (∀ h : Fin 2,rightMatrix base v firstRoot secondRoot h 1=0)

theorem axis_entry (ha : axes) (h g : Fin 2) (i : Fin 32) :
    actualVector base v firstRoot secondRoot h g
      (GenericCrossRank128.axisColumn i)=0 := by
  by_cases hi : i.val<16
  · let e : Fin 16 := ⟨i.val,hi⟩
    have eq : GenericCrossRank128.axisColumn i=column 0 0 e := by
      apply Fin.ext
      simp [GenericCrossRank128.axisColumn,column,e,hi]
    rw [eq,actualVector,pack_at]
    simp [coefficients,ha.1 h,vec,offBlock,CrossProjectorBinding.blockAt8]
  · let e : Fin 16 := ⟨i.val-16,by have ht := i.isLt; omega⟩
    have eq : GenericCrossRank128.axisColumn i=column 1 1 e := by
      apply Fin.ext
      have ht := i.isLt
      simp [GenericCrossRank128.axisColumn,column,e,hi] <;> omega
    rw [eq,actualVector,pack_at]
    simp [coefficients,ha.2 h,vec,offBlock,CrossProjectorBinding.blockAt8]

/-- Full 160-vector vanishing after the 32 pure-axis coordinates
are eliminated. Only the 128 remaining columns are tested by the
generic interior minor, not the graph-specialized derivative rows. -/
theorem vector_zero (ha : axes) (h g : Fin 2) :
    actualVector base v firstRoot secondRoot h g=0 := by
  apply GenericCrossRank128.actual_kernel g
  · intro i
    rw [source_same,left_root_same,right_root_same]
    exact interior_divisibility (actual_openChart 0 0)
      actual_ccd_nonzero (receiver_reference 0) (omega_nonzero 0) h g i
  · exact axis_entry ha h g

theorem coefficient_zero (ha : axes) (h : Fin 2) :
    ∀ ch k,coefficients base v firstRoot secondRoot h ch k=0 :=
  zero_of_packed (actual_openChart 0 0) h (vector_zero ha h)

/-- The exact cross-vanishing proposition consumed by the marked
descent. There are no further rank, spectral, or parity assumptions. -/
theorem crossZeros_of_axes (ha : axes) :
    Agent33MarkedDescentChart.CrossZeros := by
  constructor
  · intro h k
    have e := coefficient_zero ha h 0 k
    simpa [coefficients,v,Agent33MarkedDescentChart.gv] using e
  · intro h k
    have e := coefficient_zero ha h 1 k
    simpa [coefficients,v,Agent33MarkedDescentChart.gv] using e

theorem axes_of_crossZeros (hz : Agent33MarkedDescentChart.CrossZeros) : axes :=
  ⟨fun h => hz.1 h 0,fun h => hz.2 h 1⟩

theorem crossZeros_iff_axes : Agent33MarkedDescentChart.CrossZeros ↔ axes :=
  ⟨axes_of_crossZeros,crossZeros_of_axes⟩

/-- Strongest currently justified downstream dimension statement
from this generic cross elimination. Both remaining geometric
inputs are named explicitly, not hidden in a rank hypothesis. -/
theorem dimension_rank_of_axes_odd (ha : axes)
    (ho : Agent33MarkedDescentChart.OddZeros) :
    ringKrullDim Residual.DPS48LocalRing=151 ∧
      Residual.actualJacobian.rank=2153 :=
  Agent33MarkedDescentFinal.marked_dimension_rank (crossZeros_of_axes ha) ho

end
end Brent.Paper2.Nonlinear.ActualGenericCrossClosure
